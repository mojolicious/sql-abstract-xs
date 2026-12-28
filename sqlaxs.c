/* Copyright (C) 2026, Sebastian Riedel.
 *
 * This program is free software, you can redistribute it and/or modify it under the terms of the Artistic License
 * version 2.0. */

/* SQL generation in one pass: the arguments are walked once and the statement is written straight into the result
 * string, there is no intermediate tree. Every function here is a port of the default code path of one or more
 * SQL::Abstract 2.000001 and SQL::Abstract::Pg 1.02 methods, named in the comment above it. Rules that keep it safe:
 *
 * - No Perl code runs while a statement is generated. Get-magic of the arguments is run up front (sqlaxs_arg), tied
 *   and magical data is refused afterwards, and neither undef nor references are ever stringified.
 * - Everything allocated is owned by a mortal, so exceptions can be thrown anywhere.
 * - Nesting is limited, so circular data ends in an exception and not in a stack overflow.
 * - All writes to the statement go through NEED.
 *
 * See docs/Design.md for the longer explanation. */

#define PERL_NO_GET_CONTEXT
#include "sqlaxs.h"

#define MAX_DEPTH  100 /* nested data structures */
#define MAX_OP     64  /* operator or function name from a hash key */
#define MAX_OPT    8   /* quote_char, escape_char and name_sep */
#define MAX_LIT    64  /* sqltrue and sqlfalse */
#define SMALL_KEYS 12  /* hash keys sorted without allocating */
#define SMALL_OPEN 8   /* parentheses around literal SQL matched without allocating */

/* What PostgreSQL takes at most. Data that uses the same array or hash in many places can ask for far more than its
 * own size, and that ends here and not when memory runs out. */
#define MAX_SQL   0x3fffffff
#define MAX_BINDS 65535

typedef sqlaxs_ctx ctx;

/* Parsed once in new(), so options cost nothing per statement */
struct sqlaxs_opts {
  char ql[MAX_OPT], qr[MAX_OPT], esc[MAX_OPT], sep[MAX_OPT];
  char cmp[MAX_OP + 2], cmp_json[MAX_OP + 2], cmp_raw[MAX_OP];
  char sqltrue[MAX_LIT], sqlfalse[MAX_LIT];
  U8   qll, qrl, escl, sepl, cmpl, cmp_jsonl, cmp_rawl, truel, falsel;
  I8   cmp_null;      /* "column => undef" is IS NULL (1), IS NOT NULL (0) or an error (-1) */
  bool lower, arrays, columns, logic_or;
  bool simple;        /* one byte closes and escapes a quoted identifier */
  bool taint;         /* an option that ends up in every statement was tainted */
};

/* Its address marks our objects, see sqlaxs_new */
static const MGVTBL sqlaxs_vtbl = {0, 0, 0, 0, 0, 0, 0, 0};

/* What an expression turned into. SQL::Abstract tells "expanded to nothing" (UNDEF) from "rendered as an empty
 * string" (EMPTY) when it decides about parentheses, so we have to as well. */
enum { R_UNDEF, R_EMPTY, R_SQL };

/* SQL::Abstract::_refkind, VALUE is a plain scalar or an object and always ends up as a bind value */
enum { T_UNDEF, T_VALUE, T_HASH, T_ARRAY, T_LIT, T_LITBIND };

enum {
  K_GENERIC,
  K_IN,
  K_NOT_IN,
  K_BETWEEN,
  K_NOT_BETWEEN,
  K_AND,
  K_OR,
  K_IS,
  K_IS_NOT,
  K_IDENT,
  K_VALUE,
  K_JSON,
  K_NOT,
  K_NEST,
  K_BOOL,
  K_FUNC,
  K_BIND,    /* -bind and -nest with a column are not supported */
  K_NODE,    /* node types of SQL::Abstract's tree, they are plain operators after a column */
  K_RENDER   /* operators SQL::Abstract only uses internally */
};

#define ELEM(a, i) ((a)[i] ? (a)[i] : &PL_sv_undef)
#define COUNT(av)  ((SSize_t)(AvFILLp(av) + 1)) /* AvFILL would ask magic for the length */

#define DEEPER \
  STMT_START { \
    if (++c->depth > MAX_DEPTH) croak("Data structure is nested too deeply"); \
  } STMT_END
#define SHALLOWER c->depth--

/*
 * Output
 */

static void grow(pTHX_ ctx *c, STRLEN n) {
  STRLEN want = c->cur + n;
  if (want < n || want > MAX_SQL) croak("SQL statement is too long");
  want += want / 2;
  if (want > MAX_SQL) want = MAX_SQL;
  SvCUR_set(c->sv, c->cur);
  c->buf = SvGROW(c->sv, want + 1);
  c->cap = SvLEN(c->sv) - 1;
}

#define NEED(n) \
  STMT_START { \
    if ((STRLEN)(c->cap - c->cur) < (STRLEN)(n)) grow(aTHX_ c, (n)); \
  } STMT_END

static void put(pTHX_ ctx *c, const char *p, STRLEN n) {
  NEED(n);
  Copy(p, c->buf + c->cur, n, char);
  c->cur += n;
}

#define PUT(s) put(aTHX_ c, "" s "", sizeof(s) - 1)

/* Keywords in both cases, "case => 'lower'" picks the second */
#define KW(up, lo) put(aTHX_ c, c->o->lower ? "" lo "" : "" up "", sizeof(up) - 1)

#define LOGIC(or) \
  STMT_START { \
    if (or) KW(" OR ", " or "); \
    else KW(" AND ", " and "); \
  } STMT_END

/* Byte and character strings can meet in one statement, which becomes a character string then */
static const char *recode(pTHX_ ctx *c, const char *p, STRLEN *len, bool utf8) {
  STRLEN i;
  SV    *tmp;

  /* The statement so far is the same in both encodings if it is ASCII. If it is not, upgrading it would move
   * everything the callers remember positions of, so the statement is generated again as characters (finish). */
  if (utf8) {
    for (i = 0; i < c->cur && UTF8_IS_INVARIANT((U8)c->buf[i]); i++) ;
    if (i < c->cur) c->restart = TRUE;
    c->utf8 = TRUE;
    return p;
  }

  for (i = 0; i < *len && UTF8_IS_INVARIANT((U8)p[i]); i++) ;
  if (i == *len) return p;
  tmp = newSVpvn_flags(p, *len, SVs_TEMP);
  sv_utf8_upgrade_nomg(tmp);
  *len = SvCUR(tmp);
  return SvPVX(tmp);
}

#define RECODE(p, len, is_utf8) \
  STMT_START { \
    if (cBOOL(is_utf8) != c->utf8) p = recode(aTHX_ c, p, &(len), cBOOL(is_utf8)); \
  } STMT_END

/* For error messages: the start of a name, on one line, so it cannot make up log entries */
static SV *show(pTHX_ const char *p, STRLEN len, bool utf8) {
  SV    *sv;
  char  *s;
  STRLEN i;

  if (len > 60) {
    len = 60;
    if (utf8)
      while (len && UTF8_IS_CONTINUATION((U8)p[len])) len--;
  }
  sv = newSVpvn_flags(p, len, SVs_TEMP | (utf8 ? SVf_UTF8 : 0));
  s  = SvPVX(sv);
  for (i = 0; i < len; i++)
    if ((U8)s[i] < 0x20 || s[i] == 0x7f) s[i] = '?';
  return sv;
}

/*
 * Input
 */

/* Only taint magic is allowed on a value, it runs no code */
static void check_magic(SV *sv) {
  MAGIC *mg;
  for (mg = SvMAGIC(sv); mg; mg = mg->mg_moremagic)
    if (mg->mg_type != PERL_MAGIC_taint && mg->mg_virtual && mg->mg_virtual->svt_get)
      croak("Tied and magical values are not supported");
}

/* Weak references and XS modules that attach data leave magic on arrays and hashes that nothing we call looks at.
 * Everything else (tied, shared, %ENV, magic that wants to be called for reads or writes ...) would run code or
 * return data that changes while we walk it. */
static void check_container(SV *sv) {
  MAGIC *mg;
  if (SvGMAGICAL(sv) || SvSMAGICAL(sv)) croak("Tied and magical arrays and hashes are not supported");
  for (mg = SvMAGIC(sv); mg; mg = mg->mg_moremagic)
    if (mg->mg_type != PERL_MAGIC_backref && mg->mg_type != PERL_MAGIC_arylen_p && mg->mg_type != PERL_MAGIC_ext)
      croak("Tied and magical arrays and hashes are not supported");
}

static int kind(SV *v) {
  SV *rv;

  if (SvGMAGICAL(v)) check_magic(v);
  if (!SvROK(v)) return SvOK(v) ? T_VALUE : T_UNDEF;
  rv = SvRV(v);
  if (SvOBJECT(rv)) return T_VALUE;
  if (SvTYPE(rv) == SVt_PVHV || SvTYPE(rv) == SVt_PVAV) {
    if (SvMAGICAL(rv)) check_container(rv);
    return SvTYPE(rv) == SVt_PVHV ? T_HASH : T_ARRAY;
  }
  if (SvTYPE(rv) > SVt_PVMG) croak("Code, glob and other exotic references are not supported");
  if (SvGMAGICAL(rv)) check_magic(rv);
  if (!SvROK(rv)) return T_LIT;
  rv = SvRV(rv);
  if (SvOBJECT(rv) || SvTYPE(rv) != SVt_PVAV) croak("References to references are not supported, except \\[$sql, @bind]");
  if (SvMAGICAL(rv)) check_container(rv);
  return T_LITBIND;
}

/* String that becomes part of the statement. Undef is not stringified (no warning handler can run), and neither are
 * references (no overloading can run). */
static const char *str(pTHX_ ctx *c, SV *sv, STRLEN *len, const char *what) {
  if (SvGMAGICAL(sv)) {
    check_magic(sv);
    if (c && SvTAINTED(sv)) c->taint = TRUE;
  }
  if (SvROK(sv)) croak("%s must be a string, not a reference", what);
  if (!SvOK(sv)) croak("%s must be a string, not undef", what);
  return SvPV_nomg_const(sv, *len);
}

/* Perl's idea of truth, but without asking objects */
static bool truthy(pTHX_ SV *v) {
  int t = kind(v);
  return t == T_UNDEF ? FALSE : t != T_VALUE || SvROK(v) ? TRUE : cBOOL(SvTRUE_nomg(v));
}

/* ASCII strings without regard to case. Perl's foldEQ needs an interpreter in some versions and not in others. */
static bool fold_eq(const char *a, const char *b, STRLEN n) {
  STRLEN i;
  for (i = 0; i < n; i++)
    if (toLOWER(a[i]) != toLOWER(b[i])) return FALSE;
  return TRUE;
}

static bool has_prefix(const HE *he, char ch) {
  return HeKLEN(he) > 0 && HeKEY(he)[0] == ch;
}

/* A byte string and a UTF-8 string compared by character. Perl's bytes_cmp_utf8 warns about malformed UTF-8, and a
 * warning handler is Perl code, so this is our own. */
static int mixed_cmp(const U8 *b, STRLEN bl, const U8 *u, STRLEN ul) {
  const U8 *be = b + bl, *ue = u + ul;

  while (b < be && u < ue) {
    U8 cb = *b++, cu = *u++;

    /* Two bytes for a character below 256, everything else is larger than any byte */
    if (!UTF8_IS_INVARIANT(cu)) {
      if ((cu != 0xc2 && cu != 0xc3) || u == ue || (*u & 0xc0) != 0x80) return -1;
      cu = (U8)(((cu & 0x03) << 6) | (*u++ & 0x3f));
    }
    if (cb != cu) return cb < cu ? -1 : 1;
  }
  return b < be ? 1 : u < ue ? -1 : 0;
}

/* "sort keys" compares characters, so keys with and without the UTF-8 flag cannot just be compared as bytes */
static int key_cmp(const HE *a, const HE *b) {
  STRLEN la = HeKLEN(a), lb = HeKLEN(b);
  int    r;

  if (!HeKUTF8(a) == !HeKUTF8(b)) {
    r = memcmp(HeKEY(a), HeKEY(b), la < lb ? la : lb);
    return r ? r : (la > lb) - (la < lb);
  }
  return HeKUTF8(a) ? -mixed_cmp((const U8 *)HeKEY(b), lb, (const U8 *)HeKEY(a), la)
                    : mixed_cmp((const U8 *)HeKEY(a), la, (const U8 *)HeKEY(b), lb);
}

static int key_cmp_qsort(const void *a, const void *b) {
  return key_cmp(*(HE *const *)a, *(HE *const *)b);
}

/* Hash entries in the order of "sort keys %$hash". They stay valid because nothing can change the hash while we
 * walk it. Iterating to the end leaves the iterator of the hash reset, like "keys" does. */
static HE **sorted(pTHX_ HV *h, HE **small, I32 *np) {
  I32  max = hv_iterinit(h), n = 0, a, b;
  HE **v   = small, *he;

  if (max > SMALL_KEYS) v = (HE **)SvPVX(sv_2mortal(newSV((STRLEN)max * sizeof(HE *))));
  while ((he = hv_iternext(h)))
    if (n < max) v[n++] = he;
  if (n > SMALL_KEYS) qsort(v, n, sizeof(HE *), key_cmp_qsort);
  else
    for (a = 1; a < n; a++) {
      HE *x = v[a];
      for (b = a; b > 0 && key_cmp(v[b - 1], x) > 0; b--) v[b] = v[b - 1];
      v[b] = x;
    }
  *np = n;
  return v;
}

/*
 * Bind values
 */

static void push_bind(pTHX_ ctx *c, SV *sv) {
  if (c->nbind == c->capbind) {
    SSize_t cap = c->capbind * 2 < MAX_BINDS ? c->capbind * 2 : MAX_BINDS;
    SV     *b;
    if (c->nbind == MAX_BINDS) croak("More than %d bind values are not supported", MAX_BINDS);
    b = sv_2mortal(newSV((STRLEN)cap * sizeof(SV *)));
    Copy(c->bind, SvPVX(b), c->nbind, SV *);
    c->bind    = (SV **)SvPVX(b);
    c->capbind = cap;
  }
  c->bind[c->nbind++] = sv;
}

/* The caller gets copies, like "return @bind" would make them */
static void push_copy(pTHX_ ctx *c, SV *v) {
  if (SvGMAGICAL(v)) check_magic(v);
  push_bind(aTHX_ c, sv_mortalcopy(v));
}

/* SQL::Abstract::_bindtype */
static void push_value(pTHX_ ctx *c, SV *v) {
  AV *pair;

  if (!c->o->columns) {
    push_copy(aTHX_ c, v);
    return;
  }
  if (SvGMAGICAL(v)) check_magic(v);
  pair = newAV();
  push_bind(aTHX_ c, sv_2mortal(newRV_noinc((SV *)pair)));
  av_push(pair, c->col ? newSVpvn_flags(c->col, c->collen, c->colutf8 ? SVf_UTF8 : 0) : newSV(0));
  av_push(pair, newSVsv(v));
}

/* SQL::Abstract::_render_bind */
static void placeholder(pTHX_ ctx *c, SV *v) {
  PUT("?");
  push_value(aTHX_ c, v);
}

/* -json => $value, the unary operator SQL::Abstract::Pg adds */
static void json(pTHX_ ctx *c, SV *v) {
  HV *h;

  if (SvGMAGICAL(v)) check_magic(v);
  h = newHV();
  push_bind(aTHX_ c, sv_2mortal(newRV_noinc((SV *)h)));
  (void)hv_stores(h, "json", newSVsv(v));
  PUT("?");
}

/* SQL::Abstract::_assert_bindval_matches_bindtype */
static void check_pair(pTHX_ SV *v) {
  if (kind(v) != T_ARRAY || COUNT((AV *)SvRV(v)) != 2)
    croak("bindtype 'columns' selected, you need to pass: [column_name => bind_value]");
}

/*
 * Literal SQL and identifiers
 */

/* \'sql' */
static void literal(pTHX_ ctx *c, SV *sv) {
  STRLEN      len;
  const char *p = str(aTHX_ c, sv, &len, "Literal SQL");

  if (!len) croak("Literal SQL must not be empty");
  RECODE(p, len, SvUTF8(sv));
  put(aTHX_ c, p, len);
}

/* The bind values of \[$sql, @bind]. SQL::Abstract::Pg takes them as they are in some places (raw). */
static void literal_values(pTHX_ ctx *c, AV *av, bool raw) {
  SSize_t n = COUNT(av), i;
  SV    **a = AvARRAY(av);

  for (i = 1; i < n; i++) {
    if (c->o->columns && !raw) check_pair(aTHX_ ELEM(a, i));
    push_copy(aTHX_ c, ELEM(a, i));
  }
}

/* \[$sql, @bind] */
static void literal_binds(pTHX_ ctx *c, AV *av, bool raw) {
  if (COUNT(av) < 1) croak("Literal SQL with bind values must be in the form \\[$sql, @bind]");
  literal(aTHX_ c, ELEM(AvARRAY(av), 0));
  literal_values(aTHX_ c, av, raw);
}

/* SQL::Abstract::_assert_pass_injection_guard with the default guard: no ";" and no line that starts with "go " */
static void guard(pTHX_ const char *p, STRLEN len, bool utf8) {
  const char *e = p + len, *s = p, *l;
  bool        bad = cBOOL(memchr(p, ';', len));

  while (!bad && s < e) {
    for (l = s; l < e && isSPACE(*l); l++) ;
    if (e - l >= 3 && (l[0] == 'g' || l[0] == 'G') && (l[1] == 'o' || l[1] == 'O') && isSPACE(l[2])) bad = TRUE;
    else if ((s = (const char *)memchr(s, '\n', e - s))) s++;
    else break;
  }
  if (bad)
    croak("Possible SQL injection attempt '%" SVf "', use literal SQL (\\'...' or \\['...']) if this is intended",
      SVfARG(show(aTHX_ p, len, utf8)));
}

static void quote_part(pTHX_ ctx *c, const char *p, const char *e) {
  const sqlaxs_opts *o   = c->o;
  STRLEN             n   = e - p, m;
  const char        *run = p;

  if (n == 1 && *p == '*') {
    PUT("*");
    return;
  }

  /* Nothing to escape, which is almost always the case */
  if (o->simple && !memchr(p, o->qr[0], n)) {
    NEED(n + o->qll + 1);
    Copy(o->ql, c->buf + c->cur, o->qll, char);
    c->cur += o->qll;
    Copy(p, c->buf + c->cur, n, char);
    c->cur += n;
    c->buf[c->cur++] = o->qr[0];
    return;
  }

  put(aTHX_ c, o->ql, o->qll);
  while (p < e) {
    n = e - p;
    m = n >= o->escl && memEQ(p, o->esc, o->escl) ? o->escl : n >= o->qrl && memEQ(p, o->qr, o->qrl) ? o->qrl : 0;
    if (!m) {
      p++;
      continue;
    }
    put(aTHX_ c, run, p - run);
    put(aTHX_ c, o->esc, o->escl);
    run = p;
    p += m;
  }
  put(aTHX_ c, run, e - run);
  put(aTHX_ c, o->qr, o->qrl);
}

/* SQL::Abstract::_quote and _expand_ident: split on name_sep, "*" stays bare, quote and escape characters are
 * escaped, and without quote_char the injection guard applies. Stricter than the original: no empty names, no empty
 * parts and no NUL bytes. */
static void ident(pTHX_ ctx *c, const char *p, STRLEN len, bool utf8) {
  const sqlaxs_opts *o    = c->o;
  const char        *sep  = o->sep, *e, *s, *part;
  STRLEN             sepl = o->sepl;

  if (!len) croak("Identifiers must not be empty");
  if (memchr(p, '\0', len)) croak("Identifiers must not contain NUL bytes");
  RECODE(p, len, utf8);
  e = p + len;

  /* SQL::Abstract splits unquoted identifiers on "." if there is no name_sep */
  if (!o->qll && !sepl) {
    sep  = ".";
    sepl = 1;
  }

  for (part = p;; part = s + sepl) {
    s = !sepl ? NULL : sepl == 1 ? (const char *)memchr(part, sep[0], e - part) : ninstr(part, e, sep, sep + sepl);
    if ((s ? s : e) == part)
      croak("Identifier \"%" SVf "\" has an empty part", SVfARG(show(aTHX_ p, len, c->utf8)));
    if (o->qll) quote_part(aTHX_ c, part, s ? s : e);
    else guard(aTHX_ part, (s ? s : e) - part, c->utf8);
    if (!s) break;
    if (o->qll) put(aTHX_ c, sep, sepl);
  }
  if (!o->qll) put(aTHX_ c, p, len);
}

/* A column that is checked like every other, for a condition that turns out not to need its name */
static void check_ident(pTHX_ ctx *c, const char *p, STRLEN len, bool utf8) {
  STRLEN mark = c->cur;
  bool   was_utf8 = c->utf8, restart = c->restart;

  ident(aTHX_ c, p, len, utf8);
  c->cur     = mark;
  c->utf8    = was_utf8;
  c->restart = restart;
}

static void ident_sv(pTHX_ ctx *c, SV *v, const char *what) {
  STRLEN      len;
  const char *p = str(aTHX_ c, v, &len, what);
  ident(aTHX_ c, p, len, cBOOL(SvUTF8(v)));
}

/* What SQL::Abstract::_quote accepts: a name, or a reference to literal SQL */
static void name(pTHX_ ctx *c, SV *v, const char *what) {
  int t = kind(v);
  if (t == T_LIT) literal(aTHX_ c, SvRV(v));
  else if (t == T_VALUE && !SvROK(v)) ident_sv(aTHX_ c, v, what);
  else croak("%s must be a string or a reference to literal SQL", what);
}

/*
 * Operators
 */

/* SQL::Abstract::_normalize_op: lower case, no leading "-", whitespace becomes "_". Stricter than the original:
 * printable ASCII only, and no trailing digits, which SQL::Abstract strips with a deprecation warning. */
static STRLEN normalize(pTHX_ const char *p, STRLEN len, bool utf8, char *op) {
  STRLEN i = len > 1 && p[0] == '-' ? 1 : 0, n = 0;
  bool   space = FALSE;

  if (len - i > MAX_OP)
    croak("Operator \"%" SVf "...\" is too long", SVfARG(show(aTHX_ p, 20, FALSE)));
  for (; i < len; i++) {
    U8 ch = (U8)p[i];
    if (ch < 0x20 || ch > 0x7e)
      croak("Operator \"%" SVf "\" contains unsupported characters", SVfARG(show(aTHX_ p, len, utf8)));
    if (ch == ' ') {
      if (!space) op[n++] = '_';
      space = TRUE;
      continue;
    }
    space   = FALSE;
    op[n++] = toLOWER(ch);
  }
  if (!n) croak("Operators must not be empty");
  if (isDIGIT(op[n - 1]))
    croak("Operator \"%" SVf "\" must not end with a digit", SVfARG(show(aTHX_ p, len, utf8)));
  if (memchr(op, ';', n)) guard(aTHX_ p, len, utf8);
  return n;
}

static int op_kind(const char *op, STRLEN n) {
  static const struct {
    const char *name;
    U8          len, kind;
  } ops[] = {
    {"in", 2, K_IN},
    {"not_in", 6, K_NOT_IN},
    {"between", 7, K_BETWEEN},
    {"not_between", 11, K_NOT_BETWEEN},
    {"and", 3, K_AND},
    {"or", 2, K_OR},
    {"is", 2, K_IS},
    {"is_not", 6, K_IS_NOT},
    {"ident", 5, K_IDENT},
    {"value", 5, K_VALUE},
    {"json", 4, K_JSON},
    {"not", 3, K_NOT},
    {"nest", 4, K_NEST},
    {"bool", 4, K_BOOL},
    {"func", 4, K_FUNC},
    {"bind", 4, K_BIND},
    {"op", 2, K_NODE},
    {"row", 3, K_NODE},
    {"list", 4, K_NODE},
    {"values", 6, K_NODE},
    {"literal", 7, K_NODE},
    {"keyword", 7, K_NODE},
    {"select", 6, K_NODE},
    {"insert", 6, K_NODE},
    {"update", 6, K_NODE},
    {"delete", 6, K_NODE},
    {"asc", 3, K_RENDER},
    {"desc", 4, K_RENDER},
    {"is_null", 7, K_RENDER},
    {"is_not_null", 11, K_RENDER},
    {",", 1, K_RENDER}
  };
  unsigned i;

  /* Most operators are symbols */
  if (!isLOWER(op[0]) && op[0] != ',') return K_GENERIC;
  for (i = 0; i < sizeof(ops) / sizeof(ops[0]); i++)
    if (ops[i].len == n && memEQ(ops[i].name, op, n)) return ops[i].kind;
  return K_GENERIC;
}

/* " OP ", the way SQL::Abstract::_render_op_multop turns the name into a keyword */
static STRLEN render_op(char *d, const char *op, STRLEN n, bool lower) {
  STRLEN i;
  *d++ = ' ';
  for (i = 0; i < n; i++) *d++ = op[i] == '_' ? ' ' : lower ? op[i] : toUPPER(op[i]);
  *d = ' ';
  return n + 2;
}

/* SQL::Abstract::_dwim_op_to_is: does the operator mean IS NULL (1) or IS NOT NULL (0) when its value is undef, or
 * neither (-1) */
static int dwim(const sqlaxs_opts *o, const char *op, STRLEN n) {
  bool not = FALSE;

  if (n == 3 && memEQ(op, "not", 3)) return 0;
  if ((n == 1 && op[0] == '=') || (n == o->cmp_rawl && fold_eq(op, o->cmp_raw, n))) return 1;
  if (n == 2 && (memEQ(op, "!=", 2) || memEQ(op, "<>", 2))) return 0;
  if (n > 3 && memEQ(op, "is_", 3)) op += 3, n -= 3;
  if (n > 4 && memEQ(op, "not_", 4)) op += 4, n -= 4, not = TRUE;
  if ((n == 4 && memEQ(op, "like", 4)) || (n == 5 && memEQ(op, "rlike", 5))) return !not;
  return -1;
}

static bool is_undef_value(pTHX_ SV *v) {
  SV **value;
  int  t = kind(v);
  if (t != T_HASH) return t == T_UNDEF;
  value = hv_fetchs((HV *)SvRV(v), "-value", 0);
  return value && kind(*value) == T_UNDEF;
}

/* A leading "-and" or "-or" picks the logic for a list of values: 0 for none, 1 for AND, 2 for OR */
static int logic_prefix(SV **a, SSize_t n) {
  SV         *first;
  const char *p;
  STRLEN      len;

  if (n < 1 || !(first = a[0]) || kind(first) != T_VALUE || SvROK(first) || !SvPOKp(first)) return 0;
  p   = SvPVX_const(first);
  len = SvCUR(first);

  /* The original matches with "$", which allows a newline at the end */
  if (len && p[len - 1] == '\n') len--;
  if (len == 4 && fold_eq(p, "-and", 4)) return 1;
  if (len == 3 && fold_eq(p, "-or", 3)) return 2;
  return 0;
}

/*
 * Expressions
 */

static int  expr(pTHX_ ctx *c, SV *e);
static int  pair_op(pTHX_ ctx *c, const char *k, STRLEN kl, bool ku, SV *v);
static void pair_ident(pTHX_ ctx *c, const char *k, STRLEN kl, bool ku, SV *v);
static void triple(pTHX_ ctx *c, const char *k, STRLEN kl, bool ku, const char *rop, STRLEN rl, bool ru, SV *vv);

/* An expression in a place where SQL::Abstract would silently drop an empty one and generate broken SQL */
static void operand(pTHX_ ctx *c, SV *v) {
  if (expr(aTHX_ c, v) != R_SQL) croak("Undef and empty expressions are not supported as operands");
}

/* An operand the original expands twice, which it only survives if no part of the expression is empty */
static void operand_whole(pTHX_ ctx *c, SV *v) {
  bool whole = c->whole;
  c->whole   = TRUE;
  operand(aTHX_ c, v);
  c->whole = whole;
}

/* "$column IS NULL" */
static void null(pTHX_ ctx *c, const char *k, STRLEN kl, bool ku, int is, const char *op, STRLEN n) {
  if (is < 0) croak("Unexpected operator '%" SVf "' with undef operand", SVfARG(show(aTHX_ op, n, FALSE)));
  ident(aTHX_ c, k, kl, ku);
  if (is) KW(" IS NULL", " is null");
  else KW(" IS NOT NULL", " is not null");
}

/* NAME(arg, ...), SQL::Abstract::_expand_func and _render_func */
static void func(pTHX_ ctx *c, const char *name, STRLEN nl, SV **args, SSize_t n) {
  STRLEN  i;
  SSize_t a;

  NEED(nl + 1);
  for (i = 0; i < nl; i++) c->buf[c->cur++] = c->o->lower ? name[i] : toUPPER(name[i]);
  c->buf[c->cur++] = '(';
  for (a = 0; a < n; a++) {
    if (a) PUT(", ");
    operand(aTHX_ c, ELEM(args, a));
  }
  PUT(")");
}

/* SQL::Abstract::_open_outer_paren, including what Text::Balanced does there: parentheses around the whole string
 * are removed, as long as the first one is closed by the last one. The original looks for the closing one again for
 * every pair. Here one pass remembers where each of the opening ones at the start is closed, which is the same,
 * because nothing but more of them and whitespace comes before the next. */
static void open_paren(pTHX_ ctx *c, SV *sv) {
  STRLEN       len, n = 0, k, depth = 0, low;
  const char  *s = str(aTHX_ c, sv, &len, "Literal SQL"), *e, *a, *b, *q, *inner = NULL;
  const char  *small[SMALL_OPEN], **closed = small;

  RECODE(s, len, SvUTF8(sv));
  e = s + len;
  for (k = 0;; k++) {
    for (a = s; a < e && isSPACE(*a); a++) ;
    for (b = e; b > a && isSPACE(b[-1]); b--) ;
    if (b - a < 2 || *a != '(' || b[-1] != ')') break;

    /* The first closing one inside is the same for every pair, and without one there is nothing to check */
    if (!k && (inner = (const char *)memchr(a + 1, ')', b - a - 2))) {
      for (q = a; q < inner && (*q == '(' || isSPACE(*q)); q++)
        if (*q == '(') n++;
      if (n > SMALL_OPEN) closed = (const char **)SvPVX(sv_2mortal(newSV(n * sizeof(char *))));
      Zero(closed, n, const char *);
      for (q = a, low = n; q < b; q++) {
        if (*q == '\\') q++;
        else if (*q == '(') depth++;
        else if (*q == ')' && --depth < low) {
          closed[low = depth] = q;
          if (!depth) break;
        }
      }
    }
    if (inner && inner < b - 1 && closed[k] != b - 1) break;
    s = a + 1;
    e = b - 1;
  }
  if (s == e) croak("Literal SQL must not be empty");
  put(aTHX_ c, s, e - s);
}

/* SQL::Abstract::_expand_in and _render_op_in */
static void in(pTHX_ ctx *c, const char *k, STRLEN kl, bool ku, bool not, SV *vv) {
  int     t = kind(vv);
  SV    **a = &vv;
  SSize_t n = 1, i;

  if (t == T_UNDEF) croak("Argument passed to the '%sIN' operator can not be undefined", not ? "NOT " : "");
  if (t == T_ARRAY) {
    a = AvARRAY((AV *)SvRV(vv));
    n = COUNT((AV *)SvRV(vv));
    if (!n) {
      check_ident(aTHX_ c, k, kl, ku);
      if (not) put(aTHX_ c, c->o->sqltrue, c->o->truel);
      else put(aTHX_ c, c->o->sqlfalse, c->o->falsel);
      return;
    }
  }

  ident(aTHX_ c, k, kl, ku);
  if (not) KW(" NOT IN ( ", " not in ( ");
  else KW(" IN ( ", " in ( ");
  if (t == T_LIT) open_paren(aTHX_ c, SvRV(vv));
  else if (t == T_LITBIND) {
    AV *av = (AV *)SvRV(SvRV(vv));
    if (COUNT(av) < 1) croak("Literal SQL with bind values must be in the form \\[$sql, @bind]");
    open_paren(aTHX_ c, ELEM(AvARRAY(av), 0));
    literal_values(aTHX_ c, av, FALSE);
  }
  else
    for (i = 0; i < n; i++) {
      SV *el = ELEM(a, i);
      if (kind(el) == T_UNDEF) croak("Undef is not supported in lists for the '%sIN' operator", not ? "NOT " : "");
      if (i) PUT(", ");
      operand(aTHX_ c, el);
    }
  PUT(" )");
}

/* SQL::Abstract::_expand_between and _render_op_between */
static void between(pTHX_ ctx *c, const char *k, STRLEN kl, bool ku, bool not, SV *vv) {
  int     t = kind(vv);
  SV    **a = &vv;
  SSize_t n = 1;

  if (t == T_ARRAY) {
    a = AvARRAY((AV *)SvRV(vv));
    n = COUNT((AV *)SvRV(vv));
    if (n) t = kind(ELEM(a, 0));
  }
  if (!(n == 1 && (t == T_LIT || t == T_LITBIND)) && !(n == 2 && t != T_UNDEF && kind(ELEM(a, 1)) != T_UNDEF))
    croak("Operator '%sBETWEEN' requires either an arrayref with two defined values or expressions, or a single"
          " literal scalarref/arrayref-ref", not ? "NOT " : "");

  PUT("( ");
  ident(aTHX_ c, k, kl, ku);
  if (not) KW(" NOT BETWEEN ", " not between ");
  else KW(" BETWEEN ", " between ");
  operand_whole(aTHX_ c, ELEM(a, 0));
  if (n == 2) {
    KW(" AND ", " and ");
    operand_whole(aTHX_ c, ELEM(a, 1));
  }
  PUT(" )");
}

/* "$column => [@values]" and "$column => {$op => [@values]}" are one condition per value, SQL::Abstract gets there
 * with _expand_op_andor and a column */
static void spread(pTHX_ ctx *c, const char *k, STRLEN kl, bool ku, const char *rop, STRLEN rl, bool ru, SV **a,
  SSize_t n, bool or) {
  SSize_t i;

  if (n > 1) PUT("( ");
  for (i = 0; i < n; i++) {
    if (i) LOGIC(or);
    if (rop) triple(aTHX_ c, k, kl, ku, rop, rl, ru, ELEM(a, i));
    else pair_ident(aTHX_ c, k, kl, ku, ELEM(a, i));
  }
  if (n > 1) PUT(" )");
}

/* The same for "$column => {$op => $value, ...}" */
static void spread_hash(pTHX_ ctx *c, const char *k, STRLEN kl, bool ku, HV *h, bool or) {
  HE *small[SMALL_KEYS], **he;
  I32 n, i;

  he = sorted(aTHX_ h, small, &n);
  if (!n) croak("Column \"%" SVf "\" has an empty hash for a condition", SVfARG(show(aTHX_ k, kl, ku)));
  if (n > 1) PUT("( ");
  for (i = 0; i < n; i++) {
    if (i) LOGIC(or);
    triple(aTHX_ c, k, kl, ku, HeKEY(he[i]), HeKLEN(he[i]), cBOOL(HeKUTF8(he[i])), HeVAL(he[i]));
  }
  if (n > 1) PUT(" )");
}

/* SQL::Abstract::_expand_hashtriple: $column => {$op => $value} */
static void triple(pTHX_ ctx *c, const char *k, STRLEN kl, bool ku, const char *rop, STRLEN rl, bool ru, SV *vv) {
  const sqlaxs_opts *o = c->o;
  char               op[MAX_OP];
  STRLEN             n = normalize(aTHX_ rop, rl, ru, op);
  int                t, prefix;

  DEEPER;
  switch (op_kind(op, n)) {
    case K_IN:
      in(aTHX_ c, k, kl, ku, FALSE, vv);
      break;
    case K_NOT_IN:
      in(aTHX_ c, k, kl, ku, TRUE, vv);
      break;
    case K_BETWEEN:
      between(aTHX_ c, k, kl, ku, FALSE, vv);
      break;
    case K_NOT_BETWEEN:
      between(aTHX_ c, k, kl, ku, TRUE, vv);
      break;
    case K_AND:
    case K_OR:
      t = kind(vv);
      if (t == T_HASH) spread_hash(aTHX_ c, k, kl, ku, (HV *)SvRV(vv), op[0] == 'o');
      else if (t == T_ARRAY && COUNT((AV *)SvRV(vv)))
        spread(aTHX_ c, k, kl, ku, NULL, 0, FALSE, AvARRAY((AV *)SvRV(vv)), COUNT((AV *)SvRV(vv)), op[0] == 'o');
      else
        croak("Operator '%s' for column \"%" SVf "\" requires a hash or a non-empty array",
          op[0] == 'o' ? "-or" : "-and", SVfARG(show(aTHX_ k, kl, ku)));
      break;
    case K_IS:
    case K_IS_NOT:
      if (!is_undef_value(aTHX_ vv)) croak("Operator '%s' can only take undef as argument", n == 2 ? "IS" : "IS NOT");
      null(aTHX_ c, k, kl, ku, n == 2, op, n);
      break;
    case K_NOT:
      if (!is_undef_value(aTHX_ vv)) croak("Operator 'NOT' for a column can only take undef as argument");
      null(aTHX_ c, k, kl, ku, 0, op, n);
      break;
    case K_IDENT:
      ident(aTHX_ c, k, kl, ku);
      put(aTHX_ c, o->cmp, o->cmpl);
      ident_sv(aTHX_ c, vv, "Value of -ident");
      break;
    case K_VALUE:
      if (kind(vv) == T_UNDEF) null(aTHX_ c, k, kl, ku, o->cmp_null, o->cmp_raw, o->cmp_rawl);
      else {
        ident(aTHX_ c, k, kl, ku);
        put(aTHX_ c, o->cmp, o->cmpl);
        placeholder(aTHX_ c, vv);
      }
      break;
    case K_JSON:
      ident(aTHX_ c, k, kl, ku);
      put(aTHX_ c, o->cmp_json, o->cmp_jsonl);
      json(aTHX_ c, vv);
      break;
    case K_BIND:
    case K_NEST:
    case K_RENDER:
      croak("Operator \"%" SVf "\" is not supported for columns", SVfARG(show(aTHX_ rop, rl, ru)));
    default:
      t = kind(vv);
      if (t == T_ARRAY) {
        SV    **a     = AvARRAY((AV *)SvRV(vv));
        SSize_t count = COUNT((AV *)SvRV(vv));
        if ((prefix = logic_prefix(a, count))) a++, count--;
        if (count) spread(aTHX_ c, k, kl, ku, rop, rl, ru, a, count, prefix != 1);
        else {
          int is = dwim(o, op, n);
          if (is < 0)
            croak("Operator '%" SVf "' applied on an empty array (field '%" SVf "')", SVfARG(show(aTHX_ op, n, FALSE)),
              SVfARG(show(aTHX_ k, kl, ku)));
          check_ident(aTHX_ c, k, kl, ku);
          if (is) put(aTHX_ c, o->sqlfalse, o->falsel);
          else put(aTHX_ c, o->sqltrue, o->truel);
        }
      }
      else if (is_undef_value(aTHX_ vv)) null(aTHX_ c, k, kl, ku, dwim(o, op, n), op, n);
      else {
        ident(aTHX_ c, k, kl, ku);
        NEED(n + 2);
        c->cur += render_op(c->buf + c->cur, op, n, o->lower);
        operand(aTHX_ c, vv);
      }
  }
  SHALLOWER;
}

/* SQL::Abstract::_expand_hashpair_ident: $column => $value */
static void pair_ident(pTHX_ ctx *c, const char *k, STRLEN kl, bool ku, SV *v) {
  const sqlaxs_opts *o       = c->o;
  const char        *col     = c->col;
  STRLEN             collen  = c->collen;
  bool               colutf8 = c->colutf8;
  int                prefix;

  DEEPER;
  c->col     = k;
  c->collen  = kl;
  c->colutf8 = ku;

  switch (kind(v)) {
    case T_UNDEF:
      null(aTHX_ c, k, kl, ku, o->cmp_null, o->cmp_raw, o->cmp_rawl);
      break;
    case T_VALUE:
      ident(aTHX_ c, k, kl, ku);
      put(aTHX_ c, o->cmp, o->cmpl);
      placeholder(aTHX_ c, v);
      break;
    case T_HASH:
      spread_hash(aTHX_ c, k, kl, ku, (HV *)SvRV(v), FALSE);
      break;
    case T_ARRAY: {
      SV    **a = AvARRAY((AV *)SvRV(v));
      SSize_t n = COUNT((AV *)SvRV(v));
      if (!n) {
        put(aTHX_ c, o->sqlfalse, o->falsel);
        break;
      }
      if ((prefix = logic_prefix(a, n))) a++, n--;
      if (!n) croak("Column \"%" SVf "\" has no values for a condition", SVfARG(show(aTHX_ k, kl, ku)));
      spread(aTHX_ c, k, kl, ku, NULL, 0, FALSE, a, n, prefix ? prefix == 2 : o->logic_or);
      break;
    }
    case T_LIT:
      ident(aTHX_ c, k, kl, ku);
      PUT(" ");
      literal(aTHX_ c, SvRV(v));
      break;
    default:
      ident(aTHX_ c, k, kl, ku);
      PUT(" ");
      literal_binds(aTHX_ c, (AV *)SvRV(SvRV(v)), FALSE);
  }

  c->col     = col;
  c->collen  = collen;
  c->colutf8 = colutf8;
  SHALLOWER;
}

/* SQL::Abstract::_expand_hashpair: $key => $value */
static int pair(pTHX_ ctx *c, const char *k, STRLEN kl, bool ku, SV *v) {
  STRLEN i;

  if (!kl) croak("Supplying an empty left hand side argument is not supported");
  if (k[0] == '-' && kl > 1 && k[1] != '\n') return pair_op(aTHX_ c, k, kl, ku, v);

  /* Without a word character SQL::Abstract takes the key for an operator, we only do that for ASCII */
  for (i = 0; i < kl; i++)
    if (isALPHA(k[i]) || isDIGIT(k[i]) || k[i] == '_' || !UTF8_IS_INVARIANT((U8)k[i])) {
      pair_ident(aTHX_ c, k, kl, ku, v);
      return R_SQL;
    }
  croak("\"%" SVf "\" is not supported as a column name", SVfARG(show(aTHX_ k, kl, ku)));
  return R_UNDEF;
}

/* The parts of an AND or OR over a hash, in key order */
static int hash_group(pTHX_ ctx *c, HV *h, bool or, bool op) {
  HE    *small[SMALL_KEYS], **he;
  I32    n, i, parts = 0;
  STRLEN start, mark;
  int    r;

  he = sorted(aTHX_ h, small, &n);
  if (!n) return R_UNDEF;
  if (n == 1) {
    r = pair(aTHX_ c, HeKEY(he[0]), HeKLEN(he[0]), cBOOL(HeKUTF8(he[0])), HeVAL(he[0]));
    return op && r == R_UNDEF ? R_EMPTY : r;
  }

  /* Parentheses depend on the number of keys, not on how many of them generate SQL */
  start = c->cur;
  PUT("( ");
  for (i = 0; i < n; i++) {
    mark = c->cur;
    if (parts) LOGIC(or);
    if (pair(aTHX_ c, HeKEY(he[i]), HeKLEN(he[i]), cBOOL(HeKUTF8(he[i])), HeVAL(he[i])) == R_SQL) parts++;
    else if (c->whole) croak("Expressions with empty parts are not supported here");
    else c->cur = mark;
  }
  if (!parts) {
    c->cur = start;
    return R_EMPTY;
  }
  PUT(" )");
  return R_SQL;
}

/* SQL::Abstract::_expand_op_andor for arrays: [$key => $value, \%hash, \@array, \'literal', ...] */
static int array_group(pTHX_ ctx *c, AV *av, bool or) {
  SV    **a = AvARRAY(av);
  SSize_t n = COUNT(av), i;
  STRLEN  start = c->cur, mark, len;
  int     defined = 0, parts = 0, r;

  for (i = 0; i < n; i++) {
    SV *el = ELEM(a, i);
    int t  = kind(el);

    mark = c->cur;
    if (parts) LOGIC(or);
    if (t == T_UNDEF) croak("Supplying an empty left hand side argument is not supported in array-pairs");
    if (t == T_VALUE) {
      const char *k;
      if (SvROK(el)) croak("Objects are not supported as conditions");
      k = str(aTHX_ c, el, &len, "Condition");
      if (!len) croak("Supplying an empty left hand side argument is not supported in array-pairs");
      if (++i >= n) croak("Condition \"%" SVf "\" has no value", SVfARG(show(aTHX_ k, len, cBOOL(SvUTF8(el)))));
      r = pair(aTHX_ c, k, len, cBOOL(SvUTF8(el)), ELEM(a, i));
    }
    else if (t == T_ARRAY && !COUNT((AV *)SvRV(el))) r = R_UNDEF;
    else r = expr(aTHX_ c, el);

    if (r != R_UNDEF) defined++;
    if (r == R_SQL) parts++;
    else if (c->whole) croak("Expressions with empty parts are not supported here");
    else c->cur = mark;
  }
  if (!parts) return R_EMPTY;

  /* Parentheses depend on the number of elements that turned into something, which is only known now */
  if (defined > 1) {
    NEED(4);
    Move(c->buf + start, c->buf + start + 2, c->cur - start, char);
    c->buf[start]     = '(';
    c->buf[start + 1] = ' ';
    c->cur += 2;
    PUT(" )");
  }
  return R_SQL;
}

/* SQL::Abstract::_expand_hashpair_op: -$op => $value */
static int pair_op(pTHX_ ctx *c, const char *k, STRLEN kl, bool ku, SV *v) {
  char   op[MAX_OP];
  STRLEN n, len;
  int    r = R_SQL, t;

  guard(aTHX_ k + 1, kl - 1, ku);
  n = normalize(aTHX_ k, kl, ku, op);
  DEEPER;
  switch (op_kind(op, n)) {
    case K_AND:
    case K_OR:
      t = kind(v);
      if (t == T_HASH) r = hash_group(aTHX_ c, (HV *)SvRV(v), op[0] == 'o', TRUE);
      else if (t == T_ARRAY) r = array_group(aTHX_ c, (AV *)SvRV(v), op[0] == 'o');
      else croak("Operator '%s' requires a hash or an array", op[0] == 'o' ? "-or" : "-and");
      break;
    case K_NEST:
      r = expr(aTHX_ c, v);
      break;
    case K_BOOL:
      t = kind(v);
      if (t == T_UNDEF) croak("-bool => undef not supported");
      if (t == T_VALUE && !SvROK(v)) ident_sv(aTHX_ c, v, "Value of -bool");
      else r = expr(aTHX_ c, v);
      break;
    case K_NOT:
      KW("(NOT ", "(not ");
      operand(aTHX_ c, v);
      PUT(")");
      break;
    case K_IDENT:
      ident_sv(aTHX_ c, v, "Value of -ident");
      break;
    case K_VALUE:
      placeholder(aTHX_ c, v);
      break;
    case K_JSON:
      json(aTHX_ c, v);
      break;
    case K_FUNC: {
      const char *name;
      STRLEN      i;
      AV         *av;
      if (kind(v) != T_ARRAY || COUNT(av = (AV *)SvRV(v)) < 1) croak("-func must be in the form [$name, @arguments]");
      name = str(aTHX_ c, ELEM(AvARRAY(av), 0), &len, "Function name");
      if (!len) croak("Function names must not be empty");
      for (i = 0; i < len; i++)
        if ((U8)name[i] < 0x20 || (U8)name[i] > 0x7e) croak("Function name contains unsupported characters");
      guard(aTHX_ name, len, FALSE);
      func(aTHX_ c, name, len, AvARRAY(av) + 1, COUNT(av) - 1);
      break;
    }
    case K_GENERIC:

      /* -not_$op => $value */
      if (n >= 4 && memEQ(op, "not_", 4)) {
        if (n == 4) croak("Operator \"%" SVf "\" is not supported here", SVfARG(show(aTHX_ k, kl, ku)));
        KW("(NOT ", "(not ");
        op[3] = '-';
        if (pair_op(aTHX_ c, op + 3, n - 3, FALSE, v) != R_SQL)
          croak("Undef and empty expressions are not supported as operands");
        PUT(")");
      }

      /* Everything else is a function */
      else if (kind(v) == T_ARRAY) func(aTHX_ c, op, n, AvARRAY((AV *)SvRV(v)), COUNT((AV *)SvRV(v)));
      else func(aTHX_ c, op, n, &v, 1);
      break;
    default:
      croak("Operator \"%" SVf "\" is not supported here", SVfARG(show(aTHX_ k, kl, ku)));
  }
  SHALLOWER;
  return r;
}

/* SQL::Abstract::_expand_expr and the render methods for what it returns */
static int expr(pTHX_ ctx *c, SV *e) {
  int r = R_SQL;

  DEEPER;
  switch (kind(e)) {
    case T_UNDEF:
      r = R_UNDEF;
      break;
    case T_VALUE:
      placeholder(aTHX_ c, e);
      break;
    case T_HASH:
      r = hash_group(aTHX_ c, (HV *)SvRV(e), FALSE, FALSE);
      break;
    case T_ARRAY:
      r = array_group(aTHX_ c, (AV *)SvRV(e), c->o->logic_or);
      break;
    case T_LIT:
      literal(aTHX_ c, SvRV(e));
      break;
    default:
      literal_binds(aTHX_ c, (AV *)SvRV(SvRV(e)), FALSE);
  }
  SHALLOWER;
  return r;
}

/*
 * Clauses
 */

/* " WHERE ..." for select, update and delete. Stricter than the original, which binds a plain string as a value in
 * the statement methods and takes it for literal SQL in where(). */
static void where_clause(pTHX_ ctx *c, SV *w, bool paren) {
  STRLEN mark = c->cur;
  int    t    = kind(w);

  if (t == T_UNDEF) return;
  if (t == T_VALUE) croak("Conditions must be a hash, an array or a reference to literal SQL");
  KW(" WHERE ", " where ");
  if (paren) PUT("( ");
  if (expr(aTHX_ c, w) != R_SQL) c->cur = mark;
  else if (paren) PUT(" )");
}

/* The elements of SQL::Abstract::_expand_order_by */
static void order_items(pTHX_ ctx *c, SV *v, int dir, int level, int *count) {
  int t = kind(v);

  if (t == T_ARRAY) {
    SV    **a = AvARRAY((AV *)SvRV(v));
    SSize_t n = COUNT((AV *)SvRV(v)), i;
    if (level > 1) croak("Arrays in order_by are nested too deeply");
    for (i = 0; i < n; i++) order_items(aTHX_ c, ELEM(a, i), dir, level + 1, count);
    return;
  }
  if (t == T_HASH) {
    HV *h = (HV *)SvRV(v);
    HE *he;
    I32 n = hv_iterinit(h);
    if (!dir && n == 1 && (he = hv_iternext(h))) {
      (void)hv_iterinit(h);
      if (HeKLEN(he) == 4 && fold_eq(HeKEY(he), "-asc", 4)) dir = 1;
      if (HeKLEN(he) == 5 && fold_eq(HeKEY(he), "-desc", 5)) dir = 2;
      if (dir) {
        order_items(aTHX_ c, HeVAL(he), dir, 0, count);
        return;
      }
    }
    croak("Hashes in order_by must have exactly one key (-asc or -desc) and cannot be nested");
  }
  if (t == T_UNDEF || (t == T_VALUE && SvROK(v)))
    croak("Values in order_by must be strings, arrays, hashes or references to literal SQL");

  if ((*count)++) PUT(", ");
  if (t == T_VALUE) ident_sv(aTHX_ c, v, "Value in order_by");
  else if (t == T_LIT) literal(aTHX_ c, SvRV(v));
  else literal_binds(aTHX_ c, (AV *)SvRV(SvRV(v)), FALSE);
  if (dir == 1) KW(" ASC", " asc");
  if (dir == 2) KW(" DESC", " desc");
}

/* SQL::Abstract::_order_by */
static void order_by(pTHX_ ctx *c, SV *v) {
  STRLEN mark  = c->cur;
  int    count = 0;

  KW(" ORDER BY ", " order by ");
  order_items(aTHX_ c, v, 0, 0, &count);
  if (!count) c->cur = mark;
}

/* SQL::Abstract::Pg::_order_by: what follows the conditions of a SELECT */
static void tail(pTHX_ ctx *c, SV *o) {
  static const char *const names[] = {"group_by", "having", "order_by", "limit", "offset", "for"};
  SV   *val[6]  = {NULL, NULL, NULL, NULL, NULL, NULL}, *v;
  HE   *he, *unknown = NULL;
  HV   *h;
  int   t = kind(o), i;

  if (!truthy(aTHX_ o)) return;
  if (t != T_HASH) {
    order_by(aTHX_ c, o);
    return;
  }

  h = (HV *)SvRV(o);
  hv_iterinit(h);
  while ((he = hv_iternext(h))) {
    const char *k  = HeKEY(he);
    STRLEN      kl = HeKLEN(he);

    /* The original takes every key that starts like this for the old form, order_by is stricter */
    if ((kl >= 4 && fold_eq(k, "-asc", 4)) || (kl >= 5 && fold_eq(k, "-desc", 5))) {
      (void)hv_iterinit(h);
      order_by(aTHX_ c, o);
      return;
    }
    for (i = 0; i < 6 && (strlen(names[i]) != kl || memNE(names[i], k, kl)); i++) ;
    if (i < 6) val[i] = HeVAL(he);
    else unknown = he;
  }
  if (unknown)
    croak("Unknown option \"%" SVf "\"", SVfARG(show(aTHX_ HeKEY(unknown), HeKLEN(unknown), cBOOL(HeKUTF8(unknown)))));

  if ((v = val[0]) && (t = kind(v)) != T_UNDEF) {
    KW(" GROUP BY ", " group by ");
    if (t == T_LIT) literal(aTHX_ c, SvRV(v));
    else if (t == T_ARRAY && COUNT((AV *)SvRV(v))) {
      SV    **a = AvARRAY((AV *)SvRV(v));
      SSize_t n = COUNT((AV *)SvRV(v)), j;
      for (j = 0; j < n; j++) {
        if (j) PUT(", ");
        name(aTHX_ c, ELEM(a, j), "Value in group_by");
      }
    }
    else croak("group_by must be a non-empty array or a reference to literal SQL");
  }

  if ((v = val[1]) && (t = kind(v)) != T_UNDEF) {
    if (t == T_VALUE) croak("Conditions must be a hash, an array or a reference to literal SQL");
    KW(" HAVING ", " having ");
    if (expr(aTHX_ c, v) != R_SQL) croak("having must not be empty");
  }

  if ((v = val[2]) && kind(v) != T_UNDEF) order_by(aTHX_ c, v);

  for (i = 3; i < 5; i++)
    if ((v = val[i]) && (t = kind(v)) != T_UNDEF) {
      if (t != T_VALUE) croak("%s must be a number", names[i]);
      if (i == 3) KW(" LIMIT ?", " limit ?");
      else KW(" OFFSET ?", " offset ?");
      push_copy(aTHX_ c, v);
    }

  if ((v = val[5]) && (t = kind(v)) != T_UNDEF) {
    if (t == T_LIT) {
      KW(" FOR ", " for ");
      literal(aTHX_ c, SvRV(v));
    }
    else if (t == T_VALUE && !SvROK(v)) {
      STRLEN      len;
      const char *p = str(aTHX_ c, v, &len, "for");
      if (len != 6 || memNE(p, "update", 6))
        croak("for value \"%" SVf "\" is not allowed", SVfARG(show(aTHX_ p, len, cBOOL(SvUTF8(v)))));
      KW(" FOR UPDATE", " for UPDATE");
    }
    else croak("for must be \"update\" or a reference to literal SQL");
  }
}

/* "$table.$column" for a join, unless the column names its table already */
static void join_column(pTHX_ ctx *c, SV *table, SV *column) {
  const sqlaxs_opts *o = c->o;
  STRLEN             tl, cl;
  const char        *t, *col = str(aTHX_ c, column, &cl, "Column in join"), *found;
  SV                *full;

  found = o->sepl && cl ? ninstr(col, col + cl, o->sep, o->sep + o->sepl) : NULL;
  if (found && found > col) {
    ident(aTHX_ c, col, cl, cBOOL(SvUTF8(column)));
    return;
  }
  if (!table) croak("Joins need a table to join with");
  t = str(aTHX_ c, table, &tl, "Table in join");

  /* The original always joins with "." before it quotes, which is the same as this for the usual name_sep */
  if (o->sepl == 1 && o->sep[0] == '.') {
    ident(aTHX_ c, t, tl, cBOOL(SvUTF8(table)));
    PUT(".");
    ident(aTHX_ c, col, cl, cBOOL(SvUTF8(column)));
    return;
  }
  full = newSVpvn_flags(t, tl, SVs_TEMP | (SvUTF8(table) ? SVf_UTF8 : 0));
  sv_catpvs(full, ".");
  sv_catsv(full, newSVpvn_flags(col, cl, SVs_TEMP | (SvUTF8(column) ? SVf_UTF8 : 0)));
  ident(aTHX_ c, SvPVX_const(full), SvCUR(full), cBOOL(SvUTF8(full)));
}

/* SQL::Abstract::Pg::_table */
static void from(pTHX_ ctx *c, SV *table) {
  SV    **a, *first = NULL;
  SSize_t n, i, jn, p;
  STRLEN  len, x;
  int     t = kind(table), tables = 0;

  if (t != T_ARRAY) {
    name(aTHX_ c, table, "Table");
    return;
  }

  a = AvARRAY((AV *)SvRV(table));
  n = COUNT((AV *)SvRV(table));
  for (i = 0; i < n; i++) {
    SV *el = ELEM(a, i);
    if (kind(el) == T_ARRAY) continue;
    if (tables++) PUT(", ");
    else if (!SvROK(el)) first = el;
    name(aTHX_ c, el, "Table");
  }
  if (!tables) croak("At least one table is required");

  for (i = 0; i < n; i++) {
    SV *el = ELEM(a, i), **j;
    if (kind(el) != T_ARRAY) continue;
    j  = AvARRAY((AV *)SvRV(el));
    jn = COUNT((AV *)SvRV(el));
    if (jn < 3) croak("join must be in the form [$table, $fk => $pk]");

    /* [-left => $table, $fk => $pk, ...] */
    p = 0;
    if (jn % 2 == 0) {
      const char *type = str(aTHX_ c, ELEM(j, 0), &len, "Join type");
      if (len < 2 || type[0] != '-') croak("Join type must be in the form \"-left\"");
      for (x = 1; x < len; x++)
        if (!isALPHA(type[x]) && type[x] != ' ') croak("Join type contains unsupported characters");
      NEED(len);
      c->buf[c->cur++] = ' ';
      for (x = 1; x < len; x++) c->buf[c->cur++] = c->o->lower ? type[x] : toUPPER(type[x]);
      p = 1;
    }

    KW(" JOIN ", " join ");
    ident_sv(aTHX_ c, ELEM(j, p), "Table in join");
    KW(" ON (", " on (");
    for (x = p + 1; (SSize_t)x + 1 < jn; x += 2) {
      if (x > (STRLEN)p + 1) KW(" AND ", " and ");
      join_column(aTHX_ c, ELEM(j, p), ELEM(j, x));
      PUT(" = ");
      join_column(aTHX_ c, first, ELEM(j, x + 1));
    }
    PUT(")");
  }
}

/* SQL::Abstract::Pg::_select_fields, and what SQL::Abstract::select does before */
static void select_fields(pTHX_ ctx *c, SV *fields) {
  SV    **a;
  SSize_t n, i;
  int     t = kind(fields);

  if (t != T_ARRAY) {
    if (t != T_UNDEF && (t != T_VALUE || SvROK(fields)))
      croak("Fields must be a string or an array, use [\\'...'] for literal SQL");
    if (truthy(aTHX_ fields)) literal(aTHX_ c, fields);
    else PUT("*");
    return;
  }

  a = AvARRAY((AV *)SvRV(fields));
  n = COUNT((AV *)SvRV(fields));
  if (!n) croak("Fields must not be empty");
  for (i = 0; i < n; i++) {
    SV *el = ELEM(a, i);
    if (i) PUT(", ");
    t = kind(el);
    if (t == T_ARRAY) {
      AV *alias = (AV *)SvRV(el);
      if (COUNT(alias) != 2) croak("field alias must be in the form [$name => $alias]");
      name(aTHX_ c, ELEM(AvARRAY(alias), 0), "Field");
      KW(" AS ", " as ");
      name(aTHX_ c, ELEM(AvARRAY(alias), 1), "Field alias");
    }
    else if (t == T_LITBIND) literal_binds(aTHX_ c, (AV *)SvRV(SvRV(el)), TRUE);
    else name(aTHX_ c, el, "Field");
  }
}

/* Update and delete leave out a clause that is undef or an empty string, where insert tests for truth */
static bool given(pTHX_ SV *v) {
  STRLEN len;
  int    t = kind(v);

  if (t != T_VALUE || SvROK(v)) return t != T_UNDEF;
  (void)SvPV_nomg_const(v, len);
  return cBOOL(len);
}

/* SQL::Abstract::_returning */
static void returning(pTHX_ ctx *c, SV *v) {
  SV    **a = &v;
  SSize_t n = 1, i;
  int     t = kind(v);

  if (t == T_ARRAY) {
    a = AvARRAY((AV *)SvRV(v));
    n = COUNT((AV *)SvRV(v));
    if (!n) croak("returning must not be empty");
  }
  KW(" RETURNING ", " returning ");
  for (i = 0; i < n; i++) {
    SV *el = ELEM(a, i);
    if (i) PUT(", ");
    if (kind(el) == T_LITBIND) literal_binds(aTHX_ c, (AV *)SvRV(SvRV(el)), FALSE);
    else name(aTHX_ c, el, "Value in returning");
  }
}

/* SQL::Abstract::_expand_insert_value, and the values of SQL::Abstract::_expand_update_set_values. They differ for
 * hashes with keys that are no operators: insert binds them as values, update would take them for conditions. */
static void value(pTHX_ ctx *c, SV *v, bool insert) {
  int t = kind(v);

  if (t == T_HASH) {
    HV  *h = (HV *)SvRV(v);
    HE  *he;
    bool plain = FALSE, any = FALSE;
    hv_iterinit(h);
    while ((he = hv_iternext(h))) {
      any = TRUE;
      if (!has_prefix(he, '-')) plain = TRUE;
    }
    if (!any) croak("Empty hashes are not supported as values");
    if (plain && !insert) croak("Hashes are not supported as values for updates, use {-json => ...}");
    if (plain) t = T_VALUE;
  }

  if (t == T_UNDEF || t == T_VALUE || (t == T_ARRAY && c->o->arrays)) placeholder(aTHX_ c, v);
  else if (t == T_ARRAY) literal_binds(aTHX_ c, (AV *)SvRV(v), FALSE);
  else if (insert) operand(aTHX_ c, v);
  else operand_whole(aTHX_ c, v);
}

/* SQL::Abstract::_expand_update_set_values: "$column = $value, ..." */
static void set_values(pTHX_ ctx *c, HV *h) {
  HE *small[SMALL_KEYS], **he;
  I32 n, i;

  he = sorted(aTHX_ h, small, &n);
  if (!n) croak("No values to set");
  for (i = 0; i < n; i++) {
    if (i) PUT(", ");
    c->col     = HeKEY(he[i]);
    c->collen  = HeKLEN(he[i]);
    c->colutf8 = cBOOL(HeKUTF8(he[i]));
    ident(aTHX_ c, c->col, c->collen, c->colutf8);
    PUT(" = ");
    value(aTHX_ c, HeVAL(he[i]), FALSE);
  }
  c->col = NULL;
}

/* SQL::Abstract::Pg::_expand_insert_clause_from: rows with the columns of all hashes, DEFAULT where one is missing */
static void bulk(pTHX_ ctx *c, SV **rows, SSize_t n) {
  HV     *columns = (HV *)sv_2mortal((SV *)newHV());
  HE     *small[SMALL_KEYS], **he, *e;
  I32     nk, k;
  SSize_t i;

  for (i = 0; i < n; i++) {
    HV *row;
    if (kind(ELEM(rows, i)) != T_HASH) croak("bulk insert values must all be hash references");
    row = (HV *)SvRV(rows[i]);
    hv_iterinit(row);
    while ((e = hv_iternext(row))) {
      if (has_prefix(e, '-')) {
        (void)hv_iterinit(row);
        croak("Column names that start with \"-\" are not supported for insert");
      }
      (void)hv_fetch(columns, HeKEY(e), HeKUTF8(e) ? -HeKLEN(e) : HeKLEN(e), 1);
    }
  }

  he = sorted(aTHX_ columns, small, &nk);
  PUT(" (");
  for (k = 0; k < nk; k++) {
    if (k) PUT(", ");
    ident(aTHX_ c, HeKEY(he[k]), HeKLEN(he[k]), cBOOL(HeKUTF8(he[k])));
  }
  KW(") VALUES ", ") values ");
  for (i = 0; i < n; i++) {
    if (i) PUT(", ");
    PUT("(");
    for (k = 0; k < nk; k++) {
      SV **v = hv_fetch((HV *)SvRV(rows[i]), HeKEY(he[k]), HeKUTF8(he[k]) ? -HeKLEN(he[k]) : HeKLEN(he[k]), 0);
      if (k) PUT(", ");
      c->col     = HeKEY(he[k]);
      c->collen  = HeKLEN(he[k]);
      c->colutf8 = cBOOL(HeKUTF8(he[k]));
      if (v) value(aTHX_ c, *v, TRUE);
      else KW("DEFAULT", "default");
    }
    PUT(")");
  }
  c->col = NULL;
}

/* The on_conflict option of SQL::Abstract::Pg::_insert_returning */
static void on_conflict(pTHX_ ctx *c, SV *v) {
  int t = kind(v);

  KW(" ON CONFLICT ", " on conflict ");
  if (t == T_UNDEF) KW("DO NOTHING", "do nothing");
  else if (t == T_LIT) literal(aTHX_ c, SvRV(v));
  else if (t == T_LITBIND) literal_binds(aTHX_ c, (AV *)SvRV(SvRV(v)), TRUE);
  else if (t == T_ARRAY) {
    AV *av = (AV *)SvRV(v);
    SV *target, *set;
    if (COUNT(av) != 2 || kind(set = ELEM(AvARRAY(av), 1)) != T_HASH)
      croak("on_conflict value must be in the form [$target, \\%%set]");
    target = ELEM(AvARRAY(av), 0);
    PUT("(");
    if (kind(target) == T_ARRAY) {
      SV    **a = AvARRAY((AV *)SvRV(target));
      SSize_t n = COUNT((AV *)SvRV(target)), i;
      if (!n) croak("on_conflict target must not be empty");
      for (i = 0; i < n; i++) {
        if (i) PUT(", ");
        name(aTHX_ c, ELEM(a, i), "on_conflict target");
      }
    }
    else name(aTHX_ c, target, "on_conflict target");
    KW(") DO UPDATE SET ", ") do update set ");
    set_values(aTHX_ c, (HV *)SvRV(set));
  }
  else croak("on_conflict must be undef, an array or a reference to literal SQL");
}

/* The options of insert, update and delete */
static void options(pTHX_ SV *o, SV **returning_value, SV **conflict_value) {
  HV *h;
  HE *he;
  int t = kind(o);

  if (t == T_UNDEF) return;
  if (t != T_HASH) croak("Options must be a hash");
  h = (HV *)SvRV(o);
  hv_iterinit(h);
  while ((he = hv_iternext(h))) {
    if (HeKLEN(he) == 9 && memEQ(HeKEY(he), "returning", 9)) *returning_value = HeVAL(he);
    else if (conflict_value && HeKLEN(he) == 11 && memEQ(HeKEY(he), "on_conflict", 11)) *conflict_value = HeVAL(he);
    else {
      (void)hv_iterinit(h);
      croak("Unknown option \"%" SVf "\"", SVfARG(show(aTHX_ HeKEY(he), HeKLEN(he), cBOOL(HeKUTF8(he)))));
    }
  }
}

/*
 * Objects and statements
 */

SV *sqlaxs_arg(pTHX_ SV *sv) {
  if (!sv) return &PL_sv_undef;
  return SvGMAGICAL(sv) ? sv_mortalcopy(sv) : sv;
}

static const sqlaxs_opts *opts_of(pTHX_ SV *self) {
  MAGIC *mg;
  if (SvROK(self) && SvMAGICAL(SvRV(self)) && (mg = mg_findext(SvRV(self), PERL_MAGIC_ext, &sqlaxs_vtbl)) && mg->mg_obj)
    return (const sqlaxs_opts *)SvPVX_const(mg->mg_obj);
  croak("Not a SQL::Abstract::XS object");
  return NULL;
}

static void start(pTHX_ ctx *c, SV *self) {
  c->o       = opts_of(aTHX_ self);
  c->sv      = sv_2mortal(newSV(250));
  c->buf     = SvPVX(c->sv);
  c->cur     = 0;
  c->cap     = SvLEN(c->sv) - 1;
  c->bind    = c->inline_bind;
  c->nbind   = 0;
  c->capbind = SQLAXS_INLINE_BINDS;
  c->col     = NULL;
  c->collen  = 0;
  c->depth   = 0;
  c->colutf8 = c->utf8 = c->restart = c->whole = FALSE;
  c->taint   = c->o->taint;
  SvPOK_only(c->sv);
}

/* True if the statement has to be generated again, see recode */
static bool finish(pTHX_ ctx *c) {
  if (c->restart) {
    c->restart = FALSE;
    c->cur     = 0;
    c->nbind   = 0;
    return TRUE;
  }
  c->buf[c->cur] = '\0';
  SvCUR_set(c->sv, c->cur);
  if (c->utf8) SvUTF8_on(c->sv);
  if (c->taint) SvTAINTED_on(c->sv);
  return FALSE;
}

/* Option strings are short and plain, which keeps quoting simple and fast */
static U8 option_string(pTHX_ sqlaxs_opts *o, SV *v, char *dst, STRLEN max, const char *option) {
  STRLEN      len, i;
  const char *p = str(aTHX_ NULL, v, &len, option);

  if (SvTAINTED(v)) o->taint = TRUE;

  if (!len || len > max) croak("Option \"%s\" must be between 1 and %d characters long", option, (int)max);
  for (i = 0; i < len; i++)
    if ((U8)p[i] < 0x20 || (U8)p[i] > 0x7e) croak("Option \"%s\" contains unsupported characters", option);
  Copy(p, dst, len, char);
  return (U8)len;
}

SV *sqlaxs_new(pTHX_ SV *klass, SV **args, I32 n) {
  static const char *const names[] = {"quote_char", "escape_char", "name_sep", "case", "array_datatypes", "cmp", "logic",
    "sqltrue", "sqlfalse", "bindtype"};
  enum { O_QUOTE, O_ESCAPE, O_SEP, O_CASE, O_ARRAYS, O_CMP, O_LOGIC, O_TRUE, O_FALSE, O_BINDTYPE, O_COUNT };
  SV         *val[O_COUNT], *obj, *data, *v;
  sqlaxs_opts o;
  char        buf[MAX_OP], op[MAX_OP];
  const char *k, *p;
  STRLEN      kl, len;
  HV         *stash, *h = NULL;
  HE         *he = NULL;
  I32         i  = 0;
  int         x;

  /* ref($class) || $class */
  if (SvROK(klass) && SvOBJECT(SvRV(klass))) stash = SvSTASH(SvRV(klass));
  else {
    p = str(aTHX_ NULL, klass, &len, "Class name");
    if (!len) croak("Class name must not be empty");
    stash = gv_stashpvn(p, len, GV_ADD | (SvUTF8(klass) ? SVf_UTF8 : 0));
  }

  /* A list or a hash, the last value for an option wins */
  for (x = 0; x < O_COUNT; x++) val[x] = NULL;
  if (n == 1 && kind(args[0]) == T_HASH) hv_iterinit(h = (HV *)SvRV(args[0]));
  else if (n % 2) croak("Options must be a hash or a list of names and values");
  for (;;) {
    if (h) {
      if (!(he = hv_iternext(h))) break;
      k  = HeKEY(he);
      kl = HeKLEN(he);
      v  = HeVAL(he);
    }
    else {
      if (i >= n) break;
      k = str(aTHX_ NULL, args[i], &kl, "Option name");
      v = args[i + 1];
      i += 2;
    }
    for (x = 0; x < O_COUNT && (strlen(names[x]) != kl || memNE(names[x], k, kl)); x++) ;
    if (x == O_COUNT) {
      if (h) (void)hv_iterinit(h);
      croak("Unknown or unsupported option \"%" SVf "\"", SVfARG(show(aTHX_ k, kl, FALSE)));
    }
    val[x] = v;
  }

  Zero(&o, 1, sqlaxs_opts);

  if ((v = val[O_QUOTE]) && truthy(aTHX_ v)) {
    if (kind(v) == T_ARRAY) {
      if (COUNT((AV *)SvRV(v)) != 2) croak("Option \"quote_char\" must be a string or an array with two strings");
      o.qll = option_string(aTHX_ &o, ELEM(AvARRAY((AV *)SvRV(v)), 0), o.ql, MAX_OPT, names[O_QUOTE]);
      o.qrl = option_string(aTHX_ &o, ELEM(AvARRAY((AV *)SvRV(v)), 1), o.qr, MAX_OPT, names[O_QUOTE]);
    }
    else {
      o.qll = o.qrl = option_string(aTHX_ &o, v, o.ql, MAX_OPT, names[O_QUOTE]);
      Copy(o.ql, o.qr, MAX_OPT, char);
    }
  }

  if ((v = val[O_ESCAPE]) && truthy(aTHX_ v)) o.escl = option_string(aTHX_ &o, v, o.esc, MAX_OPT, names[O_ESCAPE]);
  else {
    Copy(o.qr, o.esc, MAX_OPT, char);
    o.escl = o.qrl;
  }
  o.simple = o.qrl == 1 && o.escl == 1 && o.qr[0] == o.esc[0];

  if ((v = val[O_SEP]) && truthy(aTHX_ v)) o.sepl = option_string(aTHX_ &o, v, o.sep, MAX_OPT, names[O_SEP]);

  if ((v = val[O_CASE]) && truthy(aTHX_ v)) {
    p = str(aTHX_ NULL, v, &len, names[O_CASE]);
    if (len == 5 && memEQ(p, "lower", 5)) o.lower = TRUE;
    else if (len != 5 || memNE(p, "upper", 5)) croak("Option \"case\" must be \"lower\" or \"upper\"");
  }

  o.arrays = (v = val[O_ARRAYS]) && truthy(aTHX_ v);

  o.logic_or = TRUE;
  if ((v = val[O_LOGIC]) && truthy(aTHX_ v)) {
    p = str(aTHX_ NULL, v, &len, names[O_LOGIC]);
    if (len == 3 && fold_eq(p, "and", 3)) o.logic_or = FALSE;
    else if (len != 2 || !fold_eq(p, "or", 2)) croak("Option \"logic\" must be \"and\" or \"or\"");
  }

  if ((v = val[O_BINDTYPE]) && truthy(aTHX_ v)) {
    p = str(aTHX_ NULL, v, &len, names[O_BINDTYPE]);
    if (len == 7 && memEQ(p, "columns", 7)) o.columns = TRUE;
    else if (len != 6 || memNE(p, "normal", 6)) croak("Option \"bindtype\" must be \"normal\" or \"columns\"");
  }

  Copy("1=1", o.sqltrue, o.truel = 3, char);
  Copy("0=1", o.sqlfalse, o.falsel = 3, char);
  if ((v = val[O_TRUE]) && truthy(aTHX_ v)) o.truel = option_string(aTHX_ &o, v, o.sqltrue, MAX_LIT, names[O_TRUE]);
  if ((v = val[O_FALSE]) && truthy(aTHX_ v)) o.falsel = option_string(aTHX_ &o, v, o.sqlfalse, MAX_LIT, names[O_FALSE]);

  /* The comparison operator is used all the time, so it is rendered here. With -json the original uses it without
   * normalizing it first. */
  buf[0] = '=';
  len    = 1;
  if ((v = val[O_CMP]) && truthy(aTHX_ v)) len = option_string(aTHX_ &o, v, buf, MAX_OP, names[O_CMP]);
  Copy(buf, o.cmp_raw, len, char);
  o.cmp_rawl  = (U8)len;
  o.cmp_jsonl = (U8)render_op(o.cmp_json, buf, len, o.lower);
  len         = normalize(aTHX_ buf, len, FALSE, op);
  if (op_kind(op, len) != K_GENERIC) croak("Option \"cmp\" does not support this operator");
  o.cmpl     = (U8)render_op(o.cmp, op, len, o.lower);
  o.cmp_null = (I8)dwim(&o, op, len);

  /* The options live in a string that is attached to the object with magic. Perl code cannot reach or forge it, it
   * is copied for new threads and freed with the object. */
  obj  = newSV(0);
  v    = sv_bless(sv_2mortal(newRV_noinc(obj)), stash);
  data = newSVpvn((const char *)&o, sizeof(o));
  sv_magicext(obj, data, PERL_MAGIC_ext, &sqlaxs_vtbl, NULL, 0);
  SvREFCNT_dec(data);
  return v;
}

void sqlaxs_select(pTHX_ ctx *c, SV *self, SV *table, SV *fields, SV *where, SV *order) {
  STRLEN mark;

  self   = sqlaxs_arg(aTHX_ self);
  table  = sqlaxs_arg(aTHX_ table);
  fields = sqlaxs_arg(aTHX_ fields);
  where  = sqlaxs_arg(aTHX_ where);
  order  = sqlaxs_arg(aTHX_ order);
  start(aTHX_ c, self);
again:

  KW("SELECT ", "select ");
  select_fields(aTHX_ c, fields);
  KW(" FROM ", " from ");
  from(aTHX_ c, table);
  where_clause(aTHX_ c, where, FALSE);

  /* The original joins its clauses with a space, and this one starts with a space of its own */
  mark = c->cur;
  PUT(" ");
  tail(aTHX_ c, order);
  if (c->cur == mark + 1) c->cur = mark;
  if (finish(aTHX_ c)) goto again;
}

void sqlaxs_insert(pTHX_ ctx *c, SV *self, SV *table, SV *data, SV *opts) {
  SV    *returning_value = NULL, *conflict_value = NULL, **a;
  HE    *small[SMALL_KEYS], **he;
  I32    nk, k;
  SSize_t n, i;
  STRLEN mark;
  int    t;

  self  = sqlaxs_arg(aTHX_ self);
  table = sqlaxs_arg(aTHX_ table);
  data  = sqlaxs_arg(aTHX_ data);
  opts  = sqlaxs_arg(aTHX_ opts);
  start(aTHX_ c, self);
again:
  options(aTHX_ opts, &returning_value, &conflict_value);

  KW("INSERT INTO ", "insert into ");
  name(aTHX_ c, table, "Table");
  t = kind(data);
  if (t == T_HASH) {
    he = sorted(aTHX_ (HV *)SvRV(data), small, &nk);
    if (!nk) croak("No values to insert");
    PUT(" (");
    for (k = 0; k < nk; k++) {
      if (has_prefix(he[k], '-')) croak("Column names that start with \"-\" are not supported for insert");
      if (k) PUT(", ");
      ident(aTHX_ c, HeKEY(he[k]), HeKLEN(he[k]), cBOOL(HeKUTF8(he[k])));
    }
    KW(") VALUES (", ") values (");
    for (k = 0; k < nk; k++) {
      if (k) PUT(", ");
      c->col     = HeKEY(he[k]);
      c->collen  = HeKLEN(he[k]);
      c->colutf8 = cBOOL(HeKUTF8(he[k]));
      value(aTHX_ c, HeVAL(he[k]), TRUE);
    }
    PUT(")");
    c->col = NULL;
  }
  else if (t == T_ARRAY) {
    HE *e;
    bool rows = FALSE;
    a = AvARRAY((AV *)SvRV(data));
    n = COUNT((AV *)SvRV(data));
    if (!n) croak("No values to insert");

    /* Rows if the first value is a hash with a column name, a list of values for unnamed columns otherwise */
    if (kind(ELEM(a, 0)) == T_HASH) {
      hv_iterinit((HV *)SvRV(a[0]));
      while ((e = hv_iternext((HV *)SvRV(a[0]))))
        if (!has_prefix(e, '-')) rows = TRUE;
    }
    if (rows) bulk(aTHX_ c, a, n);
    else {
      KW(" VALUES (", " values (");
      for (i = 0; i < n; i++) {
        if (i) PUT(", ");
        value(aTHX_ c, ELEM(a, i), TRUE);
      }
      PUT(")");
    }
  }
  else if (t == T_LIT || t == T_LITBIND) {
    KW(" VALUES ", " values ");
    operand(aTHX_ c, data);
  }
  else croak("Values to insert must be a hash, an array or a reference to literal SQL");

  /* As in select, two spaces before what follows */
  mark = c->cur;
  PUT(" ");
  if (conflict_value) on_conflict(aTHX_ c, conflict_value);
  if (returning_value && truthy(aTHX_ returning_value)) returning(aTHX_ c, returning_value);
  if (c->cur == mark + 1) c->cur = mark;
  if (finish(aTHX_ c)) goto again;
}

void sqlaxs_update(pTHX_ ctx *c, SV *self, SV *table, SV *set, SV *where, SV *opts) {
  SV *returning_value = NULL;

  self  = sqlaxs_arg(aTHX_ self);
  table = sqlaxs_arg(aTHX_ table);
  set   = sqlaxs_arg(aTHX_ set);
  where = sqlaxs_arg(aTHX_ where);
  opts  = sqlaxs_arg(aTHX_ opts);
  start(aTHX_ c, self);
again:
  options(aTHX_ opts, &returning_value, NULL);

  KW("UPDATE ", "update ");
  name(aTHX_ c, table, "Table");
  KW(" SET ", " set ");
  if (kind(set) != T_HASH) croak("Values to set must be a hash");
  set_values(aTHX_ c, (HV *)SvRV(set));
  where_clause(aTHX_ c, where, FALSE);
  if (returning_value && given(aTHX_ returning_value)) returning(aTHX_ c, returning_value);
  if (finish(aTHX_ c)) goto again;
}

void sqlaxs_delete(pTHX_ ctx *c, SV *self, SV *table, SV *where, SV *opts) {
  SV *returning_value = NULL;

  self  = sqlaxs_arg(aTHX_ self);
  table = sqlaxs_arg(aTHX_ table);
  where = sqlaxs_arg(aTHX_ where);
  opts  = sqlaxs_arg(aTHX_ opts);
  start(aTHX_ c, self);
again:
  options(aTHX_ opts, &returning_value, NULL);

  KW("DELETE FROM ", "delete from ");
  name(aTHX_ c, table, "Table");
  where_clause(aTHX_ c, where, FALSE);
  if (returning_value && given(aTHX_ returning_value)) returning(aTHX_ c, returning_value);
  if (finish(aTHX_ c)) goto again;
}

/* SQL::Abstract::where */
void sqlaxs_where(pTHX_ ctx *c, SV *self, SV *where, SV *order) {
  self  = sqlaxs_arg(aTHX_ self);
  where = sqlaxs_arg(aTHX_ where);
  order = sqlaxs_arg(aTHX_ order);
  start(aTHX_ c, self);
again:
  where_clause(aTHX_ c, where, TRUE);
  tail(aTHX_ c, order);
  if (finish(aTHX_ c)) goto again;
}

/* SQL::Abstract::values: the bind values insert and update would return for a hash, without the statement. Without
 * a hash there are no values, not even zero of them (c->nbind is -1). */
void sqlaxs_values(pTHX_ ctx *c, SV *self, SV *data) {
  HE *small[SMALL_KEYS], **he;
  I32 n, i;

  self = sqlaxs_arg(aTHX_ self);
  data = sqlaxs_arg(aTHX_ data);
  start(aTHX_ c, self);
  if (!truthy(aTHX_ data)) {
    c->nbind = -1;
    return;
  }
  if (kind(data) != T_HASH) croak("Values must be a hash");

  he = sorted(aTHX_ (HV *)SvRV(data), small, &n);
  for (i = 0; i < n; i++) {
    SV *v = HeVAL(he[i]);
    int t = kind(v);
    c->col     = HeKEY(he[i]);
    c->collen  = HeKLEN(he[i]);
    c->colutf8 = cBOOL(HeKUTF8(he[i]));
    if (t == T_UNDEF || t == T_VALUE || (t == T_ARRAY && c->o->arrays)) push_value(aTHX_ c, v);
    else if (t == T_ARRAY) literal_values(aTHX_ c, (AV *)SvRV(v), FALSE);
    else if (t == T_LITBIND) literal_values(aTHX_ c, (AV *)SvRV(SvRV(v)), FALSE);
    else if (t != T_LIT) croak("Hashes are not supported as values here");
  }
}
