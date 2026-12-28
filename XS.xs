/* Copyright (C) 2026, Sebastian Riedel.
 *
 * This program is free software, you can redistribute it and/or modify it under the terms of the Artistic License
 * version 2.0. */

/* Thin shim: every XSUB forwards to sqlaxs.c and pushes the result. */

#define PERL_NO_GET_CONTEXT
#include "sqlaxs.h"

/* Perl does not count references for what is on its stack, so fetching a tied argument can free another argument.
 * If any of them has magic, all of them are kept alive until the statement is done. */
#define KEEP_ARGS \
  STMT_START { \
    I32 i_, j_; \
    for (i_ = 0; i_ < items; i_++) \
      if (SvGMAGICAL(ST(i_))) { \
        for (j_ = 0; j_ < items; j_++) sv_2mortal(SvREFCNT_inc_simple_NN(ST(j_))); \
        break; \
      } \
  } STMT_END

/* The arguments are not needed anymore at this point, so the results can take their place on the stack. A tied
 * argument may have run Perl code that reallocated the stack, so the stack pointer is fetched again first. */
#define RESET_STACK \
  STMT_START { \
    SPAGAIN; \
    SP -= items; \
  } STMT_END

#define RETURN_STATEMENT \
  STMT_START { \
    RESET_STACK; \
    if (GIMME_V == G_LIST) { \
      SSize_t i_; \
      EXTEND(SP, cx.nbind + 1); \
      PUSHs(cx.sv); \
      for (i_ = 0; i_ < cx.nbind; i_++) PUSHs(cx.bind[i_]); \
    } \
    else XPUSHs(cx.sv); \
  } STMT_END

MODULE = SQL::Abstract::XS  PACKAGE = SQL::Abstract::XS

PROTOTYPES: DISABLE

void
new(klass, ...)
    SV *klass
  PREINIT:
    I32 i;
    SV *arg;
  PPCODE:
    KEEP_ARGS;

    /* No pointer into the stack is kept while magic runs, not even for the assignment */
    for (i = 0; i < items; i++) {
      arg   = sqlaxs_arg(aTHX_ ST(i));
      ST(i) = arg;
    }
    klass = sqlaxs_new(aTHX_ ST(0), &ST(1), items - 1);
    RESET_STACK;
    XPUSHs(klass);

void
select(self, table, fields = NULL, where = NULL, order = NULL)
    SV *self
    SV *table
    SV *fields
    SV *where
    SV *order
  PREINIT:
    sqlaxs_ctx cx;
  PPCODE:
    KEEP_ARGS;
    sqlaxs_select(aTHX_ &cx, self, table, fields, where, order);
    RETURN_STATEMENT;

void
insert(self, table, data, options = NULL)
    SV *self
    SV *table
    SV *data
    SV *options
  PREINIT:
    sqlaxs_ctx cx;
  PPCODE:
    KEEP_ARGS;
    sqlaxs_insert(aTHX_ &cx, self, table, data, options);
    RETURN_STATEMENT;

void
update(self, table, set, where = NULL, options = NULL)
    SV *self
    SV *table
    SV *set
    SV *where
    SV *options
  PREINIT:
    sqlaxs_ctx cx;
  PPCODE:
    KEEP_ARGS;
    sqlaxs_update(aTHX_ &cx, self, table, set, where, options);
    RETURN_STATEMENT;

void
delete(self, table, where = NULL, options = NULL)
    SV *self
    SV *table
    SV *where
    SV *options
  PREINIT:
    sqlaxs_ctx cx;
  PPCODE:
    KEEP_ARGS;
    sqlaxs_delete(aTHX_ &cx, self, table, where, options);
    RETURN_STATEMENT;

void
where(self, where = NULL, order = NULL)
    SV *self
    SV *where
    SV *order
  PREINIT:
    sqlaxs_ctx cx;
  PPCODE:
    KEEP_ARGS;
    sqlaxs_where(aTHX_ &cx, self, where, order);
    RETURN_STATEMENT;

void
values(self, data = NULL)
    SV *self
    SV *data
  PREINIT:
    sqlaxs_ctx cx;
    SSize_t i;
  PPCODE:
    KEEP_ARGS;
    sqlaxs_values(aTHX_ &cx, self, data);
    RESET_STACK;
    if (GIMME_V == G_LIST) {
      if (cx.nbind > 0) EXTEND(SP, cx.nbind);
      for (i = 0; i < cx.nbind; i++) PUSHs(cx.bind[i]);
    }
    else if (cx.nbind < 0) XPUSHs(&PL_sv_undef);
    else mXPUSHi(cx.nbind);
