/* Copyright (C) 2026, Sebastian Riedel.
 *
 * This program is free software, you can redistribute it and/or modify it under the terms of the Artistic License
 * version 2.0. */

#ifndef SQLAXS_H
#define SQLAXS_H

/* ppport.h has to come last */
#include "EXTERN.h"
#include "perl.h"
#include "XSUB.h"
#include "ppport.h"

/* Bind values of most statements fit here, so collecting them needs no allocation */
#define SQLAXS_INLINE_BINDS 16

typedef struct sqlaxs_opts sqlaxs_opts;

/* State of one statement. It lives on the C stack of the XSUB, and everything it points to is owned by a mortal, so an
 * exception at any point leaks nothing. */
typedef struct {
  const sqlaxs_opts *o;
  SV                *sv;      /* the statement, written through buf/cur/cap */
  char              *buf;
  STRLEN             cur, cap;
  SV               **bind;    /* values to return, ready to be pushed */
  SSize_t            nbind, capbind;
  const char        *col;     /* column the next bind value belongs to, for "bindtype => 'columns'" */
  STRLEN             collen;
  int                depth;
  bool               colutf8, utf8, taint;
  bool               restart; /* generate the statement again, as characters from the start */
  bool               whole;   /* an expression with an empty part is an error and not shorter */
  SV                *inline_bind[SQLAXS_INLINE_BINDS];
} sqlaxs_ctx;

/* Runs get-magic of an argument, the only place where Perl code may run. All arguments go through this before the
 * first one is looked at. */
SV *sqlaxs_arg(pTHX_ SV *sv);

/* The arguments must have gone through sqlaxs_arg already */
SV *sqlaxs_new(pTHX_ SV *klass, SV **args, I32 n);

/* These call sqlaxs_arg themselves, missing arguments are NULL. Afterwards the statement is in c->sv and the bind
 * values are in c->bind[0 .. c->nbind - 1]. */
void sqlaxs_select(pTHX_ sqlaxs_ctx *c, SV *self, SV *table, SV *fields, SV *where, SV *order);
void sqlaxs_insert(pTHX_ sqlaxs_ctx *c, SV *self, SV *table, SV *data, SV *options);
void sqlaxs_update(pTHX_ sqlaxs_ctx *c, SV *self, SV *table, SV *set, SV *where, SV *options);
void sqlaxs_delete(pTHX_ sqlaxs_ctx *c, SV *self, SV *table, SV *where, SV *options);
void sqlaxs_where(pTHX_ sqlaxs_ctx *c, SV *self, SV *where, SV *order);
void sqlaxs_values(pTHX_ sqlaxs_ctx *c, SV *self, SV *data);

#endif
