/* This file is a part of MIR project.

   Check c2mir log callback and message file diagnostics: callback-only
   diagnostics, both message_file and callback set, syntax errors without a
   message file, warning format, and verbose output newlines.  */

#include "mir.h"
#include "c2mir/c2mir.h"
#include <stdarg.h>
#include <stdio.h>
#include <string.h>

static const char *source_pos;

static int source_getc (void *data) {
  (void) data;
  return *source_pos == '\0' ? EOF : *source_pos++;
}

static char cb_message[1024];
static char cb_syntax_message[1024];
static c2mir_log_type cb_type, cb_syntax_type;
static int cb_lno, cb_ln_pos;
static char cb_fname[128];

static void log_callback (void *instance, c2mir_log_type type, const c2mir_pos *pos,
                          const char *message, va_list args) {
  (void) instance;
  cb_type = type;
  vsnprintf (cb_message, sizeof (cb_message), message, args);
  if (type == c2mir_log_syntax_error && cb_syntax_message[0] == '\0') {
    cb_syntax_type = type;
    snprintf (cb_syntax_message, sizeof (cb_syntax_message), "%s", cb_message);
  }
  cb_fname[0] = '\0';
  cb_lno = cb_ln_pos = -2;
  if (pos != NULL) {
    snprintf (cb_fname, sizeof (cb_fname), "%s", pos->fname);
    cb_lno = pos->lno;
    cb_ln_pos = pos->ln_pos;
  }
}

static void reset_callback (void) {
  cb_message[0] = '\0';
  cb_syntax_message[0] = '\0';
  cb_type = -1;
  cb_fname[0] = '\0';
  cb_lno = cb_ln_pos = -2;
}

static int compile (const char *src, const char *source_name, struct c2mir_options *ops) {
  MIR_context_t ctx = MIR_init ();
  int res;

  c2mir_init (ctx);
  source_pos = src;
  res = c2mir_compile (ctx, ops, source_getc, NULL, source_name, NULL);
  c2mir_finish (ctx);
  MIR_finish (ctx);
  return res;
}

static int read_file (FILE *f, char *buf, size_t size) {
  size_t len;

  rewind (f);
  len = fread (buf, 1, size - 1, f);
  buf[len] = '\0';
  return (int) len;
}

static int failed (const char *what) {
  fprintf (stderr, "c2mir-log-test: %s failed (message: '%s')\n", what, cb_message);
  return 1;
}

int main (void) {
  const char *warn_src = "static _Thread_local int x;\nint main (void) { return 0; }\n";
  const char *warn_msg = "Thread local is not implemented -- program might not work as assumed";
  struct c2mir_options ops;
  char buf[2048];
  FILE *f;
  int status = 0;

  /* Callback without message_file gets the warning and its position. */
  reset_callback ();
  memset (&ops, 0, sizeof (ops));
  ops.console_log = log_callback;
  if (!compile (warn_src, "warn.c", &ops)) status |= failed ("callback-only warning compile");
  if (cb_type != c2mir_log_warning || strcmp (cb_message, warn_msg) != 0 || cb_lno != 1
      || cb_ln_pos != 8 || strcmp (cb_fname, "warn.c") != 0)
    status |= failed ("callback-only warning");

  /* message_file and callback both get the warning; file keeps the old format. */
  reset_callback ();
  memset (&ops, 0, sizeof (ops));
  f = tmpfile ();
  ops.message_file = f;
  ops.console_log = log_callback;
  if (!compile (warn_src, "warn.c", &ops)) status |= failed ("file+callback warning compile");
  read_file (f, buf, sizeof (buf));
  if (strcmp (buf,
              "warn.c:1:8: warning -- Thread local is not implemented -- program might "
              "not work as assumed\n")
      != 0)
    status |= failed ("warning file format");
  if (cb_type != c2mir_log_warning || strcmp (cb_message, warn_msg) != 0)
    status |= failed ("file+callback warning callback");
  fclose (f);

  /* Formatted error: va_list must be usable in both the file and the callback. */
  reset_callback ();
  memset (&ops, 0, sizeof (ops));
  f = tmpfile ();
  ops.message_file = f;
  ops.console_log = log_callback;
  if (compile ("#include \"no-such-file.h\"\n", "err.c", &ops)) status |= failed ("error compile");
  read_file (f, buf, sizeof (buf));
  if (strstr (buf, "error in opening file no-such-file.h\n") == NULL
      || strstr (buf, "error: ") != NULL)
    status |= failed ("error file format");
  if (cb_type != c2mir_log_error
      || strcmp (cb_message, "error in opening file no-such-file.h") != 0)
    status |= failed ("error callback format");
  fclose (f);

  /* Syntax error with callback only: n_errors must be counted without a file. */
  reset_callback ();
  memset (&ops, 0, sizeof (ops));
  ops.console_log = log_callback;
  if (compile ("int f (void) { return 1 }\n", "syn.c", &ops))
    status |= failed ("syntax error callback-only compile");
  if (cb_syntax_type != c2mir_log_syntax_error
      || strstr (cb_syntax_message, "syntax error on ") == NULL
      || strstr (cb_syntax_message, "(expected '") == NULL)
    status |= failed ("syntax error callback");

  /* Verbose messages must have a single newline. */
  memset (&ops, 0, sizeof (ops));
  f = tmpfile ();
  ops.message_file = f;
  ops.verbose_p = 1;
  if (!compile ("int main (void) { return 0; }\n", "ok.c", &ops))
    status |= failed ("verbose compile");
  read_file (f, buf, sizeof (buf));
  if (strstr (buf, "C2MIR compiler end") == NULL || strstr (buf, "\n\n") != NULL)
    status |= failed ("verbose newlines");
  fclose (f);

  return status;
}
