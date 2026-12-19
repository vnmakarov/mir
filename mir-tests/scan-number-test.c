/* Regression test for MIR_scan_string numeric-literal validation.

   scan_number() detected malformed numeric literals -- bad octal digits, an
   exponent without digits, a non-decimal (hex) float, and out-of-range values
   -- into a local err_code, and scan_token() had an empty `if (errno != 0) {}`,
   but none of it was ever reported.  As a result `089` silently became 0, `1e`
   silently became 1.0, `0x1.5` was accepted, and an overflowing literal silently
   wrapped (while debug builds tripped mir_assert (*end == '\0')).

   The scanner now reports these as syntax errors.  This test checks the
   rejections and that well-formed literals still scan and evaluate correctly.  */

#include "../mir.h"
#include <setjmp.h>
#include <stdarg.h>
#include <stdio.h>
#include <string.h>

static jmp_buf err_jmp;
static char err_msg[2048];
static int err_seen;
static int failures;

static void MIR_NO_RETURN catch_error (MIR_error_type_t error_type, const char *format, ...) {
  va_list ap;
  va_start (ap, format);
  vsnprintf (err_msg, sizeof (err_msg), format, ap);
  va_end (ap);
  (void) error_type;
  err_seen = 1;
  longjmp (err_jmp, 1);
}

/* Scan src in a fresh context; return 1 if a syntax error was reported (text
   left in err_msg), 0 if the scan completed cleanly. */
static int scan_catch_error (const char *src) {
  MIR_context_t ctx = MIR_init ();
  MIR_set_error_func (ctx, catch_error);
  err_seen = 0;
  err_msg[0] = '\0';
  if (setjmp (err_jmp) == 0) {
    MIR_scan_string (ctx, src);
    MIR_finish (ctx);
    return 0;
  }
  MIR_finish (ctx);
  return err_seen;
}

static void expect_error (const char *src, const char *wanted) {
  if (!scan_catch_error (src)) {
    printf ("FAIL: expected an error containing '%s', but the scan succeeded\n", wanted);
    failures++;
    return;
  }
  if (strstr (err_msg, wanted) == NULL) {
    printf ("FAIL: expected '%s' but got: %s", wanted, err_msg);
    failures++;
  }
}

static void expect_ok (const char *src) {
  if (scan_catch_error (src)) {
    printf ("FAIL: expected a clean scan, but got an error: %s", err_msg);
    failures++;
  }
}

/* Scan a module whose main computes <body> into a and returns a; run it and
   check the returned value. */
static void expect_value (const char *body, int64_t expected) {
  char src[512];
  MIR_context_t ctx;
  MIR_module_t m;
  MIR_item_t main_func = NULL, item;
  MIR_val_t val;

  snprintf (src, sizeof (src),
            "m: module\n"
            "main: func i64\n"
            "  local i64:a, i64:b\n"
            "%s"
            "  ret a\n"
            "endfunc\n"
            "endmodule\n",
            body);
  ctx = MIR_init ();
  MIR_set_error_func (ctx, catch_error);
  err_seen = 0;
  if (setjmp (err_jmp) != 0) {
    printf ("FAIL: unexpected error scanning: %s", err_msg);
    failures++;
    return;
  }
  MIR_scan_string (ctx, src);
  m = DLIST_HEAD (MIR_module_t, *MIR_get_module_list (ctx));
  for (item = DLIST_HEAD (MIR_item_t, m->items); item != NULL; item = DLIST_NEXT (MIR_item_t, item))
    if (item->item_type == MIR_func_item && strcmp (item->u.func->name, "main") == 0)
      main_func = item;
  if (main_func == NULL) {
    printf ("FAIL: main not found\n");
    failures++;
    return;
  }
  MIR_load_module (ctx, m);
  MIR_link (ctx, MIR_set_interp_interface, NULL);
  MIR_interp (ctx, main_func, &val, 0);
  if (val.i != expected) {
    printf ("FAIL: expected %lld, got %lld\n", (long long) expected, (long long) val.i);
    failures++;
  }
  MIR_finish (ctx);
}

int main (void) {
  /* Malformed literals must now be rejected. */
  expect_error ("m: module\nf: func\n  local i64:x\n  mov x, 089\n  ret\nendfunc\nendmodule\n",
                "invalid digit in octal constant");
  expect_error ("m: module\nf: func\n  local d:d\n  dmov d, 1e\n  ret\nendfunc\nendmodule\n",
                "exponent without digits");
  expect_error ("m: module\nf: func\n  local d:d\n  dmov d, 1e+\n  ret\nendfunc\nendmodule\n",
                "exponent without digits");
  expect_error ("m: module\nf: func\n  local d:d\n  dmov d, 0x1.5\n  ret\nendfunc\nendmodule\n",
                "non-decimal floating constant");
  expect_error (
    "m: module\nf: func\n  local i64:x\n"
    "  mov x, 99999999999999999999999999999999\n  ret\nendfunc\nendmodule\n",
    "out of range");

  /* Well-formed literals must still scan cleanly. */
  expect_ok ("m: module\nf: func\n  local i64:x\n  mov x, 011\n  ret\nendfunc\nendmodule\n");
  expect_ok ("m: module\nf: func\n  local d:d\n  dmov d, 1.5e10\n  ret\nendfunc\nendmodule\n");

  /* ... and evaluate to the right values. */
  expect_value ("  mov a, 011\n  mov b, 0x20\n  add a, a, b\n", 41); /* 9 + 32 */
  expect_value ("  mov a, 0777\n", 511);
  expect_value ("  mov a, 1_000\n", 1000);

  if (failures == 0) {
    printf ("scan-number-test: OK\n");
    return 0;
  }
  printf ("scan-number-test: %d failure(s)\n", failures);
  return 1;
}