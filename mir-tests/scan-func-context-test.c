/* Regression test for MIR_scan_string function-context checking.

   A memory operand with a register base or index -- type:(base) or
   type:(base, index, scale) -- resolves the register names against the
   current function.  Outside any func the scanner dereferenced a NULL func
   and crashed (SIGSEGV) instead of reporting an error, e.g. for

       m: module
         mov i64:(r1), 5
       endmodule

   The scanner now reports "register outside func" (mirroring the existing
   "local/global outside func" check).  This test checks the rejections and
   that a well-formed memory operand inside a func still scans cleanly.  */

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

int main (void) {
  /* A register base / index in a memory operand outside any func must be
     rejected, not crash.  */
  expect_error ("m: module\n  mov i64:(r1), 5\nendmodule\n", "register outside func");
  expect_error ("m: module\n  mov i64:(r1, r2), 5\nendmodule\n", "register outside func");
  expect_error ("m: module\n  mov i64:8(r1, r2, 4), 5\nendmodule\n", "register outside func");

  /* A well-formed memory operand inside a func must still scan cleanly. */
  expect_ok (
    "m: module\n"
    "f: func\n"
    "  local i64:p\n"
    "  mov i64:(p), 5\n"
    "  ret\n"
    "endfunc\n"
    "endmodule\n");

  if (failures == 0) {
    printf ("scan-func-context-test: OK\n");
    return 0;
  }
  printf ("scan-func-context-test: %d failure(s)\n", failures);
  return 1;
}