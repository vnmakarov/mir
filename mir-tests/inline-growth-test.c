/* Regression test for the inline growth limit in process_inlines (mir.c).

   Callers larger than MIR_MAX_CALLER_SIZE_FOR_ANY_GROWTH_INLINE (200 insns)
   are allowed to grow by up to MIR_MAX_FUNC_INLINE_GROWTH (50%) via inlining.
   Previously, process_inlines compared func_insns_num against
   MIR_MAX_FUNC_INLINE_GROWTH * original_func_insns_num / 100 (50% of the
   original size rather than 150%), preventing any inlining in callers over 200
   insns.  */

#include "../mir.h"
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

static char *append_adds (char *p, int count) {
  for (int i = 0; i < count; i++) p += sprintf (p, "  add r, r, one\n");
  return p;
}

static char *append_callee (char *p, const char *name, int adds) {
  p += sprintf (p,
                "%s: func i64, i64:a\n"
                "  local i64:r, i64:one\n"
                "  mov r, a\n"
                "  mov one, 1\n",
                name);
  p = append_adds (p, adds);
  p += sprintf (p,
                "  ret r\n"
                "endfunc\n");
  return p;
}

static char *append_caller (char *p, const char *name, int adds, const char *call_op,
                            const char *proto_name, const char *callee_name, int ncalls) {
  p += sprintf (p,
                "%s: func i64, i64:x\n"
                "  local i64:r, i64:one\n"
                "  mov r, x\n"
                "  mov one, 1\n",
                name);
  p = append_adds (p, adds);
  for (int i = 0; i < ncalls; i++)
    p += sprintf (p, "  %s %s, %s, r, r\n", call_op, proto_name, callee_name);
  p += sprintf (p,
                "  ret r\n"
                "endfunc\n");
  return p;
}

static int check_func (MIR_context_t ctx, MIR_module_t m, const char *name, uint32_t min_inlines,
                       uint32_t max_inlines, int64_t arg, int64_t expected) {
  MIR_item_t item = MIR_get_module_item (ctx, m, name);
  MIR_val_t args[1], res;
  int fail = 0;

  if (item == NULL || item->item_type != MIR_func_item) {
    fprintf (stderr, "FAIL: missing function %s\n", name);
    return 1;
  }
  if (item->u.func->n_inlines < min_inlines || item->u.func->n_inlines > max_inlines) {
    fprintf (stderr, "FAIL: %s n_inlines=%u, expected [%u, %u]\n", name, item->u.func->n_inlines,
             min_inlines, max_inlines);
    fail = 1;
  }
  args[0].i = arg;
  MIR_interp_arr (ctx, item, &res, 1, args);
  if (res.i != expected) {
    fprintf (stderr, "FAIL: %s(%" PRId64 ") returned %" PRId64 ", expected %" PRId64 "\n", name,
             arg, res.i, expected);
    fail = 1;
  }
  return fail;
}

int main (void) {
  static char src[131072];
  char *p = src;
  MIR_context_t ctx;
  MIR_module_t m;
  int fails = 0;

  p += sprintf (p,
                "m: module\n"
                "p1: proto i64, i64:a\n");
  p = append_callee (p, "inc", 1);
  p = append_callee (p, "med", 12);
  p = append_callee (p, "big_inline", 150);

  p = append_caller (p, "small_caller", 10, "call", "p1", "inc", 1);
  p = append_caller (p, "small_caller_big_inline", 10, "inline", "p1", "big_inline", 1);
  p = append_caller (p, "big_caller_call", 250, "call", "p1", "inc", 1);
  p = append_caller (p, "big_caller_inline", 250, "inline", "p1", "inc", 1);
  p = append_caller (p, "big_caller_capped", 220, "call", "p1", "med", 30);
  p = append_caller (p, "big_caller_over_budget", 210, "inline", "p1", "big_inline", 1);

  p += sprintf (p,
                "  export small_caller, small_caller_big_inline, big_caller_call,"
                " big_caller_inline, big_caller_capped, big_caller_over_budget\n"
                "endmodule\n");

  ctx = MIR_init ();
  MIR_scan_string (ctx, src);
  m = DLIST_HEAD (MIR_module_t, *MIR_get_module_list (ctx));
  MIR_load_module (ctx, m);
  MIR_link (ctx, MIR_set_interp_interface, NULL);

  fails += check_func (ctx, m, "small_caller", 1, 1, 5, 5 + 10 + 1);
  fails += check_func (ctx, m, "small_caller_big_inline", 1, 1, 5, 5 + 10 + 150);
  fails += check_func (ctx, m, "big_caller_call", 1, 1, 5, 5 + 250 + 1);
  fails += check_func (ctx, m, "big_caller_inline", 1, 1, 5, 5 + 250 + 1);
  fails += check_func (ctx, m, "big_caller_capped", 1, 29, 5, 5 + 220 + 30 * 12);
  fails += check_func (ctx, m, "big_caller_over_budget", 0, 0, 5, 5 + 210 + 150);

  MIR_finish (ctx);
  if (fails == 0) printf ("inline-growth-test: OK\n");
  return fails != 0;
}
