/* This file is a part of MIR project.

   Regression test for aarch64 conditional branches to labels more than 1MB away.

   On aarch64 b.cond, cbz and cbnz have a 19-bit word offset (+-1MB). target_translate used to mask
   a farther offset to 19 bits, so a function with more than 1MB of code between a conditional
   branch and its label jumped to a wrong address.  target_translate now relaxes such branches to
   the opposite condition over a b, and reports adr or b offsets it cannot encode.

   This builds straight-line functions with BODY_INSNS additions so the branch spans more than 1MB
   of code, generates them at optimize level 0 ( relaxation is in target_translate and independent
   of the optimize level), executes them, and checks the results.  */

#include "mir.h"
#include "mir-gen.h"
#include <inttypes.h>
#include <stdio.h>

#if defined(__aarch64__)

#define BODY_INSNS 300000 /* 4 bytes each: 1.2MB, beyond the +-1MB range */

static MIR_reg_t new_reg (MIR_context_t ctx, MIR_item_t f, const char *name) {
  return MIR_new_func_reg (ctx, f->u.func, MIR_T_I64, name);
}

static void append_adds (MIR_context_t ctx, MIR_item_t f, MIR_reg_t v, int n) {
  for (int i = 0; i < n; i++)
    MIR_append_insn (ctx, f,
                     MIR_new_insn (ctx, MIR_ADD, MIR_new_reg_op (ctx, v), MIR_new_reg_op (ctx, v),
                                   MIR_new_int_op (ctx, 1)));
}

/* v = x; if (p == 0) goto after; v += 1, BODY_INSNS times; after: return v.
   Exercises cbz (MIR_BF) over more than 1MB forward.  */
static MIR_item_t build_far_bf (MIR_context_t ctx) {
  MIR_type_t res = MIR_T_I64;
  MIR_item_t f = MIR_new_func (ctx, "far_bf", 1, &res, 2, MIR_T_I64, "p", MIR_T_I64, "x");
  MIR_reg_t p = MIR_reg (ctx, "p", f->u.func), x = MIR_reg (ctx, "x", f->u.func);
  MIR_reg_t v = new_reg (ctx, f, "v");
  MIR_label_t after = MIR_new_label (ctx);

  MIR_append_insn (ctx, f,
                   MIR_new_insn (ctx, MIR_MOV, MIR_new_reg_op (ctx, v), MIR_new_reg_op (ctx, x)));
  MIR_append_insn (ctx, f,
                   MIR_new_insn (ctx, MIR_BF, MIR_new_label_op (ctx, after),
                                 MIR_new_reg_op (ctx, p)));
  append_adds (ctx, f, v, BODY_INSNS);
  MIR_append_insn (ctx, f, after);
  MIR_append_insn (ctx, f, MIR_new_ret_insn (ctx, 1, MIR_new_reg_op (ctx, v)));
  MIR_finish_func (ctx);
  return f;
}

/* v = x; if (p != 0) goto after; v += 1, BODY_INSNS times; after: return v.
   Exercises cbnz (MIR_BT) over more than 1MB forward.  */
static MIR_item_t build_far_bt (MIR_context_t ctx) {
  MIR_type_t res = MIR_T_I64;
  MIR_item_t f = MIR_new_func (ctx, "far_bt", 1, &res, 2, MIR_T_I64, "p", MIR_T_I64, "x");
  MIR_reg_t p = MIR_reg (ctx, "p", f->u.func), x = MIR_reg (ctx, "x", f->u.func);
  MIR_reg_t v = new_reg (ctx, f, "v");
  MIR_label_t after = MIR_new_label (ctx);

  MIR_append_insn (ctx, f,
                   MIR_new_insn (ctx, MIR_MOV, MIR_new_reg_op (ctx, v), MIR_new_reg_op (ctx, x)));
  MIR_append_insn (ctx, f,
                   MIR_new_insn (ctx, MIR_BT, MIR_new_label_op (ctx, after),
                                 MIR_new_reg_op (ctx, p)));
  append_adds (ctx, f, v, BODY_INSNS);
  MIR_append_insn (ctx, f, after);
  MIR_append_insn (ctx, f, MIR_new_ret_insn (ctx, 1, MIR_new_reg_op (ctx, v)));
  MIR_finish_func (ctx);
  return f;
}

/* v = x; if (p >= 2) goto after; v += 1, BODY_INSNS times; after: return v.
   Exercises b.cond (MIR_BGE) over more than 1MB forward.  */
static MIR_item_t build_far_bge (MIR_context_t ctx) {
  MIR_type_t res = MIR_T_I64;
  MIR_item_t f = MIR_new_func (ctx, "far_bge", 1, &res, 2, MIR_T_I64, "p", MIR_T_I64, "x");
  MIR_reg_t p = MIR_reg (ctx, "p", f->u.func), x = MIR_reg (ctx, "x", f->u.func);
  MIR_reg_t v = new_reg (ctx, f, "v");
  MIR_label_t after = MIR_new_label (ctx);

  MIR_append_insn (ctx, f,
                   MIR_new_insn (ctx, MIR_MOV, MIR_new_reg_op (ctx, v), MIR_new_reg_op (ctx, x)));
  MIR_append_insn (ctx, f,
                   MIR_new_insn (ctx, MIR_BGE, MIR_new_label_op (ctx, after),
                                 MIR_new_reg_op (ctx, p), MIR_new_int_op (ctx, 2)));
  append_adds (ctx, f, v, BODY_INSNS);
  MIR_append_insn (ctx, f, after);
  MIR_append_insn (ctx, f, MIR_new_ret_insn (ctx, 1, MIR_new_reg_op (ctx, v)));
  MIR_finish_func (ctx);
  return f;
}

/* v = x; do { v += 1, BODY_INSNS times; p--; } while (p > 0); return v.
   Exercises b.cond (MIR_BGT) over more than 1MB backward.  */
static MIR_item_t build_far_loop (MIR_context_t ctx) {
  MIR_type_t res = MIR_T_I64;
  MIR_item_t f = MIR_new_func (ctx, "far_loop", 1, &res, 2, MIR_T_I64, "p", MIR_T_I64, "x");
  MIR_reg_t p = MIR_reg (ctx, "p", f->u.func), x = MIR_reg (ctx, "x", f->u.func);
  MIR_reg_t v = new_reg (ctx, f, "v"), c = new_reg (ctx, f, "c");
  MIR_label_t loop = MIR_new_label (ctx);

  MIR_append_insn (ctx, f,
                   MIR_new_insn (ctx, MIR_MOV, MIR_new_reg_op (ctx, v), MIR_new_reg_op (ctx, x)));
  MIR_append_insn (ctx, f,
                   MIR_new_insn (ctx, MIR_MOV, MIR_new_reg_op (ctx, c), MIR_new_reg_op (ctx, p)));
  MIR_append_insn (ctx, f, loop);
  append_adds (ctx, f, v, BODY_INSNS);
  MIR_append_insn (ctx, f,
                   MIR_new_insn (ctx, MIR_SUB, MIR_new_reg_op (ctx, c), MIR_new_reg_op (ctx, c),
                                 MIR_new_int_op (ctx, 1)));
  MIR_append_insn (ctx, f,
                   MIR_new_insn (ctx, MIR_BGT, MIR_new_label_op (ctx, loop),
                                 MIR_new_reg_op (ctx, c), MIR_new_int_op (ctx, 0)));
  MIR_append_insn (ctx, f, MIR_new_ret_insn (ctx, 1, MIR_new_reg_op (ctx, v)));
  MIR_finish_func (ctx);
  return f;
}

static int check (const char *name, int64_t got, int64_t want) {
  if (got == want) {
    printf ("  %s: ok\n", name);
    return 0;
  }
  printf ("  %s: FAIL (got %" PRId64 ", expected %" PRId64 ")\n", name, got, want);
  return 1;
}

int main (void) {
  int status = 0;
  MIR_context_t ctx = MIR_init ();
  MIR_module_t m = MIR_new_module (ctx, "far-branches");
  MIR_item_t f_bf = build_far_bf (ctx);
  MIR_item_t f_bt = build_far_bt (ctx);
  MIR_item_t f_bge = build_far_bge (ctx);
  MIR_item_t f_loop = build_far_loop (ctx);

  MIR_finish_module (ctx);
  MIR_gen_init (ctx);
  MIR_gen_set_optimize_level (ctx, 0);
  MIR_load_module (ctx, m);
  MIR_link (ctx, MIR_set_gen_interface, NULL);

  int64_t (*bf) (int64_t, int64_t) = MIR_gen (ctx, f_bf);
  int64_t (*bt) (int64_t, int64_t) = MIR_gen (ctx, f_bt);
  int64_t (*bge) (int64_t, int64_t) = MIR_gen (ctx, f_bge);
  int64_t (*loop) (int64_t, int64_t) = MIR_gen (ctx, f_loop);

  printf ("aarch64-far-branch-test: BODY_INSNS = %d\n", BODY_INSNS);
  status |= check ("far_bf branch taken", bf (0, 10), 10);
  status |= check ("far_bf fall through", bf (1, 10), 10 + BODY_INSNS);
  status |= check ("far_bt fall through", bt (0, 10), 10 + BODY_INSNS);
  status |= check ("far_bt branch taken", bt (1, 10), 10);
  status |= check ("far_bge fall through", bge (1, 10), 10 + BODY_INSNS);
  status |= check ("far_bge branch taken", bge (2, 10), 10);
  status |= check ("far_loop one iteration", loop (1, 10), 10 + BODY_INSNS);
  status |= check ("far_loop backward branch", loop (2, 10), 10 + 2 * BODY_INSNS);
  status |= check ("far_loop zero iterations", loop (0, 10), 10 + BODY_INSNS);

  MIR_gen_finish (ctx);
  MIR_finish (ctx);
  return status;
}

#else

int main (void) {
  printf ("aarch64-far-branch-test: skipped (not aarch64)\n");
  return 0;
}

#endif
