/* MIR_op_eq_p compares floating-point values numerically, so +0.0 and -0.0 are equal.
   MIR_op_hash_step must agree with that: equal values, including the two zeros, must hash equally
   (the hash-table invariant). */
#include "../mir.h"
#include "../mir-hash.h"

static int fails;

static void check_pair (const char *what, MIR_context_t ctx, MIR_op_t op1, MIR_op_t op2,
                        int want_eq) {
  int eq = MIR_op_eq_p (ctx, op1, op2);
  htab_hash_t h1 = MIR_op_hash_step (ctx, mir_hash_init (0), op1);
  htab_hash_t h2 = MIR_op_hash_step (ctx, mir_hash_init (0), op2);

  if (eq != want_eq || (eq && h1 != h2)) {
    fails++;
    fprintf (stderr, "%s: eq=%d (want %d), hash1=%u hash2=%u\n", what, eq, want_eq, (unsigned) h1,
             (unsigned) h2);
  }
}

int main (void) {
  MIR_context_t ctx = MIR_init ();

  check_pair ("double +0/-0", ctx, MIR_new_double_op (ctx, 0.0), MIR_new_double_op (ctx, -0.0), 1);
  check_pair ("float +0/-0", ctx, MIR_new_float_op (ctx, 0.0f), MIR_new_float_op (ctx, -0.0f), 1);
  check_pair ("ldouble +0/-0", ctx, MIR_new_ldouble_op (ctx, 0.0L), MIR_new_ldouble_op (ctx, -0.0L),
              1);
  check_pair ("double 1.0/1.0", ctx, MIR_new_double_op (ctx, 1.0), MIR_new_double_op (ctx, 1.0), 1);
  check_pair ("double 1.0/2.0", ctx, MIR_new_double_op (ctx, 1.0), MIR_new_double_op (ctx, 2.0), 0);
  check_pair ("float 1.0/1.0", ctx, MIR_new_float_op (ctx, 1.0f), MIR_new_float_op (ctx, 1.0f), 1);
  check_pair ("float 1.0/2.0", ctx, MIR_new_float_op (ctx, 1.0f), MIR_new_float_op (ctx, 2.0f), 0);
  check_pair ("ldouble 1.0/1.0", ctx, MIR_new_ldouble_op (ctx, 1.0L),
              MIR_new_ldouble_op (ctx, 1.0L), 1);
  check_pair ("ldouble 1.0/2.0", ctx, MIR_new_ldouble_op (ctx, 1.0L),
              MIR_new_ldouble_op (ctx, 2.0L), 0);

  MIR_finish (ctx);
  fprintf (stderr, fails ? "FP_OP FAILURE (%d)\n" : "FP_OP OK\n", fails);
  return fails != 0;
}
