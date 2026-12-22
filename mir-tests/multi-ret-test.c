/* Merging returns must preserve all the operand values on each path.  */
#include "../mir.h"

static const char program[]
  = "m: module\n"
    "split: func i64, i64, i64:x, i64:y, i64:flag\n"
    "  bne other, flag, 0\n"
    "  ret x, 0\n"
    "other: ret 0, y\n"
    "endfunc\n"
    "swap: func i8, u8, i64:x, i64:y, i64:flag\n"
    "  bne reverse, flag, 0\n"
    "  ret x, y\n"
    "reverse: ret y, x\n"
    "endfunc\n"
    "repeat: func i64, i64, i64:x, i64:y, i64:flag\n"
    "  bne same, flag, 0\n"
    "  ret x, y\n"
    "same: ret x, x\n"
    "endfunc\n"
    "mixed: func d, i64, d, d:x, d:y, i64:flag\n"
    "  bne flip, flag, 0\n"
    "  ret x, 17, y\n"
    "flip: ret y, 43, x\n"
    "endfunc\n"
    "endmodule\n";

static int check_pair (MIR_context_t ctx, MIR_module_t m, const char *name, int x, int y, int flag,
                       int first, int second) {
  MIR_val_t args[] = {{.i = x}, {.i = y}, {.i = flag}}, results[2];

  MIR_interp_arr (ctx, MIR_get_module_item (ctx, m, name), results, 3, args);
  if (results[0].i == first && results[1].i == second) return 0;
  fprintf (stderr, "%s(%d, %d, %d) returned (%lld, %lld), expected (%d, %d)\n", name, x, y, flag,
           (long long) results[0].i, (long long) results[1].i, first, second);
  return 1;
}

static int check_mixed (MIR_context_t ctx, MIR_module_t m, int flag, double first, int second,
                        double third) {
  MIR_val_t args[] = {{.d = 1.5}, {.d = -2.25}, {.i = flag}}, results[3];

  MIR_interp_arr (ctx, MIR_get_module_item (ctx, m, "mixed"), results, 3, args);
  if (results[0].d == first && results[1].i == second && results[2].d == third) return 0;
  fprintf (stderr, "mixed(1.5, -2.25, %d) returned (%g, %lld, %g), expected (%g, %d, %g)\n", flag,
           results[0].d, (long long) results[1].i, results[2].d, first, second, third);
  return 1;
}

int main (void) {
  MIR_context_t ctx = MIR_init ();
  MIR_module_t m;
  int fails = 0;

  MIR_scan_string (ctx, program);
  m = DLIST_HEAD (MIR_module_t, *MIR_get_module_list (ctx));
  MIR_load_module (ctx, m);
  /* Interpret the linked functions directly to avoid target-specific return conventions.  */
  MIR_link (ctx, NULL, NULL);

  fails += check_pair (ctx, m, "split", 17, 43, 0, 17, 0);
  fails += check_pair (ctx, m, "split", 17, 43, 1, 0, 43);
  fails += check_pair (ctx, m, "swap", 255, 258, 0, -1, 2);
  fails += check_pair (ctx, m, "swap", 255, 258, 1, 2, 255);
  fails += check_pair (ctx, m, "repeat", 17, 43, 0, 17, 43);
  fails += check_pair (ctx, m, "repeat", 17, 43, 1, 17, 17);
  fails += check_mixed (ctx, m, 0, 1.5, 17, -2.25);
  fails += check_mixed (ctx, m, 1, -2.25, 43, 1.5);
  MIR_finish (ctx);
  return fails != 0;
}
