/* Generated code still runs after MIR_other_finish frees the MIR representation.  */
#include "../mir-gen.h"

#include <stdio.h>

static const char *str
  = "\n\
m_other_finish: module\n\
p_add3:  proto i64, i64:a\n\
add3:    func i64, i64:a\n\
         local i64:r\n\
         add r, a, 3\n\
         ret r\n\
         endfunc\n\
caller:  func i64, i64:n\n\
         local i64:r, i64:t\n\
         call p_add3, add3, t, n\n\
         mul r, t, 2\n\
         ret r\n\
         endfunc\n\
         endmodule\n\
";

typedef int64_t (*caller_t) (int64_t);

static caller_t gen_caller (MIR_context_t ctx) {
  MIR_module_t m;
  MIR_item_t func;

  MIR_scan_string (ctx, str);
  m = DLIST_TAIL (MIR_module_t, *MIR_get_module_list (ctx));
  func = DLIST_TAIL (MIR_item_t, m->items);
  MIR_load_module (ctx, m);
  MIR_gen_init (ctx);
  MIR_link (ctx, MIR_set_gen_interface, NULL);
  return (caller_t) func->addr;
}

int main (void) {
  MIR_context_t ctx;
  caller_t fun;
  int64_t res1, res2, res3;

  /* Free the MIR representation, run the code, then free the rest.  */
  ctx = MIR_init ();
  fun = gen_caller (ctx);
  MIR_gen_finish (ctx);
  MIR_other_finish (ctx);
  MIR_other_finish (ctx); /* no-op */
  res1 = fun (5);
  MIR_finish (ctx);

  /* MIR_code_finish before MIR_finish.  */
  ctx = MIR_init ();
  fun = gen_caller (ctx);
  MIR_gen_finish (ctx);
  MIR_other_finish (ctx);
  res2 = fun (10);
  MIR_code_finish (ctx);
  MIR_code_finish (ctx); /* no-op */
  MIR_finish (ctx);

  /* MIR_code_finish before MIR_other_finish.  */
  ctx = MIR_init ();
  fun = gen_caller (ctx);
  MIR_gen_finish (ctx);
  res3 = fun (7);
  MIR_code_finish (ctx);
  MIR_code_finish (ctx); /* no-op */
  MIR_finish (ctx);

  fprintf (stderr, "caller (5) -> %ld, caller (10) -> %ld, caller (7) -> %ld\n", (long) res1,
           (long) res2, (long) res3);
  return res1 == 16 && res2 == 26 && res3 == 20 ? 0 : 1;
}
