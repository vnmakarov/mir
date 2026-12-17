/* This file is a part of MIR project.

   Test lazy function generation interfaces: functions are compiled on the
   first call through the lazy wrapper, which must preserve integer/FP
   arguments, stack alignment, and import resolution.  Both
   MIR_set_lazy_gen_interface and MIR_set_lazy_bb_gen_interface are tested.  */

#include "mir.h"
#include "mir-gen.h"
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

static const char *str
  = "\n\
m_lazy: module\n\
import ext_inc, ext_add4, ext_fadd4\n\
p_add4:  proto i64, i64:a, i64:b, i64:c, i64:d\n\
p_fadd4: proto d, d:a, d:b, d:c, d:d\n\
p_ext:   proto i64, i64:a\n\
p_ext4:  proto i64, i64:a, i64:b, i64:c, i64:d\n\
p_extf4: proto d, d:a, d:b, d:c, d:d\n\
add4:    func i64, i64:a, i64:b, i64:c, i64:d\n\
         local i64:r\n\
         add r, a, b\n\
         add r, r, c\n\
         add r, r, d\n\
         ret r\n\
         endfunc\n\
fadd4:   func d, d:a, d:b, d:c, d:d\n\
         local d:r\n\
         dadd r, a, b\n\
         dadd r, r, c\n\
         dadd r, r, d\n\
         ret r\n\
         endfunc\n\
call_add4: func i64, i64:a, i64:b, i64:c, i64:d\n\
         local i64:r\n\
         call p_add4, add4, r, a, b, c, d\n\
         ret r\n\
         endfunc\n\
call_fadd4: func d, d:a, d:b, d:c, d:d\n\
         local d:r\n\
         call p_fadd4, fadd4, r, a, b, c, d\n\
         ret r\n\
         endfunc\n\
call_ext: func i64, i64:a\n\
         local i64:r\n\
         call p_ext, ext_inc, r, a\n\
         ret r\n\
         endfunc\n\
call_ext4: func i64, i64:a, i64:b, i64:c, i64:d\n\
         local i64:r\n\
         call p_ext4, ext_add4, r, a, b, c, d\n\
         ret r\n\
         endfunc\n\
call_extf4: func d, d:a, d:b, d:c, d:d\n\
         local d:r\n\
         call p_extf4, ext_fadd4, r, a, b, c, d\n\
         ret r\n\
         endfunc\n\
         endmodule\n\
";

static int64_t ext_inc (int64_t x) { return x + 1; }
static int64_t ext_add4 (int64_t a, int64_t b, int64_t c, int64_t d) {
  return a + b + c + d;
}
static double ext_fadd4 (double a, double b, double c, double d) { return a + b + c + d; }

static MIR_item_t find_func (MIR_context_t ctx, MIR_module_t m, const char *name) {
  for (MIR_item_t item = DLIST_HEAD (MIR_item_t, m->items); item != NULL;
       item = DLIST_NEXT (MIR_item_t, item))
    if (item->item_type == MIR_func_item && strcmp (MIR_item_name (ctx, item), name) == 0)
      return item;
  return NULL;
}

static int check_i64 (const char *name, int64_t got, int64_t expected) {
  if (got == expected) return 0;
  fprintf (stderr, "lazy-gen-test: %s: got %" PRId64 ", expected %" PRId64 "\n", name, got,
           expected);
  return 1;
}

static int check_double (const char *name, double got, double expected) {
  if (got == expected) return 0;
  fprintf (stderr, "lazy-gen-test: %s: got %.17g, expected %.17g\n", name, got, expected);
  return 1;
}

static int run_lazy (int lazy_bb_p) {
  int status = 0;
  MIR_context_t ctx = MIR_init ();
  MIR_module_t m;
  MIR_item_t add4, fadd4, call_add4, call_fadd4, call_ext, call_ext4, call_extf4;

  MIR_scan_string (ctx, str);
  m = DLIST_TAIL (MIR_module_t, *MIR_get_module_list (ctx));
  add4 = find_func (ctx, m, "add4");
  fadd4 = find_func (ctx, m, "fadd4");
  call_add4 = find_func (ctx, m, "call_add4");
  call_fadd4 = find_func (ctx, m, "call_fadd4");
  call_ext = find_func (ctx, m, "call_ext");
  call_ext4 = find_func (ctx, m, "call_ext4");
  call_extf4 = find_func (ctx, m, "call_extf4");
  if (add4 == NULL || fadd4 == NULL || call_add4 == NULL || call_fadd4 == NULL
      || call_ext == NULL || call_ext4 == NULL || call_extf4 == NULL) {
    fprintf (stderr, "lazy-gen-test: missing function in test module\n");
    MIR_finish (ctx);
    return 1;
  }
  MIR_load_module (ctx, m);
  MIR_load_external (ctx, "ext_inc", ext_inc);
  MIR_load_external (ctx, "ext_add4", ext_add4);
  MIR_load_external (ctx, "ext_fadd4", ext_fadd4);
  MIR_gen_init (ctx);
  MIR_gen_set_optimize_level (ctx, 0);
  MIR_link (ctx, lazy_bb_p ? MIR_set_lazy_bb_gen_interface : MIR_set_lazy_gen_interface, NULL);

  int64_t (*f_add4) (int64_t, int64_t, int64_t, int64_t) = (int64_t (*) (int64_t, int64_t, int64_t, int64_t)) add4->addr;
  double (*f_fadd4) (double, double, double, double) = (double (*) (double, double, double, double)) fadd4->addr;
  int64_t (*f_call_add4) (int64_t, int64_t, int64_t, int64_t) = (int64_t (*) (int64_t, int64_t, int64_t, int64_t)) call_add4->addr;
  double (*f_call_fadd4) (double, double, double, double) = (double (*) (double, double, double, double)) call_fadd4->addr;
  int64_t (*f_call_ext) (int64_t) = (int64_t (*) (int64_t)) call_ext->addr;
  int64_t (*f_call_ext4) (int64_t, int64_t, int64_t, int64_t) = (int64_t (*) (int64_t, int64_t, int64_t, int64_t)) call_ext4->addr;
  double (*f_call_extf4) (double, double, double, double) = (double (*) (double, double, double, double)) call_extf4->addr;

  const char *mode = lazy_bb_p ? "lazy-bb" : "lazy-gen";
  char name[64];

  snprintf (name, sizeof (name), "%s add4 #1", mode);
  status |= check_i64 (name, f_add4 (1, 2, 3, 4), 10);
  snprintf (name, sizeof (name), "%s add4 #2", mode);
  status |= check_i64 (name, f_add4 (10, -3, 7, 5), 19);
  snprintf (name, sizeof (name), "%s fadd4 #1", mode);
  status |= check_double (name, f_fadd4 (1.5, 2.25, 3.0, 4.0), 10.75);
  snprintf (name, sizeof (name), "%s fadd4 #2", mode);
  status |= check_double (name, f_fadd4 (-1.0, 0.5, 2.5, 8.0), 10.0);
  snprintf (name, sizeof (name), "%s call_add4", mode);
  status |= check_i64 (name, f_call_add4 (5, 6, 7, 8), 26);
  snprintf (name, sizeof (name), "%s call_fadd4", mode);
  status |= check_double (name, f_call_fadd4 (0.25, 0.5, 0.75, 1.0), 2.5);
  snprintf (name, sizeof (name), "%s call_ext", mode);
  status |= check_i64 (name, f_call_ext (41), 42);
  snprintf (name, sizeof (name), "%s call_ext4", mode);
  status |= check_i64 (name, f_call_ext4 (2, 4, 6, 8), 20);
  snprintf (name, sizeof (name), "%s call_extf4", mode);
  status |= check_double (name, f_call_extf4 (1.25, 2.25, 3.25, 4.25), 11.0);

  MIR_gen_finish (ctx);
  MIR_finish (ctx);
  return status;
}

int main (void) {
  return run_lazy (0) | run_lazy (1);
}
