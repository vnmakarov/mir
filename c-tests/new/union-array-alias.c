/* Elements of a union-member array must alias another member of the union. Accessing the array
   through the element type's alias class let GVN/DSE forward the stale zero stores at -O2.  This is
   the pattern the binary MIR writer uses for long double values. */
#include <stdint.h>

static int check_double (double d) {
  union {
    uint64_t u[2];
    double d;
  } x, y;

  x.u[0] = x.u[1] = 0;
  x.d = d;
  y.u[0] = x.u[0];
  y.u[1] = x.u[1];
  return y.d == d;
}

static int check_ldouble (long double ld) {
  union {
    uint64_t u[2];
    long double ld;
  } x, y;

  x.u[0] = x.u[1] = 0;
  x.ld = ld;
  y.u[0] = x.u[0];
  y.u[1] = x.u[1];
  return y.ld == ld;
}

int main (void) {
  volatile double d = 1.5;
  volatile long double ld = 0x1p63L;

  if (!check_double (d)) return 1;
  if (!check_ldouble (ld)) return 2;
  return 0;
}
