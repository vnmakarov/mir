/* Elements of a union-member array must alias another member of the union. Accessing the array
   through the element type's alias class let GVN/DSE forward the stale zero stores at -O2. This is
   the pattern the binary MIR writer uses for long double values. */
#include <stdint.h>

int main (void) {
  volatile double d = 1.5;
  volatile long double ld = 0x1p63L;
  union {
    uint64_t u[2];
    double d;
  } dx, dy;
  union {
    uint64_t u[2];
    long double ld;
  } lx, ly;

  dx.u[0] = dx.u[1] = 0;
  dx.d = d;
  dy.u[0] = dx.u[0];
  dy.u[1] = dx.u[1];
  if (dy.d != d) return 1;

  lx.u[0] = lx.u[1] = 0;
  lx.ld = ld;
  ly.u[0] = lx.u[0];
  ly.u[1] = lx.u[1];
  if (ly.ld != ld) return 2;
  return 0;
}
