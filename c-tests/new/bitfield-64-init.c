/* A constant-initialized 64-bit bitfield in the high bits must keep its value in generated code at
   -O2/-O3 (the GVN/DSE passes must not drop the stores just because the load uses a different alias
   class than the stores). */
#include <stdio.h>

struct E {
  long long q : 60;
  long long r : 4;
};

int main (void) {
  struct E e = {0, 15};
  struct E e2 = {0, 14};
  struct E e3;
  struct E *p;

  printf ("%d %d\n", (int) e.r, (int) e2.r);
  e3.q = -1;
  e3.r = 3;
  printf ("%lld %d\n", e3.q, (int) e3.r);
  p = &e;
  p->r = -1;
  printf ("%d\n", (int) e.r);
  return 0;
}
