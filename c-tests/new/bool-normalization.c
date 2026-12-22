/* _Bool conversion must normalize any nonzero value to 1 (C 6.3.1.2), for assignments,
   initializers, function arguments/returns, array elements and constant folding -- not truncate to
   8 bits. */
#include <stdio.h>

static _Bool gb = 5;
static _Bool ga[2] = {7, 256};

static _Bool f (_Bool x) { return x; }

int main (void) {
  _Bool b;

  b = 5;
  printf ("%d ", (int) b);
  b = -3;
  printf ("%d ", (int) b);
  b = 256;
  printf ("%d ", (int) b);
  printf ("%d ", (int) f (7));
  printf ("%d ", (int) gb);
  printf ("%d ", (int) ga[1]);
  printf ("%d ", (int) (_Bool) 42);
  printf ("%d ", (int) (_Bool) 2.5);
  printf ("%d ", (int) (_Bool) 0.0);
  b = 1;
  ++b;
  printf ("%d ", (int) b);
  b += 5;
  printf ("%d ", (int) b);
  /* unsigned char must NOT be normalized: */
  {
    unsigned char u = 300;
    printf ("%d\n", (int) u);
  }
  return 0;
}
