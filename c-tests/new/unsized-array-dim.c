/* An outer array with an unsized dimension, initialized from nested string
   initializers, must be sized by the number of initializers (here 2 * 6),
   and each element must be emitted in full. */
#include <stdio.h>

char global[][6] = { "Hello", "x" };

int main (void)
{
  char local[][6] = { "Hello", "x" };

  printf ("%d,%d\n", (int) sizeof global, (int) sizeof local);
  printf ("%s/%s\n", global[0], global[1]);
  printf ("%s/%s\n", local[0], local[1]);
  return 0;
}
