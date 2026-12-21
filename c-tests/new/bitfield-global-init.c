/* Initialization of a global object whose bitfields have different declared
   types must not drop values: the storage unit holding several bitfields is
   emitted in full, not truncated to the current field's type. */
#include <stdio.h>

struct S { char a : 4; long b : 4; int c : 10; };

static struct S global = { 3, 2, 18 };
static struct S global2 = { 15, 15, 1023 };

int main (void)
{
  struct S local = { 3, 2, 18 };

  printf ("%d,%d,%d\n", global.a, global.b, global.c);
  printf ("%d,%d,%d\n", global2.a, global2.b, global2.c);
  printf ("%d,%d,%d\n", local.a, local.b, local.c);
  return 0;
}
