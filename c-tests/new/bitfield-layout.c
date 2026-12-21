/* Bitfield layout must match the target ABI: unnamed bitfields do not affect
   the alignment of the containing type, and a zero-width bitfield forces
   alignment without reserving storage. */
#include <stdio.h>

union U { int : 3; char b; };
union N { int x : 3; char b; };
struct S { int : 3; char b; };
struct SB { char a : 4; long : 0; char b : 4; };

int main (void)
{
  printf ("%d,%d,%d,%d\n", (int) sizeof (union U), (int) sizeof (union N),
          (int) sizeof (struct S), (int) sizeof (struct SB));
  return 0;
}
