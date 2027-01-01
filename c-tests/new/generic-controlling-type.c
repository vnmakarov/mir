/* The controlling expression of _Generic only goes through lvalue conversion (C11 6.5.1.1, C17):
   no integer promotions, top-level qualifiers are dropped, arrays and functions become pointers.
   Association types are matched as compatible types, so qualifiers of a pointed-to type count.
   A character constant has type int. */
#include <stdio.h>

#define NAME(e)                   \
  _Generic ((e),                  \
    _Bool: "_Bool",               \
    char: "char",                 \
    signed char: "schar",         \
    unsigned char: "uchar",       \
    short: "short",               \
    unsigned short: "ushort",     \
    int: "int",                   \
    unsigned: "uint",             \
    char *: "char *",             \
    const char *: "const char *", \
    int *: "int *",               \
    default: "other")

static int f (void) { return 0; }

int main (void) {
  _Bool b = 1;
  char c = 1;
  signed char sc = 1;
  unsigned char uc = 1;
  short s = 1;
  unsigned short us = 1;
  const char cc = 1;
  volatile short vs = 1;
  char buf[2] = "a";
  const char *cp = buf;
  char *const pc = buf;
  int a[2];

  printf ("%s %s %s %s %s %s\n", NAME (b), NAME (c), NAME (sc), NAME (uc), NAME (s), NAME (us));
  printf ("%s %s\n", NAME (cc), NAME (vs));
  printf ("%s %s %s\n", NAME ((char) 1), NAME ((unsigned short) 1), NAME (c = 2));
  printf ("%s %s %s\n", NAME (c + 0), NAME (+s), NAME ('a'));
  printf ("%s, %s, %s, %s\n", NAME (buf), NAME (cp), NAME (pc), NAME (a));
  printf ("%d %d %d\n", _Generic (f, int (*) (void): 1, default: 0), c,
          sizeof ('a') == sizeof (int));
  return f ();
}
