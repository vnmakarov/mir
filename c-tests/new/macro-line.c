/* Regression test: a __LINE__ inside a macro argument that spans several lines must refer to the
   line of the argument token itself, not to the line of the macro call.  An object-like macro's
   replacement-list __LINE__ must still expand to the macro call's line, and # stringification of an
   argument must keep the argument's spelling. */
#include <stdio.h>

#define ARG_LINE(x) (x)
#define OBJ_LINE __LINE__
#define STR(x) #x

static int captured;

int main (void) {
  /* The macro call and its argument are on different lines on purpose: __LINE__ must be the line
     of the argument token, not the line of the macro call.  Do not join these lines. */
  captured = ARG_LINE (
    __LINE__
    + 1);
  printf ("captured=%d\n", captured);
  printf ("obj=%d\n", OBJ_LINE);
  printf ("str=%s\n", STR (__LINE__));
  return 0;
}
