/* Stringification (#) must preserve backslashes and quotes of the raw spelling: the stringified
   literal is decoded again, so every escape in the argument must be re-escaped. */
#include <stdio.h>

#define S(x) #x

int xyz;

int main (void) {
  printf ("[%s]\n", S ("a\nb" xyz));
  printf ("[%s]\n", S ("a\nb"));
  printf ("[%s]\n", S ("a\\b"));
  printf ("[%s]\n", S ("a\"b"));
  return 0;
}
