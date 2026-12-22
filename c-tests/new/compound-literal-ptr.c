/* Initializing a pointer with a compound literal must store the literal's address, not its
   elements. */
#include <stdio.h>

struct P {
  int *p;
  int n;
};

static int *gp = (int[]){11, 22};
static int *gp1 = (int[]){33};
static struct P sp = {(int[]){5, 6}, 2};
static int *arrp[2] = {(int[]){1, 2}, (int[]){3, 4}};

int main (void) {
  int *p = (int[]){42};
  int *q = (int[]){7, 8};

  printf ("%d %d %d %d %d %d %d %d\n", p[0], q[1], gp[0], gp[1], gp1[0], sp.p[1], arrp[0][0],
          arrp[1][1]);
  return 0;
}
