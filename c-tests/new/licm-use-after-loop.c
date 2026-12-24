/* An insn after a loop can use a value computed in the loop.  Loop invariant motion must not put it
   before the loop, because its other input can be computed after the loop too. */
struct list {
  int len, max;
};

static long base = 1000, one = 1;

static int fill (struct list *l, int *a, int max) {
  for (int i = 0; i < 4; i++) {
    a[i] = i;
    l->max = max;
  }
  return l->len * 100 + l->max;
}

static long repeat (long a, long b) {
  long t, i = 0;

  do t = a ^ b;
  while (++i < 4);
  return base + t;
}

static long nested (long a, long b, int *c) {
  long t, i, sum = 0;

  for (int j = 0; j < 3; j++) {
    i = 0;
    do t = a ^ b;
    while (++i < 4);
    sum += c[j] + t;
  }
  return sum;
}

int main (void) {
  int a[4], c[] = {100, 2000, 30000};
  struct list l = {3, 0};

  return (fill (&l, a, 7) != 307) + 2 * (repeat (one, 8) != 1009)
         + 4 * (nested (one, 16, c) != 32151);
}
