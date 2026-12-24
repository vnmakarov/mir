/* Objects that live one after the other can get the same stack bytes.  Stores to the second object
   have another alias class and leave a value loaded from the first one available for GVN.  A load
   must not reuse this value and a store of it is not redundant. */
struct ints {
  int *a, *b;
};

struct chars {
  char *a, *b;
};

static int x[] = {1, 2};
static char y[] = {3, 4};

static int blocks (void) {
  int res;

  {
    struct ints s = {&x[0], &x[1]};
    res = *s.a * 10 + *s.b;
  }
  {
    struct chars s = {&y[0], &y[1]};
    res = res * 100 + *s.a * 10 + *s.b;
  }
  return res;
}

static int get_ints (int *a, int *b) {
  struct ints s = {a, b};
  return *s.a * 10 + *s.b;
}

static struct chars get_chars (char *a, char *b) {
  struct chars s = {a, b};
  return s; /* loads with alias class 0 */
}

static int calls (void) {
  int res = get_ints (&x[0], &x[1]);
  struct chars s = get_chars (&y[0], &y[1]);

  return res * 100 + *s.a * 10 + *s.b;
}

static int antialias (void) { /* one alias class, but the last loads have no antialias id */
  int res;

  {
    long s[] = {1, 2}, *p __attribute__ ((antialias (id))) = s;
    res = p[0] * 10 + p[1];
  }
  {
    long s[2], *p __attribute__ ((antialias (id))) = s;
    p[0] = 3;
    p[1] = 4;
    res = res * 100 + s[0] * 10 + s[1];
  }
  return res;
}

static _Bool flag = 1;

static int bytes (void) { /* a char has alias class 0, nothing is stored between the loads */
  unsigned char *c = (unsigned char *) &flag;
  return ((*c * 10 + flag * 2) * 10 + *c * 3) * 10 + flag * 4;
}

static union {
  int i;
  float f;
} u = {5}, v = {1};

static int members (void) { /* the loads after the stores must not use the first *p and *q */
  int *p = &u.i, *q = &v.i;
  int res = u.i + *p + v.i + *q;

  u.i = 30;
  v.i = 3;
  res = res * 100 + *p;
  if (flag) res++;
  return res + *q;
}

static int sum (const long *p) { return p[0] * 10 + p[1]; }

static int stores (void) { /* the last store of old is needed, the second object was there */
  int (*volatile f) (const long *) = sum;
  long old;
  int res;

  {
    long s[] = {1, 2};
    old = s[0];
  }
  {
    long long s[] = {3, 4};
    res = s[0] * 10 + s[1];
  }
  {
    long s[2];
    s[0] = old;
    s[1] = 2;
    res += f (s) * 100;
  }
  return res;
}

struct val {
  union {
    long i;
    double d;
  } u;
  long tag;
};

static struct val put_back (long i, long tmp) {
  struct val v;
  long old, *p = &v.u.i;

  v.tag = 34;
  if (i > 2)
    v.u.i = i;
  else
    v.u.i = 9;
  old = v.u.i;
  if (flag) *p = tmp;
  v.u.i = old;
  return v;
}

static int restore (void) { /* the same with a member of a union, which has its own alias class */
  struct val v = put_back (flag + 11, 5);
  return v.u.i * 100 + v.tag;
}

int main (void) {
  int (*tests[]) (void) = {blocks, calls, antialias, bytes, members, stores, restore};
  int res = 0;

  for (int i = 0; i < 7; i++)
    if (tests[i]() != 1234) res |= 1 << i;
  return res;
}
