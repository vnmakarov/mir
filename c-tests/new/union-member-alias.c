/* A part of a union can be accessed through other members of the union and through a pointer to the
   part.  Optimizations at -O2 must not consider such accesses independent. */
struct ints {
  int len, el[2];
};

struct floats {
  float len, el[2];
};

static union u {
  int i, ia[4], im[2][2];
  float f, fa[4], fm[2][2];
  struct ints s, sa[2], *p;
  struct floats fs, fsa[2];
  int (*row)[2];
  union {
    int i, ia[2];
    float f, fa[2];
  } in;
  union {
    int i, a[2];
  } ints;
  union {
    float f, a[2];
  } floats;
} x, y, ua[2];

static struct anon {
  int kind;
  union {
    int i, ia[2];
    float f, fa[2];
    struct ints *p;
  };
} z;

static struct ints a[2];
static int m[2][2];

#define SAME(part, ref) (part = 1, ref = 2, part == 2)
#define OVERLAP(part, float_part) (part = 1, float_part = 0, part == 0)

static int member (void) {
  union u *u = &x;
  struct anon *an = &z;
  int *p = &x.i, *q = &z.i;

  return SAME (x.i, *p) && SAME (*p, x.i) && SAME (u->i, *p) && SAME (x.s.len, *p)
         && SAME (u->s.len, *p) && SAME (z.i, *q) && SAME (an->i, *q);
}

static int array (void) {
  union u *u = &x;
  int *p = x.ia, *q = z.ia;
  struct ints *s = x.sa;

  return SAME (x.ia[1], p[1]) && SAME (p[1], x.ia[1]) && SAME (u->ia[1], p[1])
         && SAME (x.im[1][1], p[3]) && SAME (z.ia[1], q[1]) && SAME (x.sa[1].len, s[1].len)
         && SAME (x.sa[1].el[1], s[1].el[1]);
}

static int second (const int *p) { return p[1]; }

static int local (void) { /* the stores are not dead */
  union u v;
  union {
    int i;
    float f;
  } w = {23456};
  int *p = &w.i;

  v.ia[1] = 12345;
  return second (v.ia) == 12345 && *p == 23456;
}

static int pointer (void) { /* the pointer is in a union, the object is not */
  x.p = z.p = a;
  y.row = m;
  return SAME (a[0].el[0], x.p->el[0]) && SAME (a[1].el[1], x.p[1].el[1])
         && SAME (a[1].el[0], z.p[1].el[0]) && SAME (m[1][0], y.row[1][0]);
}

static int pointer_to_union (void) {
  x.p = &y.s;
  return SAME (y.s.el[1], x.p->el[1]) && SAME (x.p->el[1], y.s.el[1]);
}

static int nested (void) { /* a union in a union */
  return SAME (x.in.i, x.i) && SAME (x.in.ia[1], x.ia[1]) && OVERLAP (x.in.ia[1], x.fa[1])
         && OVERLAP (x.ia[1], x.in.fa[1]) && OVERLAP (x.ints.a[1], x.floats.a[1]);
}

static int array_name (void) { /* used as a pointer */
  return OVERLAP (*x.ia, *x.fa) && OVERLAP ((*x.im)[1], (*x.fm)[1])
         && OVERLAP (x.sa->len, x.fsa->len) && OVERLAP (*(x.ia + 1), *(x.fa + 1))
         && OVERLAP ((x.sa + 2 - 1)->len, (x.fsa + 2 - 1)->len);
}

static int other_member (void) {
  union u *u = &x;
  struct anon *an = &z;

  return OVERLAP (x.i, x.f) && OVERLAP (u->i, u->f) && OVERLAP (z.i, z.f) && OVERLAP (an->i, an->f)
         && OVERLAP (x.s.len, x.fs.len) && OVERLAP (x.ia[1], x.fa[1])
         && OVERLAP (u->ia[1], u->fa[1]) && OVERLAP (z.ia[1], z.fa[1])
         && OVERLAP (an->ia[1], an->fa[1]) && OVERLAP (x.im[1][1], x.fm[1][1])
         && OVERLAP (x.sa[1].len, x.fsa[1].len) && OVERLAP (x.sa->el[1], x.fsa->el[1])
         && OVERLAP (ua[1].i, ua[1].f) && OVERLAP (ua->ia[1], ua->fa[1]);
}

int main (void) {
  int (*tests[]) (void)
    = {member, array, local, pointer, pointer_to_union, nested, array_name, other_member};
  int res = 0;

  for (int i = 0; i < 8; i++)
    if (!tests[i]()) res |= 1 << i;
  return res;
}
