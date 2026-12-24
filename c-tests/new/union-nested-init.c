/* Members of an array or a structure in a union are initialized through their container and can be
   read through the union or a pointer to the container.  With the alias class of the member type
   the initializing stores were removed as dead at -O2. */
union word {
  unsigned short h[2];
  unsigned w;
};

typedef union {
  struct {
    float x, y;
  };
  float v[2];
} vec2;

struct value {
  int kind;
  union {
    double d;
    struct {
      int a, b;
    } p;
  } u;
};

union outer {
  double d;
  struct {
    int tag;
    union word u;
  } s;
};

static int elements (int a) {
  union word x = {{a, 2}};
  return x.h[0] * 10 + x.h[1];
}

static int whole (int a) {
  union word x = {{a, a}}; /* the same value for both byte orders */
  return x.w == a * 0x10001u;
}

static float members (float x) {
  vec2 v = {{x, 7}};
  return v.x * 10 + v.y;
}

static int nested (int a) {
  struct value v = {1, {.p = {a, 5}}};
  return v.kind * 100 + v.u.p.a * 10 + v.u.p.b;
}

static unsigned inner (unsigned a) {
  union outer x = {.s = {a, {.w = a}}};
  return x.s.u.w * 10 + x.s.tag;
}

static int pointer (int a) {
  union word x = {{a, 2}};
  unsigned short *p = x.h;
  return p[0] * 10 + p[1];
}

int main (void) {
  /* The first one, as its memset call would keep the stores of the functions before it. */
  if (nested (8) != 185) return 1;
  if (elements (6) != 62) return 2;
  if (!whole (3)) return 3;
  if (members (4) != 47) return 4;
  if (inner (9) != 99) return 5;
  if (pointer (6) != 62) return 6;
  return 0;
}
