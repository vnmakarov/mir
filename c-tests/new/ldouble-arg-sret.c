/* A long double is passed in two consecutive integer hard regs on RISCV.
   The hidden return-address argument must not be allocated to the second
   hard reg of that pair, or the prologue overwrites the long double before
   saving it.  Keep enough locals live across a call to force the register
   allocator to reveal the conflict. */
struct expr {
  long long a[6];
  union {
    long long i;
    double d;
    long double ld;
  } c;
};
struct op {
  long long a[4];
  union {
    long long i;
    double d;
    long double ld;
  } u;
};
volatile long long sink_result;
static struct op make_op (void *ctx, long double ld) {
  struct op o;

  o.a[0] = (long long) ctx;
  o.a[1] = o.a[2] = o.a[3] = 0;
  o.u.ld = ld;
  return o;
}
static long long use (volatile long long *p) { return p[0] + p[1]; }
static struct op foo (void *ctx, struct expr *e, volatile long long *p) {
  long double ld = e->c.ld;
  long long a0 = p[0];
  long long a1 = p[1];
  long long a2 = p[2];
  long long a3 = p[3];
  long long a4 = p[4];
  long long a5 = p[5];
  long long a6 = p[6];
  long long a7 = p[7];
  long long a8 = p[8];
  long long a9 = p[9];
  long long a10 = p[10];
  long long a11 = p[11];
  long long a12 = p[12];
  long long a13 = p[13];
  long long a14 = p[14];
  long long a15 = p[15];
  long long a16 = p[16];
  long long a17 = p[17];
  long long a18 = p[18];
  long long a19 = p[19];
  long long a20 = p[20];
  long long a21 = p[21];
  long long s = use (p);
  s += a0;
  s += a1;
  s += a2;
  s += a3;
  s += a4;
  s += a5;
  s += a6;
  s += a7;
  s += a8;
  s += a9;
  s += a10;
  s += a11;
  s += a12;
  s += a13;
  s += a14;
  s += a15;
  s += a16;
  s += a17;
  s += a18;
  s += a19;
  s += a20;
  s += a21;
  sink_result = s;
  return make_op (ctx, ld);
}
int main (void) {
  volatile long double v = 0x1p63L;
  static volatile long long p[22];

  for (int i = 0; i < 22; i++) p[i] = i;
  struct expr e;
  e.c.ld = v;
  struct op o = foo ((void *) 7, &e, p);
  if (o.u.ld != v) return 1;
  if (o.a[0] != 7) return 2;
  return 0;
}
