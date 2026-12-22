/* Exercise both sides of the signed conversion boundary with nonconstant inputs. */
static volatile float f = 0x1.8p63f;
static volatile double d = 0x1.8p63;
static volatile long double ld = 0x1.8p63L;

static unsigned long long convert (double x) { return x; }

int main (void) {
  if ((unsigned long long) f != 0xc000000000000000ULL) return 1;
  if ((unsigned long long) d != 0xc000000000000000ULL) return 2;
  if ((unsigned long long) ld != 0xc000000000000000ULL) return 3;
  d = 0x1p63;
  if (convert (d) != 0x8000000000000000ULL) return 4;
  d = 0x1.fffffffffffffp63;
  if (convert (d) != 0xfffffffffffff800ULL) return 5;
  d = 0x1.fffffffffffffp62;
  if (convert (d) != 0x7ffffffffffffc00ULL) return 6;
  d = 3.75;
  if (convert (d) != 3) return 7;
  d = -0.5;
  if (convert (d) != 0) return 8;
  return 0;
}
