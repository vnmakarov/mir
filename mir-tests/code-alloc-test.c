/* An oversized code allocation must fail without consuming space.  */
#include "../mir.h"

int main (void) {
  static const uint8_t code[16];
  MIR_context_t ctx = MIR_init ();
  uint8_t *addr = _MIR_get_new_code_addr (ctx, sizeof (code));
  int fail = _MIR_get_new_code_addr (ctx, SIZE_MAX) != NULL;

  if (fail) fprintf (stderr, "Got a code address for SIZE_MAX bytes\n");
  if (addr == NULL || _MIR_publish_code_by_addr (ctx, addr, code, sizeof (code)) != addr) {
    fprintf (stderr, "Could not publish code at the original address\n");
    fail = 1;
  }
  MIR_finish (ctx);
  return fail;
}
