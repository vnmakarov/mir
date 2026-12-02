/* A store through a char pointer to an int changes only the byte the
   pointer addresses, the one with the lowest address, so the int's address
   can not be replaced by the int itself.  That byte is the least significant
   one on a little-endian machine and the most significant one on a
   big-endian machine.  */
int main (void) {
  int x = 0x01010100;
  char *c = (char *) &x;
  *c = 7;
#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
  return x != 0x01010107;
#else
  return x != 0x07010100;
#endif
}
