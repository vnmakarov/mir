/* #if uses intmax_t and uintmax_t, but each operator still has its own type rules. */
#if (1 ? -1 : 0U) < 0 || (0 ? (1U / 0) : -1) < 0
#error conditional must use both operand types without evaluating the unused arm
#endif
#if (1 << 1U) - 3 >= 0 || (2 >> 1U) - 2 >= 0
#error shift count must not change the result type
#endif
#if (1U == 1) - 2 >= 0 || (1U < 2) - 2 >= 0 || (!0U) - 2 >= 0
#error comparison and logical results must be signed
#endif
#if (1 ? -1 : (1U == 1)) >= 0 || (0 ? (1 << 1U) : -1) >= 0
#error unselected comparison and shift results must also have the right type
#endif
#if (1 ? -1 : (0 ? 1U : 2)) < 0
#error nested conditional should be unsigned
#endif

int main (void) { return 0; }
