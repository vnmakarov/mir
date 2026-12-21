/* Regression tests for malformed compressed streams in the MIR reduce codec
   (reduce_decode_get in mir-reduce.h).

   1. A reference with ref_ind == 0 indexed the not-yet-initialized ind2pos[curr_ind - 0] entry and
      decoded garbage; such a stream must be rejected.
   2. A back-reference whose destination (pos + ref_len) runs past the end of the decode buffer used
      to memcpy past the end of buf, because only the source position was checked against the buffer
      end. Such a stream must be rejected.
   3. A well-formed stream produced by reduce_encode must still decode to the original bytes, so
      that the new checks do not over-reject. */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include "mir-alloc.h"
#include "mir-reduce.h"
#include "mir-varr.h"

#include "mir-alloc-default.c"

#define BUFLEN _REDUCE_BUF_LEN

DEF_VARR (uint8_t);

static int failures;

/* Reader feeding a fixed in-memory stream to the decoder. */
static const uint8_t *in_stream;
static size_t in_pos, in_len;

static size_t stream_reader (void *start, size_t len, void *aux_data) {
  size_t n;

  (void) aux_data;
  n = in_len - in_pos;
  if (n > len) n = len;
  if (n) memcpy (start, in_stream + in_pos, n);
  in_pos += n;
  return n;
}

static size_t discard_writer (const void *start, size_t len, void *aux_data) {
  (void) start;
  (void) aux_data;
  return len;
}

/* Mirror of the encoder's _reduce_uint_write so _reduce_uint_read decodes it. */
static uint8_t *emit_uint (uint8_t *p, uint32_t u) {
  int n, i;

  for (n = 1; n <= 4 && u >= (1u << 7 * n); n++);
  *p++ = (1 << (8 - n)) | ((u >> (n - 1) * 8) & 0xff);
  for (i = 2; i <= n; i++) *p++ = (u >> (n - i) * 8) & 0xff;
  return p;
}

/* A symbol element carrying len bytes (the data need not be meaningful). */
static uint8_t *emit_sym (uint8_t *p, uint32_t len) {
  if (len < _REDUCE_SYMB_TAG_LONG)
    *p++ = (len << _REDUCE_REF_TAG_LEN);
  else {
    *p++ = (_REDUCE_SYMB_TAG_LONG << _REDUCE_REF_TAG_LEN);
    p = emit_uint (p, len);
  }
  memset (p, 'a', len);
  return p + len;
}

/* Reference element: final reference length R(R >= _REDUCE_START_LEN) and symbol offset ref_ind. */
static uint8_t *emit_ref (uint8_t *p, uint32_t R, uint32_t ref_ind) {
  uint32_t field = R - (_REDUCE_START_LEN - 1);

  if (field < _REDUCE_REF_TAG_LONG)
    *p++ = field; /* sym_len = 0, ref field */
  else {
    *p++ = _REDUCE_REF_TAG_LONG;
    p = emit_uint (p, field);
  }
  return emit_uint (p, ref_ind);
}

static void expect_rejected (const char *what, const uint8_t *stream, size_t len) {
  in_stream = stream;
  in_pos = 0;
  in_len = len;
  if (reduce_decode (&default_alloc, stream_reader, discard_writer, NULL)) {
    printf ("FAIL: %s: the decoder accepted a malformed stream\n", what);
    failures++;
  }
}

/* A reference with ref_ind == 0 as the first element reads the uninitialized ind2pos[0]. */
static void test_ref_ind_zero (void) {
  uint8_t buf[3 + 16];
  uint8_t *p = buf;

  *p++ = 'M';
  *p++ = 'I';
  *p++ = 'R';
  p = emit_ref (p, 5, 0);
  expect_rejected ("ref_ind == 0", buf, (size_t) (p - buf));
}

/* Fill the decode buffer with symbols up to BUFLEN - 4 bytes, then a reference of length 10 whose
   destination would write 6 bytes past the end of buf while its source (ind2pos[0]) is in bounds.
 */
static void test_dest_overflow (void) {
  uint32_t fill = BUFLEN - 4, full = _REDUCE_MAX_SYMB_LEN;
  uint32_t nfull = fill / full, rem = fill % full, i;
  size_t cap = 3 + nfull * (1 + 4 + full) + (1 + 4 + rem) + 16;
  uint8_t *buf = (uint8_t *) malloc (cap), *p;

  if (buf == NULL) {
    printf ("FAIL: destination overflow: out of memory\n");
    failures++;
    return;
  }
  p = buf;
  *p++ = 'M';
  *p++ = 'I';
  *p++ = 'R';
  for (i = 0; i < nfull; i++) p = emit_sym (p, full);
  if (rem) p = emit_sym (p, rem);
  /* curr_ind == fill now; a reference of length 10 with ref_ind == fill resolves to sym_pos ==
     ind2pos[0] (in bounds) but writes to buf[fill .. fill + 9], past the end of buf. */
  p = emit_ref (p, 10, fill);
  expect_rejected ("destination overflow", buf, (size_t) (p - buf));
  free (buf);
}

/* A valid stream produced by reduce_encode must decode back to the original bytes. */
static const uint8_t *enc_src;
static size_t enc_pos, enc_len;

static size_t src_reader (void *start, size_t len, void *aux_data) {
  size_t n;

  (void) aux_data;
  n = enc_len - enc_pos;
  if (n > len) n = len;
  if (n) memcpy (start, enc_src + enc_pos, n);
  enc_pos += n;
  return n;
}

static VARR (uint8_t) * comp_buf;

static size_t comp_writer (const void *start, size_t len, void *aux_data) {
  (void) aux_data;
  VARR_PUSH_ARR (uint8_t, comp_buf, (const uint8_t *) start, len);
  return len;
}

static VARR (uint8_t) * out_buf;

static size_t collect_writer (const void *start, size_t len, void *aux_data) {
  (void) aux_data;
  VARR_PUSH_ARR (uint8_t, out_buf, (const uint8_t *) start, len);
  return len;
}

static void test_valid_roundtrip (void) {
  uint32_t i, n = 4096;
  uint8_t *src;
  int ok;

  src = (uint8_t *) malloc (n);
  if (src == NULL) {
    printf ("FAIL: roundtrip: out of memory\n");
    failures++;
    return;
  }
  /* A pattern with enough repetition for the encoder to emit references. */
  for (i = 0; i < n; i++) src[i] = (uint8_t) ((i / 16) * 7 + (i % 16));
  enc_src = src;
  enc_pos = 0;
  enc_len = n;
  VARR_CREATE (uint8_t, comp_buf, &default_alloc, 0);
  if (!reduce_encode (&default_alloc, src_reader, comp_writer, NULL)) {
    printf ("FAIL: roundtrip: encoding failed\n");
    failures++;
    free (src);
    return;
  }
  in_stream = VARR_ADDR (uint8_t, comp_buf);
  in_pos = 0;
  in_len = VARR_LENGTH (uint8_t, comp_buf);
  VARR_CREATE (uint8_t, out_buf, &default_alloc, 0);
  ok = reduce_decode (&default_alloc, stream_reader, collect_writer, NULL);
  if (!ok || VARR_LENGTH (uint8_t, out_buf) != n
      || memcmp (VARR_ADDR (uint8_t, out_buf), src, n) != 0) {
    printf ("FAIL: roundtrip: decode returned %d, output matches: %d\n", ok,
            VARR_LENGTH (uint8_t, out_buf) == n
              && memcmp (VARR_ADDR (uint8_t, out_buf), src, n) == 0);
    failures++;
  }
  VARR_DESTROY (uint8_t, out_buf);
  VARR_DESTROY (uint8_t, comp_buf);
  free (src);
}

int main (void) {
  test_ref_ind_zero ();
  test_dest_overflow ();
  test_valid_roundtrip ();
  if (failures == 0) {
    printf ("reduce-malformed-test: OK\n");
    return 0;
  }
  printf ("reduce-malformed-test: %d failure(s)\n", failures);
  return 1;
}
