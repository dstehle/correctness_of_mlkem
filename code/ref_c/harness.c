/*
  Test harness around the reference implementation of ML-KEM (pq-crystals/kyber, ref/).
  Reads from stdin, in hexadecimal: d, r, m (32 bytes each) and a ciphertext rc; then 2 x 256 integers
  a, b in [0, q). Writes, one per line, "name: v_0 v_1 ...", the values that code/fips203_vectors.py
  takes from kyber-py, all in the standard (non-NTT) domain and in [0, q) unless stated otherwise.
*/
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include "params.h"
#include "indcpa.h"
#include "poly.h"
#include "polyvec.h"
#include "symmetric.h"
#include "ntt.h"

#define Q KYBER_Q
static const int32_t RINV = 169;   /* 2^-16 mod q: poly_invntt_tomont multiplies by 2^16 */

static void readhex(uint8_t *out, size_t len) {
  for (size_t i = 0; i < len; i++) { unsigned v; if (scanf("%2x", &v) != 1) { fprintf(stderr, "bad input\n"); exit(1); } out[i] = (uint8_t)v; }
}
static int readint(void) {
  int v; if (scanf("%d", &v) != 1) { fprintf(stderr, "bad input\n"); exit(1); } return v;
}
static int32_t nrm(int32_t x) { x %= Q; return x < 0 ? x + Q : x; }
static void pr_poly(const char *name, const poly *p, int unmont) {
  printf("%s:", name);
  for (int i = 0; i < KYBER_N; i++) printf(" %d", unmont ? nrm(nrm(p->coeffs[i]) * RINV) : nrm(p->coeffs[i]));
  printf("\n");
}
static void pr_bytes(const char *name, const uint8_t *b, size_t len) {
  printf("%s:", name); for (size_t i = 0; i < len; i++) printf(" %d", b[i]); printf("\n");
}
/* FIPS 203 ByteDecode_d (Algorithm 6), for d < 12: little-endian bit order */
static void pr_decode(const char *name, const uint8_t *b, int d) {
  printf("%s:", name);
  for (int i = 0; i < KYBER_N; i++) {
    unsigned v = 0;
    for (int j = 0; j < d; j++) { int bit = i * d + j; v |= (unsigned)((b[bit / 8] >> (bit % 8)) & 1) << j; }
    printf(" %u", v);
  }
  printf("\n");
}

int main(void) {
  uint8_t d[32], r[32], m[32], rc[KYBER_INDCPA_BYTES], buf[33], g[64];
  uint8_t pk[KYBER_INDCPA_PUBLICKEYBYTES], sk[KYBER_INDCPA_SECRETKEYBYTES], c[KYBER_INDCPA_BYTES], mm[32];
  uint8_t prf[64 * 3];
  char name[32];
  polyvec A[KYBER_K], t;
  poly p, a, b;
  readhex(d, 32); readhex(r, 32); readhex(m, 32); readhex(rc, KYBER_INDCPA_BYTES);
  for (int i = 0; i < KYBER_N; i++) a.coeffs[i] = (int16_t)readint();
  for (int i = 0; i < KYBER_N; i++) b.coeffs[i] = (int16_t)readint();

  /* (rho, sigma) = G(d || k), as in indcpa_keypair_derand */
  memcpy(buf, d, 32); buf[32] = KYBER_K; hash_g(g, buf, 33);
  /* A, from its NTT representation A^ = gen_matrix(rho) */
  gen_matrix(A, g, 0);
  for (int i = 0; i < KYBER_K; i++) for (int j = 0; j < KYBER_K; j++) {
    p = A[i].vec[j]; poly_invntt_tomont(&p); sprintf(name, "A%d%d", i, j); pr_poly(name, &p, 1);
  }
  /* the PRF outputs used as coins */
  for (int N = 0; N < 2 * KYBER_K; N++) {
    kyber_shake256_prf(prf, 64 * KYBER_ETA1, g + 32, (uint8_t)N); sprintf(name, "keyprf%d", N); pr_bytes(name, prf, 64 * KYBER_ETA1);
  }
  for (int N = 0; N < KYBER_K; N++) {
    kyber_shake256_prf(prf, 64 * KYBER_ETA1, r, (uint8_t)N); sprintf(name, "yprf%d", N); pr_bytes(name, prf, 64 * KYBER_ETA1);
  }
  for (int N = KYBER_K; N <= 2 * KYBER_K; N++) {
    kyber_shake256_prf(prf, 64 * KYBER_ETA2, r, (uint8_t)N); sprintf(name, "eprf%d", N); pr_bytes(name, prf, 64 * KYBER_ETA2);
  }
  /* SamplePolyCBD on the first PRF output */
  poly_getnoise_eta1(&p, g + 32, 0); pr_poly("cbd", &p, 0);
  /* K-PKE.KeyGen: t, from the public key */
  indcpa_keypair_derand(pk, sk, d);
  polyvec_frombytes(&t, pk);
  for (int i = 0; i < KYBER_K; i++) { p = t.vec[i]; poly_invntt_tomont(&p); sprintf(name, "t%d", i); pr_poly(name, &p, 1); }
  /* K-PKE.Encrypt: the compressed integers of c_1 and c_2 */
  indcpa_enc(c, m, pk, r);
  for (int i = 0; i < KYBER_K; i++) { sprintf(name, "u%d", i); pr_decode(name, c + i * KYBER_POLYVECCOMPRESSEDBYTES / KYBER_K, KYBER_POLYVECCOMPRESSEDBYTES / KYBER_K * 8 / KYBER_N); }
  pr_decode("v", c + KYBER_POLYVECCOMPRESSEDBYTES, KYBER_POLYCOMPRESSEDBYTES * 8 / KYBER_N);
  /* K-PKE.Decrypt, of c and of rc */
  indcpa_dec(mm, c, sk); pr_bytes("dec", mm, 32);
  indcpa_dec(mm, rc, sk); pr_bytes("decr", mm, 32);
  /* the product a b in R_q, through the NTT */
  poly_ntt(&a); poly_ntt(&b); poly_basemul_montgomery(&p, &a, &b); poly_invntt_tomont(&p); poly_reduce(&p);
  pr_poly("ab", &p, 0);
  return 0;
}
