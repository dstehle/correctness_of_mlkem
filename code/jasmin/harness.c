/*
  Test harness around the Jasmin implementation of ML-KEM (formosa-crypto/formosa-libjade, AVX2,
  assembly in asm/mlkem/avx2/), which is proved functionally correct against the EasyCrypt
  specification of ML-KEM. Compile with -DK=2, 3 or 4.
  Reads from stdin, in hexadecimal: d, z, m (32 bytes each). Runs ML-KEM.KeyGen_internal(d, z),
  ML-KEM.Encaps_internal(ek, m) and ML-KEM.Decaps_internal(dk, c), and writes, one per line,
  "name: b_0 b_1 ...": the encapsulation key ek, the ciphertext c, and the two shared secrets.
*/
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#if K == 2
#include "mlkem512.h"
#define PK MLKEM512_PUBLICKEYBYTES
#define SK MLKEM512_SECRETKEYBYTES
#define CT MLKEM512_CIPHERTEXTBYTES
#define KEYPAIR jade_kem_mlkem_mlkem512_amd64_avx2_keypair_derand
#define ENC jade_kem_mlkem_mlkem512_amd64_avx2_enc_derand
#define DEC jade_kem_mlkem_mlkem512_amd64_avx2_dec
#elif K == 3
#include "mlkem768.h"
#define PK MLKEM768_PUBLICKEYBYTES
#define SK MLKEM768_SECRETKEYBYTES
#define CT MLKEM768_CIPHERTEXTBYTES
#define KEYPAIR jade_kem_mlkem_mlkem768_amd64_avx2_keypair_derand
#define ENC jade_kem_mlkem_mlkem768_amd64_avx2_enc_derand
#define DEC jade_kem_mlkem_mlkem768_amd64_avx2_dec
#else
#include "mlkem1024.h"
#define PK MLKEM1024_PUBLICKEYBYTES
#define SK MLKEM1024_SECRETKEYBYTES
#define CT MLKEM1024_CIPHERTEXTBYTES
#define KEYPAIR jade_kem_mlkem_mlkem1024_amd64_avx2_keypair_derand
#define ENC jade_kem_mlkem_mlkem1024_amd64_avx2_enc_derand
#define DEC jade_kem_mlkem_mlkem1024_amd64_avx2_dec
#endif

static void readhex(uint8_t *out, size_t len) {
  for (size_t i = 0; i < len; i++) {
    unsigned v;
    if (scanf("%2x", &v) != 1) { fprintf(stderr, "bad input\n"); exit(1); }
    out[i] = (uint8_t)v;
  }
}
static void pr(const char *name, const uint8_t *b, size_t len) {
  printf("%s:", name); for (size_t i = 0; i < len; i++) printf(" %d", b[i]); printf("\n");
}

int main(void) {
  static uint8_t coins[64], m[32], pk[PK], sk[SK], ct[CT], ss1[32], ss2[32];
  readhex(coins, 32); readhex(coins + 32, 32); readhex(m, 32);
  if (KEYPAIR(pk, sk, coins) != 0) { fprintf(stderr, "keypair failed\n"); return 1; }
  if (ENC(ct, ss1, pk, m) != 0) { fprintf(stderr, "enc failed\n"); return 1; }
  if (DEC(ss2, ct, sk) != 0) { fprintf(stderr, "dec failed\n"); return 1; }
  pr("ek", pk, PK); pr("c", ct, CT); pr("K_enc", ss1, 32); pr("K_dec", ss2, 32);
  return 0;
}
