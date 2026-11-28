#!/bin/sh
# Builds the second test harness of code/fips203_vectors.py: harness.c linked with the Jasmin
# implementation of ML-KEM of formosa-libjade (https://github.com/formosa-crypto/formosa-libjade), at a
# fixed commit. This implementation is proved functionally correct against the EasyCrypt specification
# of ML-KEM. We link the assembly that the repository ships (asm/mlkem/avx2/), produced by the Jasmin
# compiler from src/mlkem/avx2/; it needs an x86-64 processor with AVX2, and Linux or macOS (on Windows:
# WSL). Needs git and a C compiler. Output: code/jasmin/build/jharness2, jharness3, jharness4.
set -e
cd "$(dirname "$0")"
COMMIT=983293c9206a2f4dcdbcd5fb43056179b579bab0
[ -d formosa-libjade ] || git clone -q https://github.com/formosa-crypto/formosa-libjade formosa-libjade
git -C formosa-libjade checkout -q "$COMMIT"
mkdir -p build
for k in 2 3 4; do
  case $k in 2) n=512;; 3) n=768;; 4) n=1024;; esac
  ${CC:-cc} -O2 -Wall -Wextra -DK=$k -Iformosa-libjade/src/include -o build/jharness$k harness.c \
    formosa-libjade/asm/mlkem/avx2/mlkem${n}_avx2_sct.s
done
echo "built code/jasmin/build/jharness{2,3,4} from formosa-libjade at $COMMIT"
