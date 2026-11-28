#!/bin/sh
# Builds the test harness of code/fips203_vectors.py against the reference implementation of ML-KEM
# (https://github.com/pq-crystals/kyber, directory ref/), at a fixed commit.
# Needs git and a C compiler. Output: code/ref_c/build/harness2, harness3, harness4 (one per k).
set -e
cd "$(dirname "$0")"
COMMIT=3edd5af5991927164edd4aacebfcbee00b8064e7
[ -d kyber ] || git clone -q https://github.com/pq-crystals/kyber kyber
git -C kyber checkout -q "$COMMIT"
mkdir -p build
for k in 2 3 4; do
  ${CC:-cc} -O2 -Wall -Wextra -DKYBER_K=$k -Ikyber/ref -o build/harness$k harness.c \
    kyber/ref/indcpa.c kyber/ref/poly.c kyber/ref/polyvec.c kyber/ref/ntt.c kyber/ref/cbd.c \
    kyber/ref/reduce.c kyber/ref/fips202.c kyber/ref/symmetric-shake.c kyber/ref/verify.c
done
echo "built code/ref_c/build/harness{2,3,4} from pq-crystals/kyber at $COMMIT"
