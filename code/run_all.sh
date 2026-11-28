#!/bin/sh
# Same as run_all.py, without the comparison with the previous logs.
set -e
cd "$(dirname "$0")"
python3 cert_tails.py | tee tails.log
python3 cert_fourier.py | tee fourier.log
python3 cert_assemble.py | tee assemble.log
python3 claims.py | tee claims.log
