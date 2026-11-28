#!/usr/bin/env python3
"""Recompute every number of the paper: runs the four scripts below in order, in the folder of this file, and writes
their outputs to the corresponding .log files. Each new log is compared with the previous one, if any, before it is
overwritten: for the reference logs of this repository, they must be identical. Usage: python3 run_all.py"""
import importlib.util, os, subprocess, sys, time

if sys.version_info < (3, 11):
    sys.exit("Python 3.11 or later is required (cert_assemble.py uses sys.set_int_max_str_digits).")
os.chdir(os.path.dirname(os.path.abspath(__file__)))
missing = [m for m in ("numpy", "gmpy2") if importlib.util.find_spec(m) is None]
if missing:
    sys.exit(f"Missing Python packages: {', '.join(missing)}. Install them for this Python interpreter with\n"
             f'    "{sys.executable}" -m pip install -r requirements.txt')
STEPS = [("cert_tails.py", "tails.log"), ("cert_fourier.py", "fourier.log"),
         ("cert_assemble.py", "assemble.log"), ("claims.py", "claims.log")]
same = True
for script, logfile in STEPS:
    start = time.time()
    run = subprocess.run([sys.executable, script], capture_output=True, text=True)
    sys.stdout.write(run.stdout)
    if run.returncode != 0:
        sys.exit(f"{script} failed:\n{run.stderr}")
    old = open(logfile).read() if os.path.exists(logfile) else None
    with open(logfile, "w", newline="\n") as out:      # the same line endings on every system
        out.write(run.stdout)
    status = "new log" if old is None else "identical to the previous log" if old == run.stdout else "DIFFERS from the previous log"
    same &= old is None or old == run.stdout
    print(f"[{script}: {time.time() - start:.0f}s, {status}]\n", flush=True)
print("All logs are identical to the previous ones." if same else "Some logs differ from the previous ones.")
