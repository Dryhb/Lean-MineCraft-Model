#!/usr/bin/env python3
"""lazycheck.py: self-test of umcube_lazy / lazyrun.py (about 20 s).

 1. N=4 must give exactly 52,660 engine runs, 14,796 full states and 14,012 passing states, whatever the work-splitting budget
    (1e6, 3000, 200 runs per task): the splitting loses and duplicates nothing.
 2. N=5 must find exactly the flying orbits the index search stored in cubic_force.sqlite3 (run 5: 12 orbits).
Prints OK / MISMATCH per check; exit code 1 on a mismatch.  Scratch output goes to a temporary directory.
"""
import json, os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
DB = os.path.join(HERE, "..", "shapes", "cubic_force.sqlite3")


def run(n, *extra):
    d = tempfile.mkdtemp(prefix="lazycheck_")
    subprocess.run([sys.executable, os.path.join(HERE, "lazyrun.py"), str(n), "--out", d, *extra], check=True, capture_output=True)
    return d, json.load(open(os.path.join(d, "stats.json")))


def main():
    bad = 0
    for b in (1_000_000, 3000, 200):
        _, st = run(4, "--budget", str(b))
        ok = (st["runs"], st["full"], st["pass"]) == (52660, 14796, 14012)
        bad += not ok; print(f"N=4 budget {b:>7}: runs {st['runs']} full {st['full']} pass {st['pass']} ({st['tasks']} tasks) {'OK' if ok else 'MISMATCH'}")
    d, st = run(5, "--budget", "300000")
    out = subprocess.run([sys.executable, os.path.join(HERE, "lazyreport.py"), "5", d, "--db", DB, "--run", "5"], capture_output=True, text=True, check=True).stdout
    print(out.strip())
    ok = "all found by the lazy search: True, lazy-only: 0" in out and "flying orbits: 12;" in out
    bad += not ok; print("N=5 flying set equals the index search:", "OK" if ok else "MISMATCH")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
