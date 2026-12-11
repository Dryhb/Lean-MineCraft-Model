# Re-run single ENTS scenarios: KEEP=1 nice -n 19 python3 -I tests/one_ents.py $PWD/tests SEED:IDX [SEED:IDX ...] (from the model folder)
import sys, random, os
sys.path.insert(0, sys.argv[1]); import wsim_check as w
picks = [(int(a.split(':')[0]), int(a.split(':')[1])) for a in sys.argv[2:]]
scen = []
for seed, idx in picks:
    rng = random.Random(seed); s = [w.ent_scenario(rng) + ('seed %d random %d' % (seed, i),) for i in range(idx + 1)]
    scen.append(s[idx])
w.run_all(scen, 60)
