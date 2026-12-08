Archive made 2026-12-08 before the lazy-search work on the enumerator (nothing here is used by the build).
  drv_cube_memo.c, umcube_memo, umcube_lazy, engine_memo.tgz : driver / engine copy / binaries at the start of the lazy work
      (index search + exact access memo + first lazy prototype, validated N=3,4)
  drv_cube_memo_before_sig.c : lazy driver after the early cuts, before the signature cache / replay skip
  runner/ : the index-search runner of that day (bfdriver.py, bfworker_cube.py, problems.py, prunes.py, chunkz.py, resultstab.py)
The locked ai/flat/c/engine/ was never touched; engine_memo/ is unchanged by the lazy work (only drv_cube_memo.c changed).
New runner: ai/testing/bruteforce/lazyrun.py (+ umcube_lazy mode Y).
