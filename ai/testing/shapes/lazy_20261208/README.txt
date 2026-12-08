Results of the lazy (trace-guided) search, 2026-12-08, produced by ai/testing/bruteforce/lazyrun.py + lazyreport.py (umcube_lazy). Now ALSO in the sqlite db ai/testing/shapes/cubic_force_lazy.sqlite3 (problem cubic_force_lazy runs 5, 6; lazyimport.py); run 7 (observer-fire roots) is stored there only.
N5/ : flying.txt (12 orbits = exactly the 12 of the index search), stats.json
N6/ : full run: 2.093e9 engine runs, 1.423e9 full states, 1.183e9 pass the prunes, wall 837 s, CPU 9693 s (11.58 of 12 hardware threads busy, nice 5).
      flying.txt = one line per mirror orbit "period<TAB>structure id" (1467 orbits: 1452 of period 10, 15 of period 17); states_250_period.txt = states_250 + period column; states_250.txt / states_249_left_world_box.txt / states_all.txt.gz
      = recorded states "c_0..c_5 d_0..d_5 t outcome gt" (gt = detection time, NOT the period) (cell index in the 4x4x4 box, alphabet index, updated piston, outcome byte, gt).
      outcome 249 = left the 16^3 world box before a repeat (7,244 states, gt 50-90): not counted as flying, worth re-simulating in a larger box.
