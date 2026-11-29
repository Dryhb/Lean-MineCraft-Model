# Ultimate_Model — Lean agent notes

## Layout (2026-11-29)
- `ai/`: everything for AI work: `ai/lean` (Lean project), `ai/testing` (test bench GUI, review deck), `ai/src` (MC
  source), `ai/research` (searches, scratch results), `ai/notes` (plans, handoffs, ideas, NEXT_PROOFS.md),
  `ai/latex` (LaTeX sources of the PDFs).
- `docs/`: human-readable output only: PDFs, docs/BEST_BOUNDS.md, docs/MODEL_FACTS*.md. New reports/PDFs go here.
- Proof agents: read `ai/lean/CLAUDE.md` (results map, working templates, gotchas, open problems) before starting.
- Repo is meant for GitHub: never add `ai/src/` (decompiled MC source) or other Mojang material; see `.gitignore`.

## Build
- Lean v4.36.0, NO Mathlib (core only: List.Perm, omega, simp, decide). Don't search for Mathlib lemmas.
- ALWAYS run Lean under a memory cap (the user's PC freezes otherwise):
  `systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 timeout 900 lake env lean UM/Speed/X.lean`
  (same prefix for `lake build UM.Speed.X`). One Lean process at a time per agent. Never pkill.
- Avoid generic `repeat' first | exact ...` searches over many alternatives on engine bodies: they blew memory;
  write explicit `pres_bind`/`pres_ite` chains (`show` to beta-reduce do-join-points), see InvMove.lean (InvPresMv2D4a/b section).
- Check your own file: `cd ai/lean && lake env lean UM/Speed/X.lean`. Only `lake build UM.Speed.X`
  for modules others import. Never `lake build` the whole project (slow, races with parallel agents).
- Model files (Basic/Block/State/Resolver/HashOrder/Engine/Tick/Flying) are already built and must
  never be edited (doing so invalidates every proof and forces a full rebuild).

## Rules
- No `sorry`, no new axioms: end files with `#print axioms <thm>` (allowed: propext, Classical.choice, Quot.sound).
- Interfaces are `def X : Prop` in Defs/Spec/P2Split. Don't edit them; prove `theorem x : X`.
  If X is false: report a concrete counterexample (cells, BEs, code path) and prove a named variant X'.
- The current attempt lives in UM/Speed/ (see UM/Speed/README_SPEED.md). Old files (Myren*, Bridge/,
  PassBound*, Row*, Geom*) are not the plan.
- Don't spawn agents. Report ≤ 200 words.
- ARGUMENT TAGS (mandatory in every report/argument to the user): mark each claim [P] = proved in Lean (simpler
  English rewording allowed, idea must match the theorem), [P'] = proved but the English is a far rewording / needs
  a step to see, [H] = not proved (hypothesis, heuristic or plan). The game is subtle: never present [H] as fact.
- The user REVIEWS ALL OUTPUT (proofs, reports, docs; Lean theorems through the ai/testing/review deck): keep claims
  exact, tagged and traceable to Lean names; no overstated results.
- Website (GitHub Pages from docs/): after changing a best bound, edit the HOME table at the end of
  docs/BEST_BOUNDS.md (best bound per category; first row = highlighted slime bound, last row = Myren) and run
  `python3 ai/tools/make_home.py` (regenerates docs/index.html). Add new results to the node list of
  docs/blueprint.html (status P/H/C, file, dependencies).
- Keep docs/BEST_BOUNDS.md (best speed bounds, slime and slime-free, with tags and Lean names) up to date.

## Reuse before writing (API map)
- Frame.lean: `Pres R m`, `EngP R n`, `engP` = one induction over the whole engine for any
  reflexive-transitive R preserved by primitives; `pres_forIn_list` etc. for `for` loops.
- Quiet.lean: `Qs`, `CR`, `Sq`, `SQ.all` (cascades are quiet), `Qs.acct`, `Qs.real`, `Qs.w`.
- P2Acq / P2Core: `Acq`, `Acq.comp`, `Acq_iff`, `AV`, `Acq_of_AV`, `acq_move`, `AV_edit`, `AV_loss`, `sumL_*`.
- P2Op: `wr`, `setBlock_spec`, `chunkSet_spec`, `pistonEv` (= piston branch, rfl).
- P2Split: `mbCore` (cascade-free shadow of moveBlocks) and the piece Props. P2ExtAsm: `extFrom`, `AV_of_Qs`.
- Resolve: `resolve_facts`. InvPres: Inv/J preservation. Reduce: `reduce` / `reduceI` (top-level glue).
- File map (UM/Speed, 30 files, after the 2026-11 compaction; old per-round files in ai/lean/archive/speed_superseded/):
  Defs, Spec, Frame, Quiet (+QuietX), Reduce (+ReduceI), P1, P3 (all P3*), Resolve;
  P2Acq (P2Acq/Core/RetAV), P2Ev (Loop/Op/Ev), P2Split, P2Shadow, P2Erase (A..H), P2ExtAsm, P2Ret (Pre..Final), P2Final;
  slime-free: SlimeFreeFinal `slimeFreeBound`, SlimeFreeDens `slimeFreeDensBound` (+ `_m`, `front_push_nonpiston`, slime: `densityBound_m`);
  OneP: `onePiston_static` (fm needs ≥ 2 pistons; InvOneP `ph2_op`); Lift2*: `pistonFreeRow_final`, `frozenPh2`; Combine: `pistonFreeRows_combined`; Facing: `ext_facing_pm`, `pull_facing`; InvSticky: `rsk_phase2`; ModelFacts8: `f_qc_self_push`; OneSourceFM: `f_one_rs_fm`;
  NoPiston: `noPiston_static`; SideRows: `pistonFreeRow_two`, `twoNonPiston_bound`, `counts_const`, `two_lift`, `many_lift`, `pistonFreeRow_bound`, `frontRow_bound`; Entry: `entry_resolve`, `entry_row`; OneRowRay: `oneRow_ray`; OneRow: `oneRow_core`, `oneRow_power`, `oneRow_static` (TRACKED OneRowBridge); RowCases: `front_cases`, `cargo_gain` (needs CargoSwap); NonPiston: `nonPistonK3'_of`, `strictBound3'_tracked`, `slimeFreeDens_tracked` (TRACKED hyps PistonOnlyStep, UnpoweredStep);
  invariants InvPres, InvMove (Inv'' / movedOK, InvPresMv*), DefsK, InvLow (+InvLowEng), InvHasEng;
  class accounting P2KBase, P2KRet (RetA..D, P2KFinal); end files Final, DensK3J, Strict3J, Power; Check (exe).
- Per-phase BE invariants (2026-11, template InvSlimeB, one `engX` induction each):
  InvProg `RP` (progress frozen in phases 1-2, new BEs (0,0)/(2,2)): `rp_ph1`, `rp_phase2`, `rpx_trans/same`;
  InvEmit `RE`/`emitB` (no new emitter in phase 2 without a 0-tick): `re_phase2`, `zt_ext`;
  InvRet `RR`/`retB` (same for retracted pistons): `rr_phase2`;
  InvLive `RLv` (removed BEs stay removed, `hasLevel` fixed): `rlv_ph1'`, `rlv_phase2'`, `rlv_ph3'`, `rlv_trans/same`.
- Model facts (ai/lean/UM/ModelFacts*.lean, namespaces UM.Facts, UM.Facts2..7; status in docs/MODEL_FACTS*.md), reusable:
  ModelFacts: `runW`, `rb`, `air`, `at'`, `ok`, `boxShift` (concrete worlds + `decide +kernel`);
  4: `wfi_reach`, `reach_split`, `c42_no_dup`, `c42_machine_const`; 5: `ph3_Ph`, `c28_tick_law`, `wfi_tick`;
  6: `b1_pot_le`, `b2_transient`, `b5_cone`, `b6_count`, `b7`..`b10` (phase facts); 7: `c26_busy_cell`, `cr_ret`.
- Before writing a helper: `grep -rn "theorem .*<keyword>" ai/lean/UM/Speed/`.

## Proof tactics that worked here
- Engine functions are fuelled `mutual` defs: unfold with `rw [f.eq_2]` (n+1 case), never `unfold` on
  the whole mutual block. Case n = 0 is always `outOfFuel` ⇒ oos (lemma `outOfFuel_oos`).
- `do` blocks: `getS`/`get` binds reduce with `show` + `rfl`; `for` = `forIn` over List (use the Frame loop lemmas).
- Prefer pointwise statements (∀ p, ...) and convert to cnt/phi/pot sums once, via `acct_of_pw` / `AV_pt`.
- Compare to IDEAL states (pure shadow programs + `Qs`), never to intermediate real states
  (a push briefly duplicates blocks).
- `cases st <;> simp_all [BS.btype, ...]` closes most block-state case splits; keep simp sets explicit.
- Write a ~20-line skeleton with `sorry`, compile, then fill one goal at a time (cheap feedback, small diffs).

## Sanity checks
- Numeric falsification before long proofs:
  `cd ai/lean && lake build umcheck && .lake/build/bin/umcheck <case>/start.txt <case>/trigger.txt 150`
  (cases in ai/testing/cases). Ticks with a 0-tick are out of scope.

## Proof review deck (ai/testing/review, user tool)
- Every theorem of ai/lean/UM/ModelFacts*.lean is a review card (id = full Lean name). After adding or changing
  theorems there (or a new ModelFactsN.lean, picked up automatically), refresh: `python3 ai/testing/review/extract.py --sim`
  (or the user runs `ai/review_proofs` or double-clicks `ai/testing/start_review.sh`, which refreshes when Lean files changed). New theorems appear unreviewed;
  a changed theorem (text hash) goes back into the deck; answers of unchanged ones are kept.
- Never edit ai/testing/review/progress/*.json (the user's answers). Give new definitions a plain-English entry in
  ai/testing/review/english.json (extract prints how many lack one); for a general (∀) theorem with no world, add an
  illustration to ai/testing/review/demos.json (a small world, or `"use"` an existing simulation).
