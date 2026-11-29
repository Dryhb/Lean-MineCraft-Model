# ai/lean — fast start for proof agents (state 2026-11-29)

Read the root ../../CLAUDE.md first (build rules, memory cap, tags [P]/[P']/[H], no sorry). This file = where things
are and what works, so you can skip straight to the open problems.

## Model (never edit)
`UM/{Basic,Block,State,Resolver,HashOrder,Engine,Tick,Flying}.lean`: Lean model of the MC 26.3 piston/redstone engine
(fuelled mutual defs). A tick = `serverTick n` = ph1 (scheduled ticks) → ph2 (`runBlockEvents`, pistons act) → ph3
(`tickBlockEntities`, moving blocks advance/land); `Speed.pre`/`mid` set handling/gameTime (`serverTick_split`, rfl).

## Results map (all in UM/Speed unless noted; tags as in docs/BEST_BOUNDS.md)
- Myren: `speed_bound` (Final). Density: `densityBound3'` (DensK3J), `densityBound_m` (SlimeFreeDens).
- Slime-free axis: `slimeFreeBound` (SlimeFreeFinal), `slimeFreeDensBound(_m)` (SlimeFreeDens), `front_cases` (RowCases).
- Static machines: `noPiston_static` (NoPiston), `onePiston_static` (OneP, invariant InvOneP `ph1_op/ph2_op/ph3_op`).
- Facing: `ext_facing_pm`, `pull_facing` (Facing). Entry rule: `entry_resolve`, `entry_row` (Entry).
- Piston-free rows: `pistonFreeRow_final` (Lift2Ph2: `frozenPh2`, `frozenTick`; Lift2Ext, Lift2Ret, Lift2),
  `pistonFreeRows_combined` (Combine), counting `counts_const`, `two_lift`, `many_lift` (SideRows).
- Tracked [H]: NonPiston (`PistonOnlyStep`, `UnpoweredStep`), OneRow (`OneRowBridge`), RowCases (`CargoSwap`).
- Concrete facts: UM/ModelFacts*.lean (`decide +kernel` on `runW` worlds), ModelFacts8 `f_qc_self_push`,
  UM/OneSourceFM.lean `f_one_rs_fm` (vertical 1-redstone-block fm, box check only).
- Search exes: UM/SearchMain.lean (`umsearch`: 2 pistons + 1 source + slime), UM/SearchRS3.lean (`umsearch3`).

## Templates that work
- Engine-wide invariant = copy a template and change the predicate:
  world-cell relation "P(b p) → P(a p) ∨ 0-tick": InvEmit / InvRet / InvSticky (≈ 1 min to adapt with sed);
  state predicate on world + all block entities: InvSlimeA; position-dependent version with restricted
  `triggerEvent`/`moveBlocks` slots: InvOneP. Each = `EngX n` (20 slots) proved by induction on fuel, `repeat' step`.
- Values read inside the monad: use a generic `op_bindV`/`pres_bindV` (V explicit), never `fun s hq => hf ...` with
  bind unfolding (whnf timeouts).
- Side conditions on literal block states inside `with_reducible exact h0 _ _ _ _ _ (by tac)`: the tactic needs
  `with_unfolding_all exact Or.inl rfl` / `Or.inr rfl` (plain `rfl` fails under reducible transparency). Do NOT drop
  `with_reducible` from the slot alternatives: plain `exact` over 30 alternatives times out (chunkSet case).
- Monadic run lemmas: `rw [f.eq_2]; simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
  StateT.get, pure]` then `show` / `rfl` (see NoPiston `np_rbe_cons`, `getBE_run`).
- Period arguments: `fin_shift` (a finite set shifted into itself by v ≠ 0 is empty), `shv_of_obs`, `real_shiftV`,
  `blk_shiftV`, `shift_statsK`; ticks: `UM.Facts5.wfi_tick`, `wfi_reach3`, `reach_split` (ModelFacts4).
- Before naming: `grep -rn "def NAME\|theorem NAME" UM` (clashes found: RP, GP, rbe_cons, real_shift, unshift_shift).

## Website
- Website (GitHub Pages from docs/): after changing a best bound, edit the HOME table at the end of
  docs/BEST_BOUNDS.md (best bound per category; first row = highlighted slime bound, last row = Myren) and run
  `python3 ai/tools/make_home.py` (regenerates docs/index.html). Add new results to the node list of
  docs/blueprint.html (status P/H/C, file, dependencies).

## Open problems (details: ../notes/NEXT_PROOFS.md, ../notes/TRACKING_IDEAS.md, ../research/ITEM3_ONE_SOURCE.md)
- discharge `PistonOnlyStep` / `UnpoweredStep` (InvSlimeA-style for "pistons only", InvEmit-style for "no new extended
  piston without power");
- discharge `OneRowBridge` (order invariant, off-row invariant, pull-chain stickiness);
- lift the front block of the frontmost pusher to the start state (+1 to m in `pistonFreeRows_combined`);
- rear-row term with slime (count slime needed to attach rear blocks);
- useless-piston tracking (orbit closure of acting pistons, marked class accounting);
- horizontal 1-source fm, "2-piston fm needs 2 sources" (PAUSED by the user).
