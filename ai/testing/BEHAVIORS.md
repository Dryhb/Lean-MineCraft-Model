# Behaviours to verify against the real game (one litematic pair each)
Setup = start.litematic; trigger = place a redstone block / lever next to it (use `poke` in scenario.json) or an observer that fires.
Observe in-game after the stated time, save as end.litematic. Tick = game tick; "gt" = game tick.

- [ ] Piston extend timing: piston(east) + redstone block adjacent. Expect head present after 2 gt (event at tick 1, moving block 2 gt) - note exact gt the head becomes solid.
- [ ] Piston retract timing: powered extended piston, remove power. Expect head gone after 2 gt (retract starts next event).
- [ ] 0-tick retract: piston fed by a 1-gt pulse (observer/redstone block placed then removed within 1 gt). Expect head not visible / piston retracts without finishing extension; sticky piston leaves block behind (no pull).
- [ ] Push limit: row of 12 sandstone in front of piston: moves; 13: does nothing. Test with 12 and 13 blocks.
- [ ] Sticky pull: sticky piston extended with sandstone at head, power off: block is pulled back 1. Repeat with a 1-gt pulse: block stays (0-tick).
- [ ] Immovable / head rules: push a piston_head side, extended piston body, obsidian-like immovable (if modelled): not movable. Piston pushing another extended piston: refused.
- [ ] Slime sticking: slime block with sandstone on 3 sides, push the slime: all attached move. Expect whole cluster moved.
- [ ] Honey sticking: same with honey block. Expect honey does NOT stick to slime (and vice versa): slime+honey adjacent, push slime: honey stays.
- [ ] Non-sticking: slime next to glass / sandstone-only neighbours: slime drags sandstone (sticks to all non-air), honey the same; piston heads / immovable not dragged.
- [ ] Glazed terracotta: pushed by piston (PUSH_ONLY): moves when pushed, is NOT pulled by sticky piston, does not stick to slime.
- [ ] Observer pulse timing: observer facing a block that changes. Expect powered after 2 gt, off 2 gt later (2 gt pulse); output powers block behind.
- [ ] Observer rise/fall: observer observing a piston extend: fires on start and when finished? Record both pulses and their gt.
- [ ] Lamp off-delay: lit lamp, remove power: stays lit 4 gt, then off. Lamp turns on immediately when powered.
- [ ] Note block: powered by redstone block next to it: plays once, `powered=true`; instrument from block below (test sandstone/glass=harp/hat, head above).
- [ ] Quasi-connectivity: piston at y, redstone block at y+1 above-adjacent (diagonal above): powers piston without direct contact. Expect extended. Repeat without BUD (no block update): stays unextended until update.
- [ ] BUD: piston powered quasi-wise, then place/remove a neighbour block: piston updates only on neighbour update.
- [ ] Redstone block vs observer: observer output into piston with redstone block as strong power source; pushing redstone block via piston triggers observer next to it (observer sees block change).
- [ ] Conductor vs glass/honey: redstone block (powers any neighbour) next to piston: glass/honey/slime between does not conduct (strong power only from solid conductors). Piston fed via sandstone adjacent to observer output works, via glass does not.
- [ ] Flying machine speed: 2-piston slime/observer engine. Expect 1 block / 2 gt per piston cycle (record blocks moved per 10 gt). Compare with Lean `max_ticks`.
- [ ] Flying machine start: single observer fire (poke at tick 0) vs. observer fired by block placed: any difference in phase of first extension.
- [ ] Moving block observed: observer next to a piston path: does it fire when a moving_piston appears/disappears (both)?
- [ ] Two observers facing each other: clock period, 4 gt (2 on / 2 off); record gt of each pulse.
- [ ] Piston pushing observer: observer pushed sideways fires? Moved observer keeps powered state.
- [ ] Piston pushing lamp: lit state kept; lamp off delay continues after move?
- [ ] Piston pushing note block / powered observer: block state preserved.
- [ ] Order effect: two pistons pushing the same block in the same tick: which wins (position / hash order). Place symmetric cases mirrored in x and z.
- [ ] Block events same tick: two pistons powered by one block update; compare which extends first via observer chains.
