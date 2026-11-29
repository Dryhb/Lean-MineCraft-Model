# Validation ideas kept for later (not needed for the high-level match)
1. Write-level diff: Fabric mod logging every setBlock (gt, phase, pos, old, new), scheduled tick, block event, BE, in the Lean ghost-log format; diff event by event.
2. Headless stepping with /tick freeze + /tick step 1 driven over RCON.
6. Branch coverage from ghost-log call sites; add tests until every site is hit.
7. Fuzzing random contraptions in a 5x5x5 box, game vs Lean, auto-diff + delta-debugging minimization.
8. GameTest framework: Lean-generated expected outcomes as batch game tests.
Also: place the same machine at several coordinates to observe the hash-order effect (ASSUMPTIONS L1).

Done since: fast driver (only written cells scanned, test-equal), per-action ghost log in trace.json, sandbox.
