# Usage statistics (this session, subagents only; from the harness reports: subagent_tokens, duration, tool uses)
Caveats: "tokens" = subagent_tokens as reported by the harness (total per agent, prompt+output; caching unknown);
durations are wall clock incl. lake builds; usage-% per Mtoken cannot be measured from here (plan quota is not visible
to me) — compare with your usage meter. Main-session (Opus coordinator) tokens are not included.

## Lean proofs (lines = final file length)
| Proof | Difficulty | Tokens | Time | Lines | Lines/s | Tokens/line | Tokens/s |
|---|---|---|---|---|---|---|---|
| GeomSides (reduction) | easy | 45k | 47 s | 122 | 2.6 | 370 | 960 |
| PassBoundProof (Layer A arithmetic) | easy | 53k | 56 s | 106 | 1.9 | 500 | 935 |
| MyrenDensityProof | easy | 59k | 97 s | 171 | 1.8 | 340 | 605 |
| MyrenProof (Myren bound) | medium | 70k | 207 s | 287 | 1.4 | 245 | 340 |
| PushLimit + PowerBound | medium | 69k | 193 s | 237 | 1.2 | 290 | 360 |
| MyrenBeta (β bound) | medium | 70k | 181 s | 238 | 1.3 | 295 | 390 |
| PowerLoss + ObserverOnly | medium | 131k | 494 s | 498 | 1.0 | 265 | 265 |
| RowSingle (potential, case split) | med-hard | 148k | 756 s | 721 | 0.95 | 205 | 195 |
| RowTriple (needed a new idea: shear) | hard | 124k | 841 s | 158 | 0.19 | 785 | 150 |
| PassLemma (Layer B design + assembly) | hard | 154k | 999 s | 215 | 0.22 | 715 | 155 |
| Bridge/Pres (engine framework) | hard | 151k | 2693 s | 390 | 0.15 | 385 | 56 |
Rough rule: easy ≈ 2 lines/s, ~400 tok/line; medium ≈ 1–1.4 lines/s, ~280 tok/line; hard ≈ 0.15–0.25 lines/s,
~400–800 tok/line (hard = design or engine-level reasoning; time dominated by failed attempts and slow elaboration).

## Research / simulation agents (Python/C/bash)
| Agent | Tokens | Time | Tool actions | Actions/min | Tokens/s |
|---|---|---|---|---|---|
| idea2 power locality (enum) | 81k | 238 s | 21 | 5.3 | 340 |
| ideas_more (calc) | 103k | 418 s | 10 | 1.4 | 245 |
| idea3 explore (value iteration) | 67k | 451 s | 16 | 2.1 | 150 |
| minusx (LP + sympy cert) | 127k | 592 s | 16 | 1.6 | 215 |
| idea3b wide search (C + LP, long runs) | 241k | 2388 s | 42 | 1.1 | 100 |
| hash test (Python search + Lean check) | 73k | 159 s | 16 | 6.0 | 455 |
Simulation-heavy agents run ~1–2 actions/min (long computations); scripting/building ~5–6 actions/min.

## Tooling agents (test bench)
| Agent | Tokens | Time | Tool actions |
|---|---|---|---|
| bench v1 (litematic, umtest, tk GUI) | 57k | 103 s | 9 |
| PySide6 GUI + viewer + observer triggers | 73k | 461 s | 19 |
| GUI/viewer upgrade (batch, stats) | 57k | 101 s | 13 |

## Totals (listed agents) ≈ 2.1M subagent tokens, ≈ 3.6 h agent wall time, ≈ 3,250 Lean proof lines.
