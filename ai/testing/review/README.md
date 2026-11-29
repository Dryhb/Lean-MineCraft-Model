# Proof review deck

`./review_proofs` (project root: refreshes the cards when Lean files changed, then opens the deck)

One card per theorem of `lean/UM/ModelFacts*.lean` (174 cards: 110 facts + 64 helper lemmas in `… / helpers` folders,
off by default). Card id = full Lean name.

- Card (top to bottom): Lean name, English (the docstring), Lean (statement; the full proof behind a dropdown when it is
  longer than 5 lines), simulator (Lean engine frames, embedded 3D viewer; "[illustration]" = not used by the proof,
  a run showing the behaviour), answer buttons Approve [A] / Flag [F] / Refute [R] + optional note.
- Left: the definitions this card uses (statement first, then proof), from the shared table `data/defs.json`.
  Hover a name in the Lean text = its meaning; click = scroll to it on the left.
- Modes: Review deck (unreviewed in order, then flagged; a flagged card goes to the end, until all are approved or
  refuted), Flagged only, Refuted only (one pass), Browse all. Folders menu = which rounds are in the deck. Undo = Ctrl+Z.
- Saving (immediate, atomic): `progress/approved.json`, `progress/flagged.json`, `progress/refuted.json`
  (`{lean name: {time, note, folder, file}}`), `progress/session.json` (folders, mode, current card -> resume).

## Data (regenerate after Lean changes)
`python3 testing/review/extract.py --sim`
- `data/cards.json`, `data/defs.json`: parsed from the Lean sources. Plain-English meanings are written once in
  `english.json` (key = Lean name); enum constructors get a rule-based meaning; theorems show their docstring + statement.
- `data/sims.json`: every closed world term used in a card (`wA3 12 k`, `runW lw0 (rb o) k`, `St.ofList …`) is run for
  ticks 0..k by `lean/UM/ReviewExport.lean` (generated, `#eval`, memory capped, ~5 s). `demos.json`: extra worlds and
  reuse of existing runs as illustrations for general (∀) theorems.
