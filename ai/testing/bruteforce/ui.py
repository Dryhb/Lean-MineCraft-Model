"""Shared hover help for the brute-force tabs: GLOSSARY (abbreviations and confusing terms) and apply_tips(root), which gives every
label / button / checkbox / group title / table or tree header whose text contains a glossary term a tooltip (existing tooltips are kept)."""
import re
from PySide6.QtWidgets import QLabel, QCheckBox, QPushButton, QGroupBox, QTableWidget, QTreeWidget

GLOSSARY = {
    "gt": "game tick (1/20 s): the engine's time unit",
    "zt": "0-tick: an event that happens within the same game tick (the model handles a limited form; counted per flying machine)",
    "tmax": "max game ticks simulated per state; still undecided after it = outcome 'undecided'",
    "lmax": "max number of slots filled = max tower length (column geometry)",
    "lmax-b": "pinhole.py option: max tower height of series B runs (5-8)",
    "min gt": "win kind 'dead': keep states that die after at least this many game ticks",
    "max gt": "longest time (game ticks) before a state became steady dead",
    "mean gt": "average game ticks until steady dead",
    "dead>=240": "states dead after 240 game ticks or more (stored in table special with their exact gt)",
    "dir": "direction vector of the column: slot i = start + i * dir",
    "origin": "world position of the problem's (0,0,0): every relative coordinate is added to it (matters for the model's HashMap order)",
    "placement": "how the state is built before tick 1: silent = blocks placed as listed, no block updates or observer pulses",
    "encoding": "how a raw index maps to a state. varlen-base-k: length 1..lmax plus base-k digits (index encodes the length); fixed-base-k: one base-k digit per slot",
    "varlen-base-k": "raw index = sum(k^l, l < L) + sum(d[i] * k^i): every length 1..lmax, shortest first",
    "fixed-base-k": "raw index = sum(d[i] * k^i), one digit per slot; put air in the alphabet for empty slots",
    "slots": "the positions the search fills, in digit order (digit i goes to slot i)",
    "cells": "explicit slot list (x,y,z per line, relative to origin): any volume shape",
    "geometry": "where the search may place blocks: a column (start + i*dir) or an explicit cell list",
    "k": "alphabet size = number base of the index",
    "raw space": "number of raw indices of the run = every state the encoding can describe",
    "raw total": "number of raw indices of the run",
    "after new": "states left once the must_extend filter (`new`) is applied, before prunes",
    "run hash": "12 hex digits over every field that changes results: two runs with the same hash describe the same search",
    "hash": "identity of the run's definition (fields that change results); a changed hash means stored results belong to the old definition",
    "extends": "inherit every field this run does not override from that run (else from Defaults)",
    "depends": "must_extend: states made only of blocks those runs already covered are skipped; `new` lists the blocks that make a state new",
    "depends on": "must_extend: states made only of blocks those runs already covered are skipped; `new` lists the blocks that make a state new",
    "must_extend": "skip states that a dependency run already covered: a state must contain a `new` block",
    "alphabet": "the block states the search may place, as codes; their order is the digit order of the index",
    "alphabet set": "named table code -> block state (Alphabets page); a run picks codes from one set",
    "digit order": "position of a code in the run's alphabet = its digit value in the raw index",
    "in defaults": "checked: defined in [defaults] (runs inherit it); unchecked: not defined there, each run must set it",
    "new (must_extend)": "a state must contain at least one of these codes (the other states were searched by the dependencies)",
    "run field": "fill this option from the run's config (dotted path, e.g. win.tmax, origin.1) when a run is launched",
    "slot 0": "position of the first slot (relative to the origin)",
    "override": "checked: this run sets the value; unchecked: inherited (greyed) from Defaults or the extended run",
    "constant": "blocks always present (relative to the origin); the search adds the slots' blocks to them",
    "trigger": "how the machine is started at tick 1",
    "pulse": "a block (redstone_block) placed before tick 1 and removed after 1 gt",
    "fire": "the observer at the position fires (existing or imaginary observer)",
    "update": "a block update is delivered to the block at the position",
    "poke": "a block is placed at the position before tick 1 and stays",
    "win": "winning condition: which outcome the search looks for",
    "flying": "flying machine: the state repeats shifted (same blocks, moved by a vector) after a period",
    "dead": "steady dead state: no tick, event or moving block pending",
    "undecided": "neither dead nor repeating after tmax game ticks",
    "oos": "out of scope: the engine reached a situation outside the model (e.g. unsupported 0-tick)",
    "out of scope": "the engine reached a situation outside the model (e.g. unsupported 0-tick)",
    "loops": "loops in place: the state repeats without moving (no flying machine)",
    "notable": "outcomes kept with their state in table special (flying, undecided, out of scope, dead >= 240)",
    "notable rows": "rows of table special (states kept with their outcome details)",
    "records": "statistics stored per state in the results db",
    "period": "game ticks between two repeats of the state",
    "t0": "first tick of the repeating period",
    "velocity": "displacement per period (dx,dy,dz)",
    "prunes": "pruning rules: skip states that provably (P) or hypothetically (H) cannot win",
    "prune": "pruning rules: skip states that provably (P) or hypothetically (H) cannot win",
    "pruned": "raw indices skipped without simulation (must_extend, prunes)",
    "status p/h": "P = proved in Lean; H = hypothesis (unproved necessary condition): results hold only under it",
    "opt1": "prune: air gaps must be bridged (series B) [H]",
    "opt2": "prune: push limit (chain <= 12) and reachability of the moving part [H]",
    "s1_requeue": "prune: series A, P0 must be re-powered (d0 = ou, or d0 a conductor with d1 = ou) [H]",
    "engine": "simulator that runs the search; implemented / planned (hook only)",
    "umbrute": "Lean batch worker ai/lean/UM/BruteMain.lean: pin-hole column only",
    "umtest": "Lean test runner: simulates one world + trigger and writes a trace (3D viewer)",
    "version": "engine / model version the results were computed with (MODEL_VERSION, git hash)",
    "nice": "process priority 0..19: higher = yields more CPU to other programs",
    "memory cap": "systemd MemoryMax: the whole search (driver + workers) is killed above it, no swap",
    "cpu quota": "systemd CPUQuota: 100% = one CPU thread",
    "workers": "parallel simulator processes (one CPU thread each)",
    "chunk-sec": "batch size as target seconds per batch = the most work a crash can lose",
    "est-sec": "seconds all workers spend measuring the next run for the time estimate",
    "start-run": "first run to compute (0 = first incomplete one)",
    "no-s1-prune": "also simulate the towers the s1_requeue prune would skip",
    "att/s": "attempts (simulated states) per second",
    "att/s/core": "simulated states per second per worker while busy",
    "att/s/worker": "simulated states per second per worker while busy",
    "cpu h": "CPU hours = worker busy time summed over workers",
    "wall h": "wall-clock hours the run has been running",
    "done %": "raw indices finished (simulated or skipped) / raw total",
    "simulated": "raw indices actually simulated (not skipped)",
    "stored": "compressed bytes of the run's result chunks",
    "wal": "SQLite write-ahead log file (db-wal): recent writes not yet merged into the db",
    "db flag": "command-line flag the script takes for the database path",
    "progress regex": "regular expression of the script's progress line (groups pct, text) -> progress bar",
    "prompt regex": "regular expression of a question waiting for y/n on stdin",
    "omit": "value meaning 'do not pass this option'",
    "stdin": "text sent to the running script (answers to its questions)",
    "seed": "random seed: same seed = same random picks",
    "index": "raw index: the number that encodes a state (see encoding)",
    "idx": "raw index: the number that encodes a state (see encoding)",
    "litematic": "Litematica schematic file (.litematic)",
    "3d": "the textured 3D viewer of the test bench",
}
_RX = [(t, re.compile(r"(?<![a-z0-9_])" + re.escape(t) + r"(?![a-z0-9_])")) for t in sorted(GLOSSARY, key=len, reverse=True)]


def gloss(text):
    """tooltip text for every glossary term in `text` (longest terms first, no term inside an already matched longer one)."""
    t = re.sub(r"<[^>]+>", "", (text or "").lower().replace("&", "")); hits, used = [], []
    for term, rx in _RX:
        for m in rx.finditer(t):
            if any(a <= m.start() < b for a, b in used): continue
            used.append((m.start(), m.end()))
            if term not in hits: hits.append(term)
    return "\n".join(f"{h}: {GLOSSARY[h]}" for h in hits)


def apply_tips(root):
    for w in root.findChildren(QLabel) + root.findChildren(QCheckBox) + root.findChildren(QPushButton):
        if not w.toolTip():
            g = gloss(w.text())
            if g: w.setToolTip(g)
    for g in root.findChildren(QGroupBox):
        if not g.toolTip():
            t = gloss(g.title())
            if t: g.setToolTip(t)
    for tb in root.findChildren(QTableWidget):
        for j in range(tb.columnCount()):
            it = tb.horizontalHeaderItem(j)
            if it and not it.toolTip():
                t = gloss(it.text())
                if t: it.setToolTip(t)
    for tr in root.findChildren(QTreeWidget):
        h = tr.headerItem()
        for j in range(tr.columnCount()):
            if not h.toolTip(j):
                t = gloss(h.text(j))
                if t: h.setToolTip(j, t)
