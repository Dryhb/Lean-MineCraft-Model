"""Win-condition hooks of runs with win.kind = "custom": hook = "hooks.<module>:<function>".
A hook gets one record per simulated state and returns True to keep it (code `win` in table special):
  {"run": id, "idx": raw index, "codes": ["ou", ...], "outcome": "dead"/"flying"/"loop"/"undecided"/"oos", "gt": int, "info": str}
It runs in the driver (bfdriver.py), whatever language the worker is written in."""
