"""Example hooks (see hooks/__init__.py)."""


def long_transient(rec):
    """states that die late (>= 30 gt) or loop: candidates for long-lived contraptions."""
    return (rec["outcome"] == "dead" and rec["gt"] >= 30) or rec["outcome"] == "loop"


def oos(rec):
    """states the model cannot handle (to study the scope limits)."""
    return rec["outcome"] == "oos"
