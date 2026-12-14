"""Shared helpers: Lean text for a record lemma."""
import json
HDR = "import TeapotBridge.UpperCert\n\nnamespace TeapotUpper\nopen USym\nset_option maxHeartbeats 0\n\n"
def word_lean(w): return "[" + ", ".join(w) + "]"
def rec_lemma(name, n, leaf):
    return (f"theorem rec_{name} : checkRec {word_lean(n['word'])} {'true' if leaf else 'false'} ({n['rec']}) = true := by\n"
            f"  decide +kernel\n\n")
def load(): return json.load(open("nodes.json"))
