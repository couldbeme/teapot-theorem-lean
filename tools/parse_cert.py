"""Parse UpperCert.lean into nodes.json: per c_i its word (from the doc comment), kind, record text and children.
Read-only on the source. Usage: python3 -I parse_cert.py <UpperCert.lean> <out.json>"""
import re, sys, json
src = open(sys.argv[1]).read()
pat = re.compile(r"/-- cylinder ([RLC.]+) \(depth (\d+)\) -/\s*\ndef (c_\d+) : CTree := (.+)")
nodes = {}
for m in pat.finditer(src):
    word, depth, name, expr = m.group(1), int(m.group(2)), m.group(3), m.group(4).strip()
    assert "..." in word or len(word) == depth, (name, word, depth)
    n = {"name": name, "comment": word, "depth": depth}
    if expr.startswith(".node ("):
        n["kind"] = "node"; n["rec"] = expr[len(".node ("):-1]; n["kids"] = []
    elif expr.startswith(".split none ["):
        n["kind"] = "split_none"; n["rec"] = None
        n["kids"] = re.findall(r"c_\d+", expr[len(".split none "):])
    elif expr.startswith(".split (some ("):
        rec, kids = re.fullmatch(r"\.split \(some \((.+)\)\) \[(.*)\]", expr).groups()
        n["kind"] = "split_some"; n["rec"] = rec; n["kids"] = re.findall(r"c_\d+", kids)
    else:
        sys.exit(f"unknown form for {name}: {expr[:60]}")
    assert n["rec"] is None or re.fullmatch(r"\.(skip|cert)( \d+)+", n["rec"]), (name, n["rec"][:50])
    nodes[name] = n
root = re.search(r"def certRoot : CTree := (c_\d+)", src).group(1)
# words top-down from the root [R]; child letter = last char of its comment (exact even when abbreviated)
nodes[root]["word"] = "R"
stack = [root]
while stack:
    n = nodes[stack.pop()]
    ks = []
    for k in n["kids"]:
        c = nodes[k]; letter = c["comment"][-1]; assert letter in "RL", (k, c["comment"])
        c["word"] = n["word"] + letter; ks.append(letter); stack.append(k)
    assert ks in ([], ["R"], ["L"], ["R", "L"]), (n["name"], ks)
for n in nodes.values():
    w = n["word"]; assert len(w) == n["depth"], (n["name"], len(w), n["depth"])
    c = n["comment"]
    if "..." in c:
        a, b = c.split("..."); assert w.startswith(a) and w.endswith(b), n["name"]
    else:
        assert w == c, (n["name"], w, c)
json.dump({"root": root, "nodes": nodes}, open(sys.argv[2], "w"), indent=0)
from collections import Counter
print(len(nodes), "nodes; root", root, nodes[root]["word"]); print(Counter(n["kind"] for n in nodes.values()))
print("records:", sum(n["rec"] is not None for n in nodes.values()),
      Counter(n["rec"].split()[0] for n in nodes.values() if n["rec"]))
print("max depth", max(len(n["word"]) for n in nodes.values()))
