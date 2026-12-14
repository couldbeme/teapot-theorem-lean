"""Generate batch files of record lemmas (KC/Bnn.lean) and the assembly (KC/Assembly.lean).
Usage: python3 -I gen_all.py <nbatches>. Records are spread by depth (proxy for cost), largest first, onto the
currently lightest batch."""
import sys, json
sys.path.insert(0, ".")
from gen_lib import HDR, word_lean, rec_lemma, load
nb = int(sys.argv[1])
d = load(); N = d["nodes"]; root = d["root"]
recs = [(k, n) for k, n in N.items() if n["rec"]]
cost = lambda n: len(n["word"]) ** 2 * (3 if n["rec"].startswith(".cert") else 1)
recs.sort(key=lambda kn: -cost(kn[1]))
bins = [[] for _ in range(nb)]; load_ = [0] * nb
for k, n in recs:
    i = load_.index(min(load_)); bins[i].append((k, n)); load_[i] += cost(n)
for i, b in enumerate(bins, 1):
    body = "".join(rec_lemma(k, n, n["kind"] == "split_some") for k, n in b)
    open(f"KC/B{i:02d}.lean", "w").write(HDR + body + "end TeapotUpper\n")
json.dump({f"B{i:02d}": [k for k, _ in b] for i, b in enumerate(bins, 1)}, open("batches.json", "w"), indent=0)
# assembly: walk lemmas bottom-up (post-order), fuel = 201 - depth
imports = "".join(f"import KC.B{i:02d}\n" for i in range(1, nb + 1))
out = [imports, HDR.replace("import TeapotBridge.UpperCert\n", ""), open("KC/Generic.lean.part").read()]
order = []; seen = set()
def post(k):
    for c in N[k]["kids"]: post(c)
    if k not in seen: seen.add(k); order.append(k)
post(root)
assert len(order) == len(N), (len(order), len(N))
for k in order:
    n = N[k]; w = n["word"]; fuel = 201 - len(w); W = word_lean(w)
    kids = n["kids"]
    allp = "all0" if not kids else ("(all1 " + f"W_{kids[0]})" if len(kids) == 1 else f"(all2 W_{kids[0]} W_{kids[1]})")
    if n["kind"] == "node":
        pf = f"walk_node_of rec_{k}"
    elif n["kind"] == "split_some":
        pf = f"walk_split_some (by decide +kernel) rec_{k} (by decide +kernel) rfl {allp}"
    else:
        pf = f"walk_split_none (by decide +kernel) (by decide +kernel) rfl {allp}"
    out.append(f"theorem W_{k} : walk {fuel} {W} {k} = true :=\n  {pf}\n\n")
out.append(f"""/-- The certificate check, proved in the kernel (no native_decide). -/
theorem checkCert_certRoot : checkCert certRoot = true := W_{root}

end TeapotUpper

namespace TeapotBridge
open TeapotUpper

{{UNCOND}}
end TeapotBridge

#print axioms TeapotUpper.checkCert_certRoot
#print axioms TeapotBridge.teapot_upper_inf_unconditional
#print axioms TeapotBridge.teapot_upper_per_unconditional
""")
src = open("TeapotBridge/UpperCert.lean").read()
import re as _re
def uncond(name, newname):
    m = _re.search(r"theorem " + name + r" \(hcert : checkCert certRoot = true\)(.*?):=\n  (\w+) hcert ([^\n]*)\n", src, _re.S)
    assert m, name
    sig, inner, args = m.group(1), m.group(2), m.group(3)
    return f"theorem {newname}{sig}:=\n  {name} checkCert_certRoot {args}\n"
U = uncond("teapot_upper_certRoot_inf", "teapot_upper_inf_unconditional") + "\n" + uncond("teapot_upper_certRoot_per", "teapot_upper_per_unconditional")
out[-1] = out[-1].replace("{UNCOND}", U)
open("KC/Assembly.lean", "w").write("".join(out))
print("batches:", nb, "records per batch:", [len(b) for b in bins], "assembly nodes:", len(order))
