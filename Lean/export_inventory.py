"""Check that every requested public result occurs as a theorem in lean4export 3.1 output.
This is an inventory, separate from type checking. Run with Python 3.10+."""
from pathlib import Path
import hashlib,json,sys
path=Path(sys.argv[1])
check=Path(sys.argv[2])
targets=[line.split()[-1] for line in check.read_text().splitlines() if line.startswith("#print axioms ")]
names={0:""}
ax=set()
th=set()
h=hashlib.sha256()
with path.open('rb') as f:
    for raw in f:
        h.update(raw)
        if not raw.startswith((b'{"in":',b'{"thm":',b'{"axiom":',b'{"meta":')): continue
        e=json.loads(raw)
        if "in" in e:
            x=e.get("str") or e.get("num")
            pre=names[x["pre"]]
            names[e["in"]]=(pre+"." if pre else "")+str(x.get("str",x.get("i")))
        elif 'thm' in e: th.add(names[e['thm']['name']])
        elif 'axiom' in e: ax.add(names[e['axiom']['name']])
        elif 'meta' in e: print(e['meta'])
print("export bytes",path.stat().st_size,"sha256",h.hexdigest())
print("axiom declarations",sorted(ax))
print("requested",len(targets),"distinct",len(set(targets)),"covered",len(set(targets)&th))
missing=set(targets)-th
if missing or len(set(targets))!=599 or ax!={'propext','Classical.choice','Quot.sound'}:
    raise SystemExit("review missing targets or axiom set "+str(missing))
print("Inventory PASS")
