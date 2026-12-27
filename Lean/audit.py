"""Compare declared module coverage and RC3 prefixes using Python 3.12+."""
from pathlib import Path
import re,sys,tomllib
root=Path(__file__).resolve().parent
def require(x,msg):
    if not x: raise RuntimeError(msg)
def read(p): return (root/p).read_text()
def targets(dir):
    return [s.split()[-1] for s in (dir/"Check.lean").read_text().splitlines()
            if s.startswith("#print axioms ")]
def modules(dir):
    return {row["name"] for row in tomllib.loads((dir/"lakefile.toml").read_text())["lean_lib"]}
mods=modules(root)
require(len(mods)==63,"module count")
require(mods=={p.stem for p in root.glob("*.lean")}-{"Statements","Check","Values","Interface"},"modules")
names=targets(root)
require(len(names)==len(set(names))==599,"targets")
require([s.split()[-1] for s in read("Statements.lean").splitlines() if s.startswith("#check ")]==names,"statement targets")
reports=read("axioms.txt").splitlines()
require(len(reports)==599,"reports")
for n,row in zip(names,reports):
    require(row in [f"'{n}' depends on axioms: [{s}]" for s in
            ["propext, Classical.choice, Quot.sound","propext, Quot.sound"]],n)
imports=set()
for m in sorted(mods):
    s=read(m+".lean")
    require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b",s),m)
    imports.update(re.findall(r"^public import (Mathlib\.\S+)",s,re.M))
require(set(read("cache.sh").split(" get ")[-1].rstrip("'\n").split())==imports,"cache imports")
print("63 project modules. 599 distinct targets with matching query and axiom lists.")
print(len(imports),"direct Mathlib import roots in cache.sh. Source keyword screen passed.")
print("These are structural checks. Run check.sh to rebuild and recompute the reports.")
if len(sys.argv)==2:
    old=Path(sys.argv[1])
    oldset=modules(old)
    require(len(oldset)==50 and oldset<mods,"old modules")
    for m in sorted(oldset):
        f=m+".lean"
        require((root/f).read_bytes()==(old/f).read_bytes(),f)
    require(len(targets(old))==365 and targets(old)==names[:365],"old checks")
    for f in ("axioms.txt","statements.txt"):
        require((root/f).read_bytes().startswith((old/f).read_bytes()),f)
    for f in ("lean-toolchain","sources.json","lake-manifest.json","values.txt"):
        require((root/f).read_bytes()==(old/f).read_bytes(),f)
    print("RC3 comparison passed. All 50 inherited module sources are byte-identical.")
    print("First 365 targets, statement and axiom prefixes, package pins and values match.")
    print("Additional modules",", ".join(sorted(mods-oldset)))
    print("Additional named checks",len(names)-len(targets(old)))
