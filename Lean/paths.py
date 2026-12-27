"""Selected syntactic paths through lean4export 3.1 expressions, Python 3.12+.
Follow thm, def and opaque bodies and types, including binder types.
A path is evidence of a reference. This is not a second type checker.
"""
from array import array
from collections import deque
import json,sys
names={0:""}
roots={}
# Triples of child indexes. -1 ends a row. A constant is encoded as -2-name.
arcs=array("i")
with open(sys.argv[1],"rb") as f:
    for line in f:
        x=json.loads(line)
        if "in" in x:
            a=x.get("str") or x["num"]
            p=names[a["pre"]]
            names[x["in"]]=(p+"." if p else "")+str(a.get("str",a.get("i")))
        elif "ie" in x:
            assert 3*x["ie"]==len(arcs)
            if "const" in x: t=(-2-x["const"]["name"],-1,-1)
            elif "app" in x:
                a=x["app"]
                t=(a["fn"],a["arg"],-1)
            elif "lam" in x or "forallE" in x or "letE" in x:
                a=x.get("lam") or x.get("forallE") or x["letE"]
                t=(a["type"],a["body"],a.get("value",-1))
            elif "proj" in x:
                t=(x["proj"]["struct"],-2-x["proj"]["typeName"],-1)
            elif any(k in x for k in ("sort","bvar","lit","natVal","strVal")): t=(-1,-1,-1)
            else: raise ValueError(x)
            arcs.extend(t)
        elif "thm" in x or "def" in x or "opaque" in x:
            a=x.get("thm") or x.get("def") or x["opaque"]
            roots[names[a["name"]]]=(a["type"],a["value"])
from functools import cache
@cache
def deps(name):
    seen=set()
    found=set()
    todo=list(roots.get(name,()))
    while todo:
        i=todo.pop()
        if i in seen or i==-1: continue
        if i<0:
            found.add(names[-2-i])
            continue
        seen.add(i)
        todo.extend(arcs[3*i:3*i+3])
    return sorted(found)
def paths(root,targets):
    q=deque([root])
    pred={root:None}
    while q and not all(y in pred for y in targets):
        x=q.popleft()
        for y in deps(x):
            if y in pred: continue
            pred[y]=x
            q.append(y)
    for y in targets:
        seq=[]
        while y is not None:
            seq.append(y)
            y=pred[y]
        print(" -> ".join(reversed(seq)))
def audit(root,ls):
    paths("TraceAudit."+root,["TraceAudit."+a for a in ls.split()])
audit("actual_main","domain_iff regular_inclusion heun_selfadjoint power_kernel square_range weighted_eq actual_trace_mixed trace_classification kernel_graph_step trace_integral actual_logCoeff")
audit("actual_classification","weighted_graph trace_classification scalarClassification")
audit("spectral_main","kernel_injective kernel_compact joint_basis domain_action diag_domain diag_graph diag_sum eigen_trace actual_classification")
audit("commutes_powers","commutes_full kernel_first_selfadjoint")
audit("ideal_main","real_ideal complex_ideal cx_direct_graph actual_trace_mixed actual_classification")
audit("complex_ideal","trace_bridge ideal_nuclear nuclear_tendsto")
audit("ideal_unique","actual_decomposition_unique log_decomposition_unique")
audit("ordered_trace","heun_ordered_basis heun_minmax normS1_diagonal")
audit("ideal_spin_derivative","SpinMatrix.actual_spin_derivative")
print("Selected reference paths PASS")
