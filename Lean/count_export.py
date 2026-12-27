"""Two accounting conventions for the same lean4export object. This is no type checker."""
import sys,collections,json
C=collections.Counter()
categories=('thm','def','inductive','quot','axiom','opaque')
heads=tuple(('{"'+x+'":').encode() for x in categories)
with open(sys.argv[1],"rb") as f:
    for l in f:
        if not l.startswith(heads): continue
        row=json.loads(l)
        k=next(iter(row))
        C[k]+=1
        if k=='inductive':
            for a in ('types','ctors','recs'): C[a]+=len(row[k][a])
common=C['thm']+C['def']+C['axiom']+C['opaque']
print(dict(C))
print('Group each inductive family and bundle Quot as one',common+C['inductive']+1)
print('Expand types, constructors, recursors and all Quot records',common+C['types']+C['ctors']+C['recs']+C['quot'])
