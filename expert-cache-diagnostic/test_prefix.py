from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from prefix_audit import analyze
from functools import lru_cache
from itertools import combinations
from random import Random

a=analyze([[0,1],[0],[1]],[[1],[1],[]],1)
assert a['misses']==a['optimal_misses']==3 and a['losses']==[0,0,0]
b=analyze([[0,1,2,3],[0,1,2]],[[0,3],[0,1]],2)
assert b['losses']==[1,0] and b['single_losses']==[0,0]
assert b['certificates'][0]==dict(gainful_in=[1,2],gainful_out=[3],minimum_repair=[(3,1)])
for x,s,c in [([[0]],[[1]],2),([[0,0]],[[0]],1),([[1]],[[1]],0)]:
    try:analyze(x,s,c)
    except ValueError:continue
    raise AssertionError("invalid trace accepted")
r=Random(621)
for _ in range(1250):
    m=r.randint(1,7);n=r.randint(1,10)
    A=[frozenset(r.sample(range(m),r.randint(0,m)))for _ in range(n)]
    C=[r.randint(0,m)for _ in range(n)]
    P=[];S=[];s=frozenset()
    for t,a in enumerate(A):
        p=s|a
        P.append(p)
        s=frozenset(r.sample(sorted(p),min(C[t],len(p))))
        S.append(s)
    @lru_cache(None)
    def val(t,p):
        if t>=n-1:return 0
        return max(len(set(q)&A[t+1])+val(t+1,frozenset(q)|A[t+1])
                   for q in combinations(p,min(len(p),C[t])))
    z=analyze(A,S,C)
    for t,(p,s) in enumerate(zip(P,S)):
        assert z["losses"][t]==val(t,p)-val(t,s)
        q=z["certificates"][t]
        for u in s:
            for v in p-s:
                good=val(t,s-{u}|{v})>val(t,s)
                assert good==(u in q['gainful_out'] and v in q['gainful_in'])
        for u,v in q["minimum_repair"]:s=s-{u}|{v}
        assert val(t,s)==val(t,p)
z=analyze([[0]]*1024,[[0]]*1024,32)
assert z["used_fallback"] and z["extra_misses"]==0 and z["misses"]==1
print("OK: examples, validation, 1250 randomized traces and fallback.")
