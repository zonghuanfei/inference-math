# SPDX-License-Identifier: MIT
"""Small independent unit-flow test for arbitrary marked subsets."""
from unittest import TestCase
from itertools import combinations
from collections import deque
from random import Random
from inference_math.pattern import Pattern


def feasible(rows, cols, pos, neg, marked):
    n,m=len(rows),len(cols)
    residual_rows=[r-(len(pos) if i in marked else 0) for i,r in enumerate(rows)]
    residual_cols=[v-(len(marked) if j in pos else 0) for j,v in enumerate(cols)]
    if min(residual_rows+residual_cols)<0:
        return False
    source,sink=n+m,n+m+1
    g=[{} for _ in range(n+m+2)]

    def edge(a,b,w):
        g[a][b]=w
        g[b][a]=0

    for i,r in enumerate(residual_rows):
        edge(source,i,r)
        for j in range(m):
            if i not in marked or (j not in pos and j not in neg):
                edge(i,n+j,1)
    for j,v in enumerate(residual_cols):
        edge(n+j,sink,v)

    for _ in range(sum(residual_rows)):
        parent={source:None}
        queue=deque([source])
        while queue and sink not in parent:
            u=queue.popleft()
            for v,c in g[u].items():
                if c and v not in parent:
                    parent[v]=u
                    queue.append(v)
        if sink not in parent:
            return False
        v=sink
        while v!=source:
            u=parent[v]
            g[u][v]-=1
            g[v][u]+=1
            v=u
    return True


def check():
    rng=Random(56931)
    count=0
    for case in range(360):
        n,m=rng.randint(3,8),rng.randint(3,9)
        a=[[rng.randrange(2)for _ in range(m)] for _ in range(n)]
        rows=sorted(map(sum,a))
        cols=list(map(sum,zip(*a)))
        pattern=[rng.choice([-1,-1,-1,0,1])for _ in cols]
        pos={i for i,u in enumerate(pattern)if u==1}
        neg={i for i,u in enumerate(pattern)if u==0}
        model=Pattern(rows,cols,pos,neg)
        best=0
        for t in range(1,n+1):
            starts=[]
            for s in combinations(range(n),t):
                count+=1
                if feasible(rows,cols,pos,neg,s):
                    best=t
                    if s[-1]-s[0]==t-1:
                        starts.append(s[0])
            if starts:
                assert starts==list(range(starts[0],starts[-1]+1))
                assert model.starts(t)==(starts[0],starts[-1])
            else:
                assert model.starts(t) is None
        assert model.maximum()==best
    print("fixed-margin cases",case+1,"arbitrary marked sets",count)


class TestArbitrarySubsets(TestCase):
    def test_independent_flow(self):
        check()
