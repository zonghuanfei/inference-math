# SPDX-License-Identifier: MIT
"""Allocation tests independent of any component decomposition."""
from unittest import TestCase
from inference_math.peeling import peel, max_defect, instance, witness
from itertools import combinations_with_replacement
from functools import lru_cache
from math import inf
from collections import Counter


def direct(T,g,h):
    @lru_cache(None)
    def put(rooms, L):
        answers = {}
        def visit(j, rem, room, pieces):
            if rem == 0:
                key = tuple(sorted(room + rooms[j:]))
                cost = pieces if pieces >= 2 else 0
                answers[key] = min(cost, answers.get(key,inf))
                return
            if j==len(rooms) or sum(rooms[j:])<rem:
                return
            visit(j+1,rem,room+(rooms[j],),pieces)
            for x in range(1,min(rooms[j],rem)+1):
                charge = g if x==L else h
                if x+charge<=rooms[j]:
                    visit(j+1,rem-x,room+(rooms[j]-x-charge,),pieces+1)
        visit(0,L,(),0)
        return answers

    @lru_cache(None)
    def state(items,m):
        if not items:
            return {(T,)*m:0}
        out = {}
        for r,w in state(items[:-1],m).items():
            for z,u in put(r,items[-1]).items():
                out[z]=min(out.get(z,inf),w+u)
        return out

    def value(items,L,m):
        # Last row is forced to split. Assign as much as possible to the
        # largest free slots, giving the fewest occupied workers for that row.
        assert L+g>T
        ans=inf
        for r,w in state(items,m).items():
            left=L
            for j,x in enumerate(reversed(r),1):
                left-=max(0,x-h)
                if left<=0:
                    ans=min(ans,w+j)
                    break
        return ans
    return value


def small_grid():
    tests=feasible=0
    for T in range(3,9):
        for g,h in ((0,0),(1,1),(0,1),(1,2)):
            C=T-h
            value=direct(T,g,h)
            for n in range(5):
                for items in combinations_with_replacement(range(1,min(T+2,6)),n):
                    b=sum(x+g<C for x in items)
                    for m in range(1,5):
                        for L in range(T-g+1,min(T-g+5,4*C+1)):
                            q=(L+C-1)//C
                            if b>2*q:
                                continue
                            a=value(items,L,m)
                            u=value(items,L+C,m+1)
                            assert a+1==u,(T,g,h,items,L,m,a,u)
                            tests+=1
                            feasible+=a!=inf
    print("allocation comparisons",tests,"feasible pairs",feasible,flush=True)


def families():
    cnt=0
    for q in range(2,18):
        for d in range(1,9):
            for kind in ('equal','discount','failure'):
                f=instance(q,d,kind)
                k,N=f.workers,f.small_count
                assert max_defect(q,N)==d and max_defect(q,N-1)==d-1
                for bigger in (0,1):
                    # Independent lower certificate: enumerate the number
                    # of split small items and bound big-row capacity.
                    m=k+bigger
                    a=f.small+f.g
                    assert f.T//a==d
                    L=f.L+f.C*bigger
                    best=inf
                    for split in range(N+1):
                        holes=d*m-(N-split)
                        if holes<0:
                            continue
                        b=f.C-d*a
                        r=max(2,(L+f.C-1)//f.C,(L-holes*a+b-1)//b)
                        low=r+2*split
                        demand=L+N*f.small+(N-split)*f.g+low*f.h
                        if r<=m and demand<=m*f.T:
                            best=min(best,low)
                    if not bigger and kind=='failure':
                        assert best==inf
                    else:
                        mat=witness(q,d,kind,bigger)
                        jobs=Counter(j for row in mat for j in row)
                        totals=Counter()
                        for row in mat:
                            assert all(x>0 for x in row.values())
                            assert sum(x+(f.g if jobs[j]==1 else f.h) for j,x in row.items())<=f.T
                            totals.update(row)
                        assert len(mat)==m and totals[0]==L and len(totals)==N+1
                        assert all(totals[j]==f.small for j in range(1,N+1))
                        w=sum(v for v in jobs.values() if v>=2)
                        assert w==best==(k+1 if bigger else k+d),(f,bigger,w,best)
                    cnt+=1
    print("sharp-family members",cnt,flush=True)


class TestPeeling(TestCase):
    def test_multiple_pieces(self):
        self.assertEqual(peel([1001, 1, 1, 1], 1000, 12, 1, 2),
                         ((21, 1, 1, 1), 902, (98, 0, 0, 0)))

    def test_sharp_families(self):
        families()

    def test_allocation_grid(self):
        small_grid()
