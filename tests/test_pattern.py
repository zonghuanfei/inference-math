# SPDX-License-Identifier: MIT
"""Enumerate actual matrices. Do not use the margin feasibility criterion here."""
from unittest import TestCase
from inference_math.pattern import Pattern, universal_cutoff
from itertools import product
from collections import defaultdict
from fractions import Fraction
from random import Random


def direct_limit(matrix, ranks):
    def cost(i, j):
        counts = [sum((v >> h) & 1 for h in range(i, j)) for v in matrix]
        return ranks[j-1]*sum(counts), sum(x > 0 for x in counts)

    best = None
    for i in range(len(ranks)):
        for j in range(i + 2, len(ranks)):
            cells = [cost(i,j), cost(i+1,j+1), cost(i,j+1), cost(i+1,j)]
            base, launches = [a+b-c-d for a,b,c,d in zip(*cells)]
            if launches > 0:
                u = Fraction(-base, launches)
                best = u if best is None else min(best,u)
    return best


def grid(n, m, full):
    ranks = (1,3,8,12)[:m]
    groups = defaultdict(list)
    for a in product(range(1 << m), repeat=n):
        rows = tuple(v.bit_count() for v in a)
        if rows != tuple(sorted(rows)):
            continue
        col = tuple(sum((v >> h) & 1 for v in a) for h in range(m))
        groups[rows, col].append(a)
    tested = 0
    patterns = list(product([-1,0,1], repeat=m)) if full else [(1,0,1,-1), (0,1,-1,-1), (1,1,-1,0)]
    for (r,c), matrices in groups.items():
        truth = [u for a in matrices if (u := direct_limit(a, ranks)) is not None]
        assert universal_cutoff(ranks,r,c) == min(truth,default=None)
        for pat in patterns:
            yes = [j for j,v in enumerate(pat) if v == 1]
            no = [j for j,v in enumerate(pat) if v == 0]
            obj = Pattern(r,c,yes,no)
            must = sum(1<<i for i in yes)
            exclude = sum(1<<i for i in no)
            marked = [tuple((v & must)==must and not (v & exclude) for v in a) for a in matrices]
            assert obj.maximum() == max(map(sum, marked)), (r,c,pat)
            for t in range(1,n+1):
                starts = [i for i in range(n+1-t) if any(all(b[i:i+t]) for b in marked)]
                expected = (min(starts),max(starts)) if starts else None
                if starts:
                    assert starts == list(range(expected[0],expected[1]+1))
                assert obj.starts(t) == expected, (r,c,pat,t,expected)
            tested += 1
    print("matrix grid", n, m, "sorted matrices", sum(map(len,groups.values())),
          "margins",len(groups),"margin-pattern pairs",tested,flush=True)


def wide():
    rng = Random(214105)
    for _ in range(2000):
        n,m = rng.randrange(2,30),rng.randrange(2,27)
        rows = [[rng.randint(0,1) for j in range(m)] for i in range(n)]
        r = sorted(map(sum,rows))
        c = list(map(sum,zip(*rows)))
        pat = [rng.choice([-1,-1,-1,0,1]) for _ in c]
        yes = [j for j,v in enumerate(pat) if v==1]
        no = [j for j,v in enumerate(pat) if v==0]
        g = Pattern(r,c,yes,no)
        t = rng.randint(1,max(1,g.upper))
        expected = []
        for a in range(n+1-t):
            if t>g.upper or a<g.lo or a+t>g.hi:
                continue
            inside = sorted([c[i]-t for i in yes]+[c[i] for i in no],reverse=True)
            free = sorted([v for v,k in zip(c,pat) if k==-1],reverse=True)
            other = r[:a]+r[a+t:]
            marked = [x-len(yes) for x in r[a:a+t]]
            ok = all(sum(inside[:i])+sum(free[:j])<=sum(min(z,i+j)for z in other)+sum(min(z,j)for z in marked)
                     for i in range(len(inside)+1)for j in range(len(free)+1))
            if ok:
                expected.append(a)
        assert g.starts(t)==((expected[0],expected[-1]) if expected else None)
    print("larger exhaustive cut tables",2000,flush=True)


class TestPattern(TestCase):
    def test_small_matrices(self):
        for n, m in [(3, 3), (3, 4), (4, 4)]:
            with self.subTest(n=n, m=m):
                grid(n, m, n <= 3)

    def test_larger_cut_tables(self):
        wide()
