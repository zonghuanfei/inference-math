# SPDX-License-Identifier: MIT
"""Safe full-fragment removal and the sharp obstruction families.

Each job has an integer page count. T is a per-worker load limit. An
unsplit row pays g, each piece of a split row pays h, with 0 <= g <= h.
Only fragments belonging to split rows count as intermediate writes.
"""
from dataclasses import dataclass


def max_defect(q, eligible):
    """Sharp worst-case write defect when g == h, over at most eligible rows."""
    if type(q) is not int or q < 2 or type(eligible) is not int or eligible < 0:
        raise ValueError("q >= 2 and a nonnegative count required")
    a, b = 0, eligible + 1
    while b - a > 1:
        d = (a + b) // 2
        if d * (q * (d + 1) + 1) <= eligible:
            a = d
        else:
            b = d
    return a


def peel(rows, workers, T, g, h):
    """Return residual lengths, remaining workers and number of full pieces by row.

    The caller can solve the residual instance and append one worker for each
    removed piece. None is an infeasibility certificate. A non-None result
    still requires a solver unless the caller already knows feasibility.
    """
    rows = tuple(rows)
    if (not rows or any(type(x) is not int or x < 1 for x in rows)
            or any(type(x) is not int for x in (workers,T,g,h))
            or workers < 1 or T <= h or not 0 <= g <= h):
        raise ValueError("positive lengths, positive worker count and T > h >= g >= 0 required")
    C = T - h
    eligible = sum(x + g < C for x in rows)
    min_q = max(2, (eligible + 1) // 2)
    kept, full = [], []
    for L in rows:
        # Keep the residual job strictly too big for direct execution.
        r = min((L - 1) // C + 1 - min_q, (L + g - T - 1) // C)
        r = max(r, 0)
        full.append(r)
        kept.append(L - r*C)
    left = workers - sum(full)
    if left < 1:
        return None
    return tuple(kept), left, tuple(full)


@dataclass(frozen=True)
class Family:
    q: int
    d: int
    workers: int
    small_count: int
    C: int
    g: int
    h: int
    L: int
    small: int

    @property
    def T(self):
        return self.C + self.h


def instance(q, d, kind="equal"):
    """The three infinite families in the note. All lengths are exact integers."""
    if any(type(i) is not int for i in (q,d)) or q < 2 or d < 1:
        raise ValueError("q >= 2, d >= 1 required")
    if kind not in ("equal", "discount", "failure"):
        raise ValueError("unknown family")
    k = q*(d+1)
    n = d*(k+1)
    A = 2*n+2 if kind == "failure" else 4*n+8
    g, h = 1, (1 if kind == "equal" else 2)
    C = (d+1)*A
    return Family(q,d,k,n,C,g,h,(q-1)*C+2,A+2-g)


def witness(q, d, kind="equal", expanded=False):
    """Explicit allocation. Job 0 is the long row. Other jobs are 1..N."""
    case = instance(q,d,kind)
    if not expanded and kind == "failure":
        raise ValueError("the unexpanded member is infeasible")
    m = case.workers + int(expanded)
    answer = [{1+i*d+j:case.small for j in range(d)} for i in range(m)]
    b = case.C - d*(case.small+case.g)
    offset = 0
    jobs = [(0,case.L+case.C*int(expanded))]
    if not expanded:
        jobs.extend((i,case.small) for i in range(m*d+1,case.small_count+1))
    for job, length in jobs:
        while length:
            worker, used = divmod(offset,b)
            take = min(length,b-used)
            answer[worker][job] = take
            offset += take
            length -= take
        offset += case.h
    return answer
