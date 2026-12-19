# SPDX-License-Identifier: MIT
"""Mixed-rank bucket selection with a trace-dependent Monge certificate."""

from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class Certificate:
    """A None threshold means all nonnegative launch prices pass.

    Each violation (i, j, excess) indexes two adjacent rows and two
    adjacent columns on the domain of nonempty intervals.
    """

    threshold: Fraction | None
    violations: tuple[tuple[int, int, int], ...]

    @property
    def holds(self) -> bool:
        return not self.violations


@dataclass(frozen=True)
class BucketPlan:
    cost: int
    intervals: tuple[tuple[int, int], ...]
    certificate: Certificate


def _statistics(ranks, trace, launch):
    ranks = tuple(ranks)
    n = len(ranks)
    if not n or any(type(x) is not int or x < 1 for x in ranks):
        raise ValueError("ranks must be positive integers")
    if any(x >= y for x, y in zip(ranks, ranks[1:])):
        raise ValueError("ranks must be strictly increasing")
    if type(launch) is not int or launch < 0:
        raise ValueError("launch must be a nonnegative integer")
    weights = [0] * n
    seen = [0] * n
    follows = [{} for _ in ranks]
    for row in trace:
        if len(row) != n:
            raise ValueError("one column per rank is required")
        last = None
        for j, count in enumerate(row):
            if type(count) is not int or count < 0:
                raise ValueError("counts must be nonnegative integers")
            if not count:
                continue
            weights[j] += count
            seen[j] += 1
            if last is not None:
                follows[last][j] = follows[last].get(j, 0) + 1
            last = j
    threshold = None
    violations = []
    for i, neighbors in enumerate(follows):
        for j, freq in neighbors.items():
            if j == i + 1:  # would require the empty interval [i+1,i+1)
                continue
            padding = weights[i] * (ranks[j] - ranks[j - 1])
            bound = Fraction(padding, freq)
            if threshold is None or bound < threshold:
                threshold = bound
            excess = launch * freq - padding
            if excess > 0:
                violations.append((i, j, excess))
    cert = Certificate(threshold, tuple(sorted(violations)))
    return ranks, weights, seen, follows, cert


def certify(ranks, trace, launch):
    """Return the exact cutoff and witnesses without forming a dense cost table."""
    return _statistics(ranks, trace, launch)[-1]


def _cost_table(ranks, weights, seen, follows, launch):
    n = len(ranks)
    cost = [[0] * (n + 1) for _ in ranks]
    active = [0] * n
    for i in reversed(range(n)):
        rows = 0
        repeated = 0
        for j in range(i, n):
            rows += weights[j]
            repeated += follows[i].get(j, 0)
            active[j] += seen[i] - repeated
            cost[i][j + 1] = ranks[j] * rows + launch * active[j]
    return cost


def partition(ranks, trace, launch, max_buckets):
    """Minimize padded work plus one launch per active bucket per batch.

    Intervals are half-open rank-index intervals, independent of raw rank values.
    The method can use fewer than max_buckets nonempty intervals.
    """
    if type(max_buckets) is not int or max_buckets < 1:
        raise ValueError("max_buckets must be positive")
    ranks, weights, seen, follows, cert = _statistics(ranks, trace, launch)
    cost = _cost_table(ranks, weights, seen, follows, launch)
    n = len(ranks)
    prev = [None] * (n + 1)
    prev[0] = 0
    back = []
    winner = None
    for k in range(1, min(max_buckets, n) + 1):
        nxt = [None] * (n + 1)
        pred = [None] * (n + 1)

        def step(j, left, right):
            value, i = min(
                (prev[i] + cost[i][j], i)
                for i in range(left, min(j, right + 1))
                if prev[i] is not None
            )
            nxt[j], pred[j] = value, i
            return i

        def search(l, r, lo, hi):
            if l > r:
                return
            j = (l + r) // 2
            i = step(j, lo, hi)
            search(l, j - 1, lo, i)
            search(j + 1, r, i, hi)

        if cert.holds:
            search(k, n, k - 1, n - 1)
        else:
            for j in range(k, n + 1):
                step(j, k - 1, n - 1)
        back.append(pred)
        if winner is None or nxt[n] < winner[0]:
            winner = (nxt[n], k)
        prev = nxt
    total, k = winner
    j = n
    intervals = []
    while k:
        i = back[k - 1][j]
        intervals.append((i, j))
        j = i
        k -= 1
    return BucketPlan(total, tuple(reversed(intervals)), cert)
