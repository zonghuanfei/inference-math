# SPDX-License-Identifier: MIT
"""Repeated partial row patterns in binary matrices with specified margins.

Indices are zero based. A feasible start designates rows after sorting by degree.
It suffices that those rows match. Other rows may also match.
"""
from bisect import bisect_left, bisect_right
from fractions import Fraction
from itertools import accumulate


def _prefix(values):
    return list(accumulate(values, initial=0))


def _minimum(table, first, stop, width):
    """Minimize over a rectangle with nondecreasing leftmost row minima."""
    if first == stop:
        return 0
    best = 0

    def visit(a, b, lo, hi):
        nonlocal best
        if a >= b:
            return
        c = (a + b) // 2
        value, u = min((table(c, j), j) for j in range(lo, hi + 1))
        best = min(best, value)
        visit(a, c, lo, u)
        visit(c + 1, b, u, hi)

    visit(first, stop, 0, width)
    return best


class Pattern:
    def __init__(self, rows, columns, ones, zeros):
        rows, columns = tuple(rows), tuple(columns)
        self.n, self.m = n, m = len(rows), len(columns)
        yes, no = frozenset(ones), frozenset(zeros)
        if (yes & no or any(type(i) is not int or not 0 <= i < m for i in yes | no)):
            raise ValueError("inconsistent pattern")
        if (any(type(i) is not int or not 0 <= i <= m for i in rows)
                or any(type(j) is not int or not 0 <= j <= n for j in columns)
                or sum(rows) != sum(columns)):
            raise ValueError("invalid margins")
        self.p = p = len(yes)
        self.b = len(yes | no)
        self.f = f = m - self.b
        self.order = sorted(range(n), key=rows.__getitem__)
        r = [rows[i] for i in self.order]
        self.sums = sums = _prefix(r)
        self.hist = hist = [bisect_right(r, k) for k in range(m + 1)]
        self.capacity = [sums[i] + k * (n - i) for k, i in enumerate(hist)]
        if any(a > b for a, b in zip(_prefix(sorted(columns, reverse=True)), self.capacity)):
            raise ValueError("unrealizable binary margins")
        self.lo = bisect_left(r, p)
        self.hi = bisect_right(r, p + f)
        self.upper = min([self.hi - self.lo] + [columns[j] for j in yes]
                         + [n - columns[j] for j in no])
        self.yes = [columns[j] for j in yes]
        self.no = [columns[j] for j in no]
        self.outside = _prefix(sorted((columns[j] for j in range(m)
                                       if j not in yes | no), reverse=True))

    def _lower(self, q, start, t):
        """Truncated sum over the t rows, truncated at q."""
        i = min(start + t, max(start, self.hist[q]))
        return self.sums[i] - self.sums[start] + q * (start + t - i)

    def _test(self, t):
        inside = _prefix(sorted([v - t for v in self.yes] + self.no, reverse=True))

        def violations(start):
            rest = [self.capacity[k] - self._lower(k, start, t)
                    for k in range(self.m + 1)]
            free = [self._lower(u + self.p, start, t) - self.p * t - self.outside[u]
                    for u in range(self.f + 1)]

            def table(c, u):
                return rest[c + u] + free[u] - inside[c]

            # Negative entries on the first side force a later start.
            later = _minimum(table, 0, self.p + 1, self.f) < 0
            earlier = _minimum(table, self.p, self.b + 1, self.f) < 0
            return later, earlier

        return violations

    def starts(self, t):
        """Inclusive endpoints of all feasible starts, or None."""
        if type(t) is not int or t < 0:
            raise ValueError("t must be a nonnegative integer")
        if not t:
            return 0, self.n
        if t > self.upper:
            return None
        test = self._test(t)
        a, b = self.lo, self.hi - t
        while a < b:
            mid = (a + b) // 2
            if test(mid)[0]:
                a = mid + 1
            else:
                b = mid
        if any(test(a)):
            return None
        left = a
        b = self.hi - t
        while a < b:
            mid = (a + b + 1) // 2
            if test(mid)[1]:
                b = mid - 1
            else:
                a = mid
        return left, a

    def maximum(self):
        a, b = 0, self.upper
        while a < b:
            mid = (a + b + 1) // 2
            if self.starts(mid) is not None:
                a = mid
            else:
                b = mid - 1
        return a


def universal_cutoff(ranks, rows, columns, weights=None):
    """Return the exact robust launch threshold. None means infinity.

    Weights are column totals with unrestricted positive multiplicities per
    active entry. If omitted, use binary activity counts.
    """
    ranks = tuple(ranks)
    rows, columns = tuple(rows), tuple(columns)
    w = tuple(columns if weights is None else weights)
    if (len(ranks) != len(columns) or len(w) != len(columns)
            or any(type(x) is not int or x < 1 for x in ranks)
            or any(x >= y for x, y in zip(ranks, ranks[1:]))
            or any(type(x) is not int or x < c or (not c and x)
                   for x, c in zip(w, columns))):
        raise ValueError("inconsistent ranks or weights")
    Pattern(rows, columns, (), ())
    threshold = None
    for i in range(len(ranks)):
        for j in range(i + 2, len(ranks)):
            hits = Pattern(rows, columns, (i, j), range(i + 1, j)).maximum()
            if hits:
                u = Fraction(w[i] * (ranks[j] - ranks[j - 1]), hits)
                if threshold is None or u < threshold:
                    threshold = u
    return threshold
