# SPDX-License-Identifier: MIT
"""Exact small-instance reference for direct and split attention rows."""
from dataclasses import dataclass
from functools import lru_cache


@dataclass(frozen=True)
class Schedule:
    peak: int
    writes: int
    pages: tuple[tuple[int, ...], ...]  # worker-major, then row index


def _validate(rows, workers, direct, split):
    if not rows or any(type(x) is not int or x < 1 for x in rows):
        raise ValueError("expected positive integer lengths")
    if type(workers) is not int or workers < 1:
        raise ValueError("expected at least one worker")
    if type(direct) is not int or type(split) is not int or not 0 <= direct <= split:
        raise ValueError("integer setup charges must satisfy 0 <= direct <= split")


def _bits(s):
    while s:
        bit = s & -s
        yield bit.bit_length() - 1
        s -= bit


def _fixed(L, m, g, h, T):
    n = len(L)
    universe = (1 << n) - 1
    unit = [x + g for x in L]
    budget = T - h - 1

    @lru_cache(None)
    def work(s):
        return sum(unit[i] for i in _bits(s))

    @lru_cache(None)
    def pack(s):
        """Minimum (bin count, last load), followed by last item index."""
        if not s:
            return 0, 0, None
        best = (m + 1, 0, None)
        for i in _bits(s):
            if unit[i] > budget:
                continue
            k, tail, _ = pack(s ^ (1 << i))
            if k > m:
                continue
            if k and tail + unit[i] <= budget:
                cand = (k, tail + unit[i], i)
            else:
                cand = (k + 1, unit[i], i)
            if cand[:2] < best[:2]:
                best = cand
        return best

    @lru_cache(None)
    def stay(s, k):
        """Largest-cardinality subset that packs as direct rows."""
        if pack(s)[0] <= k:
            return s
        return max((stay(s ^ (1 << i), k) for i in _bits(s)), key=int.bit_count)

    inf = sum(L) + 1

    @lru_cache(None)
    def dp(s, k):
        """At most k workers. Every partition has one group containing anchor."""
        if s == 0:
            return 0, None
        if work(s) > k * T:
            return inf, None
        if work(s) <= T:
            return 0, (s, 1, s)
        best = inf
        choice = None
        anchor = s & -s
        rest = s ^ anchor
        z = rest
        while True:
            part = z | anchor
            remain = s ^ part
            low = (work(part) + T - 1) // T
            high = k - (work(remain) + T - 1) // T
            for count in range(low, high + 1):
                if count == 1:
                    cost = 0
                    u = part
                else:
                    if budget < 0:
                        continue
                    u = stay(part, count)
                    residual = (part ^ u).bit_count()
                    if work(part) + residual * (h - g) - h > count * (T - h):
                        continue
                    cost = residual + count - 1
                if cost >= best:
                    continue
                val = cost + dp(remain, k - count)[0]
                if val < best:
                    best = val
                    choice = (part, count, u)
            if z == 0:
                break
            z = (z - 1) & rest
        return best, choice

    try:
        value = dp(universe, m)[0]
        if value == inf:
            return None
        out = [[0] * n for _ in range(m)]
        s = universe
        k = m
        while s:
            part, count, u = dp(s, k)[1]
            base = m - k
            if count == 1:
                for i in _bits(part):
                    out[base][i] = L[i]
            else:
                free = [T - h] * count
                residual = part ^ u
                while u:
                    b, _, i = pack(u)
                    out[base + b - 1][i] = L[i]
                    free[b - 1] -= unit[i]
                    u ^= 1 << i
                j = 0
                for i in _bits(residual):
                    residual ^= 1 << i
                    # Concatenate the row and its optional trailing gap.
                    for size, is_data in ((L[i], True), (h if residual else 0, False)):
                        while size:
                            while free[j] == 0:
                                j += 1
                            amount = min(free[j], size)
                            if is_data:
                                out[base + j][i] = amount
                            free[j] -= amount
                            size -= amount
            k -= count
            s ^= part
        degrees = [sum(x > 0 for x in column) for column in zip(*out)]
        loads = [
            sum(x + (g if d == 1 else h) for x, d in zip(row, degrees) if x) for row in out
        ]
        if (
            tuple(map(sum, zip(*out))) != L
            or max(loads) > T
            or sum(d for d in degrees if d > 1) != value
        ):
            raise ArithmeticError("inconsistent reconstruction")
        return Schedule(max(loads), value, tuple(map(tuple, out)))
    finally:
        for fun in (work, pack, stay, dp):
            fun.cache_clear()


def at_limit(lengths, workers, direct, split, limit):
    """Return a minimum-write witness under limit, or None if infeasible."""
    L = tuple(lengths)
    _validate(L, workers, direct, split)
    if type(limit) is not int or limit < 0:
        raise ValueError("limit must be a nonnegative integer")
    if limit == 0:
        return None
    return _fixed(L, workers, direct, split, limit)


def schedule(lengths, workers, direct, split):
    """Lexicographically minimize peak load and then partial writes."""
    L = tuple(lengths)
    _validate(L, workers, direct, split)
    low = 0
    high = sum(L) + len(L) * direct
    while high - low > 1:
        mid = (low + high) // 2
        if _fixed(L, workers, direct, split, mid) is None:
            low = mid
        else:
            high = mid
    return _fixed(L, workers, direct, split, high)
