# SPDX-License-Identifier: MIT
"""Independent enumerators. Run with python -m unittest discover -s tests -v."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from random import Random
from unittest import TestCase, main

from inference_math import at_limit, certify, partition, schedule


def literal_cost(ranks, trace, launch, starts):
    edges = [0, *starts, len(ranks)]
    result = 0
    for i, j in zip(edges, edges[1:]):
        for row in trace:
            count = sum(row[i:j])
            if count:
                result += count * ranks[j - 1] + launch
    return result


def table(ranks, trace, launch):
    n = len(ranks)
    C = {}
    for i, j in combinations(range(n + 1), 2):
        C[i, j] = sum(
            sum(row[i:j]) * ranks[j - 1] + launch for row in trace if any(row[i:j])
        )
    return C


def allocations(n, m):
    """Every nonnegative m-tuple with sum n, by stars and bars."""
    for cuts in combinations(range(n + m - 1), m - 1):
        pts = (-1,) + cuts + (n + m - 1,)
        yield tuple(b - a - 1 for a, b in zip(pts, pts[1:]))


def scores(rows, m, g, h):
    """Every worker-by-row integer matrix. No component assumption."""
    for cols in product(*(allocations(v, m) for v in rows)):
        cnt = [sum(x > 0 for x in col) for col in cols]
        peak = max(
            sum(x + (g if d == 1 else h) for x, d in zip(row, cnt) if x)
            for row in zip(*cols)
        )
        yield peak, sum(c for c in cnt if c >= 2)


class TestBuckets(TestCase):
    def check_table(self, ranks, trace, launch):
        C = table(ranks, trace, launch)
        n = len(ranks)
        cert = certify(ranks, trace, launch)
        holds = all(
            C[i, j] + C[a, b] <= C[i, b] + C[a, j]
            for i, a, j, b in combinations(range(n + 1), 4)
        )
        self.assertEqual(cert.holds, holds)
        self.assertEqual(cert.holds, cert.threshold is None or launch <= cert.threshold)
        bad = {}
        for i in range(n):
            for j in range(i + 2, n):
                cross = C[i, j] + C[i + 1, j + 1] - C[i, j + 1] - C[i + 1, j]
                if cross > 0:
                    bad[i, j] = cross
        self.assertEqual({(i, j): v for i, j, v in cert.violations}, bad)
        best = None
        for k in range(1, n + 1):
            exact = min(
                literal_cost(ranks, trace, launch, S)
                for S in combinations(range(1, n), k - 1)
            )
            if best is None or exact < best:
                best = exact
            plan = partition(ranks, trace, launch, k)
            self.assertEqual(plan.cost, best)
            self.assertLessEqual(len(plan.intervals), k)
            self.assertEqual(plan.certificate, cert)
            self.assertEqual(
                [a for i, j in plan.intervals for a in range(i, j)], list(range(n))
            )
            self.assertTrue(all(i < j for i, j in plan.intervals))
            self.assertEqual(
                literal_cost(ranks, trace, launch, [i for i, j in plan.intervals[1:]]), best
            )
        return cert.holds

    def test_strict_reversal(self):
        ranks = [1, 2, 3, 4]
        trace = [[0, 1, 0, 1], [0, 1, 0, 1], [1, 0, 1, 0]]
        C = table(ranks, trace, 2)
        self.assertEqual([C[0, i] + C[i, 3] for i in (1, 2)], [18, 17])
        self.assertEqual([C[0, i] + C[i, 4] for i in (1, 2, 3)], [29, 30, 30])
        self.assertEqual(certify(ranks, trace, 2).threshold, Fraction(1))
        self.assertTrue(certify(ranks, trace, 1).holds)
        self.assertFalse(certify(ranks, trace, 2).holds)
        self.assertEqual(partition(ranks, trace, 2, 2).cost, 29)

    def test_empty_interval_is_excluded(self):
        cert = certify([1, 2], [[1, 1]], 100)
        self.assertIsNone(cert.threshold)
        self.assertTrue(cert.holds)

    def test_binary_traces(self):
        trials = Counter()
        for n in range(1, 6):
            ranks = list(range(1, n + 1))
            for trace in combinations_with_replacement(product((0, 1), repeat=n), 2):
                for launch in (0, 1, 2, 5):
                    trials[self.check_table(ranks, trace, launch)] += 1
        print("H binary tables", dict(trials))

    def test_nonuniform_ranks_and_counts(self):
        rng = Random(427)
        for _ in range(240):
            n = rng.randint(1, 8)
            ranks = sorted(rng.sample(range(1, 97), n))
            trace = [
                [rng.choice((0, 0, 0, 1, 3, 6)) for _ in ranks]
                for _ in range(rng.randrange(10))
            ]
            self.check_table(ranks, trace, rng.randrange(301))


class TestFragments(TestCase):
    def witness(self, L, m, g, h, result):
        A = result.pages
        self.assertEqual(len(A), m)
        self.assertTrue(all(len(row) == len(L) and min(row) >= 0 for row in A))
        self.assertEqual(tuple(map(sum, zip(*A))), tuple(L))
        counts = [sum(v > 0 for v in col) for col in zip(*A)]
        times = [
            sum(v + (g if d == 1 else h) for v, d in zip(row, counts) if v) for row in A
        ]
        self.assertEqual(max(times), result.peak)
        self.assertEqual(sum(x for x in counts if x > 1), result.writes)

    def verify_case(self, rows, m, g, h):
        attainable = set(scores(rows, m, g, h))
        ans = schedule(rows, m, g, h)
        self.witness(rows, m, g, h, ans)
        self.assertEqual((ans.peak, ans.writes), min(attainable))
        count = 0
        for T in range(0, sum(rows) + g * len(rows) + 1):
            count += 1
            want = min((w for peak, w in attainable if peak <= T), default=None)
            result = at_limit(rows, m, g, h, T)
            if want is None:
                self.assertIsNone(result)
            else:
                self.assertIsNotNone(result)
                self.witness(rows, m, g, h, result)
                self.assertLessEqual(result.peak, T)
                self.assertEqual(result.writes, want)
        return count

    def test_complete_small_grid(self):
        trials = limits = 0
        for n in range(1, 5):
            for L in combinations_with_replacement(range(1, 5), n):
                for m in (1, 2, 3):
                    for h in range(4):
                        for g in range(h + 1):
                            limits += self.verify_case(L, m, g, h)
                            trials += 1
        print("D grid instances", trials, "thresholds", limits)

    def test_larger_setups(self):
        rng = Random(641)
        for _ in range(100):
            L = [rng.randint(1, 5) for _ in range(rng.randint(1, 4))]
            h = rng.randint(2, 10)
            self.verify_case(L, rng.randint(1, 3), rng.randrange(h + 1), h)

    def test_two_prices_change_the_layout(self):
        a = schedule([4, 4, 4], 2, 1, 3)
        b = schedule([4, 4, 4], 2, 3, 3)
        self.assertEqual((a.peak, a.writes), (10, 0))
        self.assertEqual((b.peak, b.writes), (12, 2))

    def test_charges(self):
        with self.assertRaises(ValueError):
            schedule([6, 2], 2, 4, 2)
        self.assertIsNone(at_limit([1, 2], 1, 0, 2, 0))


if __name__ == "__main__":
    main()
