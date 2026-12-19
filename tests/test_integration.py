# SPDX-License-Identifier: MIT
"""Check that the two extensions agree with the original reference solvers."""
from itertools import product
from unittest import TestCase

from inference_math import (
    Pattern, at_limit, certify, max_defect, peel, universal_cutoff,
)
from inference_math.peeling import witness


class TestIntegration(TestCase):
    def test_reduced_schedule(self):
        for sizes, workers in [((41, 1, 1, 1), 5), ((42, 32, 3), 9),
                               ((75, 17, 1), 8), ((42, 1), 2)]:
            with self.subTest(sizes=sizes):
                direct = at_limit(sizes, workers, 1, 2, 12)
                reduced = peel(sizes, workers, 12, 1, 2)
                if reduced is None:
                    self.assertIsNone(direct)
                    continue
                short, left, full = reduced
                tail = at_limit(short, left, 1, 2, 12)
                self.assertEqual(direct is None, tail is None)
                if tail is None:
                    continue
                pages = list(tail.pages)
                for j, count in enumerate(full):
                    full_row = tuple(10 if k == j else 0 for k in range(len(sizes)))
                    pages.extend([full_row] * count)
                self.assertEqual(len(pages), workers)
                self.assertEqual(tuple(map(sum, zip(*pages))), sizes)
                self.assertEqual(tail.writes + sum(full), direct.writes)
                degree = [sum(v > 0 for v in col) for col in zip(*pages)]
                self.assertEqual(sum(v for v in degree if v > 1), direct.writes)
                for row in pages:
                    load = sum(v + (1 if d == 1 else 2) for v, d in zip(row, degree) if v)
                    self.assertLessEqual(load, 12)

    def test_unsafe_extra_row(self):
        self.assertEqual(max_defect(2, 4), 0)
        self.assertEqual(max_defect(2, 5), 1)
        self.assertEqual(max_defect(2, 14), 2)
        self.assertEqual(len(witness(2, 1, kind="failure", expanded=True)), 5)
        self.assertIsNone(at_limit([26] + [13] * 5, 4, 1, 2, 26))
        self.assertEqual(at_limit([50] + [13] * 5, 5, 1, 2, 26).writes, 5)

    def test_margin_threshold_is_attained(self):
        ranks = [4, 8, 16, 32, 64]
        trace = [[int(x) for x in s] for s in ("00101", "10101", "10111", "11101")]
        rows = list(map(sum, trace))
        columns = list(map(sum, zip(*trace)))
        p = Pattern(rows, columns, [0, 2], [1])
        self.assertEqual(p.maximum(), 2)
        self.assertEqual(p.starts(2), (1, 1))
        self.assertEqual(universal_cutoff(ranks, rows, columns), 12)
        self.assertTrue(certify(ranks, trace, 12).holds)
        self.assertFalse(certify(ranks, trace, 13).holds)

    def test_cutoff_across_compatible_traces(self):
        ranks = [4, 8, 16, 32]
        examples = {}
        for bits in product((0, 1), repeat=8):
            rows = (bits[:4], bits[4:])
            margins = tuple(map(sum, rows)), tuple(map(sum, zip(*rows)))
            threshold = certify(ranks, rows, 0).threshold
            if margins not in examples or (threshold is not None and
                    (examples[margins] is None or threshold < examples[margins])):
                examples[margins] = threshold
        for margins, true_limit in examples.items():
            self.assertEqual(universal_cutoff(ranks, *margins), true_limit)
