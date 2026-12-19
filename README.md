# Inference Math

**Huanfei Zong (宗焕斐)** · Core package v0.2.0 · Python 3.10+ · No core runtime dependencies

When can a scheduler safely remove a full fragment from a long job? How much can a mixed-rank planner infer from aggregate activity counts? This repository pairs each question with a mathematical model, an exact result, a Python implementation and independent checks.

## Expert cache diagnostics

Which cache decisions caused extra expert loads? The [standalone diagnostic](expert-cache-diagnostic/README.md) compares a completed request trace with the offline optimum under equal load costs. It attributes the excess misses to individual decisions, including losses that appear only when several experts are dropped together. For a full cache, it also finds a minimum set of swaps to repair one decision assuming optimal choices thereafter.

[Python implementation](expert-cache-diagnostic/prefix_audit.py) · [Derivation](expert-cache-diagnostic/PROOF.md) · [Eight Lean lemmas](expert-cache-diagnostic/Prefix.lean) · [Tests](expert-cache-diagnostic/test_prefix.py)

This tool runs offline and requires NumPy and Numba. It is separate from the installable core package. From the repository root, run `python expert-cache-diagnostic/test_prefix.py` with those dependencies installed.

## Scheduling and grouping in the core package

| Problem | Original result in [v0.1.0](https://github.com/zonghuanfei/inference-math/tree/v0.1.0) | Extension in v0.2.0 |
|---|---|---|
| Split-row scheduling | [Direct writes and split costs](notes/direct-write.md) gives an exact minimum-write allocation under a load limit. [Solver](inference_math/fragments.py) | [Removing a full fragment](notes/full-fragments.md) identifies a sharp threshold for safe reduction, bounds the loss for equal setup charges and constructs a failure family for unequal charges. [Implementation](inference_math/peeling.py) |
| Mixed-rank grouping | [A trace-based Monge criterion](notes/rank-buckets.md) uses consecutive active ranks to certify when a bucket search can restrict its cuts. [Solver](inference_math/buckets.py) | [Partial row patterns](notes/margin-patterns.md) finds the maximum number of matching rows under fixed binary margins and derives a launch-price cutoff valid for every compatible trace. [Implementation](inference_math/pattern.py) |

The earlier public API remains available. Run the examples from the repository root or install locally with `python -m pip install .`. Each example runs on a CPU.

## Split-row scheduling

An unsplit job writes its answer directly. Each fragment of a split job produces an intermediate write. The scheduler first minimizes the maximum worker load, then minimizes writes at that load.

~~~python
from inference_math import at_limit, max_defect, peel, schedule

s = schedule([4, 4, 4], workers=2, direct=1, split=3)
assert (s.peak, s.writes) == (10, 0)
assert tuple(map(sum, zip(*s.pages))) == (4, 4, 4)

jobs = [41, 1, 1, 1]
short, left, full = peel(jobs, workers=5, T=12, g=1, h=2)
assert (short, left, full) == ((21, 1, 1, 1), 3, (2, 0, 0, 0))
tail = at_limit(short, left, direct=1, split=2, limit=12)
original = at_limit(jobs, 5, direct=1, split=2, limit=12)
assert tail.writes + sum(full) == original.writes == 5
assert max_defect(2, 4) == 0
assert max_defect(2, 5) == 1
~~~

At a fixed limit $T$, each dedicated worker handles $T-h$ data units. Let $q$ be the minimum number of pieces the distinguished job needs **after** removing one such piece. The job must still require splitting. If at most $2q$ other jobs can share a worker with a split unit, the reduction preserves feasibility and changes optimal writes by exactly one. With $2q+1$ eligible jobs, feasibility can already fail. The note distinguishes this result from the worst-case write defect for equal setup charges.

The reference scheduler uses exponential subset search. Start with a handful of jobs. Recompute the reduction whenever the load limit changes.

## Mixed-rank grouping

With a full batch trace, the planner can test the Monge inequalities directly through active-neighbor counts. The four-rank example below exhibits a strict reversal of the optimal cut. Searching all predecessors recovers cost 29.

~~~python
from inference_math import partition

trace = [[0, 1, 0, 1], [0, 1, 0, 1], [1, 0, 1, 0]]
p = partition([1, 2, 3, 4], trace, launch=2, max_buckets=2)
assert p.certificate.threshold == 1
assert not p.certificate.holds
assert p.intervals == ((0, 1), (1, 4))
assert p.cost == 29
~~~

With only row and column sums, ask how many rows could match a partial pattern. Here the pattern requires ones in columns 0 and 2 and a zero in column 1. Sorting the rows by degree makes the possible starts of a consecutive marked block an interval.

~~~python
from inference_math import Pattern, universal_cutoff

rows = [2, 3, 4, 4]
columns = [3, 1, 4, 1, 4]
p = Pattern(rows, columns, ones=[0, 2], zeros=[1])
assert p.maximum() == 2
assert p.starts(2) == (1, 1)
assert universal_cutoff([4, 8, 16, 32, 64], rows, columns) == 12
~~~

Starts are zero-based and the two reported endpoints are inclusive. The cutoff guarantees the Monge inequalities for every compatible activity matrix under the multiplicity assumptions in the note.

## Verify the results

Run with Python assertions enabled.

~~~sh
python -m unittest discover -s tests -v
~~~

- [Original checks](tests/test_claims.py) enumerate 2,852 binary trace and price cases and 2,070 scheduling instances across 25,590 fixed load limits.
- [Fragment checks](tests/test_peeling.py) compare 44,240 allocation pairs and check 768 members of the sharp families.
- [Pattern checks](tests/test_pattern.py) cover 51,696 margin-pattern combinations and 2,000 larger cut tables. [Independent flow checks](tests/test_subsets.py) examine 32,504 choices of marked rows across 360 cases.
- [Integration checks](tests/test_integration.py) reconstruct full schedules from reduced instances and compare the margin-only certificate with thresholds computed directly from traces.

The notes give the proofs and distinguish their claims from earlier results. The tests check implementations. The mathematical objectives alone do not establish hardware speedups or publication priority. Reports of equivalent results are welcome, particularly with a reference to the theorem and a mapping between its assumptions and these models.

## Machine-checked results

[Lean proofs and scope](formal/README.md) accompany the two extensions. They cover compression of matching rows, the interval property of the cut inequalities, the deletion bound, its small-count corollary and a family attaining the packing bound. The formal proofs use Lean 4.36.0 and its standard library. Lean is optional for Python users.

~~~sh
cd formal
lean -DwarningAsError=true Bounds.lean
~~~

## Attribution and reuse

Copyright © 2026 Huanfei Zong (宗焕斐).

Code, tests, configuration and code examples are available under the [MIT License](LICENSE). The original prose of the READMEs, the four core research notes and the [cache diagnostic derivation](expert-cache-diagnostic/PROOF.md) is available under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). When reusing a note, credit the author, identify the note and version, link to [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and indicate changes. Cited works retain their own terms. See [citation metadata](CITATION.cff).
