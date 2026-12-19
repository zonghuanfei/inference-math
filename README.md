# Inference Math

**Huanfei Zong (宗焕斐)** · Research notes and executable proofs of concept · v0.1.0

Two small scheduling problems arise when a GPU kernel can either group work or split it. Both models have exact solutions on integer inputs. This repository contains derivations, reference code and independent enumeration tests. It requires Python 3.10 or newer and has no runtime dependencies.

## What is being contributed

| Question | Specific contribution | Proof and implementation |
|---|---|---|
| When does the trace justify pruning cuts in a mixed-rank LoRA bucket search? | An active-neighbor counting identity gives an exact launch-price cutoff for the Monge property on nonempty intervals. A four-rank trace forces a strict reversal of the best cut outside that regime. | [Research note H](notes/rank-buckets.md) · [Python](inference_math/buckets.py) |
| How should a worker divide attention rows when a whole row writes its answer directly? | An exact partition characterization for a direct setup price below the split price, with a whole-row capacity test and a constructive integer layout minimizing partial writes at a fixed peak. | [Research note D](notes/direct-write.md) · [Python](inference_math/fragments.py) |

These are the specific formulations and derivations presented here. Each note identifies existing results it uses, including the uniform-overhead packing formula and the general Monge criterion. The claims concern these mathematical models. They do not establish publication priority, GPU speedup, or performance on a particular model.

## Try both examples

Run from the repository root or install the code locally with `python -m pip install .`. No GPU or model downloads are needed.

~~~python
from inference_math import partition, schedule

trace = [
    [0, 1, 0, 1],
    [0, 1, 0, 1],
    [1, 0, 1, 0],
]
p = partition([1, 2, 3, 4], trace, launch=2, max_buckets=2)
assert p.certificate.threshold == 1
assert not p.certificate.holds
assert p.intervals == ((0, 1), (1, 4))
assert p.cost == 29

s = schedule([4, 4, 4], workers=2, direct=1, split=3)
assert (s.peak, s.writes) == (10, 0)
assert tuple(map(sum, zip(*s.pages))) == (4, 4, 4)
~~~

The first example falls back to checking every predecessor. A monotonicity assumption would miss the optimal cost of 29. In the second, sending two whole rows to one worker and the third to the other is optimal. The note shows why making both setup prices equal to three changes the answer.

## Verify the claims

~~~sh
python -m unittest discover -s tests -v
~~~

[The tests](tests/test_claims.py) evaluate bucket costs directly from batches and enumerate worker allocations independently of the proof. The small grids cover 2,852 binary workload and price combinations and 2,070 scheduling instances across 25,590 fixed load limits. Additional tests exercise nonuniform ranks and larger setup costs. The proof of each general statement is in its note.

The split-row solver uses exponential subset search. Start with a handful of rows. Both solvers use exact integer arithmetic. Inputs, units and scope are specified in the notes.

## Extending the work

A useful issue or pull request includes the smallest input that illustrates the proposed change, the expected objective and a check against an independent construction. Earlier equivalent results are welcome. Please point to a theorem or page and map its assumptions to the corresponding model here.

## Attribution and reuse

Copyright © 2026 Huanfei Zong (宗焕斐).

- The Python code, tests, configuration and code snippets are available under the [MIT License](LICENSE).
- The original prose in this README and the two research notes is available under [Creative Commons Attribution 4.0 International](LICENSES/CC-BY-4.0.txt). For reuse of the notes, credit the author, identify the note and version, link to [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and indicate any changes.
- The cited works retain their own terms. The software citation metadata is in [CITATION.cff](CITATION.cff).
