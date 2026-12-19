# Expert cache diagnostics

Given an atomic sequence of expert requests and an observed retention policy, find which past decisions account for the difference between its miss count and the attainable minimum. The analysis needs a completed trace. It does not predict future requests at serving time.

## Quick check

Use Python 3.12, NumPy 1.26 and Numba 0.59, or a compatible environment. No GPU or model weights are required.

```sh
python test_prefix.py
lean Prefix.lean
```

The optional Lean check uses Lean 4.36.0 with Std. The test script exercises examples, infeasible traces, 1,250 randomized trajectories with independently enumerated optima and the exact fallback.

```python
from prefix_audit import analyze

result = analyze(
    events=[[0, 1, 2, 3], [0, 1, 2]],
    retained=[[0, 3], [0, 1]],
    capacity=2,
)
print(result["losses"])             # [1, 0]
print(result["single_losses"])      # [0, 0]
print(result["certificates"][0])
# {'gainful_in': [1, 2], 'gainful_out': [3], 'minimum_repair': [(3, 1)]}
```

Here four equal-size experts are available after the first event. Three will be called together. Removing either 1 or 2 from the candidate pool leaves enough useful choices, yet removing both forces one extra load. A swap of 3 for either 1 or 2 avoids it.

## Contract

- Start with an empty cache. Each event is an unordered set of distinct integer expert IDs from 0 through 255. A demand for a missing expert costs one load. A separate transient workspace is available to serve misses. No prefetch, anticipation by the observed policy, or compulsory admission is needed.
- Each post-event retention set must be a subset of the previous residents union the current demand. A fixed capacity or a list of post-event capacities is accepted. The observed cache may leave space unused. The offline comparator may choose any feasible retention set. The input limit is 3,000,000 events. Memory availability can impose a smaller limit.
- All misses include the first event. Its loads are unavoidable from a cold start. The loss attributed to decision t is measured after that event, with optimal decisions thereafter. The last decision has zero loss.
- The sum of losses is the observed miss count minus the optimal miss count. Each entry of single_losses sums losses from deleting each rejected candidate alone. The difference is the portion that only appears under joint deletion.
- Each pair from gainful_out × gainful_in, in that order, improves optimal continuation by one hit when used alone. The listed minimum repair contains a simultaneous set of (remove, add) swaps. Other combinations of individually good swaps need not be jointly optimal. For a deliberately underfilled cache this repair field is None. A set of changes at one event can alter later choices. Do not concatenate the local repairs.
- The numerical core uses an exact dominance cutoff. If the accumulated scan exceeds a budget proportional to the padded trace size times log length, it restarts with the range-minimum algorithm. The bound concerns the numerical core. Python validation, set construction, serialization and optional witness enumeration have separate costs.

See [the derivation](PROOF.md) for the formal model and the scope of the Lean checks.
