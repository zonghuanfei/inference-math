# Lean proofs for Inference Math

[Bounds.lean](Bounds.lean) checks five named statements used by the two v0.2.0 extensions. The file imports Std and has no Mathlib dependency. The adjacent lean-toolchain file pins Lean 4.36.0 for users of elan.

From this directory, run

~~~sh
lean -DwarningAsError=true Bounds.lean
~~~

Lean prints the axiom dependencies of each named theorem. The checked proofs use only the standard dependencies propext, Classical.choice and Quot.sound. See the [Lean reference on axioms](https://lean-lang.org/doc/reference/latest/Axioms/).

## Fixed binary margins

The [partial-pattern note](../notes/margin-patterns.md) allows any fixed set of required ones and zeros. Put these columns first by a common permutation. In Lean, a row has two Boolean sequences. Only the first $b$ fixed entries and $f$ free entries contribute to the stated margins. Matrices are indexed from zero and windows are half open.

- **InferenceMath.consecutive_rows** starts with a realization sorted by degree. If at least $t$ rows match, there exists a realization with the same row and column sums containing $t$ consecutive matching rows. The proof transfers ones between the free parts of two rows, checks preservation of both margins and shrinks a window.
- **InferenceMath.cut_interval** shows that the degree and capacity inequalities in equation (1) hold at every start between two passing starts. The proof works for every demand table shared by the starts. It verifies the interval property of the inequalities. Equivalence of the cut test to existence of a matrix uses the integral-flow argument in the note.

## Full-fragment removal

For the [packing lemma](../notes/full-fragments.md), items have positive integer sizes. Each bin holds a load strictly less than $C$. The assignment labels run from 0 to $k$. In Packs, every label describes a bin. In Valid, label $k$ collects deleted items and only the first $k$ bins have capacity constraints. The total size $V$ satisfies $V+qC<(k+1)C$.

- **InferenceMath.Packing.deletion_bound** proves that a packing in $k+1$ bins requiring at least $d>0$ deletions to fit into $k$ bins has $k\ge q(d+1)$ and at least $d[q(d+1)+1]$ items, for $q\ge2$. The proof minimizes the last bin's load over feasible assignments and sums the inequalities preventing moves out of that bin.
- **InferenceMath.Packing.repack** proves that at most $2q$ items under the same size bound can be repacked into $k$ bins without deleting any item.
- **InferenceMath.Packing.sharp_count** constructs uniform items attaining the deletion count bound for the packing lemma. With $k=q(d+1)$, use $d(k+1)$ items of size $k+1$ and $C=(d+1)(k+1)$. Round-robin placement needs exactly $d$ deletions to release one bin.

The scheduling argument connecting components to this packing lemma, the write-defect and infeasibility families, the flow equivalence, the cost identity, and correctness of the Python programs remain outside the Lean file. The notes supply mathematical arguments and the [Python integration tests](../tests/test_integration.py) provide independent checks.

[Repository overview](../README.md) · [Code license](../LICENSE) · [Prose license](../LICENSES/CC-BY-4.0.txt)
