# A direct-write discount in an exact split-row scheduler

Huanfei Zong (宗焕斐) · Research note D · December 19, 2026

## Model

One attention head has $n$ independent rows. Row $i$ has $L_i\ge1$ integer pages to divide across at most $m$ identical workers. Every positive entry in the worker-by-row allocation matrix is one fragment. Each column sums to its row length. A worker processes its fragments sequentially. Contiguous page ranges can be recovered by assigning each row's fragments in worker order.

An unsplit row of length $x$ costs $x+g$ and writes its final answer directly. If a row uses at least two workers, **every** fragment of size $x$ costs $x+h$ and writes one intermediate state. All quantities are integers with $0\le g\le h$. For a peak load limit $T$, the objective is to minimize the number of intermediate writes. The outer optimization first minimizes the peak and then the writes.

The extra cost of reduction across heads, worker heterogeneity, memory interference, and hardware timing are outside this model. The distinction between the two charges is essential to the proposed specialization.

## Group price

Write $W(S)=\sum_{i\in S}(L_i+g)$. A group comprises a nonempty row set $S$ and $k$ workers. For $k=1$, the group is allowed when $W(S)\le T$ and has price 0.

For $k>1$ require $T\ge h+1$. Choose a subset $U\subseteq S$ packable whole into $k$ bins, each of capacity $T-h-1$, using sizes $L_i+g$. Let $r=|S\setminus U|$. Allow the group if

$$
W(S)+r(h-g)-h\le k(T-h). \tag{1}
$$

Its price is $r+k-1$. We allow $r=0$ as a potentially loose upper bound. These groups need not be connected when realized.

**Proposition D.** The minimum number of writes under limit $T$ equals the least sum of these group prices over all partitions of the rows with total worker count at most $m$. An empty feasible set on either side means infeasibility. For each fixed pair $(S,k)$ it suffices to test a maximum-cardinality packable $U$.

### From any allocation to group prices

Form the bipartite support graph whose vertices are rows and used workers. Positive entries are edges. Treat each connected component separately. A component using one worker consists of direct rows and meets the single-worker rule.

Consider a component with $k>1$ workers. Let $U$ be its degree-one rows. Every worker must touch a split row, since a worker adjacent only to degree-one rows cannot reach another worker. One positive split fragment costs at least $1+h$. The direct rows on each worker therefore occupy at most $T-h-1$.

A connected graph on $|S|+k$ vertices has at least $|S|+k-1$ edges. Subtracting the $|U|$ direct edges leaves at least $r+k-1$ charged writes. Their setup cost gives

$$
kT\ge\sum_{i\in S} L_i+g|U|+h(r+k-1).
$$

This is (1). The resulting partition has total group price at most the true number of writes.

### From any allowed group to a schedule

First pack $U$ whole. Let $d_j$ be the direct load on worker $j$. Lay out $k$ consecutive strips of lengths $T-h-d_j\ge 1$. If $r=0$ the direct allocation is already feasible. Otherwise place the remaining rows, in any order, in one line with exactly $h$ empty positions **between** successive rows. They fit because (1) is equivalent to

$$
\sum_{i\in S\setminus U}L_i+(r-1)h\le\sum_{j=1}^{k}(T-h-d_j).
$$

Cut the line at the strip boundaries. A strip meeting $t\ge1$ data intervals contains at least $t-1$ complete internal gaps. Those gaps supply $(t-1)h$ setup units, and the $h$ set aside from that worker supplies the last charge. A boundary inside a gap creates no fragment. A residual row wholly inside a strip costs at most the amount reserved for it because $g\le h$. Thus every load is at most $T$.

There were $r$ data intervals and each of the $k-1$ boundaries creates at most one additional fragment. Only split-row fragments write intermediate states. The realized number of writes is consequently at most $r+k-1$. Combining the groups yields an allocation no more expensive than its group price. The two inequalities prove equality of the optima, even if a constructed group separates into several components. Finally, increasing $|U|$ cannot increase the left side of (1) or the group price. This proves the cardinality reduction. ∎

## Exact reference algorithm

The [implementation](../inference_math/fragments.py) uses subsets indexed by bit masks. For fixed $T$ it first solves the whole-row packing subproblem. For each subset it stores the lexicographically smallest pair of bins opened and load in the last bin. Try every row as the last addition, appending it if it fits or starting a new bin. Rows larger than a bin cannot be taken whole.

For any fixed next row this append operation preserves lexicographic order. If a better state opens one new bin and ties the worse state in bin count, the new bin contains only the new row. Its load is no larger than the competing last load. Within a fixed row order, filling the current bin until the next item does not fit minimizes the number of consecutive bins, since each boundary is as far right as possible. Every feasible packing induces such an order by listing bins consecutively. Optimizing over last additions therefore finds the minimum bin count, with valid backtracking.

If a subset cannot be packed in $k$ bins, a largest packable subset must omit at least one item. Recursing over single deletions and memoizing gives $U$. For each remaining row mask the outer program enumerates groups containing the lowest set bit, trying all admissible worker counts and charging the optimal remainder. Every partition appears. Store predecessors to reconstruct the strips and integer allocation. For the outer peak objective use binary search, since a feasible allocation stays feasible at every higher limit.

For fixed $T$, a conservative bound is $O(3^n m^2+n2^n m)$ arithmetic operations and $O(2^n m)$ cached states, plus the output matrix. This is a small-instance reference. Integer bit operations and output storage are separate from the state count.

## Example showing the effect of the two prices

Take three four-page rows and two workers. With $g=1,h=3$, a direct placement across two workers reaches peak 10 and zero writes. Without a split, one worker must hold at least two rows. With a split, the total load is at least $12+2+6=20$. The peak cannot be smaller than 10.

With the same three rows and $g=h=3$, an all-direct placement reaches peak 14. Splitting one row evenly and appending half to each of the two other whole rows yields peak 12 and two writes. Every split solution has at least four fragments, so its total load is at least 24.

## Relation to earlier work

[Casazza and Ceselli, §4.1, equation (4.1)](https://optimization-online.org/wp-content/uploads/2015/04/4859.pdf#page=16) already use a chain-capacity inequality with a uniform overhead, including unfragmented items. When $g=h$ the aggregate inequality (1) reduces algebraically to their expression. This note assigns no priority to that case or to the graph edge count.

[Load Balancing with Item Fragmentation and More Bins than Items](https://arxiv.org/abs/2611.09267) optimizes the maximum fragment count of a bin under its balancing requirements. [KVStripe, §IV](https://arxiv.org/pdf/2612.20395#page=4) uses a proxy based on largest piece, task count and merge fan-in. Those objectives differ from peak accumulated worker load with a write exemption for whole rows.

The particular derivation recorded here couples the whole-row packing capacity $T-h-1$, the discount in (1) when $g<h$, the charge on every piece of a split row, and a constructive proof attaining the partition optimum.

[Independent allocation tests](../tests/test_claims.py) · [License for this note](../LICENSES/CC-BY-4.0.txt)
