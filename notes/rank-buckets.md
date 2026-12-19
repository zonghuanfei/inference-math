# When can a mixed-rank bucket planner restrict its search?

Huanfei Zong (宗焕斐) · Research note H · December 19, 2026

## Problem

Take strictly increasing positive integer ranks $r_0,\ldots,r_{n-1}$. A recorded workload has nonnegative integer row counts $t_{bi}$ for batch $b$ and rank index $i$. A fixed partition covers these indices with at most $K$ nonempty contiguous buckets. Every index in bucket $[i,j)$ executes at rank $r_{j-1}$. Each batch with any work in that bucket incurs one charge $\lambda\geq 0$.

Set $W_i=\sum_b t_{bi}$. The cost table on **nonempty** intervals is

$$
C(i,j)=r_{j-1}\sum_{s=i}^{j-1}W_s+
\lambda \sum_b {\bf 1}\left[\sum_{s=i}^{j-1}t_{bs}>0\right].
$$

This model prices padded arithmetic and active launches. It assumes the bucket endpoints are shared across batches and only the upper rank of each bucket is materialized. Counted work need not be proportional to measured latency.

## A trace statistic

For each batch list its active rank indices in increasing order. Let $A_{ij}$ count how often $i$ is immediately followed by $j$ in these lists. A batch active at indices 0, 2 and 5 contributes to $A_{02}$ and $A_{25}$ only. Row multiplicity affects $W$ separately.

**Proposition H.** For $0\le i$, $i+2\le j<n$, the signed adjacent difference is

$$
C(i,j)+C(i+1,j+1)-C(i,j+1)-C(i+1,j)
=\lambda A_{ij}-W_i(r_j-r_{j-1}).
$$

Consequently the cost is Monge on its feasible triangular domain exactly when

$$
\lambda \le \lambda_* =
\min_{\substack{j\ge i+2\\A_{ij}>0}}
\frac{W_i(r_j-r_{j-1})}{A_{ij}},
$$

where a minimum over no pairs is infinity. This cutoff certifies the Monge property. It is not a necessary condition for every particular optimization instance to have monotone minimizing cuts.

**Proof.** In the arithmetic term every weight except $W_i$ cancels. The two prices for $W_i$ are $r_{j-1}$ and $r_j$ with opposite signs. For a single batch, activity strictly between $i$ and $j$ makes all four launch indicators equal to one. Otherwise write $x,y$ for the two endpoint indicators. The difference of the four indicators is $x+y-(x\lor y)=xy$. Summing gives the identity.

For $a<b<c<d$, sum the adjacent differences over row starts $a$ through $b-1$ and column ends $c$ through $d-1$. All terms are defined because $b<c$. The telescoping sum equals $C(a,c)+C(b,d)-C(a,d)-C(b,c)$. Thus nonpositive adjacent differences are sufficient. They are necessary by taking a single cell. Pairs with $j=i+1$ would require the undefined interval $[i+1,i+1)$ and impose no condition. Rearranging the remaining inequalities proves the cutoff. ∎

## Using the certificate

Let $D_k(j)$ be the minimum cost for the first $j$ ranks using exactly $k$ buckets. Initialize $D_0(0)=0$ and all other initial states to infinity. For $1\le k\le j$ use

$$
D_k(j)=\min_{k-1\le i<j}\{D_{k-1}(i)+C(i,j)\}.
$$

Take the minimum over $1\le k\le\min(K,n)$ at $j=n$. The implementation breaks cost ties in favor of fewer buckets, then smaller predecessor indices within each layer.

Adding row constants $D_{k-1}(i)$ preserves all defined Monge inequalities. Suppose the leftmost minimizer at an earlier column were $b$, and at a later one $a<b$. Both rows are feasible at both columns. At the earlier column $b$ strictly beats $a$, and at the later column $a$ weakly beats $b$. Adding the comparisons contradicts the Monge inequality. Therefore the leftmost minimizing row is nondecreasing. The certified branch applies divide and conquer. The fallback scans all predecessors. Both branches use the same objective.

[The implementation](../inference_math/buckets.py) builds the certificate from active lists. For $B$ dense batches and $P$ distinct active-neighbor pairs, reading entries and accumulating the counts takes expected $O(Bn+P)$ dictionary work. Sorting the returned violation list costs an additional $O(v\log(v+1))$ for $v$ witnesses. No dense cost table is needed for certification alone.

For the solver, adding index $i$ to $[i+1,j)$ activates exactly the batches containing $i$ minus those with a next active rank before $j$. A running sum of $A_{i,s}$ gives this correction, so constructing all costs takes $O(n^2)$ further work. For $k'=\min(K,n)$, the search takes $O(k'n\log(n+1))$ when certified and $O(k'n^2)$ otherwise. The dense table and predecessor records occupy $O(n^2+k'n)$ space. These bounds count arithmetic operations on integer inputs.

## Four ranks suffice for a strict reversal

Use ranks $(1,2,3,4)$, launch charge 2 and three batches.

| Batch | Rank 1 | Rank 2 | Rank 3 | Rank 4 |
|---|---:|---:|---:|---:|
| 1 | 0 | 1 | 0 | 1 |
| 2 | 0 | 1 | 0 | 1 |
| 3 | 1 | 0 | 1 | 0 |

Here $A_{02}=1$, $A_{13}=2$ and $\lambda_*=1$. For exactly two buckets, the table gives total costs by the number of ranks in the first bucket.

| Prefix length | Cut 1 | Cut 2 | Cut 3 | Unique best cut |
|---|---:|---:|---:|---:|
| 3 | 18 | 17 | — | 2 |
| 4 | 29 | 30 | 30 | 1 |

A search that uses the optimum at length 3 to exclude cut 1 at length 4 misses the optimum. A single bucket for all four ranks also costs 30. The fallback returns 29. This is the smallest possible number of ranks for a strict decrease of the two-bucket predecessor, since length 2 admits only cut 1.

## Scope and earlier results

[TOPPINGS](https://cse.hkust.edu.hk/~weiwa/papers/toppings-atc25.pdf) studies rank-aware serving. [LoRazor](https://arxiv.org/abs/2611.10049) describes graph selection for row buckets. [Colored range queries](https://users.dcc.uchile.cl/~gnavarro/ps/tcs12.3.pdf) exploit occurrence links. [Core-Sparse Monge Matrix Multiplication, Definition 2.5](https://arxiv.org/pdf/2408.04613#page=5) gives the standard density-matrix construction, with the opposite sign convention.

The specific derivation recorded here is the active-neighbor formula for this two-term cost, the cutoff restricted to valid intervals, and the strict reversal above. The general Monge criterion, divide-and-conquer search, and rank-aware batching are established methods.

[Verification](../tests/test_claims.py) · [License for this note](../LICENSES/CC-BY-4.0.txt)
