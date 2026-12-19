# Repeated partial row patterns with prescribed binary margins

Huanfei Zong (宗焕斐) · Research note · 19 December 2026

This note extends the [trace-based criterion](rank-buckets.md) to the case where only activity margins are available.

## Problem

A binary matrix has $n$ rows with prescribed sums $r_i$ and $m$ columns with prescribed sums $s_j$. Assume the margins are realizable. Fix disjoint column sets $P,Z$. A row matches when every column in $P$ is one and every column in $Z$ is zero. Its entries outside $P\cup Z$ are unrestricted. How many rows can match simultaneously, maximizing over matrices with those margins?

For example, take row sums $(2,3,4,4)$, column sums $(3,1,4,1,4)$ and the pattern $101**$. Each column by itself permits at least three matches. Only two matches can occur together. After sorting rows by sum, the only possible consecutive pair is the middle one. One realization is

~~~text
00101
10101
10111
11101
~~~

The first row must use its two ones on the two columns of sum four. Each other row needs column one. The unique one in the second column must therefore appear on a row of sum four.

## Two interval properties

Sort the rows by nondecreasing $r_i$, fixing any order within ties. Let $p=|P|$, $b=|P\cup Z|$, and $f=m-b$. A marked row is required to match, but unmarked rows may match too. Only rows of degrees in $[p,p+f]$ may be marked.

**Theorem.** Fix $t\ge1$. If any $t$ rows can be marked, some $t$ consecutive rows can be marked in a possibly different realization. Moreover, the starts of all feasible consecutive blocks of length $t$ form a single integer interval, possibly empty.

### A consecutive block suffices

In a feasible marking let $a,c$ be its outermost marked rows. If an unmarked $z$ lies strictly between them, let $s$ count its ones inside $P\cup Z$.

If $s\ge p$, exchange its entire inside pattern with that of $c$. Row $z$ now needs $s-p$ additional outside ones and $c$ must give up that many. Before the exchange, the difference in their outside counts was

$$
(r_c-p)-(r_z-s)\ge s-p.
$$

At least $s-p$ outside columns therefore contain a one in $c$ and a zero in $z$. Exchange these entries. Row $z$ now matches and all margins are restored. Replace the mark on $c$ by a mark on $z$.

If $s<p$, exchange inside patterns with $a$ instead. Now $z$ gives $p-s$ outside ones to $a$, possible since $(r_z-s)-(r_a-p)\ge p-s$. Either replacement strictly shortens the distance between the outermost marks, proving the first assertion.

### A feasibility criterion for a fixed block

For a block $M$ of length $t$ with eligible degrees, subtract $t$ from the demands of columns in $P$. Keep all other column demands. Reject negative demands. Denote by $B(c)$ the sum of the $c$ largest adjusted demands inside $P\cup Z$, and by $O(u)$ the sum of the $u$ largest outside demands. The following inequalities are necessary and sufficient for this block to be feasible, for all $0\le c\le b$ and $0\le u\le f$.

$$
B(c)+O(u)
\le\sum_{i\notin M}\min(r_i,c+u)+\sum_{i\in M}\min(r_i-p,u).
\tag{1}
$$

To see this, supply a source-to-column arc of capacity equal to each adjusted demand. Connect each column to its available rows by unit arcs, then each row to a sink with its residual row capacity. Unmarked rows see every column. Marked rows see only outside columns. The total adjusted demand equals the total residual row capacity. For a fixed source-side column set, minimizing the cut over the placement of each row contributes the lesser of its residual capacity and its number of arcs from those columns. Each pair of column counts has its largest possible demand at the sorted prefixes. Thus (1) is exactly the cut test. Integral max flow constructs a completion.

### Feasible starts have no holes

Relative to the all-unmarked sum in (1), the capacity lost by marking a row of degree $r$ is

$$
\ell_{c,u}(r)=\min(r,c+u)-\min(r-p,u).
$$

On eligible rows this is nondecreasing in $r$ when $c\ge p$ and nonincreasing when $c\le p$. Indeed the two functions change slope at $c+u$ and $p+u$, respectively. At equality the loss is the constant $p$.

Sliding the block one row to the right replaces a smaller degree by a weakly larger one. Thus constraints with $c\le p$ impose only lower bounds on the start, and those with $c\ge p$ impose only upper bounds. Equality constraints at $c=p$ can also rule out every start. Their intersection with the eligible range is an interval. This proves the second assertion. ∎

## Algorithm

For a fixed $t$, use two binary searches to find the endpoints. Feasibility of at least $t$ matches is monotone in $t$, since a mark may be dropped. An outer binary search finds the maximum.

There is no need to scan the full cut table at each probe. Define $A(v)=\sum_{i\notin M}\min(r_i,v)$. The slack in (1) has the form $A(c+u)+F(u)-B(c)$ with $F(u)=\sum_{i\in M}\min(r_i-p,u)-O(u)$. Concavity of $A$ gives a nonpositive adjacent mixed difference. Hence the slack table is Monge and its leftmost row minimizers are nondecreasing. Search each of the two rectangles separated by $c=p$ for a negative value.

[pattern.py](../inference_math/pattern.py) uses elementary divide and conquer. After sorting and prefix preprocessing, a probe takes $O((m+1)\log(m+2))$ arithmetic operations. The full one-pattern search takes

$$
O\big((n+m+1)\log(n+m+2)+(m+1)\log(m+2)\log^2(n+2)\big)
$$

operations and $O(n+m+1)$ auxiliary space. This counts arithmetic on margin sums as unit cost. A linear-time totally monotone matrix search can replace the divide-and-conquer step. The public function returning a cutoff below repeats a one-pattern search for each eligible column pair.

## Application to mixed-rank grouping

Suppose columns are increasing positive ranks $\rho_i$. Each row represents one batch. The binary matrix records which ranks occur, and $W_i$ is the total number of requests of rank $i$. For a positive column count $s_i$, allow arbitrary positive integer multiplicities on its $s_i$ active entries with sum $W_i\ge s_i$. A zero column must have weight zero. No batch total other than its number of distinct active ranks is imposed.

A nonempty interval $[i,j)$ has cost equal to $\rho_{j-1}$ times its total request count plus $\lambda$ per batch that uses the interval. For $j\ge i+2$ its adjacent mixed difference is

$$
C(i,j)+C(i+1,j+1)-C(i,j+1)-C(i+1,j)
=\lambda A_{ij}-W_i(\rho_j-\rho_{j-1}),
$$

where $A_{ij}$ counts rows with ones at $i,j$ and zeros strictly between them. The arithmetic terms telescope. For the launch term, any active interior column cancels all four indicators. Otherwise only simultaneous endpoint activity survives. This is the trace identity from the [rank-bucket note](rank-buckets.md).

Let $M_{ij}$ be the maximum computed by the theorem for this partial pattern. The exact upper endpoint of nonnegative launch prices guaranteeing Monge inequalities for **every** compatible trace is

$$
\lambda_{\rm safe}=\min_{j\ge i+2,\ M_{ij}>0}
\frac{W_i(\rho_j-\rho_{j-1})}{M_{ij}}.
$$

An empty minimum is infinity. Sufficiency follows from the identity and telescoping adjacent inequalities. Necessity uses a realization attaining the one pair that violates the threshold. Positive multiplicities can be assigned independently within each column. Simultaneous attainment of every pair maximum is unnecessary.

For the opening margins and ranks $(4,8,16,32,64)$ with unit multiplicities, the exact threshold is 12. Bounding the first pattern by its column counts alone gives 8. See the [independent enumeration](../tests/test_pattern.py).

## Relation to existing results

[Ryser](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/combinatorial-properties-of-matrices-of-zeros-and-ones/4BE766CCFDF1704C196AA182C0C5EC88) treats binary margins and interchanges. [Fulkerson](https://doi.org/10.4153/CJM-1959-045-1) gives the network-flow feasibility framework. [Aggarwal et al.](https://hcsoso.github.io/teaching/topology-f21/papers/SMAWK.pdf) give classical matrix-search techniques. This note uses those tools. The specific statements to compare with prior work are the consecutive marking and interval of feasible starts for a mixed partial pattern, and the resulting exact margin-only certificate. [Chen](https://arxiv.org/abs/2611.34733) addresses sparse violations of adjacent Monge inequalities for optimization given a cost array. That objective differs from certifying all traces compatible with specified margins.

[Lean proof coverage](../formal/README.md) · [CC BY 4.0](../LICENSES/CC-BY-4.0.txt)
