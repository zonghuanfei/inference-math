# Exact loss and local repair for set-valued expert requests

## Timing and continuation values

Let $A_t$ be the concurrent demand at event $t$, for $0\le t<n$. The eligible pool $P_t$ is available just **before** choosing up to $C_t$ residents $S_t$ for that event. The number of hits is $h_t=|S_t\cap A_t|$. Then $P_{t+1}=S_t\cup A_t$. The removed set is $D_t=P_t\setminus S_t$. In the public interface, the retention decision after event $t-1$ supplies $S_t$ and its budget. We take $P_0=\varnothing$. Equal costs, a fixed request sequence and optional admission are essential.

Write $V_t(P)$ for the maximum future hits from pool $P$, including event $t$. Write $U(t,j)=\bigcup_{q=t}^{j-1}A_q$ for the half-open prefix union. Set $b_{n,n}=0$. For $t<n$ define

$$
b_{t,j}=b_{t+1,j}+|A_t\cap U(t+1,j)|\quad(j>t),\qquad
b_{t,t}=C_t+\min_{j>t} b_{t,j}.
$$

Then

$$
V_t(P)=\min_{t\le j\le n}\{b_{t,j}+|P\cap U(t,j)|\}.
$$

**Derivation.** This holds at the terminal boundary. Substitute the continuation expression into the one-step maximization over $S\subseteq P$, $|S|\le C_t$. For every later boundary, the relevant identity is

$$
|S\cap A_t|+|(S\cup A_t)\cap U(t+1,j)|
=|A_t\cap U(t+1,j)|+|S\cap U(t,j)|.
$$

The prefix unions are nested. Select the first $C_t$ available experts in order of next use, or all if fewer are available. This single choice attains all prefix upper bounds $\min(C_t,|P\cap U(t,j)|)$ at once. Splitting this inner minimum yields the stated empty boundary and all later terms. No probabilistic assumption on the route sequence is required.

## Exact credit assignment

For one decision suppress $t$. Put $F_j(P)=b_j+|P\cap U_j|$, $s_j=F_j(P)-V(P)$. Then

$$
r=V(P)-V(P\setminus D)=\max_j\bigl(|D\cap U_j|-s_j\bigr).
$$

Removing one item costs a hit exactly when it occurs in at least one minimizing prefix of $F(P)$, equivalently before the last minimizing boundary. Removing a group need not have additive cost. The sum of the individual prices cannot exceed the joint price, since the last minimizing boundary contains every individually costly deletion.

As $|S_t|\le C_t$, keeping the entire $S_t$ is feasible and weakly dominates any subset. Thus $V_t(S_t)=h_t+V_{t+1}(P_{t+1})$. Summing the gaps telescopes to $V_0(\varnothing)-\sum_t h_t$, the exact excess misses. This is an accounting identity relative to optimal continuation. It does not assert that changing a specific decision and resuming an arbitrary heuristic realizes this many saved loads.

## All useful one-for-one exchanges

Use the minimizing boundaries of **$F(S)$**, which may differ from those of $F(P)$. Let the first and last be $L$ and $R$. A swap removing $e\in S$ and restoring $f\in D$ gains one precisely when

$$
f\in U(t,L),\qquad e\notin U(t,R).
$$

Indeed every minimizing term has to gain one. Conversely these inequalities mean that every such term gains one. The restored expert occurs earlier than the removed one, so no other term decreases. Integrality proves the gain. Two scalars therefore describe the complete Cartesian product of improving single swaps, without separately replaying every pair.

## Minimum local repair and the full budget curve

Suppose $|S|=C$ and $D=P\setminus S$. Put $v=V(S)$ and $r=V(P)-v$. With a budget of $B$ swaps the best attainable value is $v+\min(B,r)$. A single swap can change any term by at most one, and the unrestricted value is an upper bound. To attain it choose $k=\min(B,r)$, take the $k$ earliest rejected items and remove the $k$ latest selected items, using arbitrary tie breaks.

For a prefix, let $a_j=|S\cap U_j|$ and $d_j=|D\cap U_j|$. The new selected count is

$$
a'_j=a_j+\min(k,d_j)-\max(0,k-(C-a_j)).
$$

Pick a tight boundary $q$ for $S$. There $d_q\ge r$ and $C-a_q\ge r$ since $v+r\le b_q+\min(C,a_q+d_q)$. This also supplies enough items for both sides. Earlier prefixes have $C-a_j\ge r$, so the count becomes $\min(a_j+k,a_j+d_j)$. Later prefixes have $d_j\ge r$, so it becomes $\min(a_j+k,C)$. In either case $b_j+a'_j\ge v+k$, with equality at $q$. Therefore exactly $r$ swaps suffice and fewer are impossible. When $|P|<C$ and every available item is kept, the gap is already zero.

## Computing all decisions

Scan backward. For $j>t$ the bare curve $b$ receives one suffix increment per requested item whose next occurrence after $t$ is before $j$. If $G_{t+1}(j)=F_{t+1,j}(P_{t+1})$, then the conditioned curve for $S_t$ is $G_{t+1}(j)+h_t$. To obtain the curve for $P_t$, add one suffix increment for each discarded item whose next occurrence at or after $t$ is before $j$. Both curves receive a new point at $t$ with value $b_{t,t}$. A common offset absorbs the hit count. Two range-minimum trees support these operations in $O((n+\sum_t(|A_t|+|D_t|))\log(n+1))$ time with compact event lists. Padded arrays also require scanning their padding. Working storage is $O(n+E)$ for an expert universe of size $E$, excluding inputs and returned certificates.

For the scan implementation, if $J$ is the **latest** minimizer of the bare curve, every $j>J$ has strictly larger bare cost and a superset prefix. It is dominated for every possible eligible pool. Further backward steps add nondecreasing increments to old boundaries, preserving that strict inequality. Dropping the suffix after $J$ therefore preserves all minima and their first and last witnesses. The scan takes time proportional to the surviving lengths plus the input size. Its worst case is quadratic. The standalone implementation switches to the tree computation if a work budget is exceeded. A trace with a repeating request set that always fits is a reproducible case where no pruning occurs.

## Scope of verification and related ideas

[Prefix.lean](Prefix.lean) checks eight integer lemmas about splitting the capacity bound, domination, joint loss, single deletion, pruning, improving swaps and the two sides of the repair bound. It assumes the prefix-count hypotheses. The set identity, nesting from a trace, implementation correctness and timing measurements are outside that formalization. The standalone randomized test performs independent exhaustive continuation search on small instances.

Farthest-next-use selection, work functions, nested constraints, telescoping and range-minimum trees are established ideas. See [Koutsoupias and Papadimitriou](https://www.cs.ox.ac.uk/people/elias.koutsoupias/Personal/Papers/paper-kp00.pdf), [layer partitions and paging implementations, chapter 7](https://madalgo.au.dk/fileadmin/madalgo/OA_PDF_s/T49.pdf), [Parrot](https://proceedings.mlr.press/v119/liu20f.html) and [Learning Relaxed Belady](https://www.cs.princeton.edu/~wlloyd/papers/lrb-nsdi20.pdf). The research question is the joint utility of exact group-loss attribution, compact local repair witnesses and safe trace pruning under this event model. Priority over all equivalent formulations remains open.
