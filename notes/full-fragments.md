# When can one full fragment be removed?

Huanfei Zong (宗焕斐) · Research note · 19 December 2026

This note studies a preprocessing question for the [direct-write scheduler](direct-write.md).

## A small obstruction

Let the load limit be 26. A job scheduled whole pays one unit of setup. A job split across workers pays two units per piece. Five workers can handle a job of size 50 and five jobs of size 13. On each worker put a ten-unit piece and a whole job, reaching load 26. It is tempting to set aside a full piece of size 24 on its own worker and solve the residual problem of size 26 plus the five small jobs on four workers. That residual problem is infeasible. Below we give an exact boundary on when this can happen.

## Model and statements

All sizes, loads and setups are integers. Each positive entry of a worker-by-job allocation is one piece. Each column sums to its positive job size. A job supported on one worker pays $g$ extra units and incurs zero intermediate writes. Every piece of a job supported on at least two workers pays $h$ extra units and incurs one write. Assume $0\le g\le h<T$, where $T$ is the load limit per worker. Put $C=T-h$.

Fix the other jobs and let $V(L,m)$ be the minimum writes with at most $m$ workers and a distinguished job of length $L$. Infeasibility has value $+\infty$. Assume $L+g>T$ and set

$$
q=\left\lceil L/C\right\rceil,\qquad
E=\#\{i\text{ other than the distinguished job}: L_i+g\le C-1\}.
$$

Then $q\ge2$. The expanded instance has distinguished length $L+C$ and $m+1$ workers. Adding a dedicated worker gives $V(L+C,m+1)\le V(L,m)+1$.

**Theorem 1.** If $E\le2q$, then

$$
V(L+C,m+1)=V(L,m)+1.
$$

This also preserves feasibility in both directions. The bound is sharp for every $q\ge2$. With $g=1,h=2$, just $2q+1$ eligible jobs suffice for an expanded instance to be feasible while the residual instance is infeasible.

**Theorem 2.** Suppose $g=h$. Among feasible instances with the given $q$ and at most $E$ eligible jobs, the worst possible defect, allowing the capacity and other data to vary, is

$$
\max\{V(L,m)+1-V(L+C,m+1)\}
=\max\{d\in\mathbb Z_{\ge0}: d[q(d+1)+1]\le E\}.
$$

In particular, every positive step of this bound is attained with $g=h=1$. We also give finite examples attaining the same steps with $g=1,h=2$. The uniform-cost upper bound does not extend unconditionally to unequal setups.

## How much of a packing must be dropped?

**Lemma.** Items of positive integral sizes fit in $k+1$ bins of capacity $C-1$. Their total size $B$ is strictly less than $(k-q+1)C$, where $q\ge2$. If the minimum number of items to delete to fit in $k$ bins is $d>0$, then $k\ge q(d+1)$ and the original number of items is at least $d[q(d+1)+1]$.

*Proof.* In any packing into $k+1$ bins each bin holds at least $d$ items. Choose a packing whose vector of loads, sorted in decreasing order, is lexicographically greatest. Let $w$ be the smallest load. Moving any item from a lightest bin to another bin would strictly improve this vector. Consequently even the smallest item of this bin, of size at most $w/d$, does not fit elsewhere. By integrality every other load is at least $C-w/d$ and at least $w$. Thus

$$
B\ge w+k\max(w,C-w/d).
$$

If $k\le d$ the latter is at least $kC$, impossible. Otherwise it is minimized at $w=dC/(d+1)$, giving $B\ge (k+1)dC/(d+1)$. Comparing the strict upper bound gives $k+1>q(d+1)$. The item count is at least $d(k+1)$. ∎

## Proof of the bounds

Take an optimal expanded allocation if one exists. Form the bipartite support graph between workers and jobs. In the connected component containing the distinguished job, write $k+1$ for the worker count, $U$ for the set of whole jobs and $r$ for the number of split jobs. The distinguished job uses at least $q+1$ workers, so $k\ge q$. Every worker in this component touches a split job. Hence the whole loads $L_i+g$ for $i\in U$ pack into $k+1$ bins of capacity $C-1$.

Let $B$ denote their total and let $X$ be the total length of the split jobs after subtracting $C$ from the distinguished length. Connectivity gives at least $r+k$ split pieces by the edge count. Reserving one setup $h$ per worker yields

$$
B+X+(r-1)h \le kC.
$$

In particular $B\le kC-L <(k-q+1)C$. Let $d$ be the deletion number of the lemma for $U$. Its items are all among the $E$ eligible jobs. If $E\le2q$ then $d=0$.

Repack the remaining whole jobs on $k$ workers in bins of capacity $C-1$. Let their individual loads be $b_j$. Assign the $d$ deleted jobs to the residual list alongside the $r$ split jobs, with the shorter distinguished length. Arrange that list on a line with $h$ empty positions between successive jobs. It fits across consecutive strips of lengths $C-b_j$ whenever

$$
B+X+(r-1)h+d(h-g)\le kC.
$$

Indeed, dropping a whole job from the bins and inserting its data on the line costs just $h-g$ extra units. The inequality holds if $d=0$ or $g=h$. A strip touching $t\ge1$ jobs contains at least $t-1$ full internal gaps. Those gaps and the one reserved setup cover all $t$ setups. A job that happens to remain whole only uses $g\le h$. The $k-1$ strip boundaries introduce at most $k-1$ extra pieces, giving at most $r+d+k-1$ writes. Everything outside this component is unchanged.

The reduction therefore increases the defect by at most $d$, in the precise sense that $V(L,m)\le V(L+C,m+1)-1+d$. For $d=0$ this and the dedicated-worker construction give equality. When setups agree the deletion lemma gives the stated upper bound. If the expanded instance is infeasible, feasibility of the smaller instance would contradict the dedicated-worker construction. ∎

## Sharp families

Take arbitrary integers $q\ge2,d\ge1$. Set

$$
k=q(d+1),\quad N=d(k+1),\quad C=(d+1)A,\quad a=A+2,
\quad b=C-da=A-2d.
$$

There are $N$ small jobs, each of length $a-g$, and one job of length $L=(q-1)C+2=(k-d-1)A+2$. Use $k$ workers before expansion and $k+1$ afterwards. All $N$ small jobs are eligible. Each worker can have at most $d$ whole small jobs since $(d+1)a>T$ for the choices below.

**Finite defects.** Take $A=4N+8$, $g=1$ and $h=1$ or $2$. In the expanded instance put $d$ whole small jobs on each worker. The distinguished job fits into the $k+1$ strips of size $b$, since $(k+1)b\ge kA+2=L+C$. In the smaller instance put $d$ small jobs on each of $k$ workers, leaving $d$ small jobs. Place those and the long job on a line as above. The required length is $L+d(a-g)+dh\le kb$. These constructions cost at most $k+1$ and $k+d$ writes, respectively.

For the matching lower bound, suppose the smaller instance splits $d+w$ small jobs. Then $w\ge0$ slots for whole small jobs are unfilled. If the long job touches $f$ workers, they can supply it at most $fb+wa$ data units. Since $b\le A$ and $a\le2A$, the strict inequality $L>(k-d-1)A$ implies $f\ge k-d-2w$. There are at least $f+2(d+w)\ge k+d$ writes. In the expanded instance, splitting $w$ small jobs leaves $w$ slots unfilled. Now $L+C>kA$ implies $f\ge k+1-2w$, so at least $k+1$ writes are necessary. The defect is exactly $d$. If the bound in Theorem 2 is zero, the distinguished job alone attains zero defect.

**Loss of feasibility.** Take $A=2N+2$, $g=1,h=2$. In the expanded instance the same construction exactly fills the strips. In the smaller instance let $d+w$ small jobs be split and write $W$ for all intermediate writes. Put

$$
\delta=\frac{2d(d+1)}b<\frac12,\qquad \frac ab\le\frac32.
$$

These follow from $b=2dk+2$ and $k=q(d+1)$. As $L/b=k-d-\delta$, the bound $fb+wa\ge L$ implies

$$
W\ge k+d-\delta+(2-a/b)w.
$$

Using $L+Na=kC$, the total load minus $kT$ is

$$
2(W-k)-d-w \ \ge\ d-2\delta+(3-2a/b)w>0.
$$

The smaller instance is infeasible. Taking $d=1$ proves the sharp threshold, including the opening example with $q=2$.

## Using the theorem

[peeling.py](../inference_math/peeling.py) removes several full pieces in one pass. Each residual distinguished job must still satisfy $L+g>T$. This keeps the set of eligible jobs unchanged throughout. The code returns counts of removed pieces. A solver can append that many dedicated workers to a residual solution. The theorem concerns fixed $T$. Changing $T$ requires recomputing the reduction. See the [checks](../tests/test_peeling.py).

## Related results and scope

[Casazza and Ceselli, §4.1](https://optimization-online.org/wp-content/uploads/2015/04/4859.pdf#page=16) give chain capacities with a common overhead. [Bin Packing Problem with Conflicts and Item Fragmentation](https://doi.org/10.1016/j.cor.2020.105113) shows that full-bin preprocessing can fail under conflicts. [Bals et al.](https://arxiv.org/abs/2611.09267) give an exact algorithm for a balanced-load objective minimizing the maximum fragment count in a bin. The distinction studied here is the number of paid pieces of split jobs, with no conflicts and an exemption for every whole job. The results to compare are the exact count threshold, the defect staircase and the feasibility obstruction. The support graph, gap construction and bin-load exchange are proof tools.

[Lean proof coverage](../formal/README.md) · [CC BY 4.0](../LICENSES/CC-BY-4.0.txt)
