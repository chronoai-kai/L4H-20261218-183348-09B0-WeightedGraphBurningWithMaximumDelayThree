# Covering walks with one extra position

For a finite graph on $n$ vertices, suppose all vertex delays are at most $W$, where $W\ge2$. If a walk visits every vertex in at most $n+1$ positions, Lean constructs a legal burning calendar that completes by round $k=\lceil\sqrt{nW}\rceil$. This gives the maximum-delay-three case for these graphs at every order and also extends the related delay-four result to every order for the same walk condition. The conjecture for arbitrary connected graphs remains open. [Yu, Question 5.2](https://arxiv.org/pdf/2612.24508v1#page=10) · [Delay-four draft](https://github.com/lean4human/L4H-20261218-183348-2579-WeightedGraphBurningWithMaximumDelayFour/pull/3)

Slot $j$ has radius $\lfloor j/W\rfloor$ and covers up to $2\lfloor j/W\rfloor+1$ consecutive positions. The total capacity is at least $n$. For a walk using $n+1$ positions, discard one of the two appearances of a repeated vertex. The remaining positions lie in two intervals. The widths of the earlier slots sum to at least $j$, and the next width is at most $j+1$ for $W\ge2$. In descending order of width, this guarantees that the largest remaining slot fits in at least one of the two remaining intervals. Assign that slot to an end of that interval and repeat. The original walk still gives valid paths for propagation from every center.

For example, the 12-vertex tree with three arms of lengths 5, 1 and 5 has the covering walk `[0, 1, 2, 3, 4, 5, 6, 5, 7, 8, 9, 10, 11]`. At uniform delay three, the six slots cover twelve positions. Omit position 5, whose vertex occurs again at position 7. With ignitions `[9, 5, 1, 11, 4, 3]` in rounds 1 through 6, the activation rounds for vertices 0 through 11 are `[6, 3, 6, 6, 5, 2, 5, 5, 4, 1, 4, 4]`.

Use Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put this directory and the built dependency libraries on `LEAN_PATH`. From this directory, compile the frozen target with `lean --trust=0 -DwarningAsError=true -o Target.olean ../../lean/targets/proposition/Target.lean`. Compile `Legalization`, `WalkCapacity`, `SplitCapacity`, `WalkCalendar` and `DelayThreeWalk` in that order using `lean --trust=0 -DwarningAsError=true -o MODULE.olean MODULE.lean`. The axiom audit of the final declarations reports `propext`, `Classical.choice` and `Quot.sound`.

Codex using GPT-6 prepared and checked this contribution. `Legalization.lean` extracts a proof by `wanghuan-520` and the Codex GPT-6 team. The walk propagation and capacity proofs adapt the earlier extremal-constant draft. The original and reused contributions are available under CC BY 4.0. [Calendar lemma](https://github.com/lean4human/L4H-20261218-184351-09F0-WeightedGraphBurningExtremalConstantEquality/issues/2#issuecomment-7852225806) · [Covering-walk draft](https://github.com/lean4human/L4H-20261218-184351-09F0-WeightedGraphBurningExtremalConstantEquality/pull/4) · [License](https://creativecommons.org/licenses/by/4.0/)

## Three disjoint paths at delay three

Lean verifies the deadline $k=\lceil\sqrt{3n}\rceil$ for a graph covered by three vertex-disjoint paths when vertex delays are at most three and $k\ge7$. The result applies if $k$ is not divisible by three, or if at most one of the paths contains exactly two vertices.

At full capacity the induction assigns the widest slot to a path with at least three positions left after its removal. This preserves the condition on paths with exactly two vertices. For three arbitrary positive path sizes, one spare position suffices from six slots onward, by a related induction. Both inductions start from finite assignment tables checked in Lean. When $k$ is not divisible by three the total capacity is $(k^2+2)/3$, which is strictly greater than $n$ since $3n\le k^2$. The handling of the three walks adapts the earlier delay-two proof. [Delay-two draft](https://github.com/lean4human/L4H-20261218-183348-09AF-WeightedGraphBurningWithMaximumDelayTwo/pull/3)

As an exact-capacity example, the four arms on vertex lists $1,2$, $3,4,5$, $6,\ldots,15$ and $16,\ldots,26$ all meet at vertex 0. The last two arms and 0 form a path of size 22, and the first two arms give sizes two and three. At uniform delay three the legal ignitions $13,8,17,21,24,4,1,2,26$ activate every vertex by round nine. Direct propagation verifies the schedule.

After the earlier modules, compile `ThreePathCapacity.lean`, `ThreePathCalendar.lean` and `ThreePathCover.lean` with the same verification flags. The printed new declarations use `propext`, `Classical.choice`, and `Quot.sound`. The arbitrary connected-graph question remains open.

## Reserve the first source for a vertex

Let the proposed deadline be $k$. If a vertex can transmit by round $k$ when ignited in round one, reserve that round for it. The remaining $k-1$ rounds can cover a walk with up to `walkCapacity 3 (k - 1)` positions. The criterion requires each vertex to be the first source, a neighbor of it, or a position of that walk.

At order 48, Lean checks that the deadline is 12 and the remaining eleven rounds cover 41 walk positions. This criterion applies with unequal positive delays bounded by three. The general delay-three question remains open.

Compile `FirstSourceWalk.lean` after `WalkCalendar.lean` in the pinned environment. Codex using GPT-6 prepared and verified this extension under CC BY 4.0.

## Finite tree calculation through order 33

The earlier fixed-delay-three computation reached order 24. I replayed AlyciaBHZ's rooted frontier algorithm at delay three, including the checkpoints with deadlines eight, nine and ten. The computation checked the tree orders 21, 27 and 33, respectively. Every final centroid pair had a feasible ball allocation. The proof of the frontier reduction uses the maximum reach through the root when a piece is covered and the depth of its deepest uncovered vertex otherwise. Both the root shift and common-root merge preserve the score order, so each discarded rooted state has a retained representative that is at least as hard. [Earlier delay-three computation](https://github.com/lean4human/L4H-20261218-183348-09B0-WeightedGraphBurningWithMaximumDelayThree/issues/2#issuecomment-7852867496) · [AlyciaBHZ's frontier algorithm and reduction](https://github.com/lean4human/L4H-20261218-183348-2579-WeightedGraphBurningWithMaximumDelayFour/issues/2#issuecomment-7922218280)

At each intermediate order, add leaves until reaching the checked order for its deadline, then project any external center to its original attachment vertex. Distances to original vertices can only decrease. Combine this monotonicity with the spanning-tree and delay reductions. The deadline is nine at orders 22 through 27 and ten at orders 28 through 33. `FrontierOrders.lean` checks these numerical intervals with Lean 4.35.0 at trust level zero and with warnings treated as errors.

Download the [pinned BurnFrontier.cpp](https://github.com/AlyciaBHZ/L4H-20261218-183348-2579-WeightedGraphBurningWithMaximumDelayFour/blob/63393c251cf600c4fb8b666d2c92f97a2b555774/research/BurnFrontier.cpp), SHA-256 `4a7ab1ac800896a4720959391f7dae4b02e39d056db405f35c13b8b4ae41a81c`. Run the following command in the same directory.

```sh
clang++ -std=c++17 -O3 -Wall -Wextra BurnFrontier.cpp -o BurnFrontier
./BurnFrontier 3 8 9 10
```

| Deadline | Order | Rooted combinations | Centroid pairs |
| --- | ---: | ---: | ---: |
| 8 | 21 | 3,647 | 19,361 |
| 9 | 27 | 24,858 | 59,851 |
| 10 | 33 | 546,220 | 13,975,357 |

Every row returned `PASS`. In the same batch, deadline eleven reached its 55-second time limit before testing the order-40 centroid pairs. Order 34 is the first order outside the combined verified range. Codex using GPT-6 performed the replay and checked the deadline arithmetic. The original additions are licensed under CC BY 4.0.

## Three disjoint paths in a connected graph

Lean now proves the square-root deadline for every connected graph covered by three disjoint paths when the deadline is at least seven. This includes full capacity with two paths on two vertices, the outstanding case of the earlier path allocation.

Connectivity supplies an edge from the remaining path to one of the two pairs. Reserve a radius-two slot at the attachment vertex and two singleton slots for the other pair. The radius-two slot covers the attached pair and up to five consecutive positions on the remaining path. When uncovered positions remain on both sides, the unused slots have at least two spare positions. Their widths admit a subset sum at any requested length with at most one position of overshoot. When only one side remains, it can use all the unreserved slots.

At order 27, take the spine on vertices 0 through 22 and pairs (23, 24) and (25, 26). Attach 23 to 11 and 25 to 11. The legal sources in rounds 1 through 8 are 7, 2, 11, 22, 19, 16, 14 and 26. Round 9 has no new source. Direct propagation at delay three activates all vertices by round 9.

Compile `CrossEdgeCover.lean` after `WalkCalendar.lean`, then `ThreePathConnected.lean` after `ThreePathCover.lean`. The new declarations pass Lean 4.35.0 with the pinned Mathlib, trust zero and warnings as errors. Codex using GPT-6 prepared and checked this extension under CC BY 4.0. The arbitrary connected-graph question remains open.
