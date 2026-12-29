# A counterexample to the Bollobás–Erdős–Tuza conjecture on maximum independent sets

For a finite simple graph $G$, let $h(G)$ be the minimum number of vertices meeting all its maximum independent sets. The question is [Conjecture 1.2 in Alon's *Hitting all maximum independent sets*](https://arxiv.org/pdf/2103.05998#page=2).

**The threshold is $1/2$.** For every $0<c<1/2$ there is $b>0$ such that at every sufficiently large order $N$ some graph satisfies

$$
cN<\alpha(G)\le cN+1 \qquad\text{and}\qquad h(G)\ge bN.
$$

At equality $\alpha(G)=N/2$ two vertices suffice, and above $N/2$ one suffices. See the [threshold theorem](concepts/Lax490680/Threshold.lean) and the [negation of the conjecture in its clique formulation](concepts/Lax490680/Conjecture.lean).

## Why the prescribed-size result suffices

The [construction with prescribed parameters](concepts/Lax490680/Prescribed.lean) gives one $b>0$ for **all** pairs $1\le k\le cN$, with $\alpha(G)=k$ and $h(G)\ge bN$. To pass from this upper bound on $k$ to the conjecture's lower bound, fix $c<c'<1/2$. Use the construction at $c'$ with $k=\lfloor cN\rfloor+1$. Then $cN<k\le c'N$ once $(c'-c)N\ge1$. Taking complements gives the clique example.

The [quantitative theorem](concepts/Lax490680/Dyadic.lean) proves that absolute natural numbers $A,F$ suffice for

$$
h(G)\ge 2^{-(A+j)^F}N \quad\text{when}\quad 1\le k\le (1/2-2^{-j})N.
$$

This submission formalizes the earlier construction. The stronger polynomial dependence on the gap in the later manuscript is outside its scope.

## How to read the proof

The [seed](concepts/Lax490680/Seed.lean) can attain two consecutive sizes even after deletions. The [quotas](concepts/Lax490680/Quotas.lean) preserve this freedom when we combine many units. Several schedules use the same positions. A common decoding of the local tests controls which units may be omitted. Independent choices of the placements make simultaneous failure rare enough to avoid an arbitrary small set of vertices.

The way we share positions builds on [C. Davis's grid for maximal independent sets](https://itsdavis.com/solved-conjectures/results/erdos-611-clique-transversals/linear-transversals/). See also Davis's [lower bound for maximum independent sets](https://itsdavis.com/solved-conjectures/results/bollobas-erdos-tuza-maximum-sets/logarithms/).

The [induction on the binary height of the target](proofs/Lax490680Proofs/SharpInduction.lean) produces the blocks used in the [recursive construction](proofs/Lax490680Proofs/SharpQuasi.lean). It gives order at most $k/c$. A complete join adjusts the order to $N$ at the cost of at most a factor two in the transversal ratio. The [last five proofs](proofs/Lax490680Proofs/SharpThreshold.lean) then give the claimed bounds.

Each arrow points from a result to a proof that uses it. The diagram omits the three definitions of [transversals](concepts/Lax490680/Transversal.lean), [the target before padding](concepts/Lax490680/Target.lean) and [uniform probability](concepts/Lax490680/Uniform.lean).

```mermaid
flowchart LR
    Failures --> Amplification
    Intersections --> Placement
    Allocation --> Construction
    Amplification --> Construction
    Coding --> Construction
    Endpoint --> Construction
    Filling --> Construction
    Placement --> Construction
    Quotas --> Construction
    Sampling --> Construction
    Scale --> Construction
    Seed --> Construction
    Survival --> Construction
    Construction --> Dyadic
    Padding --> Dyadic
    Dyadic --> Prescribed
    Prescribed --> Density
    Density --> Conjecture
    Density --> Threshold
    Endpoint --> Threshold
```

## Statements and proofs

| Statement | Role in the argument | Proof |
| --- | --- | --- |
| [Seed](concepts/Lax490680/Seed.lean) | A dense graph with two attainable sizes | [`flexible_seed`](proofs/Lax490680Proofs/InterferenceSeed.lean#L111) |
| [Quotas](concepts/Lax490680/Quotas.lean) | Two consecutive targets on the same set of units | [`two_targets`](proofs/Lax490680Proofs/SlotQuotas.lean#L72) |
| [Intersections](concepts/Lax490680/Intersections.lean) | A family of sets with small pairwise intersections | [`sets`](proofs/Lax490680Proofs/NestBinsSets.lean#L93) |
| [Placement](concepts/Lax490680/Placement.lean) | Sharing positions between many schedules | [`matching`](proofs/Lax490680Proofs/InducedSets.lean#L86) |
| [Allocation](concepts/Lax490680/Allocation.lean) | Covering requested columns after row deletions | [`sparse_allocation`](proofs/Lax490680Proofs/PoolSizes.lean#L122) |
| [Coding](concepts/Lax490680/Coding.lean) | Three-literal tests with a common decoding | [`common_short`](proofs/Lax490680Proofs/TestExactCommon.lean#L119) |
| [Sampling](concepts/Lax490680/Sampling.lean) | Rounding weighted tests to a fixed number of copies | [`install`](proofs/Lax490680Proofs/Frequencies.lean#L133) |
| [Filling](concepts/Lax490680/Filling.lean) | Filling the remaining slots with copies of a graph | [`fill_slots`](proofs/Lax490680Proofs/VolFinal.lean#L49) |
| [Failures](concepts/Lax490680/Failures.lean) | Many failures in one schedule | [`badUnits_bound`](proofs/Lax490680Proofs/SharpProduct.lean#L38) |
| [Amplification](concepts/Lax490680/Amplification.lean) | Choosing the placements simultaneously | [`simultaneous`](proofs/Lax490680Proofs/SharpProduct.lean#L117) |
| [Survival](concepts/Lax490680/Survival.lean) | From random erasures to arbitrary forbidden sets | [`random_to_fixed`](proofs/Lax490680Proofs/ProbHits.lean#L32) |
| [Scale](concepts/Lax490680/Scale.lean) | The loss in one recursive step | [`scale_step`](proofs/Lax490680Proofs/SharpInduction.lean#L32) |
| [Endpoint](concepts/Lax490680/Endpoint.lean) | A small transversal at half density | [`small_cover`](proofs/Lax490680Proofs/Endpoint.lean#L131) |
| [Construction](concepts/Lax490680/Construction.lean) | The recursive construction | [`construction`](proofs/Lax490680Proofs/SharpQuasi.lean#L89) |
| [Padding](concepts/Lax490680/Padding.lean) | Adjusting the order by taking a complete join | [`pad`](proofs/Lax490680Proofs/NestTransfer.lean#L38) |
| [Dyadic](concepts/Lax490680/Dyadic.lean) | A uniform bound in terms of the distance from half density | [`dyadic`](proofs/Lax490680Proofs/SharpThreshold.lean#L32) |
| [Prescribed](concepts/Lax490680/Prescribed.lean) | Every prescribed order and independence number | [`prescribed`](proofs/Lax490680Proofs/SharpThreshold.lean#L59) |
| [Density](concepts/Lax490680/Density.lean) | Counterexamples at every fixed density below one half | [`at_density`](proofs/Lax490680Proofs/SharpThreshold.lean#L86) |
| [Conjecture](concepts/Lax490680/Conjecture.lean) | A counterexample to the Bollobás–Erdős–Tuza conjecture | [`counterexample`](proofs/Lax490680Proofs/SharpThreshold.lean#L164) |
| [Threshold](concepts/Lax490680/Threshold.lean) | The exact density threshold | [`threshold`](proofs/Lax490680Proofs/SharpThreshold.lean#L125) |

## Checking the submission

Run `lax build --replay` in the repository root with the [Lax CLI](https://laxarchive.org/contributing.html). The manifest pins Lean and Mathlib.

Lax keeps statements in `concepts/` and their proofs in `proofs/`. Each public claim is written as an `axiom` in the statement package. The corresponding annotated theorem in the proof package supplies its proof. The arrows above record dependencies through these claims, including uses inside helper lemmas. Following the dependencies back from either final theorem leads to the same twelve lemmas with no further Lax assumptions.
