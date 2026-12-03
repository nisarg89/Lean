# Fair division in Lean

Import the modules below to use the definitions and theorems in another Lean development. The shared modules build independently of the manuscript certificates.

## Finite items and cake

- For a finite set of indivisible items, `Allocation` assigns each item to one agent. The library defines balance, two-sided deletion fairness EF[$k$,$k$], and bounds on the number of consecutive intervals in an ordered bundle. [Allocations and balance](Definitions.lean) · [Deletion fairness](Finite/DeletionFairness.lean) · [Ordered bundles](Finite/OrderedBundles.lean)
- For additive chore costs, an allocation minimizes weighted total cost exactly when each chore goes to an agent attaining its price. The same model defines spending, KKM points, and the market graph. [Chore markets](ChoreMarkets.lean)
- Balanced fractional allocations can be rounded with constraints on which items a bundle must retain or exclude. [Fractional allocations](Finite/Fractional.lean) · [Admissible rounding](Finite/AdmissibleRoundingFlow.lean)
- For families of finite matroids, the library rounds fractional data to a partition into independent sets. It also describes faces obtained by fixing coordinates of a matroid basis polytope. [Matroid partition rounding](Matroid/PartitionRounding.lean) · [Basis polytope faces](Matroid/BasisPolytopeFaces.lean)
- The shared cake model uses finite atomless measures on the unit interval, including measures of total mass zero. It supplies interval evaluations, truthful replies to feasible cuts, and history-dependent cut policies. Probability valuations and deterministic protocols with explicit replies for infeasible cuts are available for balanced division. [Cake model](Cake.lean) · [Interval measures](Cake/Geometry/MeasureIntervals.lean) · [Probability valuations](Cake/Valuation.lean) · [Deterministic protocols](Cake/RobertsonWebb.lean)
- The Even–Paz protocol returns a connected proportional division for ordinary or burnt cake using at most $2n\lceil\log_2 n\rceil$ queries. [Even–Paz algorithm](Cake/Algorithms/EvenPaz.lean) · [Correctness for legal cut policies](Cake/Algorithms/EvenPazController.lean)
- For items, a value-query program can choose each agent and bundle from earlier answers. Two oracles that agree along the queries made by a program give the same output. [Value-query programs](Query/ValueProgram.lean)

## Constrained necklace splitting

For $n=p^r$ with $p$ prime and $r>0$, suppose each agent's favorite sets are closed, cover the constrained configuration space, and respect relabeling. Then there is an equal-length division and a bijection assigning every agent a favorite position. Each position uses at most two intervals, and at most $2n-1$ columns have positive length. Lean proves this specialization of Jojić, Panina, and Živaljević's Theorem 6.14 with normalized length as the single measure. The published theorem allows several measures. [Configuration and statement](Topology/ConstrainedNecklace/Configuration.lean) · [Matching proof](Topology/ConstrainedNecklace/FavoriteMatching.lean) · [JPZ, Theorem 6.14](https://arxiv.org/pdf/1907.09740#page=20)

The same module proves `exists_favorite_matching_primePower` for continuous equivariant scores defined only on the equal-length configurations. Taking the scores to be agents' values of the physical pieces gives the heterogeneous cake consequence used in the addendum. [Favorite matching](Topology/ConstrainedNecklace/FavoriteMatching.lean)

## Equivariant topology

The library includes connectivity bounds from shellings, an equivariant carrier theorem for constructing maps, and prime-power obstructions that force zeros of equivariant maps. [Shellings](Topology/Chessboard/ShellingTopology.lean) · [Equivariant carrier](Topology/EquivariantCarrier.lean) · [Prime-power obstruction](Topology/Volovikov/PrimePowerConnectedObstruction.lean)

On the three-torus, `torus_equivariant_zero` gives a zero of any continuous map into $\mathbb{R}^3$ satisfying the three specified symmetries. [Torus action and zero theorem](Topology/ThreeTorusObstruction.lean)

With the [pinned toolchain and dependencies](../../lean/), run `lake build FairDivision` from `lean/` to build the shared library. For the two papers' result tables, certificate audits, and compiled caches, see the [Balanced Fair Division guide](../../manuscripts/BalancedFairDivision/README.md).
