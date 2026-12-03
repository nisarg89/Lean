# Cake cutting in Lean

Import `FairDivision.Cake` for the Robertson–Webb query model, interval valuations, and truthful cut policies. Valuations are finite nonatomic measures on the unit interval. The same model covers goods and burnt cake, including agents who assign zero value to the whole cake. [Library entry point](../Cake.lean)

- [Model](Model.lean) defines valuations, complete and proportional divisions, queries, truthful cut replies, and expected query cost. [Replay](Protocol/Replay.lean) relates a protocol's execution to its observed history.
- [Canonical cuts](Geometry/CanonicalCuts.lean) and [concatenation](Geometry/Concatenation.lean) represent finite interval partitions and operations on disconnected pieces.
- [Even–Paz](Algorithms/EvenPazController.lean) proves proportionality and the query bound for the deterministic connected division protocol for both goods and burnt cake. [Weighted division](Algorithms/WeightedMany.lean) constructs divisions for specified shares.
- [Output compression](Algorithms/OutputCompression.lean) turns a deterministic output into a division described using the query transcript. [Retry costs](Probability/RetryCost.lean) and [grid sampling](Probability/GridSampling.lean) provide probability bounds for randomized protocols.
- [Query counts](Protocol/QueryCounts.lean) separates cuts from evaluations on each execution. [Late–Early completion](Algorithms/LateEarly.lean) gives a connected allocation with linearly many cuts. The [copies reduction](Algorithms/Copies.lean) and its [protocol simulation](Algorithms/CopiesReplay.lean) transfer a connected cake allocation to burnt cake.

From `lean/`, build individual modules using their import names. For example,

```sh
lake build +FairDivision.Cake +FairDivision.Cake.Algorithms.EvenPazController
```

The [proportional cake-cutting certificate](../../../manuscripts/RandomizedProportionalCake/README.md) uses this library to prove four optimal query bounds.
The [cut–evaluation tradeoff certificate](../../../manuscripts/CutEvalTradeoff/README.md) bounds the two query types separately for ordinary and burnt cake.
