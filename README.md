# Lean Certificates

Machine-checked formalizations of mathematical results.

## Certificates

- [It Ain't Easy Being Santa Claus](manuscripts/SantaClaus/README.md)
- [Balanced Fair Division and its AI-generated addendum](manuscripts/BalancedFairDivision/README.md)
- [Fair and Efficient Balanced Allocations for Additive Valuations and its AI-generated addendum](manuscripts/BalancedEF1fPO/README.md)
- [Draw, Then Draw: The Metric Distortion of Random-Size Stable Lotteries](manuscripts/RandomSizeMetricDistortion/README.md)
- [Computing Fair and Efficient Allocations of Indivisible Goods](manuscripts/EF1FPO/README.md)
- [Proportional Cake Cutting in Linear Expected Queries](manuscripts/RandomizedProportionalCake/README.md)
- [Proportional Cake Cutting With Linear Cuts and Near-Linear Evaluations](manuscripts/CutEvalTradeoff/README.md)
- [Core with Additaments Exists for Participatory Budgeting](manuscripts/AdditamentCore/README.md)

The [shared algorithms library](Library/Algorithms/SC/) provides bit programs, complexity classes, graph models and algebraic geometry codes. The Santa Claus models define max-min allocation for [additive](Library/FairDivision/SC/Model.lean) and [submodular](Library/FairDivision/SC/Submodular.lean) valuations.

The [shared cake-cutting library](Library/FairDivision/Cake/README.md) provides the Robertson–Webb model and protocols for ordinary and burnt cake.

The [shared fair-division library](Library/FairDivision/README.md) provides allocation and chore-market models, query protocols, and equivariant matching theorems.

The [shared voting library](Library/Voting/README.md) provides reusable preference, lottery, stability, distortion, and participatory budgeting results.

The shared arithmetic-program library counts exact rational operations and comparisons. [Arithmetic programs](Library/ArithmeticPrograms/Arithmetic.lean)
