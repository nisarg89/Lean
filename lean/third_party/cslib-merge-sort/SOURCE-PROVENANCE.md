# CSLib merge sort

The fixed-agent threshold search follows CSLib's monadic merge and comparison-count argument. The local implementation uses the certificate's counted and register-program interpreters. Its proof uses Lean's `List.merge` and Mathlib's sortedness and logarithm lemmas. [Local threshold search](../../../manuscripts/EF1FPO/FixedAgents/ThresholdSearch.lean)

- [Monadic merge](https://github.com/leanprover/cslib/blob/94ea80f41a5678fce997a004f0d8d12dbe47cc4b/Cslib/Algorithms/Lean/Sort/Merge.lean) by Kim Morrison and Eric Wieser, copyright (c) 2024 Lean FRO, LLC.
- [Comparison cost of merge sort](https://github.com/leanprover/cslib/blob/94ea80f41a5678fce997a004f0d8d12dbe47cc4b/Cslib/Algorithms/Lean/MergeSort/MergeSort.lean) by Sorrachai Yingchareonthawornhcai, copyright (c) 2025 Sorrachai Yingchareonthawornhcai.

Both CSLib sources carry the Apache License, Version 2.0. [License at the cited revision](LICENSE)
