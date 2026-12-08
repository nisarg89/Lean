# Fair and Efficient Balanced Allocations for Additive Valuations

Lean 4 formalization of

- [Fair and Efficient Balanced Allocations for Additive Valuations](https://www.cs.toronto.edu/~nisarg/papers/balanced-ef1-fpo.pdf) by Benjamin Cookson, Nisarg Shah, and Paritosh Verma. [Lean certificate](ManuscriptCertificate.lean)
- [Its AI-written addendum](https://www.cs.toronto.edu/~nisarg/papers/balanced-ef1-fpo-addendum.pdf), prepared under the human supervision of the same three authors. [Lean certificate](AddendumCertificate.lean)

Import `BalancedEF1fPO.Certificate` for all fourteen results. [Combined certificate](Certificate.lean)

## Results formalized

**Model.** Additive valuations can be positive, negative, or zero. Balanced integral bundles differ in size by at most one, and balanced divisible bundles have equal total mass. EF[1,1] permits removing up to one good from the other bundle and up to one chore from one's own bundle. Swap envy-freeness (swapEF) permits exchanging one item from each bundle. Fractional Pareto optimality (fPO) compares an integral allocation with real fractional competitors subject to the specified constraints. The addendum also studies ordinary Pareto optimality (PO), with the comparison class given in each result. [Definitions](../../Library/FairDivision/Definitions.lean)

### Manuscript results

[Manuscript theorem declarations](ManuscriptTheorems.lean)

| Result | Statement | Lean source |
| --- | --- | --- |
| Theorem 1 | A balanced EF[1,1] and fPO allocation exists for signed additive valuations. If the agent count divides the item count, the same allocation satisfies swapEF. | [Existence](Proofs/Manuscript/Existence.lean) |
| Theorem 2 | Computing a balanced EF[1,1] and fPO allocation belongs to PPAD for rational input. When the agent count divides the item count, the same output also satisfies swapEF. | [Membership](Proofs/Manuscript/Computation.lean) |
| Theorem 3 | Balanced EF[1,1] with fPO and balanced swapEF with fPO are each PPAD-hard when the agent count divides the item count, for goods in `[0, 1]` and separately for chores in `[-2, -1]`. | [Hardness](Proofs/Manuscript/Computation.lean) |
| Theorem 4 | A fixed machine computes the balanced indivisible allocation of Theorem 1 in $(nm)^{O(n)}\operatorname{poly}(n,m,L)$ time, where $L$ is the binary input length. | [Indivisible algorithm](Proofs/Manuscript/Computation.lean) |
| Theorem 5 | The same time bound suffices for an exact balanced EF and PO allocation of divisible items with rational values. The rational output is Pareto optimal among real balanced fractional allocations. | [Divisible algorithm](Proofs/Manuscript/Computation.lean) |
| Corollary 1 | With goods only or chores only, a balanced EF1 and fPO allocation exists. | [Pure-sign existence](Proofs/Manuscript/Existence.lean) |
| Corollary 2 | Without balance constraints, EF[1,1] and fPO are always attainable. With goods only or chores only, EF1 and fPO are attainable. | [Unconstrained existence](Proofs/Manuscript/Existence.lean) |

### Addendum results

[Addendum theorem declarations](AddendumTheorems.lean)

| Result | Statement | Lean source |
| --- | --- | --- |
| Theorem 1 | For common admissible lower and upper bundle-size bounds, an EF[1,1] allocation exists that is fPO among fractional allocations satisfying the bounds. | [Interval existence](Proofs/Addendum/Interval/Existence.lean) |
| Theorem 2 | Computing that interval-constrained allocation for rational input belongs to PPAD. | [Membership](Proofs/Addendum/Interval/Algorithms.lean) |
| Theorem 3 | Fixed machines compute exact fair and efficient allocations under common bounds in $(nm)^{O(n)}\operatorname{poly}(B)$ time for binary input length $B$. The guarantees are EF[1,1] and fPO for integral allocations, and EF and PO for divisible allocations with rational bounds. | [Algorithms](Proofs/Addendum/Interval/Algorithms.lean) |
| Theorem 4 | With balanced bounds and signed personalized bivalued valuations, a fixed rational RAM computes an EF[1,1] and fPO allocation. Its operation bound is polynomial in the agent and item counts, and its scalar and address widths are polynomial in the input length. | [Strongly polynomial algorithm](Proofs/Addendum/Interval/Bivalued.lean) |
| Theorem 5 | Exact balanced EF and PO for signed rational divisible instances is PPAD-complete. The relation uses rational answers of uniformly polynomial encoding length. In square markets, fixed-factor approximate EF with exact PO is already PPAD-hard for strictly positive goods and separately for strictly negative chores, with at most three values per agent from one finite integer alphabet. | [Divisible completeness and hardness](Proofs/Addendum/Hardness/Divisible.lean) |
| Theorem 6 | Fixed-factor approximate EF[1,1] with PO among balanced integral allocations is PPAD-hard for strictly positive goods and separately for strictly negative chores, with at most three values per agent from one finite integer alphabet. | [Integral hardness](Proofs/Addendum/Hardness/IntegralPO.lean) |
| Corollary 1 | With common rational bounds and divisible items, an EF allocation exists that maximizes positively weighted welfare. Rational valuations admit a witness of polynomial rational encoding length. | [Supported existence and rational representation](Proofs/Addendum/Interval/Existence.lean) |

## Reusable models and external results formalized

**Additive allocations and fractional comparisons.** The finite model expresses bundles, additive values, and fractional allocation matrices. [Fair-division definitions](../../Library/FairDivision/Definitions.lean)

**Assignment polytopes.** Slot expansion relates lower and upper bounds to matching constraints. The rectangular Birkhoff decomposition expresses fractional assignments as mixtures of integral assignments. [Slot expansion](../../Library/FairDivision/Finite/SlotExpansion.lean) · [Rectangular decomposition](../../Library/FairDivision/Finite/RectangularBirkhoff.lean)

**Kuhn triangulation and End-of-Line.** Uniform predecessor and successor programs encode Kuhn's simplices as an End-of-Line instance. Every returned endpoint decodes to a fully labeled simplex. [Kuhn circuit construction](../../Library/Algorithms/Complexity/Kuhn/CircuitWitnesses/KuhnCircuitWitness.lean)

**Hylland–Zeckhauser markets.** A polynomial-time reduction carries End-of-Line to restricted approximate Hylland–Zeckhauser markets. It handles every admissible market answer and supplies the shared hardness source for the manuscript and addendum. [Market reduction](../../Library/FairDivision/Markets/HyllandZeckhauser/Reduction/HardnessEndOfLineRestrictedHZPublicFP.lean)

**Balanced fractional markets.** Cloning converts equal-mass rectangular instances to square assignment markets. A fixed-point construction gives a square allocation with exact envy-freeness and Pareto optimality. [Cloning](../../Library/FairDivision/Markets/Matching/Cloning.lean) · [Square fixed point](../../Library/FairDivision/Markets/Matching/FixedPoint.lean)

**Machine simulation.** The RAM lowering preserves the encoded input and output when compiling bounded RAM computations to finite-alphabet Turing machines. [RAM-to-Turing simulation](../../Library/ArithmeticPrograms/RAM/FiniteRamToTM.lean)

## Build and audit

With Git, Python 3, and elan installed, run this command from the repository root. Lean checks fifteen named declarations across the fourteen results, including both clauses of addendum Theorem 5. The permitted transitive axioms are `propext`, `Classical.choice`, and `Quot.sound`. The statement comparison checks the theorem types and their interpreting declarations against a frozen reference. [Named audit](CertificateAudit.lean) · [Expected results](../../lean/verification/balanced-ef1-fpo-endpoints.json) · [Statement comparison](../../lean/ComparatorChallenges/BalancedEF1fPORegression.json)

```sh
python3 lean/scripts/verify-paper.py BalancedEF1fPO
```

## Restore the compiled proofs

Check out the source tagged `BalancedEF1fPO`. Download `SHA256SUMS` and all numbered `balanced-ef1-fpo-cache-lean-4.35.0-linux-x86_64-NN.tar.gz` archives from the same release. The cache is for Linux x86-64 with Lean 4.35.0. It uses the pinned Lake packages and their compiled prerequisites, including Mathlib. [BalancedEF1fPO release](https://github.com/nisarg89/Lean/releases/tag/BalancedEF1fPO) · [Dependency pins](../../lean/lake-manifest.json)

Set `asset_dir` to the directory containing the checksums and archives. Run the following from the repository root to extract all parts into the same stage and restore the project and any bundled dependency stages.

```sh
asset_dir=/absolute/path/to/assets
(
  set -e
  asset_prefix=balanced-ef1-fpo-cache-lean-4.35.0-linux-x86_64
  (cd "$asset_dir" && sha256sum -c SHA256SUMS)
  cd lean
  lake exe cache get
  cache_tmp=$(mktemp -d)
  export LAKE_ARTIFACT_CACHE=true
  export LAKE_CACHE_DIR="$cache_tmp/cache"
  export LAKE_RESTORE_ARTIFACTS=true
  mkdir "$cache_tmp/stage"
  for archive in "$asset_dir"/"$asset_prefix"-[0-9][0-9].tar.gz; do
    tar -xzf "$archive" -C "$cache_tmp/stage"
  done
  lake cache unstage "$cache_tmp/stage"
  for package in fixed-point-theorems cslib complexitylib GameTheory GameTheoryComplexity CompPoly; do
    package_stage="$cache_tmp/stage/$package"
    if [ -d "$package_stage" ]; then
      lake cache unstage "$package_stage" "$package"
    fi
  done
  python3 scripts/verify-paper.py BalancedEF1fPO --no-build
)
```
