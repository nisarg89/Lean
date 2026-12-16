# Third-party sources and dependencies

This repository contains the Lean certificates accompanying *Balanced Fair Division* and its addendum, *Improving Randomized Metric Distortion to 2.1361*, *Computing Fair and Efficient Allocations of Indivisible Goods*, *Proportional Cake Cutting in Linear Expected Queries*, *Proportional Cake and Burnt Cake Cutting With Linear Cuts and Near-Linear Evaluations*, *Existence of Additament Core for Participatory Budgeting*, *Approximating Santa Claus with Additive Valuations*, and *Balanced EF1 and fPO* and its mixed-manna addendum.
Original project code is distributed under Apache-2.0; see the repository
`LICENSE` and `lean/LICENSE`. Borrowed sources and external dependencies retain
their own licenses and notices. No claim of authorship of upstream work is made.

The authoritative active pins are `lean/lean-toolchain`,
`lean/lakefile.toml`, and `lean/lake-manifest.json`. The vendored sources below
are part of the proof closure. Dependency sources fetched by Lake are not
vendored in this release.

## Vendored DKGM topology proofs

- Upstream: [akopjan/Dolnikov-Karasev-Gromov-Milman](https://github.com/akopjan/Dolnikov-Karasev-Gromov-Milman).
- Exact revision: `a32fae66a704d736f0c2c3ec9b14afd22979fe9f`.
- License: Apache-2.0, retained verbatim in
  [`lean/third_party/dkgm-topology-source/LICENSE`](lean/third_party/dkgm-topology-source/LICENSE).
- Sources: 14 original proof modules under
  `lean/third_party/dkgm-topology-source/RequestProject/Dvoretzky/`, preserving
  their original module paths, namespaces, and proof bodies.
- Provenance and module inventory:
  [`SOURCE-PROVENANCE.md`](lean/third_party/dkgm-topology-source/SOURCE-PROVENANCE.md)
  and [`UPSTREAM-CLOSURE.json`](lean/third_party/dkgm-topology-source/UPSTREAM-CLOSURE.json).

These sources provide the chain-level cyclic Dold and elementary-abelian
join obstructions reused by the certificate. The upstream toolchain was
Lean `v4.35.0-rc3`, with Mathlib
`c55e6e786f49471c72fbddbec5415808896aec1e`. The local package configuration
uses the release's stable Lean `v4.35.0` and Mathlib pin listed below. Its
package configuration and entrypoint are local integration metadata; they
are not a second copy of Mathlib. The DKGM license text was compared with
the pinned upstream license and is byte-identical.

## PFR disjoint-coordinate independence excerpt

- Upstream: [teorth/pfr](https://github.com/teorth/pfr).
- Exact revision: `7e7fadf0c4d000fdb21b68505f3fd0e29a6e4a2f`.
- Original file:
  [`PFR/Mathlib/Probability/Independence/Kernel/IndepFun.lean`](https://github.com/teorth/pfr/blob/7e7fadf0c4d000fdb21b68505f3fd0e29a6e4a2f/PFR/Mathlib/Probability/Independence/Kernel/IndepFun.lean).
- Local adapted source:
  [`Library/FairDivision/Probability/FiniteDisjointBlocks.lean`](Library/FairDivision/Probability/FiniteDisjointBlocks.lean).
- License: Apache-2.0, retained verbatim in
  [`lean/third_party/pfr-probability-source/LICENSE`](lean/third_party/pfr-probability-source/LICENSE).

The grouped-independence proof is retained, with its module/import exposure
header adapted and measure-level wrappers added locally. The local file's
header records its upstream repository, revision, source path, license, and
adaptation. The original source header at this revision has no additional
copyright or author banner. The PFR license text was compared with the pinned
upstream license and is byte-identical. The full PFR project is not included
or required.

## OpenAI sign recovery and computation libraries

The EF1 and fPO certificates use OpenAI's Lean correctness and cost proofs for sign recovery, finite-stack procedures, and rational RAM programs. The 472 vendored Lean modules retain their original module names and source text. OpenAI and the contributors to its math repository receive credit for these sources. The upstream Lean project uses Lean 4.34.1. The integration builds them with this repository's pinned Lean and Mathlib. [OpenAI source tree at the imported revision](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean)

The source snapshot and its Apache License, Version 2.0, are included under the proof project's third-party directory. [Vendored sources](lean/third_party/openai-math/) · [License](lean/third_party/openai-math/LICENSE)

## Lax ellipsoid and word RAM proofs

The strongly polynomial EF1 and fPO certificate reuses 25 modules from the Lax formalizations of rational linear programming and the word RAM. They retain their module paths and include the Apache 2.0 license from each of the three upstream sources. Two ellipsoid proofs carry change notices for a Mathlib compatibility update. [Sources, revisions, authors and licenses](lean/third_party/lax-sign-search/SOURCE-PROVENANCE.md)

## Balanced EF1 and fPO

**End-of-Line and complexity.** The certificate uses the standard PPAD and
End-of-Line interfaces from GameTheory and its opt-in complexity extension.
Lake fetches the unmodified base dependency at revision
`c7cd6bed7498b9a16edb22262e9522ceff90648c`. The vendored, source-matched
Lean 4.35 port of the complexity extension starts from revision
`656cabb49b0c7df09d90063d49404df569fa6870` and records its local changes.
One Complexitylib package combines the stable circuit and complexity sources
with the finite-alphabet TM2-to-FP bridge. A single CSLib package supplies
the relevant Turing-machine definitions and the earlier merge-sort proof.
[GameTheory license and notices](https://github.com/elazarg/GameTheory/tree/c7cd6bed7498b9a16edb22262e9522ceff90648c)
· [Complexity extension provenance and license](lean/third_party/game-theory-complexity/SOURCE-PROVENANCE.md)
· [Complexitylib provenance and license](lean/third_party/complexitylib-tm2-fp-source/SOURCE-PROVENANCE.md)
· [CSLib provenance and license](lean/third_party/cslib-additament/SOURCE-PROVENANCE.md)

**Rational optimization and machine composition.** The manuscript and
addendum reuse the existing OpenAI sources and eight EF1FPO proof modules.
The eight implementations now live in the shared allocation and arithmetic
libraries. Their original EF1FPO module paths forward to those implementations.
The selected Lax proofs cover polynomial-time rational linear programming,
word RAM execution, the forward simulation into finite Turing machines,
and costed composition of their subroutines. Lake fetches CompPoly at
revision `06686e4c70939af82203af21516f8ab8a21a8051` for verified executable
multivariate polynomial operations.
[OpenAI license](lean/third_party/openai-math/LICENSE)
· [Lax provenance and licenses](lean/third_party/lax-sign-search/SOURCE-PROVENANCE.md)
· [CompPoly license](https://github.com/Verified-zkEVM/CompPoly/blob/06686e4c70939af82203af21516f8ab8a21a8051/LICENSE)

**Sorting networks, fixed points, and linear optimization.** The certificate
uses the bitonic network correctness proof from Geoffrey Irving's AKS
formalization, the closed-set fixed-point and linear programming proofs
from EconCSLib, and the maximum theorem and continuous selection from
Econlib. It also reuses the existing MIT-licensed finite-dimensional
fixed-point prerequisites.
[AKS provenance and license](lean/third_party/aks-bitonic/SOURCE-PROVENANCE.md)
· [EconCSLib provenance and license](lean/third_party/econ-cs-lib/SOURCE-PROVENANCE.md)
· [Econlib provenance and license](lean/third_party/econlib/SOURCE-PROVENANCE.md)
· [Fixed-point package provenance and license](lean/third_party/fixed-point-theorems/SOURCE-PROVENANCE.md)

**Sperner and Kuhn-grid geometry.** The generic geometric library includes
the abstract Sperner parity proof from `sneed-and-feed/lean-theorems-1`
under CC0-1.0 and selected Kuhn-grid geometry from Mike Arpaia's
`marpaia/crnt-lean` under MIT. The source headers record the upstream
paths and the Lean 4.35 adaptations.
[Abstract Sperner source and license](https://github.com/sneed-and-feed/lean-theorems-1/tree/774fb492a47b8c7962bed282564d6bd612ba8ac4)
· [CRNT source](https://github.com/marpaia/crnt-lean/tree/99137993e729c8add247388718a22a0e0f393dab)
· [CRNT license](lean/third_party/crnt/LICENSE)

## CSLib merge sort attribution

The fixed-agent threshold search follows CSLib's monadic merge and comparison-count proof at revision `94ea80f41a5678fce997a004f0d8d12dbe47cc4b`. The local implementation and proofs use the certificate's arithmetic interpreters, Lean and Mathlib. [Attribution, source links and license](lean/third_party/cslib-merge-sort/SOURCE-PROVENANCE.md)

## Existence of Additament Core for Participatory Budgeting

**Harmonic entropy and sorted prefixes.** The shared voting and analysis modules adapt the sorted-prefix arguments and reciprocal telescoping proof from Dominik Peters's ABCVotingLean, revision `1cdea847e12f50c9905b045649ada808263fc8ea`. The resulting bounds apply to additive utilities and positive candidate costs. [Upstream formalization](https://github.com/DominikPeters/ABCVotingLean/tree/1cdea847e12f50c9905b045649ada808263fc8ea) · [MIT license](lean/third_party/abc-voting-lean/LICENSE)

**Compact-convex projection.** The finite-dimensional variational inequality uses the metric projection and its optimality and continuity proofs from QICLean, revision `34fe86c915d7be481f2370dde2e670d509a91a8a`, together with Harfe's Brouwer fixed-point theorem, revision `93a3eed3364281a9dbf9652bb52356a8db65057c`. [QICLean source](https://github.com/LionSR/QICLean/blob/34fe86c915d7be481f2370dde2e670d509a91a8a/QICLean/Topology/CompactConvexFixedPoint.lean) · [QICLean Apache-2.0 license](lean/third_party/qiclean/LICENSE) · [Harfe's MIT-licensed proof](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c)

**Ordinal obstruction.** The budget-34 example uses the formalization and menu data accompanying *Elections with Condorcet Dimension 4*, revision `9062a014de059c0431708fb7efba3e02a4b85df4`. The port supplies kernel proofs for the 231 pair comparisons and the response witnesses. The upstream revision supplies no identified repository-wide software license. [Upstream proofs and data](https://github.com/pras1712/condorcet-dimension-4/tree/9062a014de059c0431708fb7efba3e02a4b85df4) · [Budget-34 theorem](Library/Voting/Ordinal/Budget34Witness.lean)

**Budget threshold and computational bounds.** The certificate uses the subset-sum correctness and operation-count proofs from Lean4CStheory, revision `7f0a215d60c83906e15cbc753f7dc7e7a5d3f935`, and CSLib's sorting and cost libraries at the revision recorded above. Its verified implementation also uses OpenAI's rational RAM, the rational-height bounds used by the EF1FPO certificate, and the Lax rational-size proofs. [Upstream subset-sum proof](https://github.com/Lean4CStheory/Lean4CStheory-Library/blob/7f0a215d60c83906e15cbc753f7dc7e7a5d3f935/Lean4CStheory/Algorithms/DynamicProgramming/SubsetSum.lean) · [CSLib](https://github.com/leanprover/cslib/tree/94ea80f41a5678fce997a004f0d8d12dbe47cc4b)

The vendored source directories record the upstream paths and changes for the release toolchain. [Fixed-point proofs](lean/third_party/fixed-point-theorems/SOURCE-PROVENANCE.md) · [Condorcet proofs and data](lean/third_party/hexagon-condorcet-dimension-4/SOURCE-PROVENANCE.md) · [Lean4CStheory](lean/third_party/lean4cstheory/SOURCE-PROVENANCE.md) · [CSLib](lean/third_party/cslib-additament/SOURCE-PROVENANCE.md)

## Approximating Santa Claus with Additive Valuations

**Algebraic geometry codes.** The construction uses 230 unchanged modules from [TauCeti v4.35.0](lean/third_party/santa-tauceti/SOURCE-PROVENANCE.md). The local package configuration selects that import closure and the repository’s Mathlib revision. Five modules from Google DeepMind’s PaperLib and the Garcia–Stichtenoth genus proof from its 2018 paper collection were adapted to the pinned Lean and TauCeti interfaces. The [compatibility module](lean/third_party/santa-paperlib/PaperLib/FieldTheory/FunctionField/TauCetiCompat.lean) adapts selected lemmas from a [later TauCeti revision](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0). [PaperLib and genus proof revisions](lean/third_party/santa-paperlib/SOURCE-PROVENANCE.md) · [TauCeti license](lean/third_party/santa-tauceti/LICENSE) · [PaperLib license](lean/third_party/santa-paperlib/LICENSE)

**SAT sparsification.** The width-three SAT reduction uses 118 additional modules from [OpenAI’s Lean proofs](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean). The [source manifest](lean/third_party/openai-math/UPSTREAM-CLOSURE.json) records the revision and checksums separately from the earlier import. [OpenAI license](lean/third_party/openai-math/LICENSE)

**Birkhoff decomposition.** The [counted decomposition](Library/FairDivision/LinearAlgebra/CountedBirkhoff.lean) and [permutation loop](manuscripts/SantaClaus/Appendix/PermutationLoop.lean) adapt the support-decreasing argument from Bhavik Mehta’s [Mathlib proof](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Convex/Birkhoff.lean) to record a decomposition trace and bound the number of steps. Copyright (c) 2024 Bhavik Mehta. All sources in this section use Apache-2.0.

## Lean and Mathlib

| Component | Exact active pin | License | Source |
|---|---|---|---|
| Lean 4 | `leanprover/lean4:v4.35.0` | Apache-2.0 | [leanprover/lean4](https://github.com/leanprover/lean4/tree/v4.35.0) |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` | Apache-2.0 | [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) |

Lean is installed through its pinned toolchain. Mathlib is fetched by Lake;
its original license and source notices remain in the fetched package,
including `lean/.lake/packages/mathlib/LICENSE`. The Lean distribution
retains its own license and bundled-component notices. This repository does
not redistribute a Lean toolchain or compiled Mathlib cache.

The metric-distortion and shared voting proofs use the pinned Mathlib APIs,
including `Sion.exists_isSaddlePointOn` for the finite-simplex minimax
argument and `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc` for the
exponential-weights analysis. These are imported Mathlib declarations;
their source remains in the fetched Mathlib package.

## Mathlib companion packages

The companion pins below match the accepted Mathlib dependency lock and are
also explicit in the release's Lake configuration. They are fetched rather
than copied into this source release. Each fetched package retains its
original `LICENSE` and any source notices; these are available under
`lean/.lake/packages/<package>/` after dependency retrieval.

| Package | Repository | Exact revision | License |
|---|---|---|---|
| plausible | [leanprover-community/plausible](https://github.com/leanprover-community/plausible) | `dfa4f38190d07c37e315953e08b90fe2d95b3c24` | Apache-2.0 |
| LeanSearchClient | [leanprover-community/LeanSearchClient](https://github.com/leanprover-community/LeanSearchClient) | `d6b4c7be5be75ec4917c873ac50c756dc1436372` | Apache-2.0 |
| importGraph | [leanprover-community/import-graph](https://github.com/leanprover-community/import-graph) | `a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93` | Apache-2.0 |
| proofwidgets | [leanprover-community/ProofWidgets4](https://github.com/leanprover-community/ProofWidgets4) | `df72b022e558978a1c50264cfc4d7fec86fa8e04` | Apache-2.0 |
| aesop | [leanprover-community/aesop](https://github.com/leanprover-community/aesop) | `4a174c490d8707121c4a9290800489f105d85e07` | Apache-2.0 |
| Qq | [leanprover-community/quote4](https://github.com/leanprover-community/quote4) | `dce0ad79c486cb1fb504af04f953c3466b0c6db8` | Apache-2.0 |
| batteries | [leanprover-community/batteries](https://github.com/leanprover-community/batteries) | `66e469188fe07963e5cf666c7d4433f45b8131c5` | Apache-2.0 |
| Cli | [leanprover/lean4-cli](https://github.com/leanprover/lean4-cli) | `c24fe6078c630e89b489bffe59b3e20ac30d12c8` | MIT |

The fetched Cli license includes the notice `Copyright (c) 2021 mhuisi`.
Its MIT terms remain applicable to that dependency. The project's Apache-2.0
license does not replace any third-party license or notice.
