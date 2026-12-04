# Core with Additaments for Additive Elections

The manuscript reports results developed by OpenAI models under the guidance of Benjamin Cookson, Jakob de Raaij, Nisarg Shah, and Piotr Skowron. It builds on the approval-core existence theorem of Becker, Greger, and Peters and on an earlier draft by the four researchers. [Approval-core manuscript](https://arxiv.org/abs/2609.11912v2)

Import `AdditamentCore.Certificate` for all six results. Candidate costs and the budget are positive. Utilities are nonnegative and additive, with each voter's highest candidate utility normalized to one. An additament is an allowance used when comparing the selected committee with an objection. The additament core uses each voter's favorite unselected candidate. The justified variant uses her favorite candidate in the objection outside the committee. The plus variant also excludes fractional objections. [Certificate](Certificate.lean) · [Theorem statements](Theorems.lean) · [Definitions](../../Library/Voting/ParticipatoryBudgeting/Core.lean)

| Theorem | Result |
| --- | --- |
| 1. Joint Droop guarantees | For every election, one committee is in the additament core+ and is 6-Lindahl1 at the Droop quota. It is also in the core up to one and the 6-justified additament core, and it satisfies core+ on approval ballots. With unit costs and an integer budget $k$ no greater than the number of candidates, it has exactly $k$ members. [Lean proof](Proofs/Prices/Simultaneous.lean) |
| 2. Factor four | Every election has a 4-Lindahl1 committee at the Droop quota, which is also in the 4-justified additament core. [Lean proof](Proofs/Prices/Completion.lean) |
| 3. Lower bound below two | For every $1\leq \alpha<2$, a unit-cost election with budget 34 has empty $\alpha$-justified additament core at both quotas, even when objections must propose committees disjoint from the selected one. [Copy reduction](Proofs/Ordinal/CopyReduction.lean) · [Budget-34 witness](../../Library/Voting/Ordinal/Budget34Witness.lean) |
| 4. Consequence for ordinal elections | If a factor $1\leq \alpha<4$ always suffices for the Hare justified additament core with unit costs, every ordinal election with at least $k>0$ candidates has a $4/k$-undominated set of exactly $k$ candidates. [Lean proof](Proofs/Ordinal/CopyReduction.lean) |
| 5. Harmonic entropy | Harmonic entropy has a winner in every election. Each winner is in the core up to one and the $(1+c_0)$-additament core at the Hare quota, for $c_0=3/(\pi^2-6)<0.776$. The factor is tight even with a unique winner, utilities in $\{0,1/n,1\}$, and costs in $\{1,n\}$, where $n$ counts voters. [Guarantees](Proofs/Entropy/Bounds.lean) · [Sharpness](Proofs/Entropy/Sharpness.lean) |
| 6. One algorithm for both quotas | A fixed rational RAM program returns a committee in the Hare additament core+ and the Droop additament core. For unit costs, the instruction count is polynomial in the numbers of voters and candidates and intermediate scalar and address widths are polynomial in the input length. For integral costs and budget $b$, the instruction and width bounds are polynomial in the input length plus $b$. The input has rational utilities and an integral budget. [Computation contract](Proofs/Computation/Contract.lean) · [Fixed-program proof](Proofs/Computation/FinalSearchRAM.lean) |

## Reusable models and external results formalized

**Participatory budgeting and personalized prices.** The model gives Hare and Droop affordability for both whole and fractional proposals. It connects the approval specialization to the assignment formulation of core+ and formalizes the Lindahl1 price certificate. [Election model](../../Library/Voting/ParticipatoryBudgeting/Model.lean) · [Core and prices](../../Library/Voting/ParticipatoryBudgeting/Core.lean)

**Payments and harmonic entropy.** The library formalizes reserve-based payments, their fractional certificate, the clipping inverse, and the harmonic entropy objective with its maximum-cost tie break. [Payments](../../Library/Voting/ParticipatoryBudgeting/Payments.lean) · [Clipping](../../Library/Voting/ParticipatoryBudgeting/Clipping.lean) · [Harmonic rule](../../Library/Voting/ParticipatoryBudgeting/HarmonicRule.lean)

**Ordinal opposition.** The library formalizes how many voters prefer an outsider to every member of a set. Its verified budget-34 witness comes from the external construction used in the manuscript. [Opposition](../../Library/Voting/Ordinal/Opposition.lean) · [Witness](../../Library/Voting/Ordinal/Budget34Witness.lean) · [Sources and licenses](../../THIRD_PARTY.md)

**Exact budget threshold.** The subset-sum adapter computes the least total cost exceeding the budget. It uses a table bounded by twice the budget and a scan for larger singleton costs. [Algorithm and correctness](../../Library/Algorithms/BudgetThreshold.lean)

## Build and audit

With Git, Python 3, and elan installed, run this command from the repository root. It builds under Lean 4.35.0, compares the six theorem statements and their interpreting declarations against a frozen reference in a separate Lean environment, and checks all 25 named results. The permitted transitive axioms are `propext`, `Classical.choice`, and `Quot.sound`. [Statement comparison](../../lean/ComparatorChallenges/AdditamentCoreRegression.json) · [Audit](Audit.lean) · [Expected results](../../lean/verification/additament-core-endpoints.json)

```sh
python3 lean/scripts/verify-paper.py AdditamentCore
```

### Restore the compiled certificate

Use the matching source revision and obtain the cache archive and `SHA256SUMS` together. For a private candidate, use its supplied asset directory. [Public releases index](https://github.com/nisarg89/Lean/releases) · [Dependency pins](../../lean/lake-manifest.json)

The archives use Lean 4.35.0. `SHA256SUMS` lists the builds tested for this revision. The cache requires the pinned Lake packages and their compiled prerequisites, including Mathlib. From `lean/`, run `lake exe cache get` if the prerequisites are missing.

Set `asset_dir` to the directory containing the matching archive and `SHA256SUMS`. Run this from the repository root.

```sh
asset_dir=/absolute/path/to/assets
(
  set -e
  case "$(uname -s) $(uname -m)" in
    'Linux x86_64')
      platform=linux-x86_64
      verify_checksum() { sha256sum -c -; }
      ;;
    'Darwin arm64')
      platform=darwin-arm64
      verify_checksum() { shasum -a 256 -c -; }
      ;;
    *)
      printf '%s\n' 'Use the source build for this platform.' >&2
      exit 1
      ;;
  esac
  asset_name="additament-core-cache-lean-4.35.0-$platform.tar"
  (
    cd "$asset_dir"
    checksum=$(awk -v asset="$asset_name" '
      $2 == asset { line = $0; count++ }
      END { if (count != 1) exit 1; print line }
    ' SHA256SUMS)
    printf '%s\n' "$checksum" | verify_checksum
  )
  cd lean
  cache_tmp=$(mktemp -d)
  export LAKE_ARTIFACT_CACHE=true
  export LAKE_CACHE_DIR="$cache_tmp/cache"
  mkdir "$cache_tmp/stage"
  tar -xf "$asset_dir/$asset_name" -C "$cache_tmp/stage"
  lake cache unstage "$cache_tmp/stage"
  lake cache unstage "$cache_tmp/stage/fixed-point-theorems" fixed-point-theorems
  python3 scripts/verify-paper.py AdditamentCore --no-build
)
```
