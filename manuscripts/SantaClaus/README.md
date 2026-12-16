# Approximating Santa Claus with Additive Valuations

The Lean formalization uses rational inputs and explicit bit programs. The [certificate](Certificate.lean) imports the proofs. The [axiom audit](CertificateAudit.lean) checks all [27 endpoints](../../lean/verification/santa-claus-endpoints.json). The [statement regression](../../lean/ComparatorChallenges/SantaClausRegression.json) also checks 132 declarations that give the statements their meaning.

| Manuscript result | Proofs |
| --- | --- |
| Theorem 1. Uniform deterministic approximation, fixed accuracy and quasipolynomial time | [Algorithm](Algorithm/Main.lean) |
| Theorem 2. An effectively subpolynomial approximation implies `FPT = W[1]` | [Parameterized hardness](Hardness/Effective.lean) |
| Theorem 3. Quantitative SAT running time and its specializations | [SAT](Hardness/Quantitative.lean) · [List problems, Clique and Subset Sum](Hardness/ListResults.lean) |
| Theorem 4. Dependence on accuracy | [Clique and row-constrained clique](Hardness/Accuracy.lean) · [SAT](Hardness/AccuracySAT.lean) |
| Theorem 5. Directed Steiner Tree, measured by vertices or terminals | [Steiner tree](Applications/Steiner.lean) |
| Corollary 1. The gap promise problem is in XP and is W[1]-hard | [Promise problem](Hardness/Parameterized.lean) |
| Corollary 2. Makespan hardness, even for two finite processing times and at most three eligible machines per job | [Makespan](Applications/Makespan.lean) |
| Proposition 1. Individual utility guarantees for a lottery and a deterministic allocation | [Allocation](Appendix/Lottery.lean) |
| Proposition 2. Conditional symmetry and the expected half-utility guarantee | [Symmetry](Appendix/Symmetry.lean) |

The audit also covers [cutoff removal](Hardness/Cutoff.lean) and one-sided randomized consequences for [Santa Claus](Applications/Randomized.lean), [SAT](Applications/RandomFirstCrossing.lean), [makespan and Steiner tree](Applications/RandomApplications.lean).

**Efficient rounding.** Two supplemental randomized results make the paper’s rounding convention explicit. [`randomizedPowerSaving`](Applications/RandomQuantitative.lean) assumes efficient rounding for the exponent `3/(3+ε)`. [`randomizedCompression`](Applications/RandomCompression.lean) assumes it for `ε/(4+ε)` and `ε/(6+ε)`. For a fixed exponent `e`, [`PowerRounding e`](Hardness/ScanBounds.lean) requires a polynomial-time algorithm that, given a positive integer `n` in binary, returns an integer between `n^e` and `2 n^e`. [`rationalPowerRounding`](Hardness/Rates.lean) proves this for every nonnegative rational exponent.

## Reusable models and external results formalized

**Bit programs and complexity classes.** The shared modules define deterministic and randomized [bit programs](../../Library/Algorithms/SC/Bit.lean), [parameterized classes](../../Library/Algorithms/SC/Classes.lean) and [SAT and other source problems](../../Library/Algorithms/SC/Sources.lean).

**Allocation and graph models.** The models cover [max-min allocation](../../Library/FairDivision/SC/Model.lean), [unrelated-machine makespan with eligibility constraints](../../Library/Algorithms/SC/Scheduling.lean) and [unweighted Directed Steiner Tree](../../Library/Algorithms/SC/Steiner.lean).

**Randomized compression.** The shared proofs bound the probability of any collision in a finite family for [signed sums](../../Library/Algorithms/SC/PrimeCompression.lean) and [binary linear maps](../../Library/Algorithms/SC/LinearCompression.lean).

**Algebraic geometry codes.** The [code construction](../../Library/Algorithms/SC/Codes.lean) uses the [Garcia–Stichtenoth tower](../../Library/Algorithms/SC/Tower.lean), Riemann–Roch spaces and evaluation at rational splitting places. The [source credits](../../THIRD_PARTY.md) identify the adapted proofs and licenses.

## Build and verify

From the repository root, run the pinned source build, transitive axiom audit and statement regression.

```sh
cd lean
python3 scripts/verify-paper.py SantaClaus
```

## Restore the compiled proofs

The cache targets Linux x86-64 and Lean 4.35.0. Check out the release source and put all `santa-claus-cache-lean-4.35.0-linux-x86_64-NN.tar.gz` archives and `SHA256SUMS` in one directory. Set `asset_dir` to its absolute path. The restore also uses the pinned Mathlib package cache. [SantaClaus release](https://github.com/nisarg89/Lean/releases/tag/SantaClaus) · [Dependency pins](../../lean/lake-manifest.json)

Run from the repository root in Bash.

```sh
(
  set -euo pipefail
  asset_prefix=santa-claus-cache-lean-4.35.0-linux-x86_64
  (cd "$asset_dir" && sha256sum -c SHA256SUMS)
  cd lean
  lake exe cache get
  santa_cache=$(mktemp -d)
  trap 'rm -rf "$santa_cache"' EXIT
  mkdir "$santa_cache/stage"
  for archive in "$asset_dir"/"$asset_prefix"-[0-9][0-9].tar.gz; do
    tar -xzf "$archive" -C "$santa_cache/stage"
  done
  export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
  export LAKE_CACHE_DIR="$santa_cache/artifacts"
  lake cache unstage "$santa_cache/stage"
  for index in "$santa_cache"/stage/*/outputs.jsonl; do
    [ -f "$index" ] || continue
    package_stage=$(dirname "$index")
    lake cache unstage "$package_stage" "$(basename "$package_stage")"
  done
  python3 scripts/verify-paper.py SantaClaus --no-build
)
```
