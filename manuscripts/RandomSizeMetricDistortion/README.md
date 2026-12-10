# Draw, Then Draw: The Metric Distortion of Random-Size Stable Lotteries

Lean 4 formalization of

- [Draw, Then Draw: The Metric Distortion of Random-Size Stable Lotteries](https://www.cs.toronto.edu/~nisarg/papers/metric-distortion.pdf) by Nisarg Shah, with AI assistance as described in the paper. [Lean certificate](Certificate.lean)

## Results formalized

**Model.** Voters rank candidates strictly. Distances are pseudometrics on the finite voter and candidate set that respect those rankings. Random-size stable lotteries use a distribution over positive numbers of draws, with index `k` representing `k+1` draws. The approximation program counts arithmetic operations and exponential evaluations in the real-arithmetic model. [Definitions](Definitions.lean) · [Theorem statements](Statements.lean)

| Result | Statement | Lean source |
| --- | --- | --- |
| Theorem 1 | A randomized voting rule has distortion at most $213609/100000$ on every nonempty finite profile. The bound holds for every stable lottery for the paper's specified draw law. | [Main theorem and bound for the specified draw law](Certificate.lean) · [Exact witness](StarCertificate.lean) |
| Theorem 2 | For every fixed positive-integer draw distribution, some finite profile makes every stable lottery for that distribution have distortion strictly greater than $267/125$. | [Lower bound](Certificate.lean) |
| Proposition 2 | For $n$ voters, $m\ge 2$ candidates, and $0<\varepsilon\le 1$, a fixed program finds a lottery with distortion at most $2.13609+\varepsilon$ in $O(nm^2+n^3m\log(m)/\varepsilon^2)$ operations in the real-arithmetic model. With $\varepsilon=10^-5$ it gives distortion at most $2.1361$ in polynomial time. | [Approximation program and polynomial-time corollary](Certificate.lean) |
| Introduction example | With two voters who rank two candidates in opposite order, every deterministic rule has distortion $3$ on the profile and the uniform lottery has distortion $2$. | [Two-candidate example](Certificate.lean) |
| Appendix B | Averaging stable lotteries for one and two draws can fail to produce a stable lottery for the corresponding mixture of draw counts. | [Mixing counterexample](Certificate.lean) |

## Reusable models and external results formalized

**Random-size stable lotteries.** The existence theorem (Theorem 3) uses minimax. The certificate also covers comparisons with candidate draws, rearrangement, the generating-function identity, linearity in the challenger, and the fixed-draw and maximal-lottery specializations. [Stable-lottery certificate](../../Library/Voting/Stable/Certificate.lean)

**Metric distortion.** Shared results cover rank cuts, the distortion criterion, reduction to offsets, and metric realization. Construct a `Voting.Distortion.UpperBoundCertificate` by supplying witness data and proving `Voting.Distortion.ValidCut`. Then `Voting.Distortion.distortion_le_of_certificate` bounds any stable lottery, and `Voting.Distortion.exists_stable_with_distortion_bound` gives such a lottery on every nonempty profile. [Distortion certificate](../../Library/Voting/Distortion/Certificate.lean) · [Shared voting library](../../Library/Voting/README.md)

**Exact witness.** The paper's witness has nine indexed components. `MetricDistortion.starCertificate_bound` gives the bound $213609/100000$, and `starCertificate_approximation` gives the approximate-stability condition with constant $16$. [Draw law and witness](StarCertificate.lean)

## Build and audit

Install [Elan](https://github.com/leanprover/elan). The repository pins the
Lean toolchain and dependency revisions under [`lean/`](../../lean/). To run
the certificate build, audit coverage and dependency-lock checks, also install
Python 3 and run from the repository root:

```sh
python3 lean/scripts/verify-paper.py RandomSizeMetricDistortion
```

To build the Lean certificate, the paper's concrete witness, and the shared and
paper audits directly:

```sh
cd lean
lake build +RandomSizeMetricDistortion.CertificateAudit +RandomSizeMetricDistortion.StarCertificate +Voting.Audit +Voting.Distortion.Audit
```

The audits check the exported contracts and their transitive axioms. The
permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`. The
numerical certificates use exact data and proved soundness results checked by
Lean. Building from source can require substantial computational resources.

Lake reuses artifacts when its build traces match the current inputs; source or
configuration changes can require dependent modules to be rebuilt. A downloaded
build artifact is a trusted compiled import: a checksum identifies its bytes,
but does not independently recheck its proofs. For source verification, build
the paper and shared modules in a fresh checkout without imported project build
artifacts, and choose separately whether to rebuild the pinned dependencies.

## Restore the compiled proofs

Download `shared-cache-lean-4.35.0.tar`, `metric-cache-lean-4.35.0.tar`, and
`SHA256SUMS` from the [metric-distortion GitHub release](https://github.com/nisarg89/Lean/releases/tag/metric-distortion-932c28c).
Use the source checkout at that release tag. The restore procedure was tested
on Linux x86-64 with the pinned dependency packages and their compiled
artifacts already available in `lean/.lake/packages`. Other platforms and
dependency setup from scratch have not been tested with these assets.

From the repository root, set `asset_dir` to the absolute path containing both
archives and `SHA256SUMS`, then run:

```sh
asset_dir=/absolute/path/to/downloads
(cd "$asset_dir" && sha256sum -c SHA256SUMS)
cd lean
metric_cache_tmp=$(mktemp -d)
export LAKE_ARTIFACT_CACHE=true
export LAKE_CACHE_DIR="$metric_cache_tmp/cache"
mkdir -p "$metric_cache_tmp/shared" "$metric_cache_tmp/metric"
tar -xf "$asset_dir/shared-cache-lean-4.35.0.tar" -C "$metric_cache_tmp/shared"
tar -xf "$asset_dir/metric-cache-lean-4.35.0.tar" -C "$metric_cache_tmp/metric"
lake cache unstage "$metric_cache_tmp/shared"
lake cache unstage "$metric_cache_tmp/metric"
lake --no-cache --rehash --no-build build Voting +MetricDistortion.StarCertificate +RandomSizeMetricDistortion.CertificateAudit +Voting.Audit +Voting.Distortion.Audit
```

The last command checks whether Lake considers the restored artifacts fresh;
it does not rebuild them. The verification script above can then run the audits.

See the repository's [license](../../LICENSE) and
[third-party credits](../../THIRD_PARTY.md).
