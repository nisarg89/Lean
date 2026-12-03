# Computing Fair and Efficient Allocations of Indivisible Goods

This is the lean certification of the manuscript posted at [this link](https://www.cs.toronto.edu/~nisarg/papers/ef1-fpo-poly.pdf) by Max Dupré la Tour, Ayumi Igarashi, Ryoga Mahara, Frédéric Meunier, Nisarg Shah, and Vignesh Viswanathan.

Import `EF1FPO.Certificate` for all four headline theorems and the chores lemma in Appendix C. The goods results apply to any positive number of agents with nonnegative rational additive valuations. Every original good receives an owner, including goods that all agents value at zero. [Combined certificate](Certificate.lean) · [Allocation and fairness definitions](Core/Model.lean)

| Manuscript result | Lean guarantee |
| --- | --- |
| Theorem 1 | A deterministic algorithm computes an EF1 and fractionally Pareto optimal (fPO) allocation in time polynomial in the binary input length. [Binary certificate](Binary/Certificate.lean) |
| Theorem 2 | A deterministic strongly polynomial algorithm computes an EF1 and Pareto optimal (PO) allocation. It uses the program for Theorem 3 and restricts Pareto comparisons to integral allocations. [PO corollary](StronglyPolynomial/Pareto.lean) |
| Theorem 3 | A deterministic strongly polynomial algorithm computes an EF1 and fPO allocation. Its instruction count is polynomial in the numbers of agents and goods, and the bit lengths of all intermediate scalars are polynomial in the input size. [Strongly polynomial certificate](StronglyPolynomial/Certificate.lean) |
| Theorem 4 | For each fixed number $n$ of agents, an explicit deterministic program computes an EF1 and fPO allocation in $O_n(m\log^{n-1}(m+1))$ rational arithmetic operations and comparisons on $m$ goods. The bound covers preparation, weight computation, rounding, and restoration of the original goods. [Fixed-agent program and certificate](FixedAgents/Certificate.lean) |
| Appendix C | A two-agent, three-chore instance has distinct KKM points $(1/3,2/3)$ and $(2/3,1/3)$, each supporting a unique allocation. The market graph is a forest at every positive weight vector. The conclusions persist under small simultaneous changes to all six costs, including under the stated shrunken-simplex convention. [Chores lemma and perturbations](Chores/NonuniqueKKM.lean) |

EF1 allows each agent to remove one good from another agent's nonempty bundle before comparing it with her own. PO considers improvements by reassigning whole goods. fPO also rules out improvements using real fractional shares. A Pareto improvement must weakly benefit every agent and strictly benefit at least one.

## Reusable models and external results formalized

**Finite chore markets.** `FairDivision.ChoreMarkets` defines supported allocations, prices, spending, KKM points, and the market graph for additive costs. Support is equivalent to minimizing total weighted cost. [Chore markets](../../Library/FairDivision/ChoreMarkets.lean)

**Arithmetic programs.** `ArithmeticPrograms.Arithmetic` gives exact rational arithmetic and comparison instructions, an evaluator that counts the instructions executed, and proofs for composing these costs. [Arithmetic programs](../../Library/ArithmeticPrograms/Arithmetic.lean)

The polynomial-time certificates also use OpenAI's formalized sign-search program. The strongly polynomial proof uses formalized small integer witnesses and ellipsoid bounds. [Sources, revisions, and licenses](../../THIRD_PARTY.md)

## Build and audit

With Git, Python 3, and elan installed, run this from the repository root. Lake uses the pinned Lean 4.35.0 toolchain and Mathlib revision.

```sh
python3 lean/scripts/verify-paper.py EF1FPO
```

This builds the combined certificate and checks the transitive axioms of all eight named results. It compares seven manuscript statement types and the bodies of 27 definitions against frozen declarations in independent Lean environments. The eighth result certifies the concrete program used for Theorem 4. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`. To build just the certificate, run `lake build +EF1FPO.Certificate` from `lean/`. [Audit declarations](CertificateAudit.lean) · [Expected results](../../lean/verification/ef1-fpo-endpoints.json) · [Statement comparison](../../lean/ComparatorChallenges/EF1FPORegression.json)

### Restore the compiled certificate

Check out the source tagged `EF1FPO` and download `ef1-fpo-joint-cache-lean-4.35.0-linux-x86_64.tar` and `SHA256SUMS` from the same release. The archive is for Linux x86-64 and Lean 4.35.0. It uses the pinned Lake packages and their compiled prerequisites, including Mathlib. From `lean/`, run `lake exe cache get` to obtain the dependency cache if needed. Then set `asset_dir` to the directory containing both release files and run the following from the repository root. [EF1FPO release](https://github.com/nisarg89/Lean/releases/tag/EF1FPO) · [Dependency pins](../../lean/lake-manifest.json)

```sh
asset_dir=/absolute/path/to/assets
(cd "$asset_dir" && sha256sum -c SHA256SUMS)
cd lean
cache_tmp=$(mktemp -d)
export LAKE_ARTIFACT_CACHE=true
export LAKE_CACHE_DIR="$cache_tmp/cache"
mkdir "$cache_tmp/stage"
tar -xf "$asset_dir/ef1-fpo-joint-cache-lean-4.35.0-linux-x86_64.tar" -C "$cache_tmp/stage"
lake cache unstage "$cache_tmp/stage"
python3 scripts/verify-paper.py EF1FPO --no-build
```
