# Lax rational optimization and computation sources

The strongly polynomial EF1FPO certificate uses the original 25-module excerpt of three Lax submissions. Balanced EF1 and fPO also imports the checked rational optimization, machine simulation, and subroutine composition proof ports. The source namespaces are preserved. [File inventory and SHA-256 digests](UPSTREAM-CLOSURE.json)

| Submission | Authors and contributors | Pinned source | Included files | License |
|---|---|---|---|---|
| Linear Programming: Duality, Certificates, and Polynomial-Time Optimization | Édouard Bonnet and Codex 6.1 | [EdouardBonnet/lax-109476 at `0a042604`](https://github.com/EdouardBonnet/lax-109476/tree/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864) | 22 modules in `Lax109476` and `Lax109476Proofs` | [Apache 2.0](licenses/Lax109476/LICENSE) |
| Computability and polynomial-time equivalence of Turing machines and word RAMs | Szymon Toruńczyk and GPT 5.6 | [szymtor/RAM-TM at `134e398c`](https://github.com/szymtor/RAM-TM/tree/134e398cef46599371df99f10c9007bc34ba3868) | `Lax759944.BinaryWordEncoding` and `Lax759944.RamPolytime` | [Apache 2.0](licenses/Lax759944/LICENSE) |
| Word RAM | Jan Dreier and the submission contributors | [lax-archive/lax-submissions at `9394e531`, `word-ram`](https://github.com/lax-archive/lax-submissions/tree/9394e531cc51cb67a0214bca3f9264dfe97ba5c7/word-ram) | `Lax808846.Ram` | [Apache 2.0](licenses/Lax808846/LICENSE) |
| Compositional polynomial time | Szymon Toruńczyk and the submission contributors | [szymtor/compositional-polytime at `7fadbfd0`](https://github.com/szymtor/compositional-polytime/tree/7fadbfd005b359a66ccc1165b2d1becddb2906b8) | 20 modules in `Lax218471` and `Lax218471Proofs` | [Apache 2.0](licenses/Lax218471/LICENSE) |

The original Lean 4.35 excerpt updates `Finset.prod_le_prod` to `Finset.prod_le_prod₀` in `DeterminantBounds.lean` and `EllipsoidDeterminant.lean`. Both files retain their notices. The larger proof port includes the rational linear-programming solver, word RAM correctness proofs, and the forward RAM-to-Turing simulation. The imported elimination proofs retain Jyotirmoy Bhattacharya's MIT notices in their source headers and in the [Fourier–Motzkin attribution](licenses/FourierMotzkin/LICENSE).
