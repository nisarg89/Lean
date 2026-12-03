# Lax rational ellipsoid and word RAM sources

The strongly polynomial certificate uses this 25-module fragment of three Lax submissions. The source namespaces are preserved. [File inventory and SHA-256 digests](UPSTREAM-CLOSURE.json)

| Submission | Authors and contributors | Pinned source | Included files | License |
|---|---|---|---|---|
| Linear Programming: Duality, Certificates, and Polynomial-Time Optimization | Édouard Bonnet and Codex 6.1 | [EdouardBonnet/lax-109476 at `0a042604`](https://github.com/EdouardBonnet/lax-109476/tree/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864) | 22 modules in `Lax109476` and `Lax109476Proofs` | [Apache 2.0](licenses/Lax109476/LICENSE) |
| Computability and polynomial-time equivalence of Turing machines and word RAMs | Szymon Toruńczyk and GPT 5.6 | [szymtor/RAM-TM at `134e398c`](https://github.com/szymtor/RAM-TM/tree/134e398cef46599371df99f10c9007bc34ba3868) | `Lax759944.BinaryWordEncoding` and `Lax759944.RamPolytime` | [Apache 2.0](licenses/Lax759944/LICENSE) |
| Word RAM | Jan Dreier and the submission contributors | [lax-archive/lax-submissions at `9394e531`, `word-ram`](https://github.com/lax-archive/lax-submissions/tree/9394e531cc51cb67a0214bca3f9264dfe97ba5c7/word-ram) | `Lax808846.Ram` | [Apache 2.0](licenses/Lax808846/LICENSE) |

The Lean 4.35 port updates `Finset.prod_le_prod` to `Finset.prod_le_prod₀` in `DeterminantBounds.lean` and `EllipsoidDeterminant.lean`. Both files carry a change notice. The source excerpt contains the rational encoding, ellipsoid precision and termination proofs, and the word RAM definitions they require. It excludes the separately MIT-licensed Fourier–Motzkin adaptation in the upstream LP submission.
