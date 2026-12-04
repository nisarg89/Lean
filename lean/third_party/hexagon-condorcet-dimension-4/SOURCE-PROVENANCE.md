# Elections with Condorcet Dimension 4

The ordinal witness uses the finite-election construction and grade records
from *Elections with Condorcet Dimension 4*, released through Hexagon.
The source repository is `pras1712/condorcet-dimension-4`, pinned at
`9062a014de059c0431708fb7efba3e02a4b85df4`. The manuscript credits GPT‑6.2
Astra with the original proofs and Gemini 4 Carbon and Neon with editorial
work. The repository contains the Lean formalization and the grade data.
[Upstream Lean source](https://github.com/pras1712/condorcet-dimension-4/tree/9062a014de059c0431708fb7efba3e02a4b85df4/Lean) · [Hexagon manuscript](https://hexagonmath.org/2611.00898v1)

`Elections.lean`, `Rectangle.lean`, `RowMenus.lean` and the `Condorcet/`
modules other than `Condorcet/Certificate.lean` are unchanged. The original
[`pair-menus.json`](pair-menus.json) is unchanged, with SHA‑256
`3c3470a2e1dbb96dec7fda62de51d68e534cde11ad200189debe4b70e2431c0b`.

`Checker.lean`, `LiteralWords.lean`, `WeightedRows.lean` and
`Condorcet/Certificate.lean` adapt upstream modules to check the same grade
records in Lean's kernel. The additional modules supply literal tables and
checked exclusion, coverage and total-weight evidence. `Checker.lean` embeds
the original grade records, so Lake tracks this JSON as a source input.

The pinned repository provides no identified software license for these
files. The preprint's published CC BY terms cover the preprint.
