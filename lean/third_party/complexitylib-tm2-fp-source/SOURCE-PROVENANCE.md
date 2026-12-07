# Complexitylib finite computation sources

This package retains the 575 Lean modules imported by the compiled
Balanced EF1 and fPO certificates. It combines the stable circuit and
complexity definitions with the development import closures for the
finite-alphabet TM2-to-FP bridge and the polynomial-time tactic. The
[per-file inventory](UPSTREAM-CLOSURE.json) identifies the baseline for
locally adapted files and hashes the released source. The three files
without a baseline entry are compatibility additions in the combined port.

The port shares the pinned Lean 4.35.0, Mathlib, and CSLib dependencies.
It also carries the existing file-local import and proof adaptations for
those pins. Both upstream snapshots are Apache-2.0 licensed and retain
their original credits.

[Stable revision](https://github.com/SamuelSchlesinger/complexitylib/tree/257ad90ec5f547894cc20f27bd828839b1bf7bbf)
· [Development revision](https://github.com/SamuelSchlesinger/complexitylib/tree/1d31cd7627ebca5290ae808c15ed74a49d227baa)
· [Development license](LICENSE) · [Stable license](licenses/stable/LICENSE)
