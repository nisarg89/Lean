/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger, Aviv Bar Natan.
Released under Apache 2.0 license as described in the file LICENSE.

Compatibility slice from leanprover/cslib at
311d27ad8458b61e9b7461fc83a480e4be97aef2:
  Cslib/Computability/Machines/Turing/MultiTape/Deterministic.lean
  Cslib/Computability/Machines/Turing/MultiTape/Configuration.lean
The shared project pins CSLib 94ea80f41a5678fce997a004f0d8d12dbe47cc4b,
whose step and inputSymbol definitions are identical but omit these helpers.
-/

module
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic

public section

namespace Complexity.CslibCompat

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

/-- One live step is the transition action applied to the configuration.
This is the later CSLib helper, under a port-local compatibility namespace. -/
theorem step_apply_of_state {tm : Turing.MultiTapeTM k Symbol State}
    {cfg : Turing.Cfg k Symbol State input} {q : State}
    (h : cfg.state = some q) :
    tm.step cfg = (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg := by
  rw [Turing.MultiTapeTM.step, h]

/-- Either native input boundary reads a blank. The proof is the upstream
helper applied to the unchanged pinned configuration definition. -/
theorem inputSymbol_eq_none_of_boundary {cfg : Turing.Cfg k Symbol State input}
    (h : cfg.inputPos.val = 0 ∨ cfg.inputPos.val = input.length + 1) :
    cfg.inputSymbol = none := by
  grind [Turing.Cfg.inputSymbol]

end Complexity.CslibCompat
