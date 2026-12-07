import Algorithms.Complexity.EndOfLine.Words.EndOfLineCore
import Mathlib.Data.Fintype.Pi

/-!
# Finite Boolean-circuit End-of-Line relation

This gives the concrete finite search relation used by the FE reduction.
`S` and `P` are functions on fixed-length Boolean words. Their compact
circuit encodings and the polynomial-time reduction remain separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

abbrev EOLWord (bits : ℕ) := Fin bits → Bool

/-- The circuits and the standard promised initial edge. -/
structure FiniteEOLInstance (bits : ℕ) where
  successor : EOLWord bits → EOLWord bits
  predecessor : EOLWord bits → EOLWord bits
  source : EOLWord bits
  sourcePred : predecessor source = source
  sourceMoves : successor source ≠ source
  firstEdgeValid : predecessor (successor source) = source

/-- A noninitial vertex where the raw successor and predecessor circuits
are inconsistent in at least one direction. -/
def FiniteEOLInstance.IsSolution {bits : ℕ}
    (E : FiniteEOLInstance bits) (v : EOLWord bits) : Prop :=
  v ≠ E.source ∧
    (E.predecessor (E.successor v) ≠ v ∨
      E.successor (E.predecessor v) ≠ v)

/-- Finite End-of-Line totality follows from the verified-pointer
endpoint theorem. This is the parity fact, not a complexity bound. -/
theorem FiniteEOLInstance.exists_solution {bits : ℕ}
    (E : FiniteEOLInstance bits) :
    ∃ v : EOLWord bits, E.IsSolution v := by
  classical
  obtain ⟨v, hne, _, hsucc⟩ :=
    exists_circuit_end_of_line E.successor E.predecessor
      E.source E.sourcePred E.sourceMoves E.firstEdgeValid
  refine ⟨v, hne, Or.inl ?_⟩
  intro hvalid
  have hs : verifiedSuccessor E.successor E.predecessor v =
      some (E.successor v) := by
    simp [verifiedSuccessor, hvalid]
  rw [hs] at hsucc
  cases hsucc

end FairDivision.FE
