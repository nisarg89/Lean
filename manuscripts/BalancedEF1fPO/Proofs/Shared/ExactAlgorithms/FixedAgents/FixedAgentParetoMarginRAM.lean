import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoLaxQueryWriter
import ArithmeticPrograms.LinearProgramming.LaxOptimalCertificateRamReader
import Lax109476Proofs.RamRationalArrays
import Mathlib.Tactic

/-!
# Costed positivity bit for a parsed rational LP margin

The published optimal-certificate reader places primal coordinates
first in three represented rational arrays. This leaf reads one
coordinate and emits one Boolean word, using only its canonical sign
and numerator fields. The full reply parser also handles infeasible
and unbounded tags and is separate.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays

/-- Canonical sign and nonzero numerator characterize positivity. -/
theorem rational_positive_iff_canonical_fields (q : ℚ) :
    0 < q ↔ rationalSign q = 0 ∧ 0 < q.num.natAbs := by
  constructor
  · intro hq
    have hnum : 0 < q.num := Rat.num_pos.mpr hq
    refine ⟨by simp [rationalSign, show ¬ q.num < 0 by omega], ?_⟩
    exact Int.natAbs_pos.mpr (ne_of_gt hnum)
  · rintro ⟨hsign, hmag⟩
    have hnonzero : q.num ≠ 0 := Int.natAbs_pos.mp hmag
    by_cases hneg : q.num < 0
    · simp [rationalSign, hneg] at hsign
    · exact Rat.num_pos.mp (by omega)

/-- A fixed two-condition IMP+ command emits exactly the positivity bit
from a canonical rational already loaded in the left registers. -/
def rationalParetoEmitPositiveLeft : Com :=
  .ite (.eq (.var "left.s") (.lit 0))
    (.ite (.lt (.lit 0) (.var "left.n"))
      (.write (.lit 1)) (.write (.lit 0)))
    (.write (.lit 0))

/-- The canonical left registers yield the correct output word with
at most ten IMP+ instructions. -/
theorem rationalParetoEmitPositiveLeft_spec
    (B : ℕ) (q : ℚ) (hB : 1 < B) (hnB : q.num.natAbs < B) :
    Spec B (LeftOutput q)
      rationalParetoEmitPositiveLeft
      (fun σ τ =>
        τ.out = σ.out ++ [if 0 < q then 1 else 0])
      10 := by
  intro σ hleft
  have hsign := hleft.1
  have hnum := hleft.2.1
  have hSignBound : σ.vars "left.s" < B := by
    rw [hsign]
    exact (rationalSign_le_one q).trans_lt hB
  have hNumBound : σ.vars "left.n" < B := by
    rw [hnum]
    exact hnB
  by_cases hq : 0 < q
  · have hfields :=
      (rational_positive_iff_canonical_fields q).mp hq
    run_vcg
    all_goals simp_all [rationalParetoEmitPositiveLeft,
      LeftOutput]
  · by_cases hs : rationalSign q = 0
    · have hz : q.num.natAbs = 0 := by
        by_contra hne
        exact hq ((rational_positive_iff_canonical_fields q).mpr
          ⟨hs, Nat.pos_of_ne_zero hne⟩)
      run_vcg
      all_goals simp_all [rationalParetoEmitPositiveLeft,
        LeftOutput]
    · run_vcg
      all_goals simp_all [rationalParetoEmitPositiveLeft,
        LeftOutput]

end FairDivision.FE
