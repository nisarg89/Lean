import Lax109476Proofs.RamRational
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# The shared natural-dimension quotient as a canonical rational

These two declarations are moved unchanged from
`FE.SpernerQPLinearCoefficientRAM`; the original module reexports the same
names. Section 5's Pareto LP literal writer uses this fixed scalar primitive
without importing the unrelated QP row classifier.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPLinearCoefficientRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational

def quotientFraction : Com :=
  .seq (.assign "rat.s" (.lit 0))
    (.seq (.assign "rat.n" (.div (.var "fe.m") (.var "fe.n")))
      (.assign "rat.d" (.lit 1)))

theorem quotientFraction_spec (B n m : ℕ)
    (hB : 1 < B) (hnB : n < B) (hmB : m < B) :
    Spec B
      (fun σ => σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m)
      quotientFraction
      (fun _ τ => FractionOutput (((m / n : ℕ) : ℚ)) τ ∧
        τ.vars "fe.n" = n ∧ τ.vars "fe.m" = m)
      10 := by
  have hquotB : m / n < B :=
    (Nat.div_le_self _ _).trans_lt hmB
  rintro σ ⟨hn, hm⟩
  run_vcg
  all_goals simp_all [quotientFraction,
    FractionOutput, Lax109476Proofs.RamRational.fractionValue,
    Env.setVar, Bop.apply_div]
  all_goals simp only [← Int.natCast_ediv, Int.natAbs_natCast]

end FairDivision.FE.SpernerQPLinearCoefficientRAM
