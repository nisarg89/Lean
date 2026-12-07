import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedNumericPhysicalCategory
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput
import Mathlib.Tactic

/-!
# Fixed physical-copy quotient instruction

A physical copied item has index `Q*g+c`, with `c<Q`. One bounded RAM
division recovers the expanded good `g`; all category and row formulas
then ignore the copy label.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedCopyIndexRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Recover the original expanded-good index of a copied physical item. -/
def decodeGood : Com :=
  .assign "copy.good"
    (.div (.var "copy.z") (.var "copy.Q"))

theorem decodeGood_spec
    (B z Q : ℕ) (hzB : z < B) (hQB : Q < B) :
    Spec B
      (fun σ => σ.vars "copy.z" = z ∧
        σ.vars "copy.Q" = Q)
      decodeGood
      (fun σ τ =>
        τ.vars "copy.good" = z / Q ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      4 := by
  intro σ ⟨hz, hQ⟩
  have hzEval : (Expr.var "copy.z").evalB B σ = some z := by
    simpa only [hz] using
      (evalB_var (B := B) (σ := σ) (x := "copy.z")
        (by simpa only [hz] using hzB))
  have hQEval : (Expr.var "copy.Q").evalB B σ = some Q := by
    simpa only [hQ] using
      (evalB_var (B := B) (σ := σ) (x := "copy.Q")
        (by simpa only [hQ] using hQB))
  have hdiv : (Expr.div (.var "copy.z")
      (.var "copy.Q")).evalB B σ = some (z / Q) := by
    have hdivB : z / Q < B :=
      lt_of_le_of_lt (Nat.div_le_self z Q) hzB
    simpa only [Bop.apply_div] using
      (evalB_bin (op := .div) hzEval hQEval hdivB)
  let τ := σ.setVar "copy.good" (z / Q)
  refine ⟨τ, ?_, ?_, rfl, rfl⟩
  · simpa [τ, decodeGood, Expr.size] using Run.assign hdiv
  · simp [τ]

/-- On a canonical physical item the decoded register equals its
expanded good, for every copy label. -/
theorem decodeGood_physical_spec
    {A Q : ℕ} (hQ : 0 < Q)
    (g : Fin A) (c : Fin Q) (B : ℕ)
    (hzB : (finProdFinEquiv (g, c)).val < B)
    (hQB : Q < B) :
    Spec B
      (fun σ =>
        σ.vars "copy.z" = (finProdFinEquiv (g, c)).val ∧
        σ.vars "copy.Q" = Q)
      decodeGood
      (fun σ τ =>
        τ.vars "copy.good" = g.val ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      4 := by
  intro σ hσ
  obtain ⟨τ, hr, hgood, harr, hout⟩ :=
    decodeGood_spec B (finProdFinEquiv (g, c)).val Q
      hzB hQB σ hσ
  refine ⟨τ, hr, ?_, harr, hout⟩
  rw [hgood]
  exact expandedPhysicalCopy_div hQ g c

end ExpandedCopyIndexRAM
end FairDivision.FE.Hardness
