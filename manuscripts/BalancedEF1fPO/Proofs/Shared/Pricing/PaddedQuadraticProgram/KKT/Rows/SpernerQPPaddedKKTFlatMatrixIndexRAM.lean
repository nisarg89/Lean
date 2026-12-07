import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryMemory
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Costed row and column arithmetic for one flat padded LP matrix entry

The generic builder exposes a single flat `build.i`. This fixed IMP+
command computes its matrix row and column by quotient and remainder of the
padded split-column count. The proof is independent of the KKT coefficient
chosen at that coordinate. It preserves the represented FE query and all
builder metadata for the later entry selector.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTFlatMatrixIndexRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE

/-- Both arithmetic operations are in the pinned IMP+ instruction set. -/
def setMatrixIndex : Com :=
  .seq
    (.assign "select.row" (.div (.var "build.i") (.var "fe.split")))
    (.assign "select.col"
      (.sub (.var "build.i")
        (.mul (.var "select.row") (.var "fe.split"))))

theorem setMatrixIndex_spec
    (B R S : ℕ) (q : SpernerQPPaddedKKTQuery)
    (i : Fin (R * S))
    (hB : R * S + R + S < B) :
    Spec B
      (fun σ => q.Represented σ ∧
        σ.vars "fe.rows" = R ∧ σ.vars "fe.split" = S ∧
        σ.vars "build.i" = i.val ∧
        σ.vars "build.count" = R * S + R + S)
      setMatrixIndex
      (fun _ τ => q.Represented τ ∧
        τ.vars "fe.rows" = R ∧ τ.vars "fe.split" = S ∧
        τ.vars "build.i" = i.val ∧
        τ.vars "build.count" = R * S + R + S ∧
        τ.vars "select.row" = i.val / S ∧
        τ.vars "select.col" = i.val % S ∧
        i.val / S < R ∧ i.val % S < S)
      20 := by
  have hSpos : 0 < S := by
    by_contra h
    have hzero : S = 0 := by omega
    subst S
    exact (Nat.not_lt_zero i.val) i.isLt
  have hiB : i.val < B := i.isLt.trans (by omega)
  have hSB : S < B := by omega
  have hdivB : i.val / S < B :=
    (Nat.div_le_self _ _).trans_lt hiB
  have hmulB : (i.val / S) * S < B :=
    (Nat.div_mul_le_self _ _).trans_lt hiB
  have hmodB : i.val - (i.val / S) * S < B :=
    (Nat.sub_le _ _).trans_lt hiB
  have hmod : i.val - (i.val / S) * S = i.val % S := by
    simpa [Nat.mul_comm] using
      (Nat.mod_eq_sub_mul_div (x := i.val) (k := S)).symm
  have hrow : i.val / S < R := by
    apply (Nat.div_lt_iff_lt_mul hSpos).2
    simpa [Nat.mul_comm] using i.isLt
  have hcol : i.val % S < S := Nat.mod_lt _ hSpos
  rintro σ ⟨hq, hR, hS, hi, hcount⟩
  have hrun : ∃ τ, Run B setMatrixIndex σ τ 20 ∧
      τ.vars "select.row" = i.val / S ∧
      τ.vars "select.col" = i.val % S := by
    run_vcg
    all_goals simp_all [setMatrixIndex, Env.setVar,
      Bop.apply_div, Bop.apply_mul, Bop.apply_sub, hmod]
  obtain ⟨τ, hr, hτrow, hτcol⟩ := hrun
  have hqτ : q.Represented τ :=
    q.represented_frame hq hr
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by
        intro a ha s hs
        change a ++ s ∉ ([] : List String)
        simp)
  exact ⟨τ, hr, hqτ,
    (hr.frame_var "fe.rows" (by decide)).trans hR,
    (hr.frame_var "fe.split" (by decide)).trans hS,
    (hr.frame_var "build.i" (by decide)).trans hi,
    (hr.frame_var "build.count" (by decide)).trans hcount,
    hτrow, hτcol, hrow, hcol⟩

end FairDivision.FE.SpernerQPPaddedKKTFlatMatrixIndexRAM
