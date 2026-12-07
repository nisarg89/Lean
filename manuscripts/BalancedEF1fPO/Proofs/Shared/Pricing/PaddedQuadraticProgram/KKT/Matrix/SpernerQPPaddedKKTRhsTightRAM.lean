import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTMaskLocalRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Matrix.SpernerQPPaddedKKTRhsPrimalRAM
import Lax109476Proofs.RamResultNegation
import Lax109476Proofs.RamPadSelector
import Mathlib.Tactic

/-!
# Concrete active-tightness padded-KKT RHS producer

An enabled tight row has the negation of its literal FE upper RHS;
a disabled row has zero.  This command reads the detected mask bit,
uses the existing eight-family RHS selector only in the enabled branch,
and flips its result sign.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRhsTightRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE
open SpernerQPBaseRowEndpointsRAM

def selectTightRhs : Com :=
  .seq SpernerQPPaddedKKTMaskLocalRAM.readLocalMask
    (.ite (.eq (.var "base.mask") (.lit 1))
      (.seq SpernerQPPaddedKKTRhsPrimalRAM.selectPrimalRhs
        Lax109476Proofs.RamResultNegation.negateResult)
      (Lax109476Proofs.RamPadSelector.constantFraction 0))

theorem selectTightRhs_spec (B H : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (r : Fin (spernerQPRowCount q.n q.m))
    (hH : 1 ≤ H) (hn : q.n ≤ H)
    (hρ : Height q.rho H)
    (hw : ∀ i, Height (q.w i) H)
    (hv : ∀ i g, Height (q.v i g) H)
    (hM₀ : Height q.M₀ H)
    (hRowB : spernerQPRowCount q.n q.m < B)
    (h7 : 7 < B)
    (hWord : 2 * (4 * H ^ 5) ^ 2 + 3 < B) :
    Spec B
      (fun σ =>
        SpernerQPPaddedKKTMaskFlatDataBuilder.MaskedInvariant q σ ∧
        Endpoints q.n q.m σ ∧
        σ.vars "padded.local" = r.val)
      selectTightRhs
      (fun _ τ => FractionOutput
        (if q.maskNumeric r.val then
          -spernerQPBaseUpperRhsNumeric q.v q.rho q.M₀ q.w r.val
        else 0) τ)
      (360 * (4 * H ^ 5).size + 635) := by
  intro σ hσ
  obtain ⟨υ, hr₁, hmaskυ, hendυ, hlocalυ, hbitυ⟩ :=
    (SpernerQPPaddedKKTMaskLocalRAM.readLocalMask_spec
      B q r (by omega) hRowB) σ hσ
  have hbitB : υ.vars "base.mask" < B := by
    rw [hbitυ]
    split_ifs <;> omega
  have he : (Expr.var "base.mask").evalB B υ =
      some (υ.vars "base.mask") := evalB_var hbitB
  have ho : (Expr.lit 1).evalB B υ = some 1 :=
    evalB_lit (by omega)
  by_cases hactive : q.maskNumeric r.val = true
  · have hbit1 : υ.vars "base.mask" = 1 := by
      simpa [hactive] using hbitυ
    obtain ⟨τ₁, hr₂, _, hout₁⟩ :=
      (SpernerQPPaddedKKTRhsPrimalRAM.selectPrimalRhs_spec
        B H q r hH hn hρ hw hv hM₀ hRowB h7 hWord)
        υ ⟨hmaskυ.1, hendυ, hlocalυ⟩
    obtain ⟨τ₂, hr₃, hout₂⟩ :=
      (Lax109476Proofs.RamResultNegation.negateResult_spec
        B (spernerQPBaseUpperRhsNumeric
          q.v q.rho q.M₀ q.w r.val) (by omega))
        τ₁ hout₁
    have hc : (Cond.eq (.var "base.mask") (.lit 1)).evalB B υ =
        some true := by
      simpa [hbit1] using evalB_condEq he ho
    refine ⟨τ₂, ?_, ?_⟩
    · have hr := hr₁.seq
        (Run.ite_true
          (d := Lax109476Proofs.RamPadSelector.constantFraction 0)
          hc (hr₂.seq hr₃))
      simpa only [selectTightRhs] using hr.mono (K' := 360 * (4 * H ^ 5).size + 635)
        (by simp only [Cond.size, Expr.size]; omega)
    · simpa [hactive] using hout₂
  · have hbit0 : υ.vars "base.mask" = 0 := by
      simpa [hactive] using hbitυ
    obtain ⟨τ, hr₂, hout⟩ :=
      (Lax109476Proofs.RamPadSelector.constantFraction_spec
        B 0 (by omega) (by omega)) υ True.intro
    have hc : (Cond.eq (.var "base.mask") (.lit 1)).evalB B υ =
        some false := by
      simpa [hbit0] using evalB_condEq he ho
    refine ⟨τ, ?_, ?_⟩
    · have hr := hr₁.seq
        (Run.ite_false
          (c := .seq SpernerQPPaddedKKTRhsPrimalRAM.selectPrimalRhs
            Lax109476Proofs.RamResultNegation.negateResult) hc hr₂)
      simpa only [selectTightRhs] using hr.mono (K' := 360 * (4 * H ^ 5).size + 635)
        (by simp only [Cond.size, Expr.size]; omega)
    · simpa [hactive] using hout

end FairDivision.FE.SpernerQPPaddedKKTRhsTightRAM
