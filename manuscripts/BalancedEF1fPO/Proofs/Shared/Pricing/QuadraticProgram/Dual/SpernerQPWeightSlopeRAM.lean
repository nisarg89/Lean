import Lax109476Proofs.RamScaleCoordinate
import Lax109476Proofs.RamPadSelector
import Lax109476Proofs.RamFractionInterface
import Mathlib.Tactic

/-!
# Costed slope of the FE shifted welfare weight

The manuscript's rational weight is `rho + (1-n*rho)*w_i`.
This RAM leaf computes the common slope `1-n*rho` from a
canonical `rho` left register and a natural `n` register. The subsequent
coordinate leaf multiplies by `w_i` and adds `rho`.


-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FairDivision.FE.SpernerQPWeightSlopeRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RationalArithmeticBounds

/-- Canonical exact rational output `1 - n*rho`. -/
def weightSlope : Com :=
  .seq Lax109476Proofs.RamScaleCoordinate.prepareFactor
    (.seq multiplyFraction
      (.seq resultToRightNegated
        (.seq (Lax109476Proofs.RamPadSelector.constantFraction 1)
          (.seq resultToLeft addFraction))))

theorem left_frame {B k : ℕ} {c : Com} {σ τ : Env}
    {q : ℚ} (hr : Run B c σ τ k)
    (h : LeftValue q σ)
    (hs : "left.s" ∉ c.wvars)
    (hn : "left.n" ∉ c.wvars)
    (hd : "left.d" ∉ c.wvars) :
    LeftValue q τ := by
  simpa only [LeftValue,
    hr.frame_var "left.s" hs,
    hr.frame_var "left.n" hn,
    hr.frame_var "left.d" hd] using h

theorem right_frame {B k : ℕ} {c : Com} {σ τ : Env}
    {q : ℚ} (hr : Run B c σ τ k)
    (h : RightValue q σ)
    (hs : "right.s" ∉ c.wvars)
    (hn : "right.n" ∉ c.wvars)
    (hd : "right.d" ∉ c.wvars) :
    RightValue q τ := by
  simpa only [RightValue,
    hr.frame_var "right.s" hs,
    hr.frame_var "right.n" hn,
    hr.frame_var "right.d" hd] using h

theorem weightSlope_spec (B M n : ℕ) (rho : ℚ)
    (hM : 1 ≤ M)
    (hB : 2 * M ^ 2 + 3 < B)
    (hrho : Height rho M)
    (hn : Height (n : ℚ) M)
    (hprod : Height (rho * (n : ℚ)) M) :
    Spec B
      (fun σ => LeftValue rho σ ∧ σ.vars "scale.factor" = n)
      weightSlope
      (fun _ τ => FractionOutput (1 - (n : ℚ) * rho) τ)
      (144 * M.size + 186) := by
  have h1 : 1 < B := by omega
  have hMB : M < B := by nlinarith
  have hnB : n < B := by
    have hnM : n ≤ M := by simpa using hn.1
    exact hnM.trans_lt hMB
  have hone : Height (1 : ℚ) M :=
    height_nat 1 M hM hM
  intro σ ⟨hleft, hfactor⟩
  obtain ⟨τ₁, hr₁, hright₁⟩ :=
    (Lax109476Proofs.RamScaleCoordinate.prepareFactor_spec
      B n h1 hnB) σ hfactor
  have hleft₁ : LeftValue rho τ₁ :=
    left_frame hr₁ hleft (by decide) (by decide) (by decide)
  obtain ⟨τ₂, hr₂, hproduct⟩ :=
    (multiply_spec B M rho (n : ℚ) hB hrho hn)
      τ₁ ⟨hleft₁, hright₁⟩
  obtain ⟨τ₃, hr₃, hright₃⟩ :=
    (resultToRightNegated_spec B (rho * (n : ℚ)) h1
      (hprod.1.trans_lt hMB) (hprod.2.trans_lt hMB))
      τ₂ hproduct
  obtain ⟨τ₄, hr₄, honeOut⟩ :=
    (Lax109476Proofs.RamPadSelector.constantFraction_spec
      B 1 h1 h1) τ₃ True.intro
  have hright₄ : RightValue (-(rho * (n : ℚ))) τ₄ :=
    right_frame hr₄ hright₃ (by decide) (by decide) (by decide)
  obtain ⟨τ₅, hr₅, hleft₅⟩ :=
    (resultToLeft_spec B 1 h1 (by norm_num <;> omega)
      (by norm_num <;> omega)) τ₄ honeOut
  have hright₅ : RightValue (-(rho * (n : ℚ))) τ₅ :=
    right_frame hr₅ hright₄ (by decide) (by decide) (by decide)
  obtain ⟨τ₆, hr₆, hsum⟩ :=
    (add_spec B M 1 (-(rho * (n : ℚ))) hB hone
      (height_neg _ _ hprod)) τ₅ ⟨hleft₅, hright₅⟩
  refine ⟨τ₆, ?_, ?_⟩
  · have hrun := hr₁.seq (hr₂.seq (hr₃.seq (hr₄.seq (hr₅.seq hr₆))))
    simpa only [weightSlope, Nat.add_assoc] using
      hrun.mono (K' := 144 * M.size + 186) (by omega)
  · simpa [sub_eq_add_neg, mul_comm] using hsum

end FairDivision.FE.SpernerQPWeightSlopeRAM
