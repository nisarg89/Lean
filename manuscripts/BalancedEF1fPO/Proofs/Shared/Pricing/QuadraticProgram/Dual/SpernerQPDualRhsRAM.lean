import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPDualLoadRhoRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPDualLoadWeightRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPDualLoadValuationRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPWeightCoordinateRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPDualRhsProductRAM
import Lax109476Proofs.RamFractionInterface
import Mathlib.Tactic

/-!
# One exact costed FE dual-row LP RHS entry

The fixed command reads `rho`, `w_i`, and `v_ig` from the normalized FE
query, evaluates `rho + (1-n*rho)w_i`, multiplies by `v_ig`, and reverses
the sign for the Lax upper-bound program. The row-major agent/good indices
come from the preceding dual-row index command. Intermediate rational
height premises are explicit so a later uniform query-height theorem can
supply one polynomial word cap.


-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FairDivision.FE.SpernerQPDualRhsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE

def slope (q : SpernerQPPaddedKKTQuery) : ℚ :=
  1 - (q.n : ℚ) * q.rho

def weight (q : SpernerQPPaddedKKTQuery) (i : Fin q.n) : ℚ :=
  q.rho + slope q * q.w i

/-- Uniform command for a dual-row upper RHS. -/
def dualRhs : Com :=
  .seq SpernerQPDualLoadRhoRAM.loadRhoAndN
    (.seq SpernerQPWeightSlopeRAM.weightSlope
      (.seq resultToLeft
        (.seq SpernerQPDualLoadWeightRAM.loadWeightAndReset
          (.seq SpernerQPWeightCoordinateRAM.weightCoordinate
            (.seq resultToLeft
              (.seq SpernerQPDualLoadValuationRAM.loadDualValuation
                SpernerQPDualRhsProductRAM.negativeProduct))))))

private theorem query_frame {B K : ℕ} {c : Com} {σ τ : Env}
    (q : SpernerQPPaddedKKTQuery)
    (h : q.Represented σ) (hr : Run B c σ τ K)
    (hf : ∀ f ∈ ["fe.n", "fe.m", "fe.D", "fe.C"],
      f ∉ c.wvars)
    (ha : c.warrs = []) : q.Represented τ := by
  exact q.represented_frame h hr hf (by
    intro a ha' s hs
    rw [ha]
    simp)

theorem dualRhs_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (i : Fin q.n) (g : Fin q.m)
    (hM : 1 ≤ M)
    (hB : 2 * M ^ 2 + 3 < B)
    (hρ : Height q.rho M)
    (hn : Height (q.n : ℚ) M)
    (hρn : Height (q.rho * (q.n : ℚ)) M)
    (hslope : Height (slope q) M)
    (hw : Height (q.w i) M)
    (hslopew : Height (slope q * q.w i) M)
    (hweight : Height (weight q i) M)
    (hv : Height (q.v i g) M)
    (hrankB : g.val + q.m * i.val < B) :
    Spec B
      (fun σ => q.Represented σ ∧
        σ.vars "base.agent" = i.val ∧
        σ.vars "base.row" = g.val + q.m * i.val)
      dualRhs
      (fun _ τ => q.Represented τ ∧
        FractionOutput
          (-(spernerRationalWeight q.n q.rho q.w i * q.v i g)) τ)
      (360 * M.size + 478) := by
  have h1 : 1 < B := by omega
  have hMB : M < B := by nlinarith
  have hnB : q.n < B := hn.1.trans_lt hMB
  have hiB : i.val < B := i.isLt.trans hnB
  intro σ ⟨hq, hagent, hrow⟩
  obtain ⟨τ₁, hr₁, hq₁, hleftρ, hfactor, _⟩ :=
    (SpernerQPDualLoadRhoRAM.loadRhoAndN_spec
      B M q h1 hMB hnB hρ) σ hq
  obtain ⟨τ₂, hr₂, hslopeOut⟩ :=
    (SpernerQPWeightSlopeRAM.weightSlope_spec
      B M q.n q.rho hM hB hρ hn hρn)
      τ₁ ⟨hleftρ, hfactor⟩
  have hq₂ : q.Represented τ₂ :=
    query_frame q hq₁ hr₂
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by decide)
  obtain ⟨τ₃, hr₃, hleftSlope⟩ :=
    (resultToLeft_spec B (slope q) h1
      (hslope.1.trans_lt hMB)
      (hslope.2.trans_lt hMB)) τ₂ (by
        simpa only [slope] using hslopeOut)
  have hq₃ : q.Represented τ₃ :=
    query_frame q hq₂ hr₃
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by decide)
  have hagent₃ : τ₃.vars "base.agent" = i.val :=
    ((hr₁.seq (hr₂.seq hr₃)).frame_var "base.agent"
      (by decide)).trans hagent
  obtain ⟨τ₄, hr₄, hq₄, hrightW, _, hzero₄⟩ :=
    (SpernerQPDualLoadWeightRAM.loadWeightAndReset_spec
      B M q i h1 hMB hiB hw) τ₃ ⟨hq₃, hagent₃⟩
  have hleftSlope₄ : LeftValue (slope q) τ₄ :=
    SpernerQPWeightSlopeRAM.left_frame hr₄ hleftSlope
      (by decide) (by decide) (by decide)
  have hrepρ₄ : Represents "fe.rho" [q.rho] τ₄ :=
    hq₄.2.2.2.2.2.1
  obtain ⟨τ₅, hr₅, hweightOut⟩ :=
    (SpernerQPWeightCoordinateRAM.weightCoordinate_spec
      B M (slope q) (q.w i) q.rho hB
      hslope hw hρ hslopew)
      τ₄ ⟨hleftSlope₄, hrightW, hrepρ₄, hzero₄⟩
  have hq₅ : q.Represented τ₅ :=
    query_frame q hq₄ hr₅
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by decide)
  obtain ⟨τ₆, hr₆, hleftWeight⟩ :=
    (resultToLeft_spec B (weight q i) h1
      (hweight.1.trans_lt hMB)
      (hweight.2.trans_lt hMB)) τ₅ (by
        simpa [weight, add_comm] using hweightOut)
  have hq₆ : q.Represented τ₆ :=
    query_frame q hq₅ hr₆
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by decide)
  have hrow₆ : τ₆.vars "base.row" = g.val + q.m * i.val := by
    have hframe :=
      (((((hr₁.seq hr₂).seq hr₃).seq hr₄).seq hr₅).seq hr₆).frame_var
        "base.row" (by decide)
    exact hframe.trans hrow
  obtain ⟨τ₇, hr₇, hq₇, hrightV, _⟩ :=
    (SpernerQPDualLoadValuationRAM.loadDualValuation_spec
      B M q i g h1 hMB hrankB hv)
      τ₆ ⟨hq₆, hrow₆⟩
  have hleftWeight₇ : LeftValue (weight q i) τ₇ :=
    SpernerQPWeightSlopeRAM.left_frame hr₇ hleftWeight
      (by decide) (by decide) (by decide)
  obtain ⟨τ₈, hr₈, hresult⟩ :=
    (SpernerQPDualRhsProductRAM.negativeProduct_spec
      B M (weight q i) (q.v i g) hB hweight hv)
      τ₇ ⟨hleftWeight₇, hrightV⟩
  have hq₈ : q.Represented τ₈ :=
    query_frame q hq₇ hr₈
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by decide)
  refine ⟨τ₈, ?_, hq₈, ?_⟩
  · have hrun :=
      hr₁.seq (hr₂.seq (hr₃.seq
        (hr₄.seq (hr₅.seq (hr₆.seq (hr₇.seq hr₈))))))
    simpa only [dualRhs, Nat.add_assoc] using
      hrun.mono (K' := 360 * M.size + 478) (by omega)
  · simpa [weight, slope, spernerRationalWeight,
      add_comm, mul_comm] using hresult

end FairDivision.FE.SpernerQPDualRhsRAM
