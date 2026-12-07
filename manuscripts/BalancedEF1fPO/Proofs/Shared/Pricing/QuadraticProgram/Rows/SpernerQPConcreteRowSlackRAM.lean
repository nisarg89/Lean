import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPNumberedSlackIdentity
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPSlackCombineRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPRowValueSelectorRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseRhsSelectorRAM
import Mathlib.Tactic

/-!
# One exact costed FE row slack

The row index comes from the active-mask loop. Endpoints and the row
register are regenerated for each call. The base RHS is saved in a
disjoint scalar triple while the eight-family row-value selector runs;
the final rational addition produces the manuscript's literal slack.


-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace FairDivision.FE.SpernerQPConcreteRowSlackRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE
open SpernerQPBaseRowEndpointsRAM

private def N (q : SpernerQPPaddedKKTQuery) :=
  spernerQPRowCount q.n q.m

/-- Compute the row value before saving it. The row may use the same scratch for its inner sum, while the RHS selector preserves it. -/
def selectRowSlack : Com :=
  .seq initializeBaseEndpoints
    (.seq (.assign "base.row" (.var "mask.i"))
      (SpernerQPSlackCombineRAM.combineSlack
        SpernerQPRowValueSelectorRAM.selectRowValue
        SpernerQPBaseRhsSelectorRAM.selectBaseRhs))

private theorem endpoints_frame (n m : ℕ) {B K : ℕ} {c : Com}
    {σ τ : Env} (hr : Run B c σ τ K)
    (h : Endpoints n m σ)
    (hf : ∀ x ∈ ["base.e0", "base.e1", "base.e2", "base.e3",
        "base.e4", "base.e5", "base.e6", "base.e7"],
      x ∉ c.wvars) : Endpoints n m τ := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨(hr.frame_var _ (hf _ (by simp))).trans h0,
    (hr.frame_var _ (hf _ (by simp))).trans h1,
    (hr.frame_var _ (hf _ (by simp))).trans h2,
    (hr.frame_var _ (hf _ (by simp))).trans h3,
    (hr.frame_var _ (hf _ (by simp))).trans h4,
    (hr.frame_var _ (hf _ (by simp))).trans h5,
    (hr.frame_var _ (hf _ (by simp))).trans h6,
    (hr.frame_var _ (hf _ (by simp))).trans h7⟩

private theorem query_frame {B K : ℕ} {c : Com}
    {σ τ : Env} (q : SpernerQPPaddedKKTQuery)
    (hq : q.Represented σ) (hr : Run B c σ τ K)
    (hf : ∀ f ∈ ["fe.n", "fe.m", "fe.D", "fe.C"],
      f ∉ c.wvars)
    (ha : ∀ a ∈ ["fe.v", "fe.rho", "fe.M0", "fe.lam",
        "fe.w", "fe.xi", "fe.price", "fe.positiveXi"],
      ∀ suffix ∈ [".s", ".n", ".d"],
        a ++ suffix ∉ c.warrs) : q.Represented τ :=
  q.represented_frame hq hr hf ha

private theorem saved_frame {B K : ℕ} {c : Com}
    {σ τ : Env} (b : ℚ)
    (h : Value "slack.rhs" b σ) (hr : Run B c σ τ K)
    (hf : ∀ s ∈ [".s", ".n", ".d"],
      "slack.rhs" ++ s ∉ c.wvars) :
    Value "slack.rhs" b τ := by
  simpa only [Value,
    hr.frame_var ("slack.rhs" ++ ".s") (hf ".s" (by simp)),
    hr.frame_var ("slack.rhs" ++ ".n") (hf ".n" (by simp)),
    hr.frame_var ("slack.rhs" ++ ".d") (hf ".d" (by simp))] using h

/-- The two rational operand heights remain explicit until the uniform
FE QP point-height lemma is connected. -/
theorem selectRowSlack_spec (B H M : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (i : Fin (N q))
    (hH : 1 ≤ H) (hn : q.n ≤ H)
    (hρ : Height q.rho H)
    (hw : ∀ j, Height (q.w j) H)
    (hv : ∀ j g, Height (q.v j g) H)
    (hM₀ : Height q.M₀ H)
    (hxi : ∀ j, Height (q.x.xi j) M)
    (hprice : ∀ g, Height (q.x.price g) M)
    (hvalue : Height
      (spernerQPRowValueByKind q.x
        (SpernerQPBaseRowKindRAM.baseKind q.n q.m i.val)
        (SpernerQPBaseRowKindRAM.baseLocal q.n q.m i.val)) M)
    (hb : Height
      (spernerQPBaseUpperRhsNumeric q.v q.rho q.M₀ q.w i.val) M)
    (hRows : N q < B) (h7 : 7 < B)
    (hRhsWord : 2 * (4 * H ^ 5) ^ 2 + 3 < B)
    (hWord : 2 * M ^ 2 + 3 < B) :
    Spec B
      (fun σ => SpernerQPTightMaskBuildRAM.MaskBuildInvariant q σ ∧
        σ.vars "mask.i" = i.val)
      selectRowSlack
      (fun _ τ =>
        SpernerQPTightMaskBuildRAM.MaskBuildInvariant q τ ∧
        τ.vars "mask.i" = i.val ∧
        FractionOutput (SpernerQPTightMaskOneRowRAM.slack q i) τ)
      (360 * (4 * H ^ 5).size + 144 * M.size + 1100) := by
  let b := spernerQPBaseUpperRhsNumeric q.v q.rho q.M₀ q.w i.val
  let value := spernerQPRowValueByKind q.x
    (SpernerQPBaseRowKindRAM.baseKind q.n q.m i.val)
    (SpernerQPBaseRowKindRAM.baseLocal q.n q.m i.val)
  let I : Env → Prop := fun τ =>
    q.Represented τ ∧ Endpoints q.n q.m τ ∧
    τ.vars "base.row" = i.val ∧ τ.vars "mask.i" = i.val
  have hnB : q.n < B := by
    dsimp [N, spernerQPRowCount] at hRows
    omega
  have hmB : q.m < B := by
    dsimp [N, spernerQPRowCount] at hRows
    omega
  have hRhs : Spec B (fun σ => I σ ∧ Value "slack.rhs" value σ) SpernerQPBaseRhsSelectorRAM.selectBaseRhs
      (fun _ τ => I τ ∧ FractionOutput b τ ∧ Value "slack.rhs" value τ)
      (360 * (4 * H ^ 5).size + 620) := by
    intro σ ⟨⟨hq, hend, hrow, hi⟩, hsaved⟩
    obtain ⟨τ, hr, hqτ, hout⟩ :=
      (SpernerQPBaseRhsSelectorRAM.selectBaseRhs_spec
        B H q i hH hn hρ hw hv hM₀ hRows h7 hRhsWord)
        σ ⟨hq, hend, hrow⟩
    exact ⟨τ, hr,
      ⟨hqτ, endpoints_frame q.n q.m hr hend (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          decide),
        (hr.frame_var "base.row" (by decide)).trans hrow,
        (hr.frame_var "mask.i" (by decide)).trans hi⟩,
      hout, saved_frame value hsaved hr (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide)⟩
  have hSave : ∀ σ τ K,
      Run B (save "slack.rhs") σ τ K → I σ → I τ := by
    intro σ τ K hr ⟨hq, hend, hrow, hi⟩
    refine ⟨query_frame q hq hr
      (by
        intro f hf
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by
        intro a ha suffix hs
        change a ++ suffix ∉ ([] : List String)
        simp),
      endpoints_frame q.n q.m hr hend (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          decide),
      (hr.frame_var "base.row" (by decide)).trans hrow,
      (hr.frame_var "mask.i" (by decide)).trans hi⟩
  have hRow : Spec B I SpernerQPRowValueSelectorRAM.selectRowValue
      (fun _ τ => I τ ∧ FractionOutput value τ)
      (72 * M.size + 300) := by
    intro σ ⟨hq, hend, hrow, hi⟩
    obtain ⟨τ, hr, hqτ, hout⟩ :=
      (SpernerQPRowValueSelectorRAM.selectRowValue_spec
        B M q i hRows h7 hWord hxi hprice)
        σ ⟨hq, hend, hrow⟩
    refine ⟨τ, hr,
      ⟨hqτ, endpoints_frame q.n q.m hr hend (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          decide),
        (hr.frame_var "base.row" (by decide)).trans hrow,
        (hr.frame_var "mask.i" (by decide)).trans hi⟩,
      hout⟩
  have hCombined :=
    SpernerQPSlackCombineRAM.combineSlack_invariant_spec
      B M (72 * M.size + 300) (360 * Nat.size (4 * H ^ 5) + 620) I value b
      SpernerQPRowValueSelectorRAM.selectRowValue
      SpernerQPBaseRhsSelectorRAM.selectBaseRhs
      hWord hvalue hb hRow hSave (by exact hRhs)
  intro σ ⟨hI, hi⟩
  obtain ⟨υ, hr₁, hend₁, _, _⟩ :=
    (initializeBaseEndpoints_spec B q.n q.m
      hRows hnB hmB) σ ⟨hI.1.1, hI.1.2.1⟩
  have hi₁ : υ.vars "mask.i" = i.val :=
    (hr₁.frame_var "mask.i" (by decide)).trans hi
  have hie : (Expr.var "mask.i").evalB B υ = some i.val := by
    simpa only [hi₁] using (evalB_var (B:=B) (σ:=υ) (x:="mask.i")
      (by rw [hi₁]; exact i.isLt.trans hRows))
  let υ₂ := υ.setVar "base.row" i.val
  have hr₂ : Run B (.assign "base.row" (.var "mask.i"))
      υ υ₂ 2 := by
    simpa only [υ₂,Expr.size] using Run.assign hie
  have hrInit := hr₁.seq hr₂
  have hq₂ : q.Represented υ₂ :=
    query_frame q hI.1 hrInit
      (by
        intro f hf
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by
        intro a ha suffix hs
        change a ++ suffix ∉ ([] : List String)
        simp)
  have hend₂ : Endpoints q.n q.m υ₂ := by
    simpa [Endpoints, υ₂, Env.setVar] using hend₁
  obtain ⟨τ, hr₃, hout⟩ :=
    hCombined υ₂ ⟨hq₂, hend₂,
      by simp [υ₂, Env.setVar],
      by simp [υ₂, Env.setVar, hi₁]⟩
  have hrAll := hr₁.seq (hr₂.seq hr₃)
  have hqτ : q.Represented τ :=
    query_frame q hI.1 hrAll
      (by
        intro f hf
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by
        intro a ha suffix hs
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hs
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hs with rfl | rfl | rfl <;> decide)
  have hbelowτ := hI.2.1.of_eq
      (hrAll.frame_arr "fe.mask" (by decide))
      (hrAll.frame_var "mask.i" (by decide))
  have hcountτ : τ.vars "mask.count" = N q :=
    (hrAll.frame_var "mask.count" (by decide)).trans hI.2.2
  have hiτ : τ.vars "mask.i" = i.val :=
    (hrAll.frame_var "mask.i" (by decide)).trans hi
  have hslack : value + b =
      SpernerQPTightMaskOneRowRAM.slack q i :=
    SpernerQPNumberedSlackIdentity.row_value_add_upper_rhs_eq_slack q i
  refine ⟨τ, ?_, ⟨hqτ, hbelowτ, hcountτ⟩, hiτ, ?_⟩
  · simpa only [selectRowSlack] using hrAll.mono (by omega)
  · simpa only [add_comm b value,hslack] using hout

end FairDivision.FE.SpernerQPConcreteRowSlackRAM
