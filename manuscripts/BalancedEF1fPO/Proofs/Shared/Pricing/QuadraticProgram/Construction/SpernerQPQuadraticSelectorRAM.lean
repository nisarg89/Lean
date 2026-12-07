import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPQuadraticCoefficientRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTNumericMatrix
import Lax109476Proofs.RamPadSelector
import Mathlib.Tactic

/-!
# Costed diagonal QP coefficient at one numeric primal column

The ξ and price coordinates have `2λ`; positive-part coordinates have
zero.  The exact rational doubling routine is invoked only in the
first interval.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPQuadraticSelectorRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalArrays Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE

def selectQuadratic : Com :=
  .ite (.lt (.var "base.col")
      (.add (.var "fe.n") (.var "fe.m")))
    SpernerQPQuadraticCoefficientRAM.doubleLambda
    (Lax109476Proofs.RamPadSelector.constantFraction 0)

set_option maxHeartbeats 800000 in
private theorem addFraction_short_clock_spec (B M s₁ n₁ d₁ s₂ n₂ d₂ : ℕ)
    (hB : 2 * M ^ 2 + 3 < B) (hs₁ : s₁ ≤ 1) (hs₂ : s₂ ≤ 1)
    (hn₁ : n₁ ≤ M) (hd₁ : d₁ ≤ M) (hn₂ : n₂ ≤ M) (hd₂ : d₂ ≤ M)
    (hd₁pos : 0 < d₁) (hd₂pos : 0 < d₂) :
    Spec B (fractionInputs s₁ n₁ d₁ s₂ n₂ d₂) addFraction
      (fun _ σ' => FractionOutput (fractionValue s₁ n₁ d₁ + fractionValue s₂ n₂ d₂) σ')
      (36 * (d₁ * d₂).size + 92) := by
  have hM : M < B := by nlinarith
  have hn₁B := hn₁.trans_lt hM
  have hd₁B := hd₁.trans_lt hM
  have hn₂B := hn₂.trans_lt hM
  have hd₂B := hd₂.trans_lt hM
  have hu : n₁ * d₂ ≤ M * M := Nat.mul_le_mul hn₁ hd₂
  have hv : n₂ * d₁ ≤ M * M := Nat.mul_le_mul hn₂ hd₁
  have huB : n₁ * d₂ < B := hu.trans_lt (by nlinarith)
  have hvB : n₂ * d₁ < B := hv.trans_lt (by nlinarith)
  have huvB : n₁ * d₂ + n₂ * d₁ < B := by nlinarith
  have hdd : d₁ * d₂ < B := (Nat.mul_le_mul hd₁ hd₂).trans_lt (by nlinarith)
  have hnB : sumNumerator s₁ n₁ d₁ s₂ n₂ d₂ < B := by
    unfold sumNumerator
    split_ifs <;> omega
  have h1 : 1 < B := by nlinarith
  have hs₁B := hs₁.trans_lt h1
  have hs₂B := hs₂.trans_lt h1
  have hss : sumSign s₁ n₁ d₁ s₂ n₂ d₂ ≤ 1 := by unfold sumSign; split_ifs <;> omega
  have hn := normalizeFraction_output_spec B (sumSign s₁ n₁ d₁ s₂ n₂ d₂)
    (sumNumerator s₁ n₁ d₁ s₂ n₂ d₂) (d₁ * d₂) hss hnB hdd
    (Nat.mul_pos hd₁pos hd₂pos)
  have hsum := fractionValue_sum s₁ n₁ d₁ s₂ n₂ d₂ hs₁ hs₂ hd₁pos hd₂pos
  rintro σ ⟨hσs₁, hσn₁, hσd₁, hσs₂, hσn₂, hσd₂⟩
  run_vcg [hn]
  all_goals simp_all [sumNumerator, sumSign]
  all_goals try omega


/-- Same pinned adder, with four units of its coarse constant slack
removed. Its exact prefix plus normalizer still fits this bound. -/
private theorem add_short_clock_spec (B M : ℕ) (q r : ℚ)
    (hB : 2 * M ^ 2 + 3 < B) (hq : Height q M) (hr : Height r M) :
    Spec B (fun σ => LeftValue q σ ∧ RightValue r σ) addFraction
      (fun _ τ => FractionOutput (q + r) τ) (72 * M.size + 92) := by
  rintro σ ⟨⟨hqval,hqn,hqd,hqs⟩,⟨hrval,hrn,hrd,hrs⟩⟩
  rw [hqn,hqd] at hqval
  rw [hrn,hrd] at hrval
  obtain ⟨τ,hrun,hτ⟩ := addFraction_short_clock_spec B M
    (σ.vars "left.s") q.num.natAbs q.den (σ.vars "right.s") r.num.natAbs r.den
    hB hqs hrs hq.1 hq.2 hr.1 hr.2 q.den_pos r.den_pos
    σ ⟨rfl,hqn,hqd,rfl,hrn,hrd⟩
  refine ⟨τ,hrun.mono ?_,?_⟩
  · have hs := Lax109476Proofs.RationalSizeBounds.size_mul_le q.den r.den
    have h₁ := Nat.size_le_size hq.2
    have h₂ := Nat.size_le_size hr.2
    omega
  · simpa only [hqval,hrval] using hτ

private theorem fraction_frame {B K : ℕ} {c : Com}
    {σ τ : Env} (v : ℚ) (h : FractionOutput v σ)
    (hr : Run B c σ τ K)
    (hf : ∀ suffix ∈ [".s", ".n", ".d"],
      "rat" ++ suffix ∉ c.wvars) : FractionOutput v τ := by
  simpa only [FractionOutput,
    hr.frame_var "rat.s" (hf ".s" (by simp)),
    hr.frame_var "rat.n" (hf ".n" (by simp)),
    hr.frame_var "rat.d" (hf ".d" (by simp))] using h

private theorem left_frame {B K : ℕ} {c : Com}
    {σ τ : Env} (v : ℚ) (h : LeftValue v σ)
    (hr : Run B c σ τ K)
    (hf : ∀ suffix ∈ [".s", ".n", ".d"],
      "left" ++ suffix ∉ c.wvars) : LeftValue v τ := by
  simpa only [LeftValue,
    hr.frame_var "left.s" (hf ".s" (by simp)),
    hr.frame_var "left.n" (hf ".n" (by simp)),
    hr.frame_var "left.d" (hf ".d" (by simp))] using h

private theorem doubleLambda_short_clock_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (hWord : 2 * M ^ 2 + 3 < B)
    (hlam : Height q.lam M) :
    Spec B q.Represented SpernerQPQuadraticCoefficientRAM.doubleLambda
      (fun _ τ => q.Represented τ ∧
        FractionOutput (2 * q.lam) τ)
      (72 * M.size + 121) := by
  have h1 : 1 < B := by nlinarith
  have hMB : M < B := by nlinarith
  intro σ hq
  have hfirst : Run B (.assign "vec.i" (.lit 0))
      σ (σ.setVar "vec.i" 0) 2 := by
    exact Run.assign (evalB_lit (by omega))
  let υ := σ.setVar "vec.i" 0
  have hrepυ : Represents "fe.lam" [q.lam] υ :=
    Lax109476Proofs.RamReadBody.represents_frame
      "fe.lam" [q.lam] hq.2.2.2.2.2.2.2.1 hfirst (by
        intro suffix _
        change "fe.lam" ++ suffix ∉ ([] : List String)
        simp)
  obtain ⟨τ₁, hr₁, hout₁⟩ :=
    (Lax109476Proofs.RamArrayResult.load_spec
      B "fe.lam" [q.lam] 0 (by simp) h1 (by omega)
      (by simpa using hlam.1.trans_lt hMB)
      (by simpa using hlam.2.trans_lt hMB))
      υ ⟨hrepυ, by simp [υ, Env.setVar]⟩
  obtain ⟨τ₂, hr₂, hleft₂⟩ :=
    (resultToLeft_spec B q.lam h1
      (hlam.1.trans_lt hMB) (hlam.2.trans_lt hMB))
      τ₁ (by simpa using hout₁)
  have hout₂ : FractionOutput q.lam τ₂ :=
    fraction_frame q.lam (by simpa using hout₁) hr₂ (by
      intro suffix hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  obtain ⟨τ₃, hr₃, hright₃⟩ :=
    (resultToRight_spec B q.lam h1
      (hlam.1.trans_lt hMB) (hlam.2.trans_lt hMB))
      τ₂ hout₂
  have hleft₃ : LeftValue q.lam τ₃ :=
    left_frame q.lam hleft₂ hr₃ (by
      intro suffix hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  obtain ⟨τ₄, hr₄, hsum⟩ :=
    (add_short_clock_spec B M q.lam q.lam hWord hlam hlam)
      τ₃ ⟨hleft₃, hright₃⟩
  have hr := hfirst.seq (hr₁.seq (hr₂.seq (hr₃.seq hr₄)))
  have hqτ : q.Represented τ₄ :=
    q.represented_frame hq hr
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by
        intro a ha suffix hs
        change a ++ suffix ∉ ([] : List String)
        simp)
  refine ⟨τ₄, ?_, hqτ, ?_⟩
  · simpa only [SpernerQPQuadraticCoefficientRAM.doubleLambda] using hr.mono (K' := 72 * M.size + 121) (by omega)
  · simpa [two_mul] using hsum


theorem selectQuadratic_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (c : Fin (q.n + (q.m + q.n)))
    (hWord : 2 * M ^ 2 + 3 < B)
    (hDimB : q.n + q.m < B)
    (hColB : c.val < B)
    (hlam : Height q.lam M) :
    Spec B
      (fun σ => q.Represented σ ∧ σ.vars "base.col" = c.val)
      selectQuadratic
      (fun _ τ => q.Represented τ ∧
        FractionOutput (q.quadraticNumeric c.val) τ)
      (72 * M.size + 127) := by
  have h1 : 1 < B := by nlinarith
  intro σ ⟨hq, hcol⟩
  have hnB : q.n < B := by omega
  have hmB : q.m < B := by omega
  have hvarC : (Expr.var "base.col").evalB B σ = some c.val := by
    simpa only [hcol] using
      (evalB_var (B := B) (σ := σ) (x := "base.col")
        (by simpa only [hcol] using hColB))
  have hvarN : (Expr.var "fe.n").evalB B σ = some q.n := by
    simpa only [hq.1] using
      (evalB_var (B := B) (σ := σ) (x := "fe.n")
        (by simpa only [hq.1] using hnB))
  have hvarM : (Expr.var "fe.m").evalB B σ = some q.m := by
    simpa only [hq.2.1] using
      (evalB_var (B := B) (σ := σ) (x := "fe.m")
        (by simpa only [hq.2.1] using hmB))
  have hsum :
      (Expr.add (.var "fe.n") (.var "fe.m")).evalB B σ =
        some (q.n + q.m) := by
    apply evalB_bin hvarN hvarM
    simpa only [Bop.apply_add] using hDimB
  by_cases hfirst : c.val < q.n + q.m
  · obtain ⟨τ, hr, hqτ, hout⟩ :=
      (doubleLambda_short_clock_spec
        B M q hWord hlam) σ hq
    have hc : (Cond.lt (.var "base.col")
        (.add (.var "fe.n") (.var "fe.m"))).evalB B σ =
          some true := by
      simpa [hfirst] using evalB_condLt hvarC hsum
    refine ⟨τ, ?_, hqτ, ?_⟩
    · simpa only [selectQuadratic] using
        (Run.ite_true hc hr).mono (by simp only [Cond.size,Expr.size]; omega)
    · simpa [SpernerQPPaddedKKTQuery.quadraticNumeric,
        hfirst] using hout
  · obtain ⟨τ, hr, hout⟩ :=
      (Lax109476Proofs.RamPadSelector.constantFraction_spec
        B 0 h1 (by omega)) σ True.intro
    have hc : (Cond.lt (.var "base.col")
        (.add (.var "fe.n") (.var "fe.m"))).evalB B σ =
          some false := by
      simpa [hfirst] using evalB_condLt hvarC hsum
    have hqτ : q.Represented τ :=
      q.represented_frame hq hr
        (by
          intro f hf
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl <;> decide)
        (by
          intro a ha suffix hs
          change a ++ suffix ∉ ([] : List String)
          simp)
    refine ⟨τ, ?_, hqτ, ?_⟩
    · simpa only [selectQuadratic] using
        (Run.ite_false hc hr).mono (by simp only [Cond.size,Expr.size]; omega)
    · simpa [SpernerQPPaddedKKTQuery.quadraticNumeric,
        hfirst] using hout

end FairDivision.FE.SpernerQPQuadraticSelectorRAM
