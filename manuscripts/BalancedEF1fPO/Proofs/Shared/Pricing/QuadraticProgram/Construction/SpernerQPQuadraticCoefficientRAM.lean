import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryMemory
import Lax109476Proofs.RamArrayResult
import Lax109476Proofs.RamFractionInterface
import Lax109476Proofs.RamReadBody
import Mathlib.Tactic

/-!
# Costed exact diagonal QP coefficient `2λ`

A padded stationarity row needs the canonical rational `2λ` on ξ and
price coordinates.  Doubling the stored numerator directly would leave
an unreduced fraction, so this command loads λ once, copies it to both
arithmetic operands, and uses the pinned exact rational adder.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPQuadraticCoefficientRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE

def doubleLambda : Com :=
  .seq (.assign "vec.i" (.lit 0))
    (.seq (Lax109476Proofs.RamArrayResult.load "fe.lam")
      (.seq resultToLeft
        (.seq resultToRight addFraction)))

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

theorem doubleLambda_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (hWord : 2 * M ^ 2 + 3 < B)
    (hlam : Height q.lam M) :
    Spec B q.Represented doubleLambda
      (fun _ τ => q.Represented τ ∧
        FractionOutput (2 * q.lam) τ)
      (72 * M.size + 125) := by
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
    (add_spec B M q.lam q.lam hWord hlam hlam)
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
  · simpa only [doubleLambda] using hr.mono (K' := 72 * M.size + 125) (by omega)
  · simpa [two_mul] using hsum

end FairDivision.FE.SpernerQPQuadraticCoefficientRAM
