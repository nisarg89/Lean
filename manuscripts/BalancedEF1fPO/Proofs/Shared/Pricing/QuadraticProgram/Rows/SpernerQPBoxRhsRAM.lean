import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryMemory
import Lax109476Proofs.RamCopy
import Lax109476Proofs.RamReadBody
import Lax109476Proofs.RamResultNegation
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Costed common FE QP box RHS parameter

Six of the seven nondual FE QP rows have constant lower RHS `-M₀` or
zero. In the Lax upper-bound orientation, the nonzero value is `M₀`.
This command loads the normalized singleton query field and emits its
canonical rational triple. The negative variant serves enabled upper
tightness rows whose Lax RHS reverses again.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPBoxRhsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE

def loadBoxRhs : Com :=
  .seq (.assign "vec.i" (.lit 0))
    (.seq (loadLeft "fe.M0") Lax109476Proofs.RamCopy.leftToResult)

def loadNegativeBoxRhs : Com :=
  .seq loadBoxRhs Lax109476Proofs.RamResultNegation.negateResult

theorem loadBoxRhs_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (h1 : 1 < B) (hMB : M < B)
    (hM₀ : Height q.M₀ M) :
    Spec B
      (fun σ => q.Represented σ)
      loadBoxRhs
      (fun _ τ => q.Represented τ ∧ FractionOutput q.M₀ τ)
      17 := by
  intro σ hq
  rcases hq with ⟨hn, hm, hD, hC, hv, hρ, hM₀rep,
    hlam, hw, hxi, hprice, hpositive⟩
  have hfirst : ∃ τ, Run B (.assign "vec.i" (.lit 0)) σ τ 2 ∧
      τ.vars "vec.i" = 0 := by
    run_vcg
    all_goals simp [Env.setVar]
  obtain ⟨τ₁, hr₁, hi₁⟩ := hfirst
  have hrep₁ : Represents "fe.M0" [q.M₀] τ₁ :=
    Lax109476Proofs.RamReadBody.represents_frame
      "fe.M0" [q.M₀] hM₀rep hr₁ (by
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> decide)
  obtain ⟨τ₂, hr₂, hleft⟩ :=
    (loadLeft_spec B "fe.M0" [q.M₀] 0
      (by simp) h1 (by omega)
      (by simpa using hM₀.1.trans_lt hMB)
      (by simpa using hM₀.2.trans_lt hMB))
      τ₁ ⟨hrep₁, hi₁⟩
  obtain ⟨τ₃, hr₃, hout⟩ :=
    (Lax109476Proofs.RamCopy.leftToResult_spec B q.M₀ h1
      (hM₀.1.trans_lt hMB)
      (hM₀.2.trans_lt hMB)) τ₂ (by simpa using hleft)
  have hquery₃ : q.Represented τ₃ := by
    apply q.represented_frame
      (σ := σ) (τ := τ₃) (B := B) (K := 17)
      ⟨hn, hm, hD, hC, hv, hρ, hM₀rep,
        hlam, hw, hxi, hprice, hpositive⟩
      (by simpa only [loadBoxRhs] using
        hr₁.seq (hr₂.seq hr₃))
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> decide
    · intro a ha s hs
      change a ++ s ∉ ([] : List String)
      simp
  refine ⟨τ₃, ?_, hquery₃, hout⟩
  simpa only [loadBoxRhs] using (hr₁.seq (hr₂.seq hr₃))

theorem loadNegativeBoxRhs_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (h1 : 1 < B) (hMB : M < B)
    (hM₀ : Height q.M₀ M) :
    Spec B
      (fun σ => q.Represented σ)
      loadNegativeBoxRhs
      (fun _ τ => q.Represented τ ∧ FractionOutput (-q.M₀) τ)
      21 := by
  intro σ hq
  obtain ⟨τ₁, hr₁, hq₁, hout₁⟩ :=
    (loadBoxRhs_spec B M q h1 hMB hM₀) σ hq
  obtain ⟨τ₂, hr₂, hneg₂⟩ :=
    (Lax109476Proofs.RamResultNegation.negateResult_spec
      B q.M₀ h1) τ₁ hout₁
  have hq₂ : q.Represented τ₂ :=
    q.represented_frame hq₁ hr₂
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by
        intro a ha s hs
        change a ++ s ∉ ([] : List String)
        simp)
  refine ⟨τ₂, ?_, hq₂, hneg₂⟩
  simpa only [loadNegativeBoxRhs] using (hr₁.seq hr₂)

end FairDivision.FE.SpernerQPBoxRhsRAM
