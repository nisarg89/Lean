import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBoundCoordinateValueRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPSlackCombineRAM
import Mathlib.Tactic

/-!
# Costed final FE bound-row value `max(ξ,0)-ξ`

The positive part is recomputed from the ξ coordinate.  The first
result is saved while the second ξ read and sign flip run; the fixed
rational adder then returns the exact final-family row value.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPositiveAboveXiValueRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE

private def saved := "slack.rhs"
private def State (q : SpernerQPPaddedKKTQuery)
    (i : Fin q.n) (σ : Env) : Prop :=
  q.Represented σ ∧ σ.vars "base.local" = i.val

def selectPositiveAboveXiValue : Com :=
  SpernerQPSlackCombineRAM.combineSlack
    SpernerQPPositiveCoordinateRAM.loadPositiveXi
    SpernerQPBoundCoordinateValueRAM.negativeXi

private theorem max_height (v : ℚ) (M : ℕ)
    (hv : Height v M) : Height (max v 0) M := by
  have hM : 1 ≤ M := (le_trans v.den_pos hv.2)
  by_cases h : v ≤ 0
  · simpa [max_eq_right h] using
      (height_mono 0 height_zero hM)
  · have hp : 0 ≤ v := le_of_lt (lt_of_not_ge h)
    simpa [max_eq_left hp] using hv

private theorem query_frame {B K : ℕ} {c : Com}
    {σ τ : Env} (q : SpernerQPPaddedKKTQuery)
    (h : q.Represented σ) (hr : Run B c σ τ K)
    (hf : ∀ f ∈ ["fe.n", "fe.m", "fe.D", "fe.C"],
      f ∉ c.wvars) (ha : c.warrs = []) : q.Represented τ :=
  q.represented_frame h hr hf (by
    intro a ha' suffix hs
    rw [ha]
    simp)

private theorem saved_frame {B K : ℕ} {c : Com}
    {σ τ : Env} (v : ℚ) (h : Value saved v σ)
    (hr : Run B c σ τ K)
    (hf : ∀ suffix ∈ [".s", ".n", ".d"],
      saved ++ suffix ∉ c.wvars) : Value saved v τ := by
  simpa only [Value,
    hr.frame_var (saved ++ ".s") (hf ".s" (by simp)),
    hr.frame_var (saved ++ ".n") (hf ".n" (by simp)),
    hr.frame_var (saved ++ ".d") (hf ".d" (by simp))] using h

theorem selectPositiveAboveXiValue_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery) (i : Fin q.n)
    (hWord : 2 * M ^ 2 + 3 < B)
    (hiB : i.val < B) (hxi : Height (q.x.xi i) M) :
    Spec B (State q i) selectPositiveAboveXiValue
      (fun _ τ => FractionOutput
        (max (q.x.xi i) 0 - q.x.xi i) τ)
      (72 * M.size + 168) := by
  have h1 : 1 < B := by nlinarith
  have hMB : M < B := by nlinarith
  have hmax : Height (max (q.x.xi i) 0) M :=
    max_height _ _ hxi
  have hneg : Height (-(q.x.xi i)) M :=
    height_neg _ _ hxi
  have hpositive : Spec B (State q i)
      SpernerQPPositiveCoordinateRAM.loadPositiveXi
      (fun _ τ => State q i τ ∧
        FractionOutput (max (q.x.xi i) 0) τ) 33 := by
    intro σ hσ
    obtain ⟨τ, hr, hq, hlocal, hout⟩ :=
      (SpernerQPPositiveCoordinateRAM.loadPositiveXi_spec
        B M q i h1 hMB hiB hxi) σ hσ
    exact ⟨τ, hr, ⟨hq, hlocal⟩, hout⟩
  have hsave : ∀ σ τ K,
      Run B (save saved) σ τ K →
      State q i σ → State q i τ := by
    intro σ τ K hr ⟨hq, hlocal⟩
    exact ⟨query_frame q hq hr
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by decide),
      (hr.frame_var "base.local" (by decide)).trans hlocal⟩
  have hnegative : Spec B
      (fun σ => State q i σ ∧
        Value saved (max (q.x.xi i) 0) σ)
      SpernerQPBoundCoordinateValueRAM.negativeXi
      (fun _ τ => State q i τ ∧
        FractionOutput (-(q.x.xi i)) τ ∧
        Value saved (max (q.x.xi i) 0) τ) 21 := by
    intro σ ⟨hState, hsaved⟩
    obtain ⟨τ, hr, hq, hlocal, hout⟩ :=
      (SpernerQPBoundCoordinateValueRAM.negativeXi_spec
        B M q i h1 hMB hiB hxi) σ hState
    exact ⟨τ, hr, ⟨hq, hlocal⟩, hout,
      saved_frame (max (q.x.xi i) 0) hsaved hr (by
        intro suffix hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> decide)⟩
  intro σ hσ
  obtain ⟨τ, hr, hout⟩ :=
    (SpernerQPSlackCombineRAM.combineSlack_invariant_spec
      B M 33 21 (State q i)
      (max (q.x.xi i) 0) (-(q.x.xi i))
      SpernerQPPositiveCoordinateRAM.loadPositiveXi
      SpernerQPBoundCoordinateValueRAM.negativeXi
      hWord hmax hneg hpositive hsave hnegative) σ hσ
  refine ⟨τ, ?_, ?_⟩
  · simpa only [selectPositiveAboveXiValue] using
      (hr.mono (K' := 72 * M.size + 168) (by omega))
  · simpa only [sub_eq_add_neg, add_comm] using hout

end FairDivision.FE.SpernerQPPositiveAboveXiValueRAM
