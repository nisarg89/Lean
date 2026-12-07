import Lax109476Proofs.RamRationalScalars
import Lax109476Proofs.RamFractionInterface
import Mathlib.Tactic

/-!
# Exact costed combination of an FE row value and its upper RHS

An upper-bound row `-a·x ≤ b` has slack `a·x + b` in the FE
convention.  The RHS computation may use the arithmetic left/right
registers.  We save its reduced value in a disjoint scalar triple before
calling the row-value producer; the latter must preserve that triple.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPSlackCombineRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds

private def saved := "slack.rhs"

def combineSlack (rhsSelector rowValueSelector : Com) : Com :=
  .seq rhsSelector
    (.seq (save saved)
      (.seq rowValueSelector
        (.seq resultToLeft
          (.seq (readRight saved) addFraction))))

private theorem saved_frame {B K : ℕ} {c : Com} {σ τ : Env}
    (q : ℚ) (h : Value saved q σ) (hr : Run B c σ τ K)
    (hf : ∀ suffix ∈ [".s", ".n", ".d"],
      saved ++ suffix ∉ c.wvars) : Value saved q τ := by
  simpa only [Value,
    hr.frame_var (saved ++ ".s") (hf ".s" (by simp)),
    hr.frame_var (saved ++ ".n") (hf ".n" (by simp)),
    hr.frame_var (saved ++ ".d") (hf ".d" (by simp))] using h

private theorem left_frame {B K : ℕ} {c : Com} {σ τ : Env}
    (q : ℚ) (h : LeftValue q σ) (hr : Run B c σ τ K)
    (hf : ∀ suffix ∈ [".s", ".n", ".d"],
      "left" ++ suffix ∉ c.wvars) : LeftValue q τ := by
  simpa only [LeftValue,
    hr.frame_var "left.s" (hf ".s" (by simp)),
    hr.frame_var "left.n" (hf ".n" (by simp)),
    hr.frame_var "left.d" (hf ".d" (by simp))] using h

/-- This exact composition keeps the two semantic subroutines explicit.
The row-value selector's postcondition requires preservation of the saved
RHS, preventing an accidental overwrite of the first operand. -/
theorem combineSlack_spec (B M Crhs Crow : ℕ)
    (P : Env → Prop) (b value : ℚ)
    (rhsSelector rowValueSelector : Com)
    (hWord : 2 * M ^ 2 + 3 < B)
    (hb : Height b M) (hv : Height value M)
    (hRhs : Spec B P rhsSelector
      (fun _ τ => FractionOutput b τ) Crhs)
    (hRow : Spec B (Value saved b) rowValueSelector
      (fun _ τ => FractionOutput value τ ∧ Value saved b τ) Crow) :
    Spec B P (combineSlack rhsSelector rowValueSelector)
      (fun _ τ => FractionOutput (value + b) τ)
      (Crhs + Crow + 72 * M.size + 114) := by
  have h1 : 1 < B := by nlinarith
  have hMB : M < B := by nlinarith
  intro σ hσ
  obtain ⟨τ₁, hr₁, hb₁⟩ := hRhs σ hσ
  obtain ⟨τ₂, hr₂, hsaved₂⟩ :=
    (save_spec B saved b h1 (hb.1.trans_lt hMB)
      (hb.2.trans_lt hMB) (by
        intro s hs t ht
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide)) τ₁ hb₁
  obtain ⟨τ₃, hr₃, hvalue₃, hsaved₃⟩ :=
    hRow τ₂ hsaved₂
  obtain ⟨τ₄, hr₄, hleft₄⟩ :=
    (resultToLeft_spec B value h1 (hv.1.trans_lt hMB)
      (hv.2.trans_lt hMB)) τ₃ hvalue₃
  have hsaved₄ : Value saved b τ₄ :=
    saved_frame b hsaved₃ hr₄ (by
      intro suffix hs
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  obtain ⟨τ₅, hr₅, hright₅⟩ :=
    (readRight_spec B saved b h1 (hb.1.trans_lt hMB)
      (hb.2.trans_lt hMB) (by
        intro s hs t ht
        simp only [Lax109476Proofs.RamCopy.suffixes,
          List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide))
      τ₄ hsaved₄
  have hleft₅ : LeftValue value τ₅ :=
    left_frame value hleft₄ hr₅ (by
      intro suffix hs
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  obtain ⟨τ₆, hr₆, hout₆⟩ :=
    (add_spec B M value b hWord hv hb) τ₅ ⟨hleft₅, hright₅⟩
  refine ⟨τ₆, ?_, hout₆⟩
  have hr := hr₁.seq (hr₂.seq (hr₃.seq (hr₄.seq (hr₅.seq hr₆))))
  simpa only [combineSlack, Nat.add_assoc] using hr.mono (by omega)

/-- Invariant-carrying variant for selectors that read the FE query and
classified row indices.  The only caller-specific preservation premise is
for the fixed six-step save command; both entry producers preserve the
invariant in their own Specs. -/
theorem combineSlack_invariant_spec (B M Crhs Crow : ℕ)
    (I : Env → Prop) (b value : ℚ)
    (rhsSelector rowValueSelector : Com)
    (hWord : 2 * M ^ 2 + 3 < B)
    (hb : Height b M) (hv : Height value M)
    (hRhs : Spec B I rhsSelector
      (fun _ τ => I τ ∧ FractionOutput b τ) Crhs)
    (hSave : ∀ σ τ K, Run B (save saved) σ τ K →
      I σ → I τ)
    (hRow : Spec B (fun σ => I σ ∧ Value saved b σ)
      rowValueSelector
      (fun _ τ => I τ ∧ FractionOutput value τ ∧
        Value saved b τ) Crow) :
    Spec B I (combineSlack rhsSelector rowValueSelector)
      (fun _ τ => FractionOutput (value + b) τ)
      (Crhs + Crow + 72 * M.size + 114) := by
  have h1 : 1 < B := by nlinarith
  have hMB : M < B := by nlinarith
  intro σ hσ
  obtain ⟨τ₁, hr₁, hI₁, hb₁⟩ := hRhs σ hσ
  obtain ⟨τ₂, hr₂, hsaved₂⟩ :=
    (save_spec B saved b h1 (hb.1.trans_lt hMB)
      (hb.2.trans_lt hMB) (by
        intro s hs t ht
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide)) τ₁ hb₁
  have hI₂ : I τ₂ := hSave τ₁ τ₂ 6 hr₂ hI₁
  obtain ⟨τ₃, hr₃, _, hvalue₃, hsaved₃⟩ :=
    hRow τ₂ ⟨hI₂, hsaved₂⟩
  obtain ⟨τ₄, hr₄, hleft₄⟩ :=
    (resultToLeft_spec B value h1 (hv.1.trans_lt hMB)
      (hv.2.trans_lt hMB)) τ₃ hvalue₃
  have hsaved₄ : Value saved b τ₄ :=
    saved_frame b hsaved₃ hr₄ (by
      intro suffix hs
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  obtain ⟨τ₅, hr₅, hright₅⟩ :=
    (readRight_spec B saved b h1 (hb.1.trans_lt hMB)
      (hb.2.trans_lt hMB) (by
        intro s hs t ht
        simp only [Lax109476Proofs.RamCopy.suffixes,
          List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide))
      τ₄ hsaved₄
  have hleft₅ : LeftValue value τ₅ :=
    left_frame value hleft₄ hr₅ (by
      intro suffix hs
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  obtain ⟨τ₆, hr₆, hout₆⟩ :=
    (add_spec B M value b hWord hv hb) τ₅ ⟨hleft₅, hright₅⟩
  refine ⟨τ₆, ?_, hout₆⟩
  have hr := hr₁.seq (hr₂.seq (hr₃.seq (hr₄.seq (hr₅.seq hr₆))))
  simpa only [combineSlack, Nat.add_assoc] using hr.mono (by omega)

end FairDivision.FE.SpernerQPSlackCombineRAM
