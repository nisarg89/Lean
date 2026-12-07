import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentRationalCandidates
import Lax759944.BinaryWordEncoding
import Mathlib.Tactic

/-!
# Dense recipient-mask words for an accepted rational face

The primal LP reply gives a rational face point. For each item and each
agent, the exact adjusted-score comparison determines one zero/one word.
This module fixes the layout and word/bit budget of that recipient table.
The arithmetic IMP+ comparison loop remains a separate machine proof.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax759944.BinaryWordEncoding

/-- One rational adjusted score at the accepted face point. -/
def comparisonFaceAdjustedScore {n m : ℕ}
    (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) (g : Fin m) (i : Fin n) : ℚ :=
  β i * w i g - ζ i

/-- One zero/one recipient indicator, with exact rational ties retained. -/
def comparisonFaceRecipientFlag {n m : ℕ}
    (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) (g : Fin m) (i : Fin n) : ℕ :=
  if ∀ j : Fin n,
      comparisonFaceAdjustedScore w β ζ g j ≤
        comparisonFaceAdjustedScore w β ζ g i
  then 1 else 0

theorem comparisonFaceRecipientFlag_eq_one_iff
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) (g : Fin m) (i : Fin n) :
    comparisonFaceRecipientFlag w β ζ g i = 1 ↔
      i ∈ rationalMaximizingAgents w β ζ g := by
  simp [comparisonFaceRecipientFlag,
    comparisonFaceAdjustedScore, rationalMaximizingAgents]

theorem comparisonFaceRecipientFlag_le_one
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) (g : Fin m) (i : Fin n) :
    comparisonFaceRecipientFlag w β ζ g i ≤ 1 := by
  unfold comparisonFaceRecipientFlag
  split_ifs <;> omega

/-- Every item has exactly `n` recipient flags, in agent order. -/
def comparisonFaceRecipientRowWords {n m : ℕ}
    (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) (g : Fin m) : List ℕ :=
  List.ofFn (comparisonFaceRecipientFlag w β ζ g)

theorem comparisonFaceRecipientRowWords_length
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) (g : Fin m) :
    (comparisonFaceRecipientRowWords w β ζ g).length = n := by
  simp [comparisonFaceRecipientRowWords]

theorem comparisonFaceRecipientRowWords_get
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) (g : Fin m) (i : Fin n) :
    (comparisonFaceRecipientRowWords w β ζ g)[i.val]'(by
      rw [comparisonFaceRecipientRowWords_length]
      exact i.isLt) = comparisonFaceRecipientFlag w β ζ g i := by
  simp [comparisonFaceRecipientRowWords]

/-- Complete dense recipient mask, item-major and agent-minor. -/
def comparisonFaceRecipientMaskWords {n m : ℕ}
    (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) : List ℕ :=
  (List.ofFn fun g : Fin m =>
    comparisonFaceRecipientRowWords w β ζ g).flatten

theorem comparisonFaceRecipientMaskWords_length
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) :
    (comparisonFaceRecipientMaskWords w β ζ).length = m * n := by
  simp [comparisonFaceRecipientMaskWords,
    List.length_flatten, List.sum_ofFn,
    comparisonFaceRecipientRowWords_length]

private theorem recipient_mask_word_bitSize_le_two (x : ℕ)
    (hx : x ≤ 1) : (encodeNat x).length ≤ 2 := by
  interval_cases x <;> decide

/-- The dense zero/one recipient table uses at most two binary symbols
per entry in the three-symbol Lax word encoding. -/
theorem comparisonFaceRecipientMaskWords_bitSize_le
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) :
    bitSize (comparisonFaceRecipientMaskWords w β ζ) ≤
      2 * (m * n) := by
  have hWord (g : Fin m) (i : Fin n) :
      (encodeNat (comparisonFaceRecipientFlag w β ζ g i)).length ≤ 2 :=
    recipient_mask_word_bitSize_le_two _
      (comparisonFaceRecipientFlag_le_one w β ζ g i)
  calc
    bitSize (comparisonFaceRecipientMaskWords w β ζ) =
        ∑ g : Fin m, ∑ i : Fin n,
          (encodeNat (comparisonFaceRecipientFlag w β ζ g i)).length := by
            simp [bitSize, encode,
              comparisonFaceRecipientMaskWords,
              comparisonFaceRecipientRowWords,
              List.length_flatMap, List.sum_ofFn]
    _ ≤ ∑ _g : Fin m, ∑ _i : Fin n, (2 : ℕ) := by
          apply Finset.sum_le_sum
          intro g _
          apply Finset.sum_le_sum
          intro i _
          exact hWord g i
    _ = 2 * (m * n) := by simp [mul_comm, mul_left_comm, mul_assoc]

/-- Explicit schedule of all comparisons underlying the dense mask.
Each triple is an item, proposed recipient, and challenger agent. -/
def comparisonFaceRecipientComparisonSchedule (n m : ℕ) :
    List (Fin m × Fin n × Fin n) :=
  (List.ofFn fun g : Fin m =>
    (List.ofFn fun i : Fin n =>
      List.ofFn fun j : Fin n => (g, i, j)).flatten).flatten

theorem comparisonFaceRecipientComparisonSchedule_length
    (n m : ℕ) :
    (comparisonFaceRecipientComparisonSchedule n m).length =
      m * n * n := by
  simp [comparisonFaceRecipientComparisonSchedule,
    List.length_flatten, List.sum_ofFn]
  ring

end FairDivision.FE
