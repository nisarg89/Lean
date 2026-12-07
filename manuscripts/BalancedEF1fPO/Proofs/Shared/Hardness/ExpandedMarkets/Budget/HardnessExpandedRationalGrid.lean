import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalValue
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessThreeValueGrid
import Mathlib.Tactic

/-!
# Fixed denominator grid of the expanded FE market

Each intermediate row uses one rational level with denominator `2T`.
Original rows use level `T/(2T)=1/2`, and reference rows use zero.
This is the exact three-value grid hypothesis used by the already
proved integral goods/chores transfer theorems.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The row's middle-level numerator on the common `2T` grid. -/
def expandedGridMiddleIndex
    {n k T : ℕ} (hT : 0 < T)
    (a : ExpandedAgent n k T) : Fin (2 * T + 1) :=
  match a with
  | .inl (.inl _) => ⟨T, by omega⟩
  | .inl (.inr _) => ⟨0, by omega⟩
  | .inr (_, t) =>
      if hphase : t.val < T then
        ⟨2 * (t.val + 1), by omega⟩
      else
        ⟨t.val + 1 - T, by omega⟩

/-- The rational interpolation level equals the selected common-grid
fraction exactly. -/
theorem interpolationLevelRat_commonGrid
    {n k T : ℕ} (hT : 0 < T)
    (i : Fin n) (t : Fin (2 * T - 1)) :
    interpolationLevelRat T t =
      ((expandedGridMiddleIndex (n := n) (k := k) hT
        (Sum.inr (i, t))).val : ℚ) / (2 * T : ℕ) := by
  have hTq : (T : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hT)
  by_cases hphase : t.val < T
  · simp only [interpolationLevelRat,
      expandedGridMiddleIndex, dif_pos hphase, if_pos hphase]
    push_cast
    field_simp [hTq]
    <;> ring
  · simp only [interpolationLevelRat,
      expandedGridMiddleIndex, dif_neg hphase, if_neg hphase]
    simp only [Nat.cast_mul, Nat.cast_ofNat]

/-- Original-agent middle value is the common-grid value with
numerator `T`. -/
theorem expandedOriginal_half_commonGrid
    {n k T : ℕ} (hT : 0 < T)
    (i : Fin n) (a : Fin k) :
    (1 / 2 : ℚ) =
      ((expandedGridMiddleIndex (n := n) (k := k) hT
        (Sum.inl (Sum.inl (i, a)))).val : ℚ) /
          (2 * T : ℕ) := by
  have hTq : (T : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hT)
  simp only [expandedGridMiddleIndex]
  push_cast
  field_simp [hTq]
  <;> ring

/-- Rational rowwise three-value grid with one chosen middle numerator
per agent. -/
theorem expandedValueRat_commonGrid
    {n k T d : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i g,
      u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (a : ExpandedAgent n k T)
    (g : ExpandedGood n k T d) :
    expandedValueRat u a g = 0 ∨
    expandedValueRat u a g =
      ((expandedGridMiddleIndex hT a).val : ℚ) /
        (2 * T : ℕ) ∨
    expandedValueRat u a g = 1 := by
  rcases g with (g | g)
  · rcases g with (g | g)
    · rcases a with (a | a)
      · rcases a with (a | a)
        · rcases a with ⟨i, acopy⟩
          rcases hsource i g.1 with h | h | h
          · exact Or.inl (by simpa [expandedValueRat] using h)
          · exact Or.inr (Or.inl (by
              simpa [expandedValueRat, h] using
                expandedOriginal_half_commonGrid
                  (n := n) (k := k) hT i acopy))
          · exact Or.inr (Or.inr (by
              simpa [expandedValueRat] using h))
        · exact Or.inl (by simp [expandedValueRat])
      · rcases a with ⟨i, t⟩
        have hlevel := interpolationLevelRat_commonGrid
          (n := n) (k := k) hT i t
        by_cases hphase : t.val < T
        · by_cases hv : u i g.1 = 1
          · exact Or.inr (Or.inl (by
              simpa only [expandedValueRat, interpolationValueRat,
                if_pos hphase, if_pos hv] using hlevel))
          · exact Or.inl (by
              simp only [expandedValueRat, interpolationValueRat,
                if_pos hphase, if_neg hv])
        · by_cases hv : u i g.1 = 1
          · exact Or.inr (Or.inr (by
              simp only [expandedValueRat, interpolationValueRat,
                if_neg hphase, if_pos hv]))
          · by_cases hm : u i g.1 = 1 / 2
            · exact Or.inr (Or.inl (by
                simpa only [expandedValueRat, interpolationValueRat,
                  if_neg hphase, if_neg hv, if_pos hm] using hlevel))
            · exact Or.inl (by
                simp only [expandedValueRat, interpolationValueRat,
                  if_neg hphase, if_neg hv, if_neg hm])
    · exact Or.inr (Or.inr (by simp [expandedValueRat]))
  · exact Or.inl (by simp [expandedValueRat])

/-- The explicit real square market meets `ThreeValueGrid T`. -/
theorem expandedSquareValueExplicit_threeValueGrid
    {n k T d : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i g,
      u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1) :
    ThreeValueGrid T
      (expandedSquareValueExplicit (k := k) (T := T) (d := d)
        (fun i g => (u i g : ℝ))) := by
  let r : Fin (expandedAgentCount n k T) → Fin (2 * T + 1) :=
    fun i => expandedGridMiddleIndex hT
      ((expandedAgentCode n k T).symm i)
  refine ⟨r, ?_⟩
  intro i g
  let a := (expandedAgentCode n k T).symm i
  let b := (expandedGoodCode n k T d).symm g
  have hrow := expandedValueRat_commonGrid hT u hsource a b
  have hcast := expandedSquareValueRatExplicit_cast
    (k := k) (T := T) (d := d) u i g
  change expandedValueRat u a b = 0 ∨
    expandedValueRat u a b =
      ((expandedGridMiddleIndex hT a).val : ℚ) /
        (2 * T : ℕ) ∨
    expandedValueRat u a b = 1 at hrow
  have hvalue :
      expandedSquareValueExplicit (k := k) (T := T) (d := d)
        (fun a b => (u a b : ℝ)) i g =
          (expandedValueRat u a b : ℝ) := by
    simpa only [expandedSquareValueRatExplicit, a, b]
      using hcast.symm
  rcases hrow with hzero | hmiddle | hone
  · exact Or.inl (by
      rw [hvalue, hzero]
      norm_num)
  · exact Or.inr (Or.inl (by
      have hmiddleReal :
          (expandedValueRat u a b : ℝ) =
            ((expandedGridMiddleIndex hT a).val : ℝ) /
              (2 * T : ℕ) := by
        simpa only [Rat.cast_div, Rat.cast_natCast] using
          congrArg (fun q : ℚ => (q : ℝ)) hmiddle
      rw [hvalue]
      simpa only [r, a] using hmiddleReal))
  · exact Or.inr (Or.inr (by
      rw [hvalue, hone]
      norm_num))

end FairDivision.FE.Hardness
