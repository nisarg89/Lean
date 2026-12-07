import BalancedEF1fPO.Proofs.Shared.Hardness.DivisibleMarkets.HardnessDivisiblePublicRelations
import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZRationalAnswerCodec

/-! The signed square valuation words share the fixed integer alphabet. -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.DivisiblePublicRelations

open ExpandedPublicSourcePromises

theorem table_promises (ζ : ℚ) {n : ℕ} (u : Fin n → Fin n → ℚ) (hP : RestrictedHZThreeValuePromise u) :
    PositiveIntegerThreeValueWord (expandedRationalInterpolation ζ)
      (FairDivision.FE.rationalInstanceBits (goodsTable ζ u)) ∧
    NegativeIntegerThreeValueWord (expandedRationalInterpolation ζ)
      (FairDivision.FE.rationalInstanceBits (choresTable ζ u)) := by
  let A := expandedFixedAgentCount ζ n
  let k := ComputedFixedRecovery.copies ζ n
  let T := expandedRationalInterpolation ζ
  let hT : 0 < T := expandedRationalInterpolation_pos ζ
  let goods : Fin A → Fin A → ℤ :=
    expandedGoodsIntegerEntry (k := k) (d := expandedRationalDimension ζ) hT u
  let chores : Fin A → Fin A → ℤ :=
    expandedChoresIntegerEntry (k := k) (d := expandedRationalDimension ζ) hT u
  have hA := expandedFixedAgentCount_pos ζ hP.1
  let middle (i : Fin A) : Fin (2 * T + 1) :=
    expandedGridMiddleIndex hT ((expandedAgentCode n k T).symm i)
  have goodsRow (i g : Fin A) : goods i g = ((2 * T : ℕ) : ℤ) ∨
      goods i g = ((2 * T + (middle i).val : ℕ) : ℤ) ∨ goods i g = ((4 * T : ℕ) : ℤ) := by
    dsimp only [goods, expandedGoodsIntegerEntry]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  have choresRow (i g : Fin A) : chores i g = -((4 * T : ℕ) : ℤ) ∨
      chores i g = ((middle i).val : ℤ) - (4 * T : ℕ) ∨ chores i g = -((2 * T : ℕ) : ℤ) := by
    dsimp only [chores, expandedChoresIntegerEntry]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  refine ⟨⟨A, A, hA, dvd_refl A, goods, rfl, ?_, fun i => ⟨middle i, goodsRow i⟩⟩,
    ⟨A, A, hA, dvd_refl A, chores, rfl, ?_, fun i => ⟨middle i, choresRow i⟩⟩⟩
  · intro i g
    have hr := (middle i).isLt
    rcases goodsRow i g with h | h | h <;> rw [h] <;> push_cast <;> omega
  · intro i g
    have hr := (middle i).isLt
    rcases choresRow i g with h | h | h <;> rw [h] <;> push_cast <;> omega

end FairDivision.FE.Hardness.DivisiblePublicRelations
