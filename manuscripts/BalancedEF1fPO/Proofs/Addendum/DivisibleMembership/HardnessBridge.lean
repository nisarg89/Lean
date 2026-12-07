import FairDivision.Markets.Matching.Cloning
import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.Relation
import BalancedEF1fPO.Proofs.Shared.Hardness.DivisibleMarkets.HardnessDivisiblePublicRelationsCore
import GameTheoryComplexity.PPAD.Defs

/-! Exact acceptance implies the older goods promise on every square source instance. -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace FairDivision.FE.MixedManna.DivisibleMembership

open GameTheory.Complexity GameTheory.Complexity.Backend
open FairDivision.FE.Hardness
open FairDivision.FE.Hardness.ExpandedPublicSourcePromises

theorem exact_answer_accepts_goods {cap : ℕ → ℕ} {T : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {input answer : Word} (hsquare : DivisiblePublicRelations.squareWord input)
    (hpos : PositiveIntegerThreeValueWord T input)
    (h : balancedDivisibleRelationWith cap input answer) :
    DivisiblePublicRelations.goodsEF T ε input answer := by
  obtain ⟨N, hN, v, rfl⟩ := hsquare
  have hnonneg (i g : Fin N) : 0 ≤ (v i g : ℝ) := by
    obtain ⟨a, b, _, _, w, hword, hRange, _⟩ := hpos
    have hdec {n m : ℕ} (w : Fin n → Fin m → ℚ) :
        decodeRationalInstancePrefix (rationalInstanceBits w) = some ⟨n, m, (w, [])⟩ := by
      simpa using decodeRationalInstancePrefix_append w []
    have heq := congrArg decodeRationalInstancePrefix hword
    rw [hdec, hdec] at heq
    cases heq
    have hw : 0 ≤ w i g := (Int.natCast_nonneg _).trans (hRange i g).1
    change (0 : ℝ) ≤ ((w i g : ℚ) : ℝ)
    exact Rat.cast_nonneg.mpr (by exact_mod_cast hw)
  obtain ⟨x, hword, hgood, _⟩ := (relation_on_table_with cap hN v answer).mp h
  obtain ⟨hX, hF, hP⟩ := hgood
  refine ⟨hpos, (DivisiblePublicRelations.accepted_on_table hN v false ε answer).mpr
    ⟨x, hword, ?_, ?_⟩⟩
  · refine ⟨(matching_iff_equal_mass _).mpr hX, fun y hy hh => ?_⟩
    exact hP y ((matching_iff_equal_mass y).mp hy) hh
  · intro i j
    have hown : 0 ≤ crossValue (fun i g => (v i g : ℝ)) (fun i g => (x i g : ℝ)) i i :=
      Finset.sum_nonneg (fun g _ => mul_nonneg (hX.1 i g) (hnonneg i g))
    let v' (i g : Fin N) : ℝ := v i g
    let x' (i g : Fin N) : ℝ := x i g
    have h' : crossValue v' x' i j ≤ crossValue v' x' i i := hF i j
    change crossValue v' x' i j ≤ (1 + ε) * crossValue v' x' i i
    exact h'.trans (by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1 + ε by linarith) hown)

noncomputable def exactReductionOfGoods (cap : ℕ → ℕ) {S : Word → Word → Prop}
    {T : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (R : SearchReduction S (DivisiblePublicRelations.goodsEF T ε))
    (hsource : ∀ x, DivisiblePublicRelations.squareWord (R.instanceMap x) ∧
      PositiveIntegerThreeValueWord T (R.instanceMap x)) :
    SearchReduction S (balancedDivisibleRelationWith cap) where
  instanceMap := R.instanceMap
  instanceMap_mem_FP := R.instanceMap_mem_FP
  decode := R.decode
  decode_mem_FPn := R.decode_mem_FPn
  sound := by
    intro x y h
    have hx := hsource x
    exact R.sound x y (exact_answer_accepts_goods hε hx.1 hx.2 h)

end FairDivision.FE.MixedManna.DivisibleMembership
