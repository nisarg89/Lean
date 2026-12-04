import VerifiedPhysicalMixed

/-! The numerical conclusions of the checked physical enumeration. -/

namespace Physical
noncomputable section

/-- Closed lower bound for the supremum of pair opposition over finite strict elections. -/
theorem pair_opposition :
    (PairBound.numerator : ℝ) / PairBound.denominator ≤ ElectionLift.A₂ :=
  pair_opposition_verified

theorem pair_opposition_exact :
    (351449648252133 : ℝ) / 512000000000000 ≤ ElectionLift.A₂ := pair_opposition

/-- Every smaller opposition fraction holds in one actual finite strict election. -/
theorem finite_witness (q : ℝ) (hq : q < (PairBound.numerator:ℝ)/PairBound.denominator) :
    ∃ e : ElectionLift.Election, (∀ v, Function.Injective (e.rank v)) ∧ ElectionLift.blocks e q := by
  obtain ⟨b,hb,hqb⟩ := exists_lt_of_lt_csSup ElectionLift.realizable_nonempty
    (show q < sSup ElectionLift.realizable from hq.trans_le pair_opposition)
  obtain ⟨e,strict,good⟩ := hb
  refine ⟨e,strict,fun a c => ?_⟩
  obtain ⟨h,hh⟩ := good a c
  exact ⟨h,hqb.le.trans hh⟩

end
end Physical

namespace Physical
open Finset
open scoped BigOperators
noncomputable section

theorem perturbed_response (a b : model.Cand) :
    ∃ h : model.Cand, PairBound.width * PairBound.num <
      ∑ r : R, model.score weight PairBound.den PairBound.num a b h.1 r (h.2 r) := by
  classical
  have data : ∀ i j : K, i ≤ j → ∃ h g, ElectionLift.Matches weight model roworder i j h g := by
    intro i j ij
    exact ⟨firstHead i j,secondHead i j,(every_literal_state_verified i j ij).imp (fun r s hr => passes_local r i j s hr)⟩
  obtain ⟨t,ht⟩ := ElectionLift.maxima_from_local weight model roworder roworder_perm data a b
  choose c _ hc using fun r => Finset.exists_mem_eq_sup (univ : Finset (model.Choice t r))
    univ_nonempty (model.score weight PairBound.den PairBound.num a b t r)
  refine ⟨⟨t,c⟩, lt_of_lt_of_eq ht ?_⟩
  apply Finset.sum_congr rfl
  intro r _
  exact hc r

end
end Physical
