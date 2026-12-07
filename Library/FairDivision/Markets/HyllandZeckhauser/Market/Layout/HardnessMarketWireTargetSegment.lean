import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBuyerTargetSegments
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketWireTargetRankBridge
import Mathlib.Tactic

/-!
# Wire target lookup inside the local buyer block

The fourth buyer segment is the product-ordered wire list.  Subtracting
its start address exposes the wire ordinal, whose remainder selects the
target neighbor.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketDescriptorSegment

theorem getElem_append_middle
    {α : Type*} («prefix» middle suffix : List α)
    (i : ℕ)
    (hstart : «prefix».length ≤ i)
    (hfinish : i < «prefix».length + middle.length) :
    («prefix» ++ middle ++ suffix)[i]'(by
      simp only [List.length_append]
      omega) = middle[i - «prefix».length]'(by omega) := by
  have hi : i < («prefix» ++ middle).length := by
    simpa only [List.length_append] using hfinish
  rw [List.getElem_append_left hi, List.getElem_append_right hstart]

theorem getD_append_middle («prefix» middle suffix : List ℕ) (i : ℕ)
    (hstart : «prefix».length ≤ i)
    (hfinish : i < «prefix».length + middle.length) :
    («prefix» ++ middle ++ suffix).getD i 0 =
      middle.getD (i - «prefix».length) 0 := by
  have hi : i < («prefix» ++ middle ++ suffix).length := by
    simp only [List.length_append]
    omega
  have hm : i - «prefix».length < middle.length := by omega
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hm]
  exact getElem_append_middle «prefix» middle suffix i hstart hfinish

end MarketDescriptorSegment

namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)

theorem buyerBlockTarget_at_wire
    (t : Fin (s.wireMultiplicity *
      (G.outNeighbors v).card)) :
    (s.buyerBlockTargetWords G v)[s.buyerGroupStart G v .wire + t.val]'(by
        rw [s.buyerBlockTargetWords_length G v]
        have h := s.buyerGroupEnd_le G v .wire
        simpa [buyerGroupSize] using
          (Nat.add_lt_add_left t.isLt
            (s.buyerGroupStart G v .wire)).trans_le h) =
      (selectedOutgoingNeighbor G v
        ⟨t.val % (G.outNeighbors v).card,
          Nat.mod_lt _ (by
            have ht := t.isLt
            by_contra hz
            have hzero : (G.outNeighbors v).card = 0 :=
              Nat.eq_zero_of_not_pos hz
            simp [hzero] at ht)⟩).val := by
  have hi : s.buyerGroupStart G v .wire + t.val < (s.buyerBlockTargetWords G v).length := by
    rw [s.buyerBlockTargetWords_length G v]
    exact (Nat.add_lt_add_left (show t.val < s.buyerGroupSize G v .wire from t.isLt) _).trans_le
      (s.buyerGroupEnd_le G v .wire)
  rw [← List.getD_eq_getElem _ 0 hi]
  change ((s.buyerBlockDescriptors G v).map (fun d => d.target.val)).getD _ 0 = _
  rw [s.buyerBlockTargets G v]
  let «prefix» : List ℕ :=
    List.replicate
        (s.lowerLinks (G.inNeighbors v).card) v.val ++
      List.replicate
        (s.upperBuyers (G.outNeighbors v).card) v.val ++
      List.replicate
        (s.floorBuyers (G.outNeighbors v).card) v.val
  let suffix : List ℕ :=
    List.replicate
        (s.floorAnchors (G.outNeighbors v).card) v.val ++
      List.replicate
        (s.upperAnchors (G.outNeighbors v).card) v.val
  have hstart : «prefix».length =
      s.buyerGroupStart G v .wire := by
    simp [«prefix», buyerGroupStart, Nat.add_assoc]
  have hmiddle :
      (s.wireTargetWords G v).length =
        s.wireMultiplicity *
          (G.outNeighbors v).card :=
    s.wireTargetWords_length G v
  have hlookup := MarketDescriptorSegment.getD_append_middle
    «prefix» (s.wireTargetWords G v) suffix
    (s.buyerGroupStart G v .wire + t.val)
    (by simp [hstart])
    (by simp [hstart, hmiddle, t.isLt])
  have hwire :
      (s.wireTargetWords G v).getD t.val 0 =
      (selectedOutgoingNeighbor G v
        ⟨t.val % (G.outNeighbors v).card,
          Nat.mod_lt _ (by
            have ht := t.isLt
            by_contra hz
            have hzero : (G.outNeighbors v).card = 0 :=
              Nat.eq_zero_of_not_pos hz
            simp [hzero] at ht)⟩).val :=
    s.wireTargetWords_getD_mod G v t
  rw [hstart, Nat.add_sub_cancel_left] at hlookup
  refine (congrArg (fun words : List ℕ => words.getD (s.buyerGroupStart G v .wire + t.val) 0) ?_).trans
    (hlookup.trans hwire)
  simp only [«prefix», suffix]
  repeat first
    | rw [List.append_assoc]
    | rw [List.nil_append]
    | rw [List.append_nil]
  try rfl

end ThresholdMarketScale
end FairDivision.FE.Hardness
