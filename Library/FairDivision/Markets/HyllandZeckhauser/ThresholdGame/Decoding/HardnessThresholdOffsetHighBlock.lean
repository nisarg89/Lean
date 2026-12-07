import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdOffsetHighGroupScan
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketOffsetFormula

/-!
# Contiguous 32-price blocks in the explicit FE market numbering

The prefix-block good numbering places the high goods after the low and
middle goods of each source vertex. Their offsets are consecutive. This
replaces a general tag search by one base-offset computation and a fixed
32-entry minimum scan in the answer decoder.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n)

/-- The first offset of vertex `v`'s high-good block. -/
def highGoodOffsetBase (v : Fin n) : ℕ :=
  (∑ w : Fin v,
    s.listedGoodsAt
      (G.outNeighbors (Fin.castLE v.isLt.le w)).card) +
    s.lowGoods (G.outNeighbors v).card +
    s.middleGoods (G.outNeighbors v).card

/-- The high block has the expected local offset after the low and middle
good populations. -/
theorem localGoodOffsetEquiv_high_val (v : Fin n)
    (t : Fin s.highGoods) :
    ((s.localGoodOffsetEquiv G v)
      (.inr (.inr (.inl t))) : ℕ) =
      s.lowGoods (G.outNeighbors v).card +
        s.middleGoods (G.outNeighbors v).card + (t : ℕ) := by
  let degree := (G.outNeighbors v).card
  let low := s.lowGoods degree
  let middle := s.middleGoods degree
  let floor := s.floorReferenceGoods degree
  let upper := s.upperReferenceGoods degree
  let e4 : (Fin s.highGoods ⊕ (Fin floor ⊕ Fin upper)) ≃
      Fin (s.highGoods + (floor + upper)) :=
    (Equiv.sumCongr (Equiv.refl _)
      (finSumFinEquiv (m := floor) (n := upper))).trans finSumFinEquiv
  let e3 : (Fin middle ⊕ (Fin s.highGoods ⊕ (Fin floor ⊕ Fin upper))) ≃
      Fin (middle + (s.highGoods + (floor + upper))) :=
    (Equiv.sumCongr (Equiv.refl _) e4).trans finSumFinEquiv
  let e : s.LocalListedGood G v ≃
      Fin (low + (middle + (s.highGoods + (floor + upper)))) :=
    (Equiv.sumCongr (Equiv.refl _) e3).trans finSumFinEquiv
  have hSize : low + (middle + (s.highGoods + (floor + upper))) =
      s.listedGoodsAt degree := by
    simp only [listedGoodsAt, low, middle, floor, upper, Nat.add_assoc]
  change (finCongr hSize (e (.inr (.inr (.inl t)))) : ℕ) =
    low + middle + (t : ℕ)
  rw [finCongr_apply_coe]
  simp [e, e3, e4, finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd, Nat.add_assoc] <;> rfl

set_option maxRecDepth 4096 in
/-- Every named high good occupies exactly `base + t` in the global
offset-indexed HZ price vector. -/
theorem goodOffsetEquiv_high_val (hG : G.IsAdmissible)
    (v : Fin n) (t : Fin s.highGoods) :
    ((s.goodOffsetEquiv G hG)
      (.inl ⟨v, .inr (.inr (.inl t))⟩) : ℕ) =
      s.highGoodOffsetBase G v + (t : ℕ) := by
  have hSize : s.totalListedGoods G + s.balancingGoodsCount G =
      s.marketSize G :=
    s.listedGoods_add_balancing_eq_buyers G hG
  change
    (finCongr hSize
      (finSumFinEquiv (m := s.totalListedGoods G)
        (n := s.balancingGoodsCount G)
        (Sum.inl ((s.listedGoodOffsetEquiv G)
          ⟨v, .inr (.inr (.inl t))⟩))) : ℕ) =
      s.highGoodOffsetBase G v + (t : ℕ)
  rw [finCongr_apply_coe, finSumFinEquiv_apply_left, Fin.val_castAdd]
  rw [s.listedGoodOffsetEquiv_val G v (.inr (.inr (.inl t))),
    s.localGoodOffsetEquiv_high_val G v t]
  simp only [highGoodOffsetBase, Nat.add_assoc]

/-- The exact rational high-group price is a finite minimum over one
fixed 32-element contiguous price block. -/
theorem highGroupMinimumPriceOffsetRat_eq_blockMinimum
    (hG : G.IsAdmissible)
    (p : Fin (s.marketSize G) → ℚ) (v : Fin n) :
    s.highGroupMinimumPriceOffsetRat G hG p v =
      (Finset.univ : Finset (Fin s.highGoods)).inf'
        (by
          exact ⟨⟨0, by simp [highGoods]⟩, Finset.mem_univ _⟩)
        (fun t => p ((s.goodOffsetEquiv G hG)
          (.inl ⟨v, .inr (.inr (.inl t))⟩))) := by
  have hN : 0 < s.highGoods := by norm_num [highGoods]
  have hUniv : (Finset.univ : Finset (Fin s.highGoods)).Nonempty :=
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let f : Fin s.highGoods → Fin (s.marketSize G) :=
    fun t => (s.goodOffsetEquiv G hG)
      (.inl ⟨v, .inr (.inr (.inl t))⟩)
  have himage : s.highGoodOffsetSet G hG v =
      (Finset.univ : Finset (Fin s.highGoods)).image f := by
    simp only [highGoodOffsetSet, highGoodSet, Finset.image_image,
      Function.comp_def, f]
  have hSet : (s.highGoodOffsetSet G hG v).Nonempty := by
    rw [himage]
    exact hUniv.image f
  have hMinimum : s.highGroupMinimumPriceOffsetRat G hG p v =
      (s.highGoodOffsetSet G hG v).inf' hSet p :=
    s.highGroupMinimumPriceOffsetRat_eq_highGoodOffsetSet G hG p v
  have hImageMinimum :
      ((Finset.univ : Finset (Fin s.highGoods)).image f).inf'
          (hUniv.image f) p =
        (Finset.univ : Finset (Fin s.highGoods)).inf' hUniv
          (fun t => p (f t)) :=
    Finset.inf'_image (hUniv.image f) p
  have hChangeSet :
      (s.highGoodOffsetSet G hG v).inf' hSet p =
        ((Finset.univ : Finset (Fin s.highGoods)).image f).inf'
          (hUniv.image f) p :=
    Finset.inf'_congr hSet himage (fun _ _ => rfl)
  exact hMinimum.trans (hChangeSet.trans hImageMinimum)

end ThresholdMarketScale
end FairDivision.FE.Hardness
