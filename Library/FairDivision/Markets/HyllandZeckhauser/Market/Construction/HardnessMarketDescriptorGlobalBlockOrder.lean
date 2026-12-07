import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketDescriptorLocalBlockOrder
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketNumericTagTable

/-!
# From local descriptor blocks to the global market tables

The only generic list-order fact used here is the finite-sigma flatten
identity stated as `SigmaBlockFlatten`.  Keeping it explicit makes the
remaining library-order obligation visible while the two market-specific
bridges are fully specified.  No new axiom is introduced.  Source staged
under the no-build instruction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketDescriptorOrdinalList

/-- One generic order statement: Mathlib's finite-sigma ordinal agrees
with vertex-order concatenation of the local finite-ordinal lists. -/
def SigmaBlockFlatten (n : ℕ) : Prop :=
  ∀ (α : Type) (d : Fin n → ℕ)
    (f : (Σ v : Fin n, Fin (d v)) → α),
    List.ofFn (fun i : Fin (∑ v : Fin n, d v) =>
      f ((finSigmaFinEquiv (n := d)).symm i)) =
      (List.finRange n).flatMap
        (fun v => List.ofFn (fun j : Fin (d v) => f ⟨v, j⟩))

end MarketDescriptorOrdinalList

namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n)

/-- Assuming only the generic finite-sigma list-order identity, the
actual market row table is exactly the writer's six-block traversal. -/
theorem buyerDescriptorTable_eq_buyerDescriptorsByBlocks_of_sigma
    (hSigma : MarketDescriptorOrdinalList.SigmaBlockFlatten n) :
    s.buyerDescriptorTable G = s.buyerDescriptorsByBlocks G := by
  let d : Fin n → ℕ := fun v =>
    s.listedBuyersAt (G.inNeighbors v).card (G.outNeighbors v).card
  let f : (Σ v : Fin n, Fin (d v)) → BuyerTagDescriptor n :=
    fun p => buyerTagDescriptor
      (s.buyerRole G ⟨p.1, (s.localBuyerOffsetEquiv G p.1).symm p.2⟩)
  have hflat := hSigma (BuyerTagDescriptor n) d f
  unfold buyerDescriptorTable
  rw [← List.ofFn_eq_map]
  change List.ofFn (fun i : Fin (s.marketSize G) =>
    buyerTagDescriptor (s.buyerRole G
      ((s.buyerOffsetEquiv G).symm i))) =
        s.buyerDescriptorsByBlocks G
  have htable :
      List.ofFn (fun i : Fin (s.marketSize G) =>
        buyerTagDescriptor (s.buyerRole G
          ((s.buyerOffsetEquiv G).symm i))) =
      List.ofFn (fun i : Fin (∑ v : Fin n, d v) =>
        f ((finSigmaFinEquiv (n := d)).symm i)) := by
    rfl
  rw [htable, hflat]
  unfold buyerDescriptorsByBlocks
  have hblocks :
      (fun v : Fin n => List.ofFn (fun j : Fin (d v) => f ⟨v, j⟩)) =
        s.buyerBlockDescriptors G := by
    funext v
    exact (s.buyerBlockDescriptors_eq_localOfFn G v).symm
  exact congrArg
    (fun blocks : Fin n → List (BuyerTagDescriptor n) =>
      (List.finRange n).flatMap blocks) hblocks

/-- The analogous global column order includes the balancing tail after
all five-block listed-good groups. -/
theorem goodDescriptorTable_eq_goodDescriptorsByBlocks_of_sigma
    (hG : G.IsAdmissible)
    (hSigma : MarketDescriptorOrdinalList.SigmaBlockFlatten n) :
    s.goodDescriptorTable G hG = s.goodDescriptorsByBlocks G := by
  let d : Fin n → ℕ := fun v =>
    s.listedGoodsAt (G.outNeighbors v).card
  let f : (Σ v : Fin n, Fin (d v)) → GoodTagDescriptor n :=
    fun p => goodTagDescriptor
      (s.goodRole G
        (.inl ⟨p.1, (s.localGoodOffsetEquiv G p.1).symm p.2⟩))
  have hflat := hSigma (GoodTagDescriptor n) d f
  unfold goodDescriptorTable
  rw [← List.ofFn_eq_map]
  change List.ofFn (fun i : Fin (s.marketSize G) =>
    goodTagDescriptor (s.goodRole G
      ((s.goodOffsetEquiv G hG).symm i))) =
        s.goodDescriptorsByBlocks G
  unfold goodOffsetEquiv
  rw [← Equiv.trans_assoc]
  rw [MarketDescriptorOrdinalList.ofFn_finCongr
    (((s.listedGoodOffsetEquiv G).sumCongr
      (Equiv.refl (Fin (s.balancingGoodsCount G)))).trans
        finSumFinEquiv)
    (s.listedGoods_add_balancing_eq_buyers G hG)
    (fun role : s.MarketGood G =>
      goodTagDescriptor (s.goodRole G role))]
  rw [MarketDescriptorOrdinalList.ofFn_sumCongr
    (s.listedGoodOffsetEquiv G)
    (Equiv.refl (Fin (s.balancingGoodsCount G)))
    (fun role : s.MarketGood G =>
      goodTagDescriptor (s.goodRole G role))]
  have hlisted :
      List.ofFn (fun i : Fin (s.totalListedGoods G) =>
        goodTagDescriptor (s.goodRole G
          (.inl ((s.listedGoodOffsetEquiv G).symm i)))) =
      List.ofFn (fun i : Fin (∑ v : Fin n, d v) =>
        f ((finSigmaFinEquiv (n := d)).symm i)) := by
    rfl
  rw [hlisted, hflat]
  unfold goodDescriptorsByBlocks
  have hblocks :
      (fun v : Fin n => List.ofFn (fun j : Fin (d v) => f ⟨v, j⟩)) =
        s.goodBlockDescriptors G := by
    funext v
    exact (s.goodBlockDescriptors_eq_localOfFn G v).symm
  apply congrArg₂ (fun xs ys : List (GoodTagDescriptor n) => xs ++ ys)
  · exact congrArg
      (fun blocks : Fin n → List (GoodTagDescriptor n) =>
        (List.finRange n).flatMap blocks) hblocks
  · simp only [Equiv.refl_symm, Equiv.refl_apply, goodRole,
      goodTagDescriptor, MarketDescriptorOrdinalList.ofFn_const_block]

end ThresholdMarketScale
end FairDivision.FE.Hardness
