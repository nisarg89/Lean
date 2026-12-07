import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketBalancingTailRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketGlobalLoopInvariant
import Mathlib.Tactic

/-!
# Both balancing-good suffixes and completed block fields

The listed-good vertex loop is followed by the constant kind and
absent-owner suffixes. All five global short arrays are then exact
block-word lists.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

def writeBothBalancingTails : Com :=
  .seq (writeBalancingKindTail)
    (writeBalancingOwnerTail)

include hG in
theorem writeBothBalancingTails_run
    (B : ℕ)
    (hnB : n < B)
    (hsizeB : s.marketSize G < B)
    (hfiveB : 5 < B)
    (σ : Env)
    (hbk : σ.arrs "market.short.buyerKind" =
      s.buyerKindBlocksWords G)
    (hbo : σ.arrs "market.short.buyerOwner" =
      s.buyerOwnerBlocksWords G)
    (hbt : σ.arrs "market.short.buyerTarget" =
      s.buyerTargetBlocksWords G)
    (hgk : PrefixFilled (s.goodKindBlocksWords G)
      (σ.arrs "market.short.goodKind")
      (s.totalListedGoods G))
    (hgo : PrefixFilled (s.goodOwnerBlocksWords G)
      (σ.arrs "market.short.goodOwner")
      (s.totalListedGoods G))
    (hmem : s.MarketPersistentMemory G σ) :
    ∃ τ, Run B (writeBothBalancingTails)
      σ τ (22 * s.balancingGoodsCount G + 20) ∧
      s.BlockShortDescriptorArrays G τ ∧
      s.MarketScratchCapacities G τ ∧
      τ.vars "market.size" = s.marketSize G ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  rcases hmem with
    ⟨_, _, _, _, _, _, hgoodPrefix,
      _, hcount, hsize, hcap⟩
  obtain ⟨υ, hrKind, hkindυ,
      hcountυ, hprefixυ, hsizeυ,
      hendυ, hinυ, houtυ⟩ :=
    s.writeBalancingKindTail_run G hG B
      hnB hsizeB hfiveB σ
      hcount hgoodPrefix hsize hgk
  have hgoυ : PrefixFilled
      (s.goodOwnerBlocksWords G)
      (υ.arrs "market.short.goodOwner")
      (s.totalListedGoods G) := by
    rw [hrKind.frame_arr "market.short.goodOwner" (by decide)]
    exact hgo
  obtain ⟨τ, hrOwner, hownerτ,
      _, _, _, hinτ, houtτ⟩ :=
    s.writeBalancingOwnerTail_run G hG B
      hnB hsizeB υ
      hcountυ hprefixυ hendυ hgoυ
  have hblocks : s.BlockShortDescriptorArrays G τ := by
    refine ⟨?_, ?_, ?_, ?_, hownerτ⟩
    · rw [hrOwner.frame_arr "market.short.buyerKind" (by decide)]
      rw [hrKind.frame_arr "market.short.buyerKind" (by decide)]
      exact hbk
    · rw [hrOwner.frame_arr "market.short.buyerOwner" (by decide)]
      rw [hrKind.frame_arr "market.short.buyerOwner" (by decide)]
      exact hbo
    · rw [hrOwner.frame_arr "market.short.buyerTarget" (by decide)]
      rw [hrKind.frame_arr "market.short.buyerTarget" (by decide)]
      exact hbt
    · rw [hrOwner.frame_arr "market.short.goodKind" (by decide)]
      exact hkindυ
  have hcapτ : s.MarketScratchCapacities G τ :=
    s.MarketScratchCapacities_of_run G
      (hrKind.seq hrOwner) hcap
  have hsizeτ : τ.vars "market.size" =
      s.marketSize G := by
    rw [hrOwner.frame_var "market.size" (by decide)]
    exact hsizeυ
  refine ⟨τ, ?_, hblocks, hcapτ,
    hsizeτ, ?_, ?_⟩
  · unfold writeBothBalancingTails
    convert hrKind.seq hrOwner using 1 <;> omega
  · exact hinτ.trans hinυ
  · exact houtτ.trans houtυ

end ThresholdMarketScale
end FairDivision.FE.Hardness
