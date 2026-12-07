import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketSigmaBlockFlattenProof

/-!
# Exact market descriptor array order

These are the unconditional equalities used by the Section 4 RAM market
writer.  Their only generic order input is the finite-sigma flatten
proof in the imported module.  Source staged under the no-build
instruction.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n)

/-- The public buyer descriptor table is the source-vertex order, then
the six local buyer groups in manuscript order. -/
theorem buyerDescriptorTable_eq_buyerDescriptorsByBlocks :
    s.buyerDescriptorTable G = s.buyerDescriptorsByBlocks G :=
  s.buyerDescriptorTable_eq_buyerDescriptorsByBlocks_of_sigma G
    (MarketDescriptorOrdinalList.sigmaBlockFlatten n)

/-- The public good descriptor table is the source-vertex order, then
the five listed-good groups, then the balancing-good tail. -/
theorem goodDescriptorTable_eq_goodDescriptorsByBlocks
    (hG : G.IsAdmissible) :
    s.goodDescriptorTable G hG = s.goodDescriptorsByBlocks G :=
  s.goodDescriptorTable_eq_goodDescriptorsByBlocks_of_sigma G hG
    (MarketDescriptorOrdinalList.sigmaBlockFlatten n)

end ThresholdMarketScale
end FairDivision.FE.Hardness
