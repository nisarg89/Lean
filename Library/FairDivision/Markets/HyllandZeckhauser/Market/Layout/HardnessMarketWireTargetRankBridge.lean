import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketWireTargetOrder
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphNeighborOrderBridge
import Mathlib.Tactic

/-!
# The wire target at a product ordinal is a selected graph neighbor

The row scan selects the outgoing neighbor whose zero-based rank is the
wire ordinal's remainder modulo the outdegree.  This bridge identifies
that concrete scan result with the semantic wire descriptor field.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (v : Fin n)

theorem wireTargetWords_at_rank
    (t : Fin (s.wireMultiplicity *
      (G.outNeighbors v).card)) :
    (s.wireTargetWords G v)[t.val]'(by
      simpa [s.wireTargetWords_length G v] using t.isLt) =
      (selectedOutgoingNeighbor G v
        (finProdFinEquiv.symm t).2).val := by
  rw [selectedOutgoingNeighbor_eq_marketOrdinal s G v]
  simp [wireTargetWords,
    wireBuyerOffsetEquiv, finProdFinEquiv,
    outNeighborOffsetEquiv]

theorem wireTargetWords_getD_rank
    (t : Fin (s.wireMultiplicity *
      (G.outNeighbors v).card)) :
    (s.wireTargetWords G v).getD t.val 0 =
      (selectedOutgoingNeighbor G v
        (finProdFinEquiv.symm t).2).val := by
  have ht : t.val < (s.wireTargetWords G v).length := by
    simpa [s.wireTargetWords_length G v] using t.isLt
  rw [List.getD_eq_getElem _ _ ht]
  exact s.wireTargetWords_at_rank G v t

theorem wireTargetWords_getD_mod
    (t : Fin (s.wireMultiplicity *
      (G.outNeighbors v).card)) :
    (s.wireTargetWords G v).getD t.val 0 =
      (selectedOutgoingNeighbor G v
        ⟨t.val % (G.outNeighbors v).card,
          Nat.mod_lt _ (by
            have hprod := t.isLt
            by_contra hz
            have hzero : (G.outNeighbors v).card = 0 :=
              Nat.eq_zero_of_not_pos hz
            simp [hzero] at hprod)⟩).val := by
  rw [s.wireTargetWords_getD_rank G v t]
  congr 1

end ThresholdMarketScale
end FairDivision.FE.Hardness
