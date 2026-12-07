import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketFin

/-!
# Transport named threshold-market groups to square `Fin N` indices

This isolates the noncomputable mathematical reindexing used by the FE
source-class promise. The eventual PPAD reduction still needs an explicit
polynomial-time group-offset codec; these equivalences do not supply it.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

noncomputable def buyerSetFin (C : Finset (s.ListedBuyer G)) :
    Finset (Fin (s.marketSize G)) :=
  C.image (s.buyerEquivFin G)

noncomputable def goodSetFin (hG : G.IsAdmissible)
    (C : Finset (s.MarketGood G)) : Finset (Fin (s.marketSize G)) :=
  C.image (s.goodEquivFin G hG)

/-- Reindexing a buyer group preserves its exact supply count. -/
theorem buyerSetFin_card (C : Finset (s.ListedBuyer G)) :
    (s.buyerSetFin G C).card = C.card := by
  classical
  unfold buyerSetFin
  exact Finset.card_image_of_injective C (s.buyerEquivFin G).injective

/-- Reindexing a good group preserves its exact supply count. -/
theorem goodSetFin_card (hG : G.IsAdmissible)
    (C : Finset (s.MarketGood G)) :
    (s.goodSetFin G hG C).card = C.card := by
  classical
  unfold goodSetFin
  exact Finset.card_image_of_injective C (s.goodEquivFin G hG).injective

/-- Membership can be checked by transporting a square buyer index back
through the equivalence. -/
theorem mem_buyerSetFin_iff (C : Finset (s.ListedBuyer G))
    (i : Fin (s.marketSize G)) :
    i ∈ s.buyerSetFin G C ↔ (s.buyerEquivFin G).symm i ∈ C := by
  classical
  unfold buyerSetFin
  constructor
  · intro hi
    obtain ⟨b, hb, hbi⟩ := Finset.mem_image.mp hi
    have hb' : b = (s.buyerEquivFin G).symm i := by
      calc
        b = (s.buyerEquivFin G).symm ((s.buyerEquivFin G) b) :=
          ((s.buyerEquivFin G).symm_apply_apply b).symm
        _ = (s.buyerEquivFin G).symm i := congrArg _ hbi
    rw [← hb']
    exact hb
  · intro hi
    exact Finset.mem_image.mpr
      ⟨(s.buyerEquivFin G).symm i, hi, (s.buyerEquivFin G).apply_symm_apply i⟩

/-- The analogous membership criterion for square good indices. -/
theorem mem_goodSetFin_iff (hG : G.IsAdmissible)
    (C : Finset (s.MarketGood G)) (g : Fin (s.marketSize G)) :
    g ∈ s.goodSetFin G hG C ↔ (s.goodEquivFin G hG).symm g ∈ C := by
  classical
  unfold goodSetFin
  constructor
  · intro hg
    obtain ⟨h, hh, hhg⟩ := Finset.mem_image.mp hg
    have hh' : h = (s.goodEquivFin G hG).symm g := by
      calc
        h = (s.goodEquivFin G hG).symm ((s.goodEquivFin G hG) h) :=
          ((s.goodEquivFin G hG).symm_apply_apply h).symm
        _ = (s.goodEquivFin G hG).symm g := congrArg _ hhg
    rw [← hh']
    exact hh
  · intro hg
    exact Finset.mem_image.mpr
      ⟨(s.goodEquivFin G hG).symm g, hg,
        (s.goodEquivFin G hG).apply_symm_apply g⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
