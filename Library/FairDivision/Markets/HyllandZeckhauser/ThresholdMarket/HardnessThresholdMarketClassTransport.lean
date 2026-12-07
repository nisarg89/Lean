import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketSetTransport
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessSourceClassPromises

/-!
# Transporting typed threshold-market class data to the square FE interface

The market is most naturally defined with tagged buyer and good types, while
`SourceClassCovered` is phrased on square `Fin` indices. This module isolates
the noncomputable mathematical reindexing. A polynomial-time reduction will
need a separate explicit group-offset codec.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- A typed indicator-valued anchor population yields a square-indexed
`SourceReferenceClass` witness with the same cardinality ratio. -/
theorem sourceReferenceClass_of_typed (hG : G.IsAdmissible)
    (S : Finset (s.ListedBuyer G)) (H : Finset (s.MarketGood G))
    (b : s.ListedBuyer G) (hb : b ∈ S)
    (hrow : ∀ r ∈ S, ∀ g : s.MarketGood G,
      (s.marketUtility G r g : ℝ) = if g ∈ H then 1 else 0)
    (hratio : (H.card : ℝ) ≤ (S.card : ℝ) * (2 / 3 : ℝ)) :
    SourceReferenceClass (s.marketValueFin G hG)
      ((s.buyerEquivFin G) b) := by
  classical
  refine ⟨s.buyerSetFin G S, s.goodSetFin G hG H, ?_, ?_, ?_⟩
  · exact (s.mem_buyerSetFin_iff G S _).2 (by simpa using hb)
  · intro r hr g
    have hr' := (s.mem_buyerSetFin_iff G S r).1 hr
    have hu := hrow ((s.buyerEquivFin G).symm r) hr'
      ((s.goodEquivFin G hG).symm g)
    change (s.marketUtility G ((s.buyerEquivFin G).symm r)
      ((s.goodEquivFin G hG).symm g) : ℝ) =
        if g ∈ s.goodSetFin G hG H then 1 else 0
    simpa only [s.mem_goodSetFin_iff G hG H g] using hu
  · simpa only [s.goodSetFin_card G hG H,
      s.buyerSetFin_card G S] using hratio

/-- Typed floor/reference groups satisfying the FE inequalities yield
the square-indexed class-(i) source promise. -/
theorem sourceClassI_of_typed (hG : G.IsAdmissible)
    (C Sref : Finset (s.ListedBuyer G))
    (Gref L : Finset (s.MarketGood G))
    (b : s.ListedBuyer G) (hb : b ∈ C)
    (hSref : Sref.Nonempty)
    (hident : ∀ r ∈ C, ∀ g : s.MarketGood G,
      s.marketUtility G r g = s.marketUtility G b g)
    (hdom : ∀ g : s.MarketGood G,
      (s.marketUtility G b g : ℝ) ≤
        (if g ∈ Gref then 1 else 0) + (if g ∈ L then 1 else 0))
    (href : ∀ r ∈ Sref, ∀ g : s.MarketGood G,
      (s.marketUtility G r g : ℝ) = if g ∈ Gref then 1 else 0)
    (hratio : (Gref.card : ℝ) ≤ (Sref.card : ℝ) * (2 / 3 : ℝ))
    (hquarter : (L.card : ℝ) ≤ (C.card : ℝ) / 4) :
    SourceClassI (s.marketValueFin G hG)
      ((s.buyerEquivFin G) b) := by
  classical
  refine ⟨s.buyerSetFin G C, s.buyerSetFin G Sref,
    s.goodSetFin G hG Gref, s.goodSetFin G hG L,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (s.mem_buyerSetFin_iff G C _).2 (by simpa using hb)
  · obtain ⟨r, hr⟩ := hSref
    exact ⟨(s.buyerEquivFin G) r,
      (s.mem_buyerSetFin_iff G Sref _).2 (by simpa using hr)⟩
  · intro r hr g
    have hr' := (s.mem_buyerSetFin_iff G C r).1 hr
    have hu := hident ((s.buyerEquivFin G).symm r) hr'
      ((s.goodEquivFin G hG).symm g)
    change (s.marketUtility G ((s.buyerEquivFin G).symm r)
      ((s.goodEquivFin G hG).symm g) : ℝ) =
      (s.marketUtility G ((s.buyerEquivFin G).symm
        ((s.buyerEquivFin G) b))
        ((s.goodEquivFin G hG).symm g) : ℝ)
    rw [(s.buyerEquivFin G).symm_apply_apply]
    exact congrArg (fun q : ℚ => (q : ℝ)) hu
  · intro g
    have hu := hdom ((s.goodEquivFin G hG).symm g)
    change (s.marketUtility G ((s.buyerEquivFin G).symm
      ((s.buyerEquivFin G) b))
      ((s.goodEquivFin G hG).symm g) : ℝ) ≤
      (if g ∈ s.goodSetFin G hG Gref then 1 else 0) +
        (if g ∈ s.goodSetFin G hG L then 1 else 0)
    rw [(s.buyerEquivFin G).symm_apply_apply]
    simpa only [s.mem_goodSetFin_iff G hG Gref g,
      s.mem_goodSetFin_iff G hG L g] using hu
  · intro r hr g
    have hr' := (s.mem_buyerSetFin_iff G Sref r).1 hr
    have hu := href ((s.buyerEquivFin G).symm r) hr'
      ((s.goodEquivFin G hG).symm g)
    change (s.marketUtility G ((s.buyerEquivFin G).symm r)
      ((s.goodEquivFin G hG).symm g) : ℝ) =
        if g ∈ s.goodSetFin G hG Gref then 1 else 0
    simpa only [s.mem_goodSetFin_iff G hG Gref g] using hu
  · simpa only [s.goodSetFin_card G hG Gref,
      s.buyerSetFin_card G Sref] using hratio
  · simpa only [s.goodSetFin_card G hG L,
      s.buyerSetFin_card G C] using hquarter

/-- A typed high-good group and identical buyer population yield the
square-indexed class-(iii) source promise. -/
theorem sourceClassIII_of_typed (hG : G.IsAdmissible)
    (C : Finset (s.ListedBuyer G)) (H : Finset (s.MarketGood G))
    (b : s.ListedBuyer G) (hb : b ∈ C)
    (hident : ∀ r ∈ C, ∀ g : s.MarketGood G,
      s.marketUtility G r g = s.marketUtility G b g)
    (hbound : ∀ r ∈ C, ∀ g : s.MarketGood G,
      (s.marketUtility G r g : ℝ) ≤ if g ∈ H then 1 else 1 / 2)
    (hratio : (H.card : ℝ) ≤ (C.card : ℝ) / 2) :
    SourceClassIII (s.marketValueFin G hG)
      ((s.buyerEquivFin G) b) := by
  classical
  refine ⟨s.buyerSetFin G C, s.goodSetFin G hG H, ?_, ?_, ?_, ?_⟩
  · exact (s.mem_buyerSetFin_iff G C _).2 (by simpa using hb)
  · intro r hr g
    have hr' := (s.mem_buyerSetFin_iff G C r).1 hr
    have hu := hident ((s.buyerEquivFin G).symm r) hr'
      ((s.goodEquivFin G hG).symm g)
    change (s.marketUtility G ((s.buyerEquivFin G).symm r)
      ((s.goodEquivFin G hG).symm g) : ℝ) =
      (s.marketUtility G ((s.buyerEquivFin G).symm
        ((s.buyerEquivFin G) b))
        ((s.goodEquivFin G hG).symm g) : ℝ)
    rw [(s.buyerEquivFin G).symm_apply_apply]
    exact congrArg (fun q : ℚ => (q : ℝ)) hu
  · intro r hr g
    have hr' := (s.mem_buyerSetFin_iff G C r).1 hr
    have hu := hbound ((s.buyerEquivFin G).symm r) hr'
      ((s.goodEquivFin G hG).symm g)
    change (s.marketUtility G ((s.buyerEquivFin G).symm r)
      ((s.goodEquivFin G hG).symm g) : ℝ) ≤
        if g ∈ s.goodSetFin G hG H then 1 else 1 / 2
    simpa only [s.mem_goodSetFin_iff G hG H g] using hu
  · simpa only [s.goodSetFin_card G hG H,
      s.buyerSetFin_card G C] using hratio

end ThresholdMarketScale
end FairDivision.FE.Hardness
