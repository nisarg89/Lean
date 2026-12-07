import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedLateralUnique
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedVerticalExclusive
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedMixedVertical
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedRainbowSign
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedEdgeSigns
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnBoundaryDescendUnique

/-!
# Incoming uniqueness for two cell-to-cell edges

This module isolates the nine constructor pairings. The external
source arrival is handled separately by `SpernerKuhnDirectedSourceArrival`.
It is not imported by the reader certificate while the pairings are built.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Two cell-to-cell edges ending at one nested cell have the same source. -/
theorem KuhnNestedEdge.cell_predecessor_unique {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (j : Fin n) (c : Cell (j.val + 1) q)
    (s₁ s₂ : KuhnNestedCell n q)
    (h₁ : KuhnNestedEdge C (some s₁) (some ⟨j, c⟩))
    (h₂ : KuhnNestedEdge C (some s₂) (some ⟨j, c⟩)) :
    s₁ = s₂ := by
  generalize ht₁ : (some ⟨j, c⟩ : KuhnRecursiveState n q) = t₁ at h₁
  generalize ht₂ : (some ⟨j, c⟩ : KuhnRecursiveState n q) = t₂ at h₂
  cases h₁ <;> cases h₂
  case lateral.lateral j₁ c₁ d₁ m₁ hneg₁ hn₁ j₂ c₂ d₂ m₂ hneg₂ hn₂ =>
    have htarget : (⟨j₁, d₁⟩ : KuhnNestedCell n q) = ⟨j₂, d₂⟩ :=
      Option.some.inj (ht₁.symm.trans ht₂)
    obtain ⟨hj, hc⟩ := Sigma.mk.inj_iff.mp htarget
    cases hj
    cases hc
    have heq := C.negative_lateral_source_unique j₁ d₁ c₁ c₂
      m₁ m₂ hneg₁ hneg₂ hn₁ hn₂
    rw [heq]
  case lateral.upward j₁ c₁ d₁ m₁ hneg₁ hn₁
      j₂ hj₂ c₂ m₂ hp₂ hpos₂ =>
    have htarget : (⟨j₁, d₁⟩ : KuhnNestedCell n q) =
        ⟨⟨j₂.val + 1, hj₂⟩, kuhnFaceLiftCell c₂⟩ :=
      Option.some.inj (ht₁.symm.trans ht₂)
    obtain ⟨hj, hc⟩ := Sigma.mk.inj_iff.mp htarget
    cases hj
    cases hc
    obtain ⟨k, hfacet, hpos⟩ := C.lateral_edge_target_positive
      ⟨j₂.val + 1, hj₂⟩ c₁ (kuhnFaceLiftCell c₂) m₁ hneg₁ hn₁
    have hne : c₁ ≠ kuhnFaceLiftCell c₂ :=
      (kuhnFacetNeighbor?_sound c₁ (kuhnFaceLiftCell c₂) m₁ hn₁).1.symm
    have hrev : kuhnFacetNeighbor? (kuhnFaceLiftCell c₂) k = some c₁ :=
      kuhnFacetNeighbor?_complete (kuhnFaceLiftCell c₂) c₁ k m₁
        hfacet.symm hne
    exact False.elim (C.positive_vertical_excludes_lateral
      j₂ hj₂ c₂ m₂ hp₂ hpos₂ k hpos c₁ hrev)
  case lateral.downward j₁ c₁ d₁ m₁ hneg₁ hn₁
      j₂ hj₂ c₂ m₂ hp₂ hneg₂ =>
    have htarget : (⟨j₁, d₁⟩ : KuhnNestedCell n q) = ⟨j₂, c₂⟩ :=
      Option.some.inj (ht₁.symm.trans ht₂)
    obtain ⟨hj, hc⟩ := Sigma.mk.inj_iff.mp htarget
    cases hj
    cases hc
    obtain ⟨k, _, hpos⟩ := C.lateral_edge_target_positive
      j₁ c₁ d₁ m₁ hneg₁ hn₁
    exact False.elim (C.rainbow_no_opposite_raw_signs
      j₁ d₁ hp₂ k m₂ hpos hneg₂)
  case upward.lateral j₁ hj₁ c₁ m₁ hp₁ hpos₁
      j₂ c₂ d₂ m₂ hneg₂ hn₂ =>
    have htarget : (⟨⟨j₁.val + 1, hj₁⟩, kuhnFaceLiftCell c₁⟩ :
        KuhnNestedCell n q) = ⟨j₂, d₂⟩ :=
      Option.some.inj (ht₁.symm.trans ht₂)
    obtain ⟨hj, hc⟩ := Sigma.mk.inj_iff.mp htarget
    cases hj
    cases hc
    obtain ⟨k, hfacet, hpos⟩ := C.lateral_edge_target_positive
      ⟨j₁.val + 1, hj₁⟩ c₂ (kuhnFaceLiftCell c₁) m₂ hneg₂ hn₂
    have hne : c₂ ≠ kuhnFaceLiftCell c₁ :=
      (kuhnFacetNeighbor?_sound c₂ (kuhnFaceLiftCell c₁) m₂ hn₂).1.symm
    have hrev : kuhnFacetNeighbor? (kuhnFaceLiftCell c₁) k = some c₂ :=
      kuhnFacetNeighbor?_complete (kuhnFaceLiftCell c₁) c₂ k m₂
        hfacet.symm hne
    exact False.elim (C.positive_vertical_excludes_lateral
      j₁ hj₁ c₁ m₁ hp₁ hpos₁ k hpos c₂ hrev)
  case upward.upward j₁ hj₁ c₁ m₁ hp₁ hpos₁
      j₂ hj₂ c₂ m₂ hp₂ hpos₂ =>
    have htarget : (⟨⟨j₁.val + 1, hj₁⟩, kuhnFaceLiftCell c₁⟩ :
        KuhnNestedCell n q) =
        ⟨⟨j₂.val + 1, hj₂⟩, kuhnFaceLiftCell c₂⟩ :=
      Option.some.inj (ht₁.symm.trans ht₂)
    obtain ⟨hj, hc⟩ := Sigma.mk.inj_iff.mp htarget
    have hidx : j₁ = j₂ := by
      apply Fin.ext
      have hv := congrArg Fin.val hj
      dsimp at hv
      omega
    cases hidx
    have hcells : kuhnFaceLiftCell c₁ = kuhnFaceLiftCell c₂ := eq_of_heq hc
    have heq : c₁ = c₂ := kuhnFaceLiftCell_injective hcells
    rw [heq]
  case upward.downward j₁ hj₁ c₁ m₁ hp₁ hpos₁
      j₂ hj₂ c₂ m₂ hp₂ hneg₂ =>
    have htarget : (⟨⟨j₁.val + 1, hj₁⟩, kuhnFaceLiftCell c₁⟩ :
        KuhnNestedCell n q) = ⟨j₂, c₂⟩ :=
      Option.some.inj (ht₁.symm.trans ht₂)
    obtain ⟨hj, hc⟩ := Sigma.mk.inj_iff.mp htarget
    cases hj
    cases hc
    exact False.elim (C.positive_lift_excludes_upper_negative
      j₁ hj₁ c₁ m₁ hp₁ hpos₁ hp₂ m₂ hneg₂)
  case downward.lateral j₁ hj₁ c₁ m₁ hp₁ hneg₁
      j₂ c₂ d₂ m₂ hneg₂ hn₂ =>
    have htarget : (⟨j₁, c₁⟩ : KuhnNestedCell n q) = ⟨j₂, d₂⟩ :=
      Option.some.inj (ht₁.symm.trans ht₂)
    obtain ⟨hj, hc⟩ := Sigma.mk.inj_iff.mp htarget
    cases hj
    cases hc
    obtain ⟨k, _, hpos⟩ := C.lateral_edge_target_positive
      j₁ c₂ c₁ m₂ hneg₂ hn₂
    exact False.elim (C.rainbow_no_opposite_raw_signs
      j₁ c₁ hp₁ k m₁ hpos hneg₁)
  case downward.upward j₁ hj₁ c₁ m₁ hp₁ hneg₁
      j₂ hj₂ c₂ m₂ hp₂ hpos₂ =>
    have htarget : (⟨j₁, c₁⟩ : KuhnNestedCell n q) =
        ⟨⟨j₂.val + 1, hj₂⟩, kuhnFaceLiftCell c₂⟩ :=
      Option.some.inj (ht₁.symm.trans ht₂)
    obtain ⟨hj, hc⟩ := Sigma.mk.inj_iff.mp htarget
    cases hj
    cases hc
    exact False.elim (C.positive_lift_excludes_upper_negative
      j₂ hj₂ c₂ m₂ hp₂ hpos₂ hp₁ m₁ hneg₁)
  case downward.downward j₁ hj₁ c₁ m₁ hp₁ hneg₁
      j₂ hj₂ c₂ m₂ hp₂ hneg₂ =>
    have htarget : (⟨j₁, c₁⟩ : KuhnNestedCell n q) = ⟨j₂, c₂⟩ :=
      Option.some.inj (ht₁.symm.trans ht₂)
    obtain ⟨hj, hc⟩ := Sigma.mk.inj_iff.mp htarget
    cases hj
    cases hc
    rfl
  all_goals simp_all

end FairDivision.FE
