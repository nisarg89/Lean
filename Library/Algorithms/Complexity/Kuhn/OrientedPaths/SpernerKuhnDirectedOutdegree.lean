import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedLateralUnique
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedVerticalExclusive
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedMixedVertical
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedRainbowSign
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedSource
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnBoundaryDescendUnique

/-!
# At most one directed successor per nested Kuhn state

Each source cell has at most one negative lateral door, and a vertical
edge excludes the competing lateral case. Distinct vertical descents have
identical lower cells by injectivity of the face lift. The external source
has its prescribed unique target.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- A fixed nested cell has at most one outgoing graph edge. -/
theorem KuhnNestedEdge.cell_successor_unique {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (j : Fin n) (c : Cell (j.val + 1) q)
    (t₁ t₂ : KuhnRecursiveState n q)
    (h₁ : KuhnNestedEdge C (some ⟨j, c⟩) t₁)
    (h₂ : KuhnNestedEdge C (some ⟨j, c⟩) t₂) : t₁ = t₂ := by
  generalize hs₁ : (some ⟨j, c⟩ : KuhnRecursiveState n q) = s₁ at h₁
  generalize hs₂ : (some ⟨j, c⟩ : KuhnRecursiveState n q) = s₂ at h₂
  cases h₁ <;> cases h₂
  case lateral.lateral j₁ c₁ d₁ m₁ hneg₁ hn₁ j₂ c₂ d₂ m₂ hneg₂ hn₂ =>
    have hsource : (⟨j₁, c₁⟩ : KuhnNestedCell n q) = ⟨j₂, c₂⟩ :=
      Option.some.inj (hs₁.symm.trans hs₂)
    obtain ⟨hj, hc⟩ := Sigma.mk.inj_iff.mp hsource
    cases hj
    cases hc
    have hd := C.negative_lateral_target_unique j₁ c₁ d₁ d₂
      m₁ m₂ hneg₁ hneg₂ hn₁ hn₂
    rw [hd]
  case lateral.upward j₁ c₁ d₁ m₁ hneg₁ hn₁ j₂ hj₂ c₂ m₂ hp₂ hpos₂ =>
    have hsource : (⟨j₁, c₁⟩ : KuhnNestedCell n q) = ⟨j₂, c₂⟩ :=
      Option.some.inj (hs₁.symm.trans hs₂)
    obtain ⟨hj, hc⟩ := Sigma.mk.inj_iff.mp hsource
    cases hj
    cases hc
    exact False.elim (C.rainbow_no_opposite_raw_signs
      j₁ c₁ hp₂ m₂ m₁ hpos₂ hneg₁)
  case upward.lateral j₁ hj₁ c₁ m₁ hp₁ hpos₁ j₂ c₂ d₂ m₂ hneg₂ hn₂ =>
    have hsource : (⟨j₁, c₁⟩ : KuhnNestedCell n q) = ⟨j₂, c₂⟩ :=
      Option.some.inj (hs₁.symm.trans hs₂)
    obtain ⟨hj, hc⟩ := Sigma.mk.inj_iff.mp hsource
    cases hj
    cases hc
    exact False.elim (C.rainbow_no_opposite_raw_signs
      j₁ c₁ hp₁ m₁ m₂ hpos₁ hneg₂)
  case lateral.downward j₁ c₁ d₁ m₁ hneg₁ hn₁ j₂ hj₂ c₂ m₂ hp₂ hneg₂ =>
    have hsource : (⟨j₁, c₁⟩ : KuhnNestedCell n q) =
        ⟨⟨j₂.val + 1, hj₂⟩, kuhnFaceLiftCell c₂⟩ :=
      Option.some.inj (hs₁.symm.trans hs₂)
    obtain ⟨hj, hc⟩ := Sigma.mk.inj_iff.mp hsource
    cases hj
    cases hc
    exact False.elim (C.negative_vertical_excludes_lateral
      j₂ hj₂ c₂ m₂ hp₂ hneg₂ m₁ hneg₁ d₁ hn₁)
  case downward.lateral j₁ hj₁ c₁ m₁ hp₁ hneg₁ j₂ c₂ d₂ m₂ hneg₂ hn₂ =>
    have hsource : (⟨⟨j₁.val + 1, hj₁⟩, kuhnFaceLiftCell c₁⟩ :
        KuhnNestedCell n q) = ⟨j₂, c₂⟩ :=
      Option.some.inj (hs₁.symm.trans hs₂)
    obtain ⟨hj, hc⟩ := Sigma.mk.inj_iff.mp hsource
    cases hj
    cases hc
    exact False.elim (C.negative_vertical_excludes_lateral
      j₁ hj₁ c₁ m₁ hp₁ hneg₁ m₂ hneg₂ d₂ hn₂)
  case upward.upward j₁ hj₁ c₁ m₁ hp₁ hpos₁ j₂ hj₂ c₂ m₂ hp₂ hpos₂ =>
    have hsource : (⟨j₁, c₁⟩ : KuhnNestedCell n q) = ⟨j₂, c₂⟩ :=
      Option.some.inj (hs₁.symm.trans hs₂)
    obtain ⟨hj, hc⟩ := Sigma.mk.inj_iff.mp hsource
    cases hj
    cases hc
    rfl
  case upward.downward j₁ hj₁ c₁ m₁ hp₁ hpos₁
      j₂ hj₂ c₂ m₂ hp₂ hneg₂ =>
    have hsource : (⟨j₁, c₁⟩ : KuhnNestedCell n q) =
        ⟨⟨j₂.val + 1, hj₂⟩, kuhnFaceLiftCell c₂⟩ :=
      Option.some.inj (hs₁.symm.trans hs₂)
    obtain ⟨hj, hc⟩ := Sigma.mk.inj_iff.mp hsource
    cases hj
    cases hc
    exact False.elim (C.negative_lift_excludes_upper_positive
      j₂ hj₂ c₂ m₂ hp₂ hneg₂ hp₁ m₁ hpos₁)
  case downward.upward j₁ hj₁ c₁ m₁ hp₁ hneg₁
      j₂ hj₂ c₂ m₂ hp₂ hpos₂ =>
    have hsource : (⟨⟨j₁.val + 1, hj₁⟩, kuhnFaceLiftCell c₁⟩ :
        KuhnNestedCell n q) = ⟨j₂, c₂⟩ :=
      Option.some.inj (hs₁.symm.trans hs₂)
    obtain ⟨hj, hc⟩ := Sigma.mk.inj_iff.mp hsource
    cases hj
    cases hc
    exact False.elim (C.negative_lift_excludes_upper_positive
      j₁ hj₁ c₁ m₁ hp₁ hneg₁ hp₂ m₂ hpos₂)
  case downward.downward j₁ hj₁ c₁ m₁ hp₁ hneg₁
      j₂ hj₂ c₂ m₂ hp₂ hneg₂ =>
    have hsource : (⟨⟨j₁.val + 1, hj₁⟩, kuhnFaceLiftCell c₁⟩ :
        KuhnNestedCell n q) =
        ⟨⟨j₂.val + 1, hj₂⟩, kuhnFaceLiftCell c₂⟩ :=
      Option.some.inj (hs₁.symm.trans hs₂)
    obtain ⟨hj, hc⟩ := Sigma.mk.inj_iff.mp hsource
    have hidx : j₁ = j₂ := by
      apply Fin.ext
      have hv := congrArg Fin.val hj
      dsimp at hv
      omega
    cases hidx
    have hcells : kuhnFaceLiftCell c₁ = kuhnFaceLiftCell c₂ := eq_of_heq hc
    have heq : c₁ = c₂ := kuhnFaceLiftCell_injective hcells
    rw [heq]
  all_goals simp_all

end FairDivision.FE
