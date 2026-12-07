import FairDivision.Finite.ExactFairness.PairIndex
import Mathlib.Data.Finset.Card

/-!
# One color in each enumerated pair

A one-element color intersection with a two-element pair fiber is
equivalent to its two endpoints having opposite colors.
-/

set_option autoImplicit false

namespace FairDivision

/-- If a color occurs once in pair class `j`, its two endpoints have
opposite membership in that color. -/
theorem pairClass_color_opposite
    {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (e : Fin m × Bool ≃ V) (C : Finset V) (j : Fin m)
    (hcard : ((Finset.univ : Finset V).filter
      (fun v => pairClass e v = j ∧ v ∈ C)).card = 1) :
    (e (j, false) ∈ C) ↔ (e (j, true) ∉ C) := by
  classical
  let S := (Finset.univ : Finset V).filter
    (fun v => pairClass e v = j ∧ v ∈ C)
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  have hxmem : x ∈ S := by
    change x ∈ (Finset.univ : Finset V).filter
      (fun v => pairClass e v = j ∧ v ∈ C)
    rw [hx]
    simp
  have hclass : pairClass e x = j := (Finset.mem_filter.mp hxmem).2.1
  have hxC : x ∈ C := (Finset.mem_filter.mp hxmem).2.2
  have hpair : x = e (j, false) ∨ x = e (j, true) := by
    have hfst : (e.symm x).1 = j := hclass
    cases hsecond : (e.symm x).2 with
    | false =>
        left
        have hprod : e.symm x = (j, false) := by
          apply Prod.ext
          · exact hfst
          · exact hsecond
        rw [← hprod]
        exact (e.apply_symm_apply x).symm
    | true =>
        right
        have hprod : e.symm x = (j, true) := by
          apply Prod.ext
          · exact hfst
          · exact hsecond
        rw [← hprod]
        exact (e.apply_symm_apply x).symm
  rcases hpair with hleft | hright
  · have hleftC : e (j, false) ∈ C := hleft ▸ hxC
    have hrightNotS : e (j, true) ∉ S := by
      change e (j, true) ∉ (Finset.univ : Finset V).filter
        (fun v => pairClass e v = j ∧ v ∈ C)
      rw [hx]
      simp [hleft, e.injective.eq_iff]
    have hrightNotC : e (j, true) ∉ C := by
      intro hc
      apply hrightNotS
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [pairClass, hc]⟩
    simp [hleftC, hrightNotC]
  · have hrightC : e (j, true) ∈ C := hright ▸ hxC
    have hleftNotS : e (j, false) ∉ S := by
      change e (j, false) ∉ (Finset.univ : Finset V).filter
        (fun v => pairClass e v = j ∧ v ∈ C)
      rw [hx]
      simp [hright, e.injective.eq_iff]
    have hleftNotC : e (j, false) ∉ C := by
      intro hc
      apply hleftNotS
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [pairClass, hc]⟩
    simp [hleftNotC, hrightC]

end FairDivision
