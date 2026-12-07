import Mathlib

/-!
# Fiber count for ternary arrangement patterns

This is the finite combinatorial part of the deletion–restriction proof for
all faces of a hyperplane arrangement. A pattern has an old part `oldPart`
and one new sign. If both strict signs occur over the same old pattern,
convexity supplies the zero sign. Hence each zero pattern pays for at most
two extra extensions of an old pattern.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The finite counting step behind the sharp all-face arrangement bound.
The `hzero` premise will be supplied by convexity of sign fibers. -/
theorem card_ternary_patterns_le_projection_add_two_zero
    {Pattern Prefix : Type*} [DecidableEq Pattern] [DecidableEq Prefix]
    (S : Finset Pattern) (oldPart : Pattern → Prefix)
    (lastSign : Pattern → Ordering)
    (hdet : ∀ a ∈ S, ∀ b ∈ S,
      oldPart a = oldPart b → lastSign a = lastSign b → a = b)
    (hzero : ∀ a ∈ S, ∀ b ∈ S,
      oldPart a = oldPart b → lastSign a = .lt → lastSign b = .gt →
      ∃ c ∈ S, oldPart c = oldPart a ∧ lastSign c = .eq) :
    S.card ≤ (S.image oldPart).card +
      2 * ((S.filter fun a => lastSign a = .eq).image oldPart).card := by
  classical
  let P : Finset Prefix := S.image oldPart
  let Z : Finset Prefix := (S.filter fun a => lastSign a = .eq).image oldPart
  have hZP : Z ⊆ P := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩
  have hfiber (b : Prefix) (hb : b ∈ P) :
      (S.filter fun a => oldPart a = b).card ≤
        if b ∈ Z then 3 else 1 := by
    let F : Finset Pattern := S.filter fun a => oldPart a = b
    have hinj : Set.InjOn lastSign F := by
      intro a ha c hc heq
      exact hdet a (Finset.mem_filter.mp ha).1
        c (Finset.mem_filter.mp hc).1
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hc).2.symm) heq
    have hthree : F.card ≤ 3 := by
      calc
        F.card = (F.image lastSign).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset Ordering).card :=
          Finset.card_le_card (Finset.subset_univ _)
        _ = 3 := by decide
    by_cases hbZ : b ∈ Z
    · simpa [F, hbZ] using hthree
    · have hnoeq : ∀ a ∈ F, lastSign a ≠ .eq := by
        intro a ha heq
        apply hbZ
        exact Finset.mem_image.mpr
          ⟨a, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, heq⟩,
            (Finset.mem_filter.mp ha).2⟩
      have hone : F.card ≤ 1 := Finset.card_le_one.mpr (by
        intro a ha c hc
        have haS := (Finset.mem_filter.mp ha).1
        have hcS := (Finset.mem_filter.mp hc).1
        have hp := (Finset.mem_filter.mp ha).2.trans
          (Finset.mem_filter.mp hc).2.symm
        cases haSign : lastSign a <;> cases hcSign : lastSign c
        · exact hdet a haS c hcS hp (haSign.trans hcSign.symm)
        · exact False.elim ((hnoeq c hc) hcSign)
        · obtain ⟨d, hdS, hdp, hdz⟩ :=
            hzero a haS c hcS hp haSign hcSign
          exact False.elim (hbZ (Finset.mem_image.mpr
            ⟨d, Finset.mem_filter.mpr ⟨hdS, hdz⟩,
              hdp.trans (Finset.mem_filter.mp ha).2⟩))
        · exact False.elim ((hnoeq a ha) haSign)
        · exact False.elim ((hnoeq a ha) haSign)
        · exact False.elim ((hnoeq a ha) haSign)
        · obtain ⟨d, hdS, hdp, hdz⟩ :=
            hzero c hcS a haS hp.symm hcSign haSign
          exact False.elim (hbZ (Finset.mem_image.mpr
            ⟨d, Finset.mem_filter.mpr ⟨hdS, hdz⟩,
              hdp.trans (Finset.mem_filter.mp hc).2⟩))
        · exact False.elim ((hnoeq c hc) hcSign)
        · exact hdet a haS c hcS hp (haSign.trans hcSign.symm))
      simpa [F, hbZ] using hone
  have hsum : (∑ b ∈ P, if b ∈ Z then 3 else 1) =
      P.card + 2 * Z.card := by
    have hrewrite : ∀ b : Prefix,
        (if b ∈ Z then 3 else 1 : ℕ) =
          1 + 2 * (if b ∈ Z then 1 else 0) := by
      intro b
      by_cases hb : b ∈ Z <;> simp [hb]
    simp_rw [hrewrite]
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    rw [← Finset.mul_sum]
    have hfilter : (P.filter fun b => b ∈ Z) = Z := by
      rw [Finset.filter_mem_eq_inter]
      exact Finset.inter_eq_right.mpr hZP
    rw [← Finset.sum_filter, hfilter]
    simp
  change S.card ≤ P.card + 2 * Z.card
  calc
    S.card = ∑ b ∈ P, (S.filter fun a => oldPart a = b).card :=
      Finset.card_eq_sum_card_image oldPart S
    _ ≤ ∑ b ∈ P, (if b ∈ Z then 3 else 1) := by
      apply Finset.sum_le_sum
      intro b hb
      exact hfiber b hb
    _ = P.card + 2 * Z.card := hsum

end FairDivision.FE
