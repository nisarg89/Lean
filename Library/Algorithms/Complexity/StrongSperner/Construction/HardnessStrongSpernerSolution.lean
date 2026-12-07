import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerSource

/-!
# Boundary contradiction in the StrongSperner solution lemma

This is the final logical step of DFHM §3.2. Once the sorting/selection
feedback property holds for the good copies, an all-equal label in any
coordinate forces those points to the opposite boundary label. The circuit
and selection stages must still establish that feedback property.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open Finset

/-- If unanimous labels feed back to the corresponding all-zero or all-one
unary coordinate, both signs must occur among nonempty good copies. -/
theorem StrongSpernerLabel.coversSigns_of_feedback
    {N M K : ℕ} (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M) (good : Finset (Fin K))
    (hgood : good.Nonempty)
    (hfeedback : ∀ (i : Fin N) (b : Bool),
      (∀ k ∈ good, S.label (points k) i = b) →
      ∀ k ∈ good, (points k i).val = if b then M - 1 else 0) :
    ∀ (i : Fin N) (sign : Bool),
      ∃ k ∈ good, S.label (points k) i = sign := by
  intro i sign
  by_contra hnone
  have hall : ∀ k ∈ good, S.label (points k) i = !sign := by
    intro k hk
    have hne : S.label (points k) i ≠ sign := by
      intro heq
      exact hnone ⟨k, hk, heq⟩
    cases sign <;> cases hlabel : S.label (points k) i <;> simp_all
  obtain ⟨k, hk⟩ := hgood
  have hcoord := hfeedback i (!sign) hall k hk
  have hlabel := hall k hk
  cases sign with
  | false =>
      have hup : (points k i).val = M - 1 := by simpa using hcoord
      have hboundary := S.upper_boundary (points k) i hup
      simp [hboundary] at hlabel
  | true =>
      have hlow : (points k i).val = 0 := by simpa using hcoord
      have hboundary := S.lower_boundary (points k) i hlow
      simp [hboundary] at hlabel

/-- The collection of good copies forms a covering unit cluster.
The later fixed-size witness extraction turns this into `IsSolution`. -/
def StrongSpernerLabel.GoodCopiesSolve
    {N M K : ℕ} (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M) (good : Finset (Fin K)) : Prop :=
  (∀ a ∈ good, ∀ b ∈ good, ∀ i,
    (points a i).val ≤ (points b i).val + 1 ∧
    (points b i).val ≤ (points a i).val + 1) ∧
  (∀ i sign, ∃ k ∈ good, S.label (points k) i = sign)

/-- The boundary contradiction and a cluster bound on just the good copies
produce the paper's intermediate collection of points. -/
theorem StrongSpernerLabel.goodCopiesSolve_of_feedback
    {N M K : ℕ} (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M) (good : Finset (Fin K))
    (hgood : good.Nonempty)
    (hcluster : ∀ a ∈ good, ∀ b ∈ good, ∀ i,
      (points a i).val ≤ (points b i).val + 1 ∧
      (points b i).val ≤ (points a i).val + 1)
    (hfeedback : ∀ (i : Fin N) (b : Bool),
      (∀ k ∈ good, S.label (points k) i = b) →
      ∀ k ∈ good, (points k i).val = if b then M - 1 else 0) :
    S.GoodCopiesSolve points good := by
  exact ⟨hcluster, S.coversSigns_of_feedback points good hgood hfeedback⟩

end FairDivision.FE.Hardness
