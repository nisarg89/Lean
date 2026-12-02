import BalancedFairDivision.Addendum.CakeIdenticalExistence
import FairDivision.Cake.TwoIntervalOverlap.Compactness

/-! An overlap score on the identical-items domain gives a cake score once it is independent
of the endpoint representative of a physical piece. Only continuity on the overlap domain is
needed, so the approximate selector can be used without a Tietze extension. -/

set_option autoImplicit false

namespace BalancedFairDivision.Addendum.IdenticalCakeScoreBridge

open CakeIdenticalExistence CakePhysicalPieces CakeFeasibilityClosed
open FairDivision.Cake.TwoIntervalOverlap.Domain FairDivision.Cake.TwoIntervalOverlap.Compactness

/-- Convert unit-cake endpoints to the item-cell coordinates on `[0, m]`. -/
noncomputable def parentOverlap (m : ℕ) {n : ℕ} (parent : Parent n 1) : Option (Fin m) → ℝ :=
  pieceOverlap m n ((m : ℝ) * parent.val.val.1) ((m : ℝ) * parent.val.val.2.1)
    ((m : ℝ) * parent.val.val.2.2.1) ((m : ℝ) * parent.val.val.2.2.2)

/-- The score, not necessarily its entire input vector, must agree on physical-piece fibers.
The resulting pullback is exactly the continuity hypothesis of
`cake_identical_of_endpoint_continuous`. -/
theorem exists_endpoint_continuous_score {m n : ℕ} (f : (Option (Fin m) → ℝ) → ℝ)
    (hf : ContinuousOn f (overlapDomain m n))
    (hfiber : ∀ first second : Parent n 1, project first = project second →
      f (parentOverlap m first) = f (parentOverlap m second)) :
    ∃ score : Q n 1 → ℝ,
      Continuous (fun parent : Parent n 1 => score (project parent)) ∧
      ∀ parent : Parent n 1, score (project parent) = f (parentOverlap m parent) := by
  have hscale : Continuous (fun p : Parent n 1 =>
      ((m : ℝ) * p.val.val.1, (m : ℝ) * p.val.val.2.1,
        (m : ℝ) * p.val.val.2.2.1, (m : ℝ) * p.val.val.2.2.2)) := by
    have hend : Continuous (fun p : Parent n 1 => p.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (continuous_const.mul hend.fst).prodMk
      ((continuous_const.mul hend.snd.fst).prodMk
        ((continuous_const.mul hend.snd.snd.fst).prodMk (continuous_const.mul hend.snd.snd.snd)))
  have hcont : Continuous (parentOverlap m : Parent n 1 → Option (Fin m) → ℝ) :=
    (pieceOverlap_continuous m n).comp hscale
  have hmem (p : Parent n 1) : parentOverlap m p ∈ overlapDomain m n := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := p.val.property
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hlen : (p.val.val.2.1 - p.val.val.1) + (p.val.val.2.2.2 - p.val.val.2.2.1) =
        (1 : ℝ) / n := by
      simpa only [fixedLength, Set.mem_setOf_eq, endpointLength, Nat.cast_one] using p.property
    refine ⟨_, _, _, _, ⟨mul_nonneg hm h0, mul_le_mul_of_nonneg_left h1 hm,
      mul_le_mul_of_nonneg_left h2 hm, mul_le_mul_of_nonneg_left h3 hm, ?_, ?_⟩, rfl⟩
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left h4 hm
    · rw [← mul_sub, ← mul_sub, ← mul_add, hlen, ← mul_div_assoc, mul_one]
  let preimage := fun child : Q n 1 => Classical.choose ((project_quotient n 1).surjective child)
  have hpreimage (child : Q n 1) : project (preimage child) = child :=
    Classical.choose_spec ((project_quotient n 1).surjective child)
  let score := fun child : Q n 1 => f (parentOverlap m (preimage child))
  have hscore (p : Parent n 1) : score (project p) = f (parentOverlap m p) :=
    hfiber (preimage (project p)) p (hpreimage (project p))
  exact ⟨score, (hf.comp_continuous hcont hmem).congr (fun p => (hscore p).symm), hscore⟩

end BalancedFairDivision.Addendum.IdenticalCakeScoreBridge
