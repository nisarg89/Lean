import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.SimplexMap
import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.Relation
import FairDivision.Computation.Optimization.Convexity.BoundedCandidateSearchFP
import ArithmeticPrograms.Rational.RationalWordOrderFP
import ArithmeticPrograms.WordPrograms.UniformLaxProgramFP

/-! The physical bounded search for a legal label given two exact simplex coordinate readers. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.DivisibleMembership

open Complexity Complexity.Tactic.PolyTime Optimization
open RationalWordOpsFP UniformLaxProgramFP

noncomputable def labelTest (point image : Word → Word) (arg : Word) : Prop :=
  RationalWordOrderFP.positive (point arg) ∧ RationalWordOrderFP.le (image arg) (point arg)

noncomputable def labelIndex (count : Word → ℕ) (point image : Word → Word) : Word → ℕ := by
  classical
  exact BoundedCandidateSearchFP.index count (labelTest point image)

noncomputable def labelWord (count : Word → ℕ) (point image : Word → Word)
    (input : Word) : Word :=
  List.replicate (labelIndex count point image input) true

theorem labelWord_fp {count : Word → ℕ} (hcount : UnaryFn count)
    {point image : Word → Word} (hpoint : point ∈ FP) (himage : image ∈ FP) :
    labelWord count point image ∈ FP := by
  classical
  have htest : FPPred (labelTest point image) :=
    (RationalWordOrderFP.positive_pred.comp hpoint).and
      (RationalWordOrderFP.le_pred himage hpoint)
  exact (hcount.find htest).mem_FP

theorem labelWord_agrees {count : Word → ℕ} {point image : Word → Word}
    (input : Word) {d : ℕ} (hcount : count input = d + 1)
    (x y : Fin (d + 1) → ℚ)
    (hx : InSimplex (fun i => (x i : ℝ))) (hy : InSimplex (fun i => (y i : ℝ)))
    (hpoint : ∀ i : Fin (d + 1), point (child input i.val) = rat (x i))
    (himage : ∀ i : Fin (d + 1), image (child input i.val) = rat (y i)) :
    ∃ i : Fin (d + 1), labelWord count point image input = List.replicate i.val true ∧
      0 < x i ∧ y i ≤ x i := by
  classical
  let good (word : Word) : Prop :=
    ∃ i : Fin (d + 1), word = List.replicate i.val true ∧ 0 < x i ∧ y i ≤ x i
  have test (i : Fin (d + 1)) :
      labelTest point image (child input i.val) ↔ 0 < x i ∧ y i ≤ x i := by
    simp [labelTest, hpoint i, himage i, RationalWordOrderFP.positive_exact,
      RationalWordOrderFP.le_exact]
  have complete : ∃ i < count input, labelTest point image (child input i) := by
    obtain ⟨i, hpos, hres⟩ := simplex_residual_has_label _ _ hx hy
    have hpos' : 0 < x i := by exact_mod_cast hpos
    have hres' : y i ≤ x i := by exact_mod_cast sub_nonneg.mp hres
    exact ⟨i.val, by rw [hcount]; exact i.isLt, (test i).mpr ⟨hpos', hres'⟩⟩
  have sound (k : ℕ) (hk : k < count input) (h : labelTest point image (child input k)) :
      good (pairSnd (child input k)) := by
    let i : Fin (d + 1) := ⟨k, by rwa [← hcount]⟩
    exact ⟨i, pairSnd_pair .., (test i).mp h⟩
  have hgood := BoundedCandidateSearchFP.correct count (labelTest point image) pairSnd
    good input complete sound
  simpa only [BoundedCandidateSearchFP.output, child, pairSnd_pair, labelWord, labelIndex]
    using hgood

end FairDivision.FE.MixedManna.DivisibleMembership
