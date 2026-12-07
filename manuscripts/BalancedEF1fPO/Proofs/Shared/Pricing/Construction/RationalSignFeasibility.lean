import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalFeasibilityTransfer
import Mathlib.Data.Real.StarOrdered

/-!
# Rational points in strict rational sign regions

A finite system of rational homogeneous linear forms has the same realized
three-valued sign patterns over `ℝ` and `ℚ`. Each strict real inequality
admits a smaller positive rational margin. The resulting weak rational
system is feasible by the already compiled Farkas transfer.
-/

set_option autoImplicit false

namespace FairDivision.FE

open EconCSLib.LinearAlgebra

/-- The meaning of a negative, zero, or positive sign. -/
def HoldsSign (s : Ordering) (x : ℝ) : Prop :=
  match s with
  | .lt => x < 0
  | .eq => x = 0
  | .gt => 0 < x

/-- Every real number realizes its own comparison sign. -/
theorem holdsSign_compare (x : ℝ) : HoldsSign (compare x 0) x := by
  cases h : compare x 0 with
  | lt => exact (compare_lt_iff_lt).1 h
  | eq => exact (compare_eq_iff_eq).1 h
  | gt => exact (compare_gt_iff_gt).1 h

/-- The sign predicate determines the order-comparison code. -/
theorem compare_eq_of_holdsSign (s : Ordering) (x : ℝ)
    (h : HoldsSign s x) : compare x 0 = s := by
  cases s with
  | lt => exact (compare_lt_iff_lt).2 h
  | eq => exact (compare_eq_iff_eq).2 h
  | gt => exact (compare_gt_iff_gt).2 h

/-- The sign of a score difference is the comparison code of the scores. -/
theorem holdsSign_compare_sub (a b : ℝ) :
    HoldsSign (compare a b) (a - b) := by
  cases h : compare a b with
  | lt =>
      have hab : a < b := (compare_lt_iff_lt).1 h
      change a - b < 0
      linarith
  | eq =>
      have hab : a = b := (compare_eq_iff_eq).1 h
      change a - b = 0
      rw [hab]
      simp
  | gt =>
      have hab : b < a := (compare_gt_iff_gt).1 h
      change 0 < a - b
      linarith

/-- A sign code for a score difference determines the score comparison. -/
theorem compare_eq_of_holdsSign_sub (s : Ordering) (a b : ℝ)
    (h : HoldsSign s (a - b)) : compare a b = s := by
  cases s with
  | lt =>
      apply (compare_lt_iff_lt).2
      change a - b < 0 at h
      linarith
  | eq =>
      apply (compare_eq_iff_eq).2
      change a - b = 0 at h
      linarith
  | gt =>
      apply (compare_gt_iff_gt).2
      change 0 < a - b at h
      linarith

/-- A real point realizing a finite rational sign pattern has a rational
point realizing the same pattern. -/
theorem exists_rational_realizing_sign_pattern
    {I : Type*} [Fintype I] [DecidableEq I] {c : ℕ}
    (A : I → Fin c → ℚ) (s : I → Ordering)
    (x : Fin c → ℝ)
    (hx : ∀ i, HoldsSign (s i)
      (∑ j : Fin c, (A i j : ℝ) * x j)) :
    ∃ y : Fin c → ℚ,
      ∀ i, HoldsSign (s i) ((∑ j : Fin c, A i j * y j : ℚ) : ℝ) := by
  classical
  let L (i : I) : ℝ := ∑ j : Fin c, (A i j : ℝ) * x j
  have hmargin (i : I) : ∃ e : ℚ, 0 < e ∧
      match s i with
      | .lt => (e : ℝ) < -L i
      | .eq => True
      | .gt => (e : ℝ) < L i := by
    cases hs : s i with
    | lt =>
        have hneg : L i < 0 := by simpa [HoldsSign, L, hs] using hx i
        obtain ⟨e, he0, heL⟩ := exists_rat_btwn (show (0 : ℝ) < -L i by linarith)
        exact ⟨e, by exact_mod_cast he0, by simpa [hs] using heL⟩
    | eq =>
        exact ⟨1, by norm_num, by simp [hs]⟩
    | gt =>
        have hpos : 0 < L i := by simpa [HoldsSign, L, hs] using hx i
        obtain ⟨e, he0, heL⟩ := exists_rat_btwn hpos
        exact ⟨e, by exact_mod_cast he0, by simpa [hs] using heL⟩
  choose e hepos heval using hmargin
  let B : (I × Bool) → Fin c → ℚ :=
    fun row j =>
      match row.2, s row.1 with
      | false, .lt => -A row.1 j
      | false, .eq => A row.1 j
      | false, .gt => A row.1 j
      | true, .eq => -A row.1 j
      | true, _ => 0
  let b : I × Bool → ℚ :=
    fun row =>
      match row.2, s row.1 with
      | false, .lt => e row.1
      | false, .gt => e row.1
      | _, _ => 0
  have hreal : IsFeasible
      (fun row j => (B row j : ℝ)) (fun row => (b row : ℝ)) := by
    refine ⟨x, ?_⟩
    intro ⟨i, flag⟩
    cases flag <;> cases hs : s i
    · have h := heval i
      simp only [hs] at h
      simpa [B, b, rowEval, hs, L, neg_mul,
        Finset.sum_neg_distrib] using le_of_lt h
    · have h : L i = 0 := by simpa [HoldsSign, L, hs] using hx i
      have h' : (0 : ℝ) ≤ L i := le_of_eq h.symm
      simpa [B, b, rowEval, hs, L] using h'
    · have h := heval i
      simp only [hs] at h
      simpa [B, b, rowEval, hs, L] using le_of_lt h
    · simp [B, b, rowEval, hs]
    · have h : L i = 0 := by simpa [HoldsSign, L, hs] using hx i
      have h' : (0 : ℝ) ≤ -L i := by rw [h]; simp
      simpa [B, b, rowEval, hs, L, neg_mul,
        Finset.sum_neg_distrib] using h'
    · simp [B, b, rowEval, hs]
  obtain ⟨y, hy⟩ := rational_feasible_of_real_feasible B b hreal
  refine ⟨y, ?_⟩
  intro i
  cases hs : s i
  · have hi := hy (i, false)
    have he : (0 : ℚ) < e i := hepos i
    simp [B, b, rowEval, hs, Finset.sum_neg_distrib] at hi
    have hlt : (∑ j : Fin c, A i j * y j : ℚ) < 0 := by linarith
    change (((∑ j : Fin c, A i j * y j : ℚ) : ℚ) : ℝ) < 0
    exact_mod_cast hlt
  · have hlo := hy (i, false)
    have hhi := hy (i, true)
    simp [B, b, rowEval, hs, Finset.sum_neg_distrib] at hlo hhi
    have heq : (∑ j : Fin c, A i j * y j : ℚ) = 0 := by linarith
    change (((∑ j : Fin c, A i j * y j : ℚ) : ℚ) : ℝ) = 0
    exact_mod_cast heq
  · have hi := hy (i, false)
    have he : (0 : ℚ) < e i := hepos i
    simp [B, b, rowEval, hs, Finset.sum_neg_distrib] at hi
    have hgt : (0 : ℚ) < ∑ j : Fin c, A i j * y j := by linarith
    change (0 : ℝ) < (((∑ j : Fin c, A i j * y j : ℚ) : ℚ) : ℝ)
    exact_mod_cast hgt

/-- The sign-pattern transfer with an arbitrary finite coordinate index. -/
theorem exists_rational_realizing_sign_pattern_finite
    {I C : Type*} [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C]
    (A : I → C → ℚ) (s : I → Ordering)
    (x : C → ℝ)
    (hx : ∀ i, HoldsSign (s i)
      (∑ j : C, (A i j : ℝ) * x j)) :
    ∃ y : C → ℚ,
      ∀ i, HoldsSign (s i) ((∑ j : C, A i j * y j : ℚ) : ℝ) := by
  classical
  let e : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  let Af : I → Fin (Fintype.card C) → ℚ := fun i k => A i (e.symm k)
  let xf : Fin (Fintype.card C) → ℝ := fun k => x (e.symm k)
  have hxf : ∀ i, HoldsSign (s i)
      (∑ k : Fin (Fintype.card C), (Af i k : ℝ) * xf k) := by
    intro i
    change HoldsSign (s i)
      (∑ k : Fin (Fintype.card C), (A i (e.symm k) : ℝ) * x (e.symm k))
    have hsum :
        (∑ k : Fin (Fintype.card C),
          (A i (e.symm k) : ℝ) * x (e.symm k)) =
          ∑ j : C, (A i j : ℝ) * x j := by
      simpa using
        (e.symm.sum_comp (fun j : C => (A i j : ℝ) * x j))
    rw [hsum]
    exact hx i
  obtain ⟨yf, hyf⟩ :=
    exists_rational_realizing_sign_pattern Af s xf hxf
  refine ⟨fun j => yf (e j), ?_⟩
  intro i
  have hsum :
      (∑ k : Fin (Fintype.card C), A i (e.symm k) * yf k) =
        ∑ j : C, A i j * yf (e j) := by
    simpa using
      (e.symm.sum_comp (fun j : C => A i j * yf (e j)))
  have hi := hyf i
  change HoldsSign (s i)
    ((∑ k : Fin (Fintype.card C), A i (e.symm k) * yf k : ℚ) : ℝ) at hi
  rw [hsum] at hi
  exact hi

end FairDivision.FE
