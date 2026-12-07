import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalSignFeasibility

/-!
# Rational points in bounded sign regions

A real point satisfying prescribed rational linear signs and rational weak
inequalities has a rational point satisfying both. The weak rows include
normalization equalities and the fixed-agent box bounds in FE Section 5.
Strict signs are converted to weak rational inequalities with positive
rational margins before applying the compiled Farkas transfer.
-/

set_option autoImplicit false

namespace FairDivision.FE

open EconCSLib.LinearAlgebra

/-- Simultaneously rationalize a finite homogeneous sign pattern and a
finite rational weak-inequality system. -/
theorem exists_rational_sign_pattern_with_weak_bounds
    {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {c : ℕ}
    (A : I → Fin c → ℚ) (s : I → Ordering)
    (C : J → Fin c → ℚ) (d : J → ℚ)
    (x : Fin c → ℝ)
    (hsign : ∀ i, HoldsSign (s i)
      (∑ k : Fin c, (A i k : ℝ) * x k))
    (hweak : ∀ j, (d j : ℝ) ≤
      ∑ k : Fin c, (C j k : ℝ) * x k) :
    ∃ y : Fin c → ℚ,
      (∀ i, HoldsSign (s i)
        ((∑ k : Fin c, A i k * y k : ℚ) : ℝ)) ∧
      (∀ j, d j ≤ ∑ k : Fin c, C j k * y k) := by
  classical
  let L (i : I) : ℝ := ∑ k : Fin c, (A i k : ℝ) * x k
  have hmargin (i : I) : ∃ e : ℚ, 0 < e ∧
      match s i with
      | .lt => (e : ℝ) < -L i
      | .eq => True
      | .gt => (e : ℝ) < L i := by
    cases hs : s i with
    | lt =>
        have hneg : L i < 0 := by
          simpa [HoldsSign, L, hs] using hsign i
        obtain ⟨e, he0, heL⟩ :=
          exists_rat_btwn (show (0 : ℝ) < -L i by linarith)
        exact ⟨e, by exact_mod_cast he0, by simpa [hs] using heL⟩
    | eq => exact ⟨1, by norm_num, by simp [hs]⟩
    | gt =>
        have hpos : 0 < L i := by
          simpa [HoldsSign, L, hs] using hsign i
        obtain ⟨e, he0, heL⟩ := exists_rat_btwn hpos
        exact ⟨e, by exact_mod_cast he0, by simpa [hs] using heL⟩
  choose e hepos heval using hmargin
  let B : ((I × Bool) ⊕ J) → Fin c → ℚ :=
    fun row k =>
      match row with
      | .inl (i, false) =>
          match s i with
          | .lt => -A i k
          | .eq => A i k
          | .gt => A i k
      | .inl (i, true) =>
          match s i with
          | .eq => -A i k
          | _ => 0
      | .inr j => C j k
  let b : ((I × Bool) ⊕ J) → ℚ :=
    fun row =>
      match row with
      | .inl (i, false) =>
          match s i with
          | .lt => e i
          | .gt => e i
          | .eq => 0
      | .inl (_, true) => 0
      | .inr j => d j
  have hreal : IsFeasible
      (fun row k => (B row k : ℝ)) (fun row => (b row : ℝ)) := by
    refine ⟨x, ?_⟩
    intro row
    cases row with
    | inl pair =>
        rcases pair with ⟨i, flag⟩
        cases flag <;> cases hs : s i
        · have h := heval i
          simp only [hs] at h
          simpa [B, b, rowEval, hs, L, neg_mul,
            Finset.sum_neg_distrib] using le_of_lt h
        · have h : L i = 0 := by
            simpa [HoldsSign, L, hs] using hsign i
          have h' : (0 : ℝ) ≤ L i := le_of_eq h.symm
          simpa [B, b, rowEval, hs, L] using h'
        · have h := heval i
          simp only [hs] at h
          simpa [B, b, rowEval, hs, L] using le_of_lt h
        · simp [B, b, rowEval, hs]
        · have h : L i = 0 := by
            simpa [HoldsSign, L, hs] using hsign i
          have h' : (0 : ℝ) ≤ -L i := by rw [h]; simp
          simpa [B, b, rowEval, hs, L, neg_mul,
            Finset.sum_neg_distrib] using h'
        · simp [B, b, rowEval, hs]
    | inr j => simpa [B, b, rowEval] using hweak j
  obtain ⟨y, hy⟩ := rational_feasible_of_real_feasible B b hreal
  refine ⟨y, ?_, ?_⟩
  · intro i
    cases hs : s i
    · have hi := hy (Sum.inl (i, false))
      have he : (0 : ℚ) < e i := hepos i
      simp [B, b, rowEval, hs, Finset.sum_neg_distrib] at hi
      have hlt : (∑ k : Fin c, A i k * y k : ℚ) < 0 := by
        linarith
      change (((∑ k : Fin c, A i k * y k : ℚ) : ℚ) : ℝ) < 0
      exact_mod_cast hlt
    · have hlo := hy (Sum.inl (i, false))
      have hhi := hy (Sum.inl (i, true))
      simp [B, b, rowEval, hs, Finset.sum_neg_distrib] at hlo hhi
      have heq : (∑ k : Fin c, A i k * y k : ℚ) = 0 := by
        linarith
      change (((∑ k : Fin c, A i k * y k : ℚ) : ℚ) : ℝ) = 0
      exact_mod_cast heq
    · have hi := hy (Sum.inl (i, false))
      have he : (0 : ℚ) < e i := hepos i
      simp [B, b, rowEval, hs, Finset.sum_neg_distrib] at hi
      have hgt : (0 : ℚ) < ∑ k : Fin c, A i k * y k := by
        linarith
      change (0 : ℝ) < (((∑ k : Fin c, A i k * y k : ℚ) : ℚ) : ℝ)
      exact_mod_cast hgt
  · intro j
    simpa [B, b, rowEval] using hy (Sum.inr j)

/-- The bounded sign-region transfer with an arbitrary finite coordinate
index, for direct use with the FE comparison-matrix columns. -/
theorem exists_rational_sign_pattern_with_weak_bounds_finite
    {I J C : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
    (A : I → C → ℚ) (s : I → Ordering)
    (B : J → C → ℚ) (d : J → ℚ)
    (x : C → ℝ)
    (hsign : ∀ i, HoldsSign (s i)
      (∑ k : C, (A i k : ℝ) * x k))
    (hweak : ∀ j, (d j : ℝ) ≤
      ∑ k : C, (B j k : ℝ) * x k) :
    ∃ y : C → ℚ,
      (∀ i, HoldsSign (s i)
        ((∑ k : C, A i k * y k : ℚ) : ℝ)) ∧
      (∀ j, d j ≤ ∑ k : C, B j k * y k) := by
  classical
  let e : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  let Af : I → Fin (Fintype.card C) → ℚ :=
    fun i k => A i (e.symm k)
  let Bf : J → Fin (Fintype.card C) → ℚ :=
    fun j k => B j (e.symm k)
  let xf : Fin (Fintype.card C) → ℝ := fun k => x (e.symm k)
  have hsignf : ∀ i, HoldsSign (s i)
      (∑ k : Fin (Fintype.card C), (Af i k : ℝ) * xf k) := by
    intro i
    change HoldsSign (s i)
      (∑ k : Fin (Fintype.card C),
        (A i (e.symm k) : ℝ) * x (e.symm k))
    have hsum :
        (∑ k : Fin (Fintype.card C),
          (A i (e.symm k) : ℝ) * x (e.symm k)) =
          ∑ k : C, (A i k : ℝ) * x k := by
      simpa using
        (e.symm.sum_comp (fun k : C => (A i k : ℝ) * x k))
    rw [hsum]
    exact hsign i
  have hweakf : ∀ j, (d j : ℝ) ≤
      ∑ k : Fin (Fintype.card C), (Bf j k : ℝ) * xf k := by
    intro j
    change (d j : ℝ) ≤
      ∑ k : Fin (Fintype.card C),
        (B j (e.symm k) : ℝ) * x (e.symm k)
    have hsum :
        (∑ k : Fin (Fintype.card C),
          (B j (e.symm k) : ℝ) * x (e.symm k)) =
          ∑ k : C, (B j k : ℝ) * x k := by
      simpa using
        (e.symm.sum_comp (fun k : C => (B j k : ℝ) * x k))
    rw [hsum]
    exact hweak j
  obtain ⟨yf, hsigny, hweaky⟩ :=
    exists_rational_sign_pattern_with_weak_bounds
      Af s Bf d xf hsignf hweakf
  refine ⟨fun k => yf (e k), ?_, ?_⟩
  · intro i
    have hsum :
        (∑ k : Fin (Fintype.card C), A i (e.symm k) * yf k) =
          ∑ k : C, A i k * yf (e k) := by
      simpa using
        (e.symm.sum_comp (fun k : C => A i k * yf (e k)))
    have hi := hsigny i
    change HoldsSign (s i)
      ((∑ k : Fin (Fintype.card C),
        A i (e.symm k) * yf k : ℚ) : ℝ) at hi
    rw [hsum] at hi
    exact hi
  · intro j
    have hsum :
        (∑ k : Fin (Fintype.card C), B j (e.symm k) * yf k) =
          ∑ k : C, B j k * yf (e k) := by
      simpa using
        (e.symm.sum_comp (fun k : C => B j k * yf (e k)))
    have hj := hweaky j
    change d j ≤
      ∑ k : Fin (Fintype.card C), B j (e.symm k) * yf k at hj
    rw [hsum] at hj
    exact hj

end FairDivision.FE
