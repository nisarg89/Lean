import FairDivision.Finite.ExactFairness.TwoPairMatrix

/-!
# Simultaneous transversal of two pair partitions

Birkhoff's theorem turns the doubly stochastic overlap matrix into a
permutation of pair classes. A supported permutation gives one member
of every pair in each partition. This is the abstract coloring step for
the price-interlacing recoloring.
-/

set_option autoImplicit false

namespace FairDivision

open Matrix

/-- Two partitions of a finite type into pairs have a simultaneous
transversal: choose one element from each `a`-fiber so that the chosen
elements also meet each `b`-fiber exactly once. -/
theorem exists_twoPair_transversal
    {V : Type*} [Fintype V] {m : ℕ}
    (a b : V → Fin m)
    (ha : ∀ i : Fin m,
      ((Finset.univ : Finset V).filter (fun x => a x = i)).card = 2)
    (hb : ∀ j : Fin m,
      ((Finset.univ : Finset V).filter (fun x => b x = j)).card = 2) :
    ∃ σ : Equiv.Perm (Fin m), ∃ x : Fin m → V,
      ∀ i : Fin m, a (x i) = i ∧ b (x i) = σ i := by
  classical
  let M := twoPairIncidence a b
  obtain ⟨w, hw, hwsum, hdecomp⟩ :=
    exists_eq_sum_perm_of_mem_doublyStochastic
      (twoPairIncidence_mem_doublyStochastic a b ha hb)
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin m), 0 < w σ := by
    by_contra h
    push_neg at h
    have hzero (τ : Equiv.Perm (Fin m)) : w τ = 0 :=
      le_antisymm (h τ) (hw τ)
    simp [hzero] at hwsum
  have hMpos (i : Fin m) : 0 < M i (σ i) := by
    have hsum := congrArg
      (fun N : Matrix (Fin m) (Fin m) ℝ => N i (σ i)) hdecomp
    have hterm_nonneg (τ : Equiv.Perm (Fin m)) :
        0 ≤ w τ * τ.permMatrix ℝ i (σ i) := by
      apply mul_nonneg (hw τ)
      exact (mem_doublyStochastic_iff_sum.mp
        (permMatrix_mem_doublyStochastic (R := ℝ) (σ := τ))).1 _ _
    have hsum' :
        (∑ τ : Equiv.Perm (Fin m),
          w τ * τ.permMatrix ℝ i (σ i)) = M i (σ i) := by
      simpa [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hsum
    have hle : w σ * σ.permMatrix ℝ i (σ i) ≤ M i (σ i) := by
      rw [← hsum']
      exact Finset.single_le_sum (fun τ _ => hterm_nonneg τ)
        (Finset.mem_univ σ)
    have hone : σ.permMatrix ℝ i (σ i) = 1 := by
      simp [Equiv.Perm.permMatrix]
    rw [hone, mul_one] at hle
    exact lt_of_lt_of_le hσ hle
  have hchoice (i : Fin m) :
      ∃ x : V, a x = i ∧ b x = σ i := by
    have hsum : 0 < ∑ x : V,
        if a x = i ∧ b x = σ i then (1 / 2 : ℝ) else 0 := hMpos i
    have hnonneg (x : V) :
        0 ≤ if a x = i ∧ b x = σ i then (1 / 2 : ℝ) else 0 := by
      split_ifs <;> norm_num
    obtain ⟨x, _, hx⟩ :=
      (Finset.sum_pos_iff_of_nonneg (fun x _ => hnonneg x)).mp hsum
    by_cases h : a x = i ∧ b x = σ i
    · exact ⟨x, h⟩
    · simp [h] at hx
  choose x hx using hchoice
  exact ⟨σ, x, hx⟩

end FairDivision
