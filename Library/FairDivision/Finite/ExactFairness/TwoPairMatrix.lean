import Mathlib.Analysis.Convex.Birkhoff

/-!
# A doubly stochastic incidence matrix for two pair partitions

Each element belongs to one two-element fiber of each of two maps.
Halving the common-fiber counts gives a doubly stochastic matrix.
This is the linear-algebra core of splitting two pair partitions
simultaneously, which will replace alternating-path bookkeeping in
the price-recoloring proof.
-/

set_option autoImplicit false

namespace FairDivision

open Matrix

/-- Halved overlap counts between two partitions into pairs. -/
noncomputable def twoPairIncidence {V : Type*} [Fintype V] {m : ℕ}
    (a b : V → Fin m) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => ∑ x : V,
    if a x = i ∧ b x = j then (1 / 2 : ℝ) else 0

/-- The two-pair incidence matrix is doubly stochastic. -/
theorem twoPairIncidence_mem_doublyStochastic
    {V : Type*} [Fintype V] {m : ℕ}
    (a b : V → Fin m)
    (ha : ∀ i : Fin m,
      ((Finset.univ : Finset V).filter (fun x => a x = i)).card = 2)
    (hb : ∀ j : Fin m,
      ((Finset.univ : Finset V).filter (fun x => b x = j)).card = 2) :
    twoPairIncidence a b ∈ doublyStochastic ℝ (Fin m) := by
  classical
  apply mem_doublyStochastic_iff_sum.mpr
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold twoPairIncidence
    exact Finset.sum_nonneg (fun x _ => by split_ifs <;> norm_num)
  · intro i
    unfold twoPairIncidence
    rw [Finset.sum_comm]
    have hinner (x : V) :
        (∑ j : Fin m, if a x = i ∧ b x = j then (1 / 2 : ℝ) else 0) =
          if a x = i then (1 / 2 : ℝ) else 0 := by
      by_cases hax : a x = i <;> simp [hax]
    simp_rw [hinner]
    calc
      (∑ x : V, if a x = i then (1 / 2 : ℝ) else 0) =
          ∑ x ∈ (Finset.univ : Finset V).filter (fun x => a x = i),
            (1 / 2 : ℝ) := by simp [Finset.sum_ite]
      _ = 1 := by simp [ha i]
  · intro j
    unfold twoPairIncidence
    rw [Finset.sum_comm]
    have hinner (x : V) :
        (∑ i : Fin m, if a x = i ∧ b x = j then (1 / 2 : ℝ) else 0) =
          if b x = j then (1 / 2 : ℝ) else 0 := by
      by_cases hbx : b x = j <;> simp [hbx, and_comm]
    simp_rw [hinner]
    calc
      (∑ x : V, if b x = j then (1 / 2 : ℝ) else 0) =
          ∑ x ∈ (Finset.univ : Finset V).filter (fun x => b x = j),
            (1 / 2 : ℝ) := by simp [Finset.sum_ite]
      _ = 1 := by simp [hb j]

end FairDivision
