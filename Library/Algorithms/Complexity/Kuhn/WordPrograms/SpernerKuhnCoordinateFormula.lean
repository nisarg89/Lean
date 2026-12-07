import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellFields
import Mathlib.Tactic

/-!
# Constant-time coordinate formula after inverting a Kuhn permutation

For a fixed coordinate, a prefix of distinct simple roots contributes at
most one positive and one negative unit. The inverse permutation therefore
replaces a sum over the whole prefix by two index comparisons. This is the
literal simple-root geometry used in the manuscript's local Kuhn graph.
Source writing only;
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerKuhnCoordinateFormula

open CRNT.Analysis.SpernerN

/-- Does the root with this natural index occur before vertex k? -/
def prefixFlag {d : ℕ} (σ : Equiv.Perm (Fin d)) (k : Fin (d + 1)) (i : ℕ) : ℕ :=
  if hi : i < d then if (σ.symm ⟨i, hi⟩).val < k.val then 1 else 0 else 0

def positiveFlag {d : ℕ} (σ : Equiv.Perm (Fin d)) (k i : Fin (d + 1)) : ℕ :=
  prefixFlag σ k i.val

def negativeFlag {d : ℕ} (σ : Equiv.Perm (Fin d)) (k i : Fin (d + 1)) : ℕ :=
  if 0 < i.val then prefixFlag σ k (i.val - 1) else 0

private theorem positive_indicator {d : ℕ} (σ : Equiv.Perm (Fin d))
    (k i : Fin (d + 1)) :
    (∑ l ∈ Finset.univ.filter (fun l : Fin d => l.val < k.val),
      if i = (σ l).castSucc then (1 : ℤ) else 0) = positiveFlag σ k i := by
  by_cases hi : i.val < d
  · let a : Fin d := ⟨i.val, hi⟩
    have heq (l : Fin d) : i = (σ l).castSucc ↔ l = σ.symm a := by
      constructor
      · intro h
        have ha : a = σ l := by
          apply Fin.ext
          exact congrArg (fun j : Fin (d + 1) => j.val) h
        exact (Equiv.eq_symm_apply σ).mpr ha.symm
      · intro h
        subst l
        apply Fin.ext
        simp [a]
    simp only [heq, positiveFlag, prefixFlag, hi, dite_true]
    simp [a]
  · have heq (l : Fin d) : i ≠ (σ l).castSucc := by
      intro h
      have hx := (σ l).isLt
      have hy := congrArg Fin.val h
      simp only [Fin.val_castSucc] at hy
      omega
    simp [positiveFlag, prefixFlag, hi, heq]

private theorem negative_indicator {d : ℕ} (σ : Equiv.Perm (Fin d))
    (k i : Fin (d + 1)) :
    (∑ l ∈ Finset.univ.filter (fun l : Fin d => l.val < k.val),
      if i = (σ l).succ then (1 : ℤ) else 0) = negativeFlag σ k i := by
  by_cases hi : 0 < i.val
  · have him : i.val - 1 < d := by have h := i.isLt; omega
    let a : Fin d := ⟨i.val - 1, him⟩
    have heq (l : Fin d) : i = (σ l).succ ↔ l = σ.symm a := by
      constructor
      · intro h
        have hv := congrArg Fin.val h
        have ha : a = σ l := by apply Fin.ext; simp only [a]; simp only [Fin.val_succ] at hv; omega
        exact (Equiv.eq_symm_apply σ).mpr ha.symm
      · intro h
        subst l
        apply Fin.ext
        simp only [Fin.val_succ, Equiv.apply_symm_apply, a]
        omega
    simp only [heq, negativeFlag, hi, ite_true, prefixFlag, him, dite_true]
    simp [a]
  · have hiz : i.val = 0 := by omega
    have heq (l : Fin d) : i ≠ (σ l).succ := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_succ] at hv
      omega
    simp [negativeFlag, hi, heq]

/-- The exact signed root-prefix sum is two inverse-permutation flags. -/
theorem voff_eq_flags {d : ℕ} (σ : Equiv.Perm (Fin d)) (k i : Fin (d + 1)) :
    voff σ k i = (positiveFlag σ k i : ℤ) - (negativeFlag σ k i : ℤ) := by
  simp only [voff, root, Finset.sum_sub_distrib]
  rw [positive_indicator, negative_indicator]

@[simp] theorem positiveFlag_le_one {d : ℕ} (σ : Equiv.Perm (Fin d)) (k i : Fin (d + 1)) :
    positiveFlag σ k i ≤ 1 := by
  unfold positiveFlag prefixFlag
  split_ifs <;> omega

@[simp] theorem negativeFlag_le_one {d : ℕ} (σ : Equiv.Perm (Fin d)) (k i : Fin (d + 1)) :
    negativeFlag σ k i ≤ 1 := by
  unfold negativeFlag prefixFlag
  split_ifs <;> omega

/-- The natural subtraction is never truncated on a valid cell. -/
theorem negativeFlag_le_base_add {d q : ℕ} (c : Cell d q) (k i : Fin (d + 1)) :
    negativeFlag c.perm k i ≤ c.base i + positiveFlag c.perm k i := by
  have h := c.valid k i
  rw [voff_eq_flags] at h
  omega

/-- Literal natural arithmetic used to emit every queried grid vertex. -/
theorem vertex_eq_natural {d q : ℕ} (c : Cell d q) (k i : Fin (d + 1)) :
    (c.vertex k).1 i = c.base i + positiveFlag c.perm k i - negativeFlag c.perm k i := by
  have h := c.vertex_val k i
  rw [voff_eq_flags] at h
  have hsafe := negativeFlag_le_base_add c k i
  omega

end FairDivision.FE.SpernerKuhnCoordinateFormula
