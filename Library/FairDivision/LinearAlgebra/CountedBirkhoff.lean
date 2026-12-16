/-
The support-decreasing induction below adapts
Mathlib.Analysis.Convex.Birkhoff.doublyStochastic_sum_perm_aux.
Copyright (c) 2024 Bhavik Mehta. Released under Apache 2.0.
The additional trace and counting conclusions record that same algorithm.
-/
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Counting the minimum-matching Birkhoff subtraction algorithm

Each recorded step chooses a perfect matching in the positive support and
subtracts its smallest entry. The residual loses a positive coordinate.
The number of steps is therefore bounded by the initial support size.
Matching existence reuses Mathlib's public Birkhoff theorem and thus its
existing Hall proof; Hall's theorem is not proved again here.
-/

set_option autoImplicit false

namespace FairDivision.LinearAlgebra.CountedBirkhoff

open Finset Function Matrix

variable {R ι : Type*} [Fintype ι] [DecidableEq ι]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

noncomputable section

def positiveEntries (M : Matrix ι ι R) : Finset (ι × ι) := by
  classical
  exact Finset.univ.filter (fun ij => M ij.1 ij.2 ≠ 0)

theorem positiveEntries_card_le (M : Matrix ι ι R) :
    (positiveEntries M).card ≤ (Fintype.card ι)^2 := by
  calc
    (positiveEntries M).card ≤ Fintype.card (ι × ι) := Finset.card_le_univ _
    _ = (Fintype.card ι)^2 := by simp [pow_two]

/-- A literal trace of minimum-entry supported-matching subtraction. -/
inductive GreedyTrace : Matrix ι ι R → List (R × Equiv.Perm ι) → Prop
  | zero : GreedyTrace 0 []
  | subtract {M : Matrix ι ι R} {σ : Equiv.Perm ι} (i : ι)
      (supported : ∀ j, 0 < M j (σ j))
      (minimum : ∀ j, M i (σ i) ≤ M j (σ j))
      {rest : List (R × Equiv.Perm ι)}
      (tail : GreedyTrace (M - M i (σ i) • σ.permMatrix R) rest) :
      GreedyTrace M ((M i (σ i), σ) :: rest)

def mixture (terms : List (R × Equiv.Perm ι)) : Matrix ι ι R :=
  (terms.map (fun t => t.1 • t.2.permMatrix R)).sum

theorem GreedyTrace.mixture_eq {M : Matrix ι ι R} {terms : List (R × Equiv.Perm ι)}
    (h : GreedyTrace M terms) : mixture terms = M := by
  induction h with
  | zero => simp [mixture]
  | @subtract M σ i hSupported hMinimum rest hTail ih =>
      change M i (σ i) • σ.permMatrix R + mixture rest = M
      rw [ih]
      abel

theorem GreedyTrace.coefficients_pos {M : Matrix ι ι R}
    {terms : List (R × Equiv.Perm ι)} (h : GreedyTrace M terms) :
    ∀ t ∈ terms, 0 < t.1 := by
  induction h with
  | zero => simp
  | @subtract M σ i hSupported hMinimum rest hTail ih =>
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hSupported i
      · exact ih t ht

set_option backward.isDefEq.respectTransparency false in
/-- Mathlib's public convex decomposition already supplies a supported
matching: any positive coefficient has only positive matrix coordinates. -/
theorem exists_supported_perm {M : Matrix ι ι R} {s : R} (hs : 0 < s)
    (hM : ∃ M' ∈ doublyStochastic R ι, M = s • M') :
    ∃ σ : Equiv.Perm ι, ∀ i, 0 < M i (σ i) := by
  classical
  obtain ⟨M', hM', rfl⟩ := hM
  obtain ⟨w, hw, hsum, hdecomp⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM'
  obtain ⟨σ, _, hσ⟩ :=
    (Finset.sum_pos_iff_of_nonneg (fun τ _ => hw τ)).mp
      (show 0 < ∑ τ, w τ by rw [hsum]; exact zero_lt_one)
  refine ⟨σ, fun i => ?_⟩
  have hcoord := congrFun (congrFun hdecomp i) (σ i)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hcoord
  have hterm := Finset.single_le_sum
    (f := fun τ : Equiv.Perm ι => w τ * τ.permMatrix R i (σ i))
    (fun τ _ => mul_nonneg (hw τ)
      (by
        simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
          Option.mem_def, Option.some.injEq]
        split_ifs <;> positivity)) (Finset.mem_univ σ)
  rw [hcoord] at hterm
  have hpositive : 0 < M' i (σ i) := by
    apply hσ.trans_le
    simpa [Equiv.toPEquiv_apply] using hterm
  exact mul_pos hs hpositive

/-- The exact support-decreasing induction in Mathlib, retaining its steps. -/
theorem exists_greedy_scaled [Nonempty ι] (M : Matrix ι ι R)
    (s : R) (hs : 0 ≤ s)
    (hM : ∃ M' ∈ doublyStochastic R ι, M = s • M') :
    ∃ terms : List (R × Equiv.Perm ι),
      GreedyTrace M terms ∧ terms.length ≤ (positiveEntries M).card := by
  classical
  set d : ℕ := (positiveEntries M).card with ← hd
  clear_value d
  induction d using Nat.strongRecOn generalizing M s
  case ind d ih =>
    rcases eq_or_lt_of_le hs with rfl | hsPos
    · obtain ⟨M', hM', hzero⟩ := hM
      have hzero' : M = 0 := by simpa using hzero
      refine ⟨[], ?_, by simp⟩
      rw [hzero']
      exact .zero
    obtain ⟨σ, hSupported⟩ := exists_supported_perm hsPos hM
    obtain ⟨i, _, hMinimum⟩ :=
      exists_min_image Finset.univ (fun j => M j (σ j)) Finset.univ_nonempty
    have hσ (j k : ι) (hzero : M j k = 0) : σ.permMatrix R j k = 0 := by
      have hne : σ j ≠ k := by
        intro heq
        exact (ne_of_gt (hSupported j)) (by simpa only [heq] using hzero)
      simp [Equiv.toPEquiv_apply, hne]
    rw [exists_mem_doublyStochastic_eq_smul_iff hs] at hM
    let N : Matrix ι ι R := M - M i (σ i) • σ.permMatrix R
    let s' : R := s - M i (σ i)
    have hs' : 0 ≤ s' := by
      simp only [s', sub_nonneg, ← hM.2.1 i]
      exact single_le_sum (fun j _ => hM.1 i j) (by simp)
    have hN : ∃ M' ∈ doublyStochastic R ι, N = s' • M' := by
      rw [exists_mem_doublyStochastic_eq_smul_iff hs']
      simp only [Matrix.sub_apply, Matrix.smul_apply, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, smul_eq_mul,
        mul_ite, mul_one, mul_zero, sub_nonneg, sum_sub_distrib,
        sum_ite_eq, mem_univ, ↓reduceIte, N]
      refine ⟨fun j k => ?_, by simp [s', hM.2.1],
        by simp [s', ← σ.eq_symm_apply, hM]⟩
      split
      · next heq => exact (hMinimum j (by simp)).trans_eq (by rw [heq])
      · exact hM.1 _ _
    have hd' : (positiveEntries N).card < d := by
      rw [← hd]
      unfold positiveEntries
      gcongr
      rw [ssubset_iff_of_subset (monotone_filter_right _ _)]
      · simp_rw [mem_filter_univ, not_not, Prod.exists]
        exact ⟨i, σ i, (hSupported i).ne', by simp [N, Equiv.toPEquiv_apply]⟩
      · rintro ⟨j, k⟩ _ hNonzero hzero
        have hne : σ j ≠ k := by
          simpa [Equiv.toPEquiv_apply] using hσ j k hzero
        exact hNonzero (by simp [N, hzero, hne, Equiv.toPEquiv_apply])
    obtain ⟨rest, hRest, hLength⟩ := ih _ hd' _ s' hs' hN rfl
    refine ⟨(M i (σ i), σ) :: rest,
      .subtract i hSupported (fun j => hMinimum j (by simp)) hRest, ?_⟩
    simp only [List.length_cons]
    omega

/-- Combine repeated permutation terms; merging never creates new support. -/
def weights (terms : List (R × Equiv.Perm ι)) (σ : Equiv.Perm ι) : R := by
  classical
  exact (terms.map (fun t => if t.2 = σ then t.1 else 0)).sum

@[simp] theorem weights_nil (σ : Equiv.Perm ι) : weights ([] : List (R × Equiv.Perm ι)) σ = 0 := rfl

@[simp] theorem weights_cons (t : R × Equiv.Perm ι)
    (terms : List (R × Equiv.Perm ι)) (σ : Equiv.Perm ι) :
    weights (t :: terms) σ = (if t.2 = σ then t.1 else 0) + weights terms σ := rfl

theorem weights_nonneg (terms : List (R × Equiv.Perm ι))
    (h : ∀ t ∈ terms, 0 ≤ t.1) (σ : Equiv.Perm ι) : 0 ≤ weights terms σ := by
  classical
  apply List.sum_nonneg
  intro q hq
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
  split
  · exact h t ht
  · exact le_rfl

theorem weights_mixture (terms : List (R × Equiv.Perm ι)) :
    (∑ σ, weights terms σ • σ.permMatrix R) = mixture terms := by
  classical
  induction terms with
  | nil => simp [mixture]
  | cons t terms ih =>
      simp [weights_cons, add_smul, Finset.sum_add_distrib, ih, mixture, ite_smul]

theorem weights_positive_mem (terms : List (R × Equiv.Perm ι)) (σ : Equiv.Perm ι)
    (h : 0 < weights terms σ) : σ ∈ terms.map Prod.snd := by
  classical
  by_contra hmem
  have hzero : weights terms σ = 0 := by
    unfold weights
    apply List.sum_eq_zero
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    have hne : t.2 ≠ σ := by
      intro heq
      exact hmem (List.mem_map.mpr ⟨t, ht, heq⟩)
    simp [hne]
  exact (ne_of_gt h) hzero

set_option backward.isDefEq.respectTransparency false in
theorem exists_greedy_decomposition [Nonempty ι] {M : Matrix ι ι R}
    (hM : M ∈ doublyStochastic R ι) :
    ∃ terms : List (R × Equiv.Perm ι),
      GreedyTrace M terms ∧ terms.length ≤ (Fintype.card ι)^2 ∧
      (∀ σ, 0 ≤ weights terms σ) ∧
      (∑ σ, weights terms σ) = 1 ∧
      (∑ σ, weights terms σ • σ.permMatrix R) = M := by
  classical
  obtain ⟨terms, hTrace, hLength⟩ :=
    exists_greedy_scaled M 1 (by simp) ⟨M, hM, by simp⟩
  have hdecomp := (weights_mixture terms).trans hTrace.mixture_eq
  refine ⟨terms, hTrace, hLength.trans (positiveEntries_card_le M),
    weights_nonneg terms (fun t ht => (hTrace.coefficients_pos t ht).le), ?_, hdecomp⟩
  inhabit ι
  have hrow : ∑ j, ∑ σ : Equiv.Perm ι,
      weights terms σ • σ.permMatrix R default j = 1 := by
    simp only [← smul_apply (m := ι), ← Finset.sum_apply, hdecomp]
    rw [sum_row_of_mem_doublyStochastic hM]
  simpa [sum_comm (γ := ι), Equiv.toPEquiv_apply] using hrow

end

end FairDivision.LinearAlgebra.CountedBirkhoff
