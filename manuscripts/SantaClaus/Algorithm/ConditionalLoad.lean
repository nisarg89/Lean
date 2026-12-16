import SantaClaus.Algorithm.ExpectedTree

/-! Conditional normalized load estimates, including zero subtrees. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable {s : ExchangeInput} {T : History s → ExchangeTree.Flow s} {A : Parts s}

theorem loadTree_bound (h : Feasible T) (a : ExchangeTree.Partition T A)
    (g : Good s) (u : History s) (k : ℕ) (hk : u.length + k = s.h) (hne : u ≠ []) :
    MomentBound (k+1) (costTree T A g u k) (loadTree T A (meanSchedule T) g u k) ∧
      (loadTree T A (meanSchedule T) g u k).fst ≤ 1 + (U T A u g : ℝ) / 8 := by
  induction k generalizing u with
  | zero =>
    have hu : u.length = s.h := by omega
    have ht (i : Agent s) : transition T u i = 0 := by
      simp [transition, (h.localFlow u hu.le).bottom hu i]
    have hU := U_rec h a u hu.le hne g
    simp only [ht, zero_mul, Finset.sum_const_zero, add_zero] at hU
    have hl : (d T A u g : ℝ) ≤ U T A u g := Rat.cast_le.mpr hU
    have hd : 0 ≤ (d T A u g : ℝ) := by exact_mod_cast (d_bounds h a u hu.le hne g).1
    have hw : 0 ≤ (charge T A u g : ℝ) := by exact_mod_cast (charge_bounds h a u hu.le hne g).1
    have hb : (U T A u g : ℝ) ≤ 3 := by exact_mod_cast (U_bounds h a u hu.le g).2
    rw [costTree, loadTree]
    refine ⟨productBound_finish (nodeMoment_bound 0 hd (by positivity)) ?_, ?_⟩
    · change 1 + (d T A u g : ℝ)/16 ≤ 2
      linarith
    · change 1 + (d T A u g : ℝ)/16 ≤ _
      linarith
  | succ k ih =>
    have hu : u.length ≤ s.h := by omega
    have hd : 0 ≤ (d T A u g : ℝ) := by exact_mod_cast (d_bounds h a u hu hne g).1
    have hw : 0 ≤ (charge T A u g : ℝ) := by exact_mod_cast (charge_bounds h a u hu hne g).1
    have hb : (U T A u g : ℝ) ≤ 3 := by exact_mod_cast (U_bounds h a u hu g).2
    have hc := (Rat.cast_le (K := ℝ)).mpr (U_rec h a u hu hne g)
    push_cast at hc
    rw [costTree, loadTree]
    exact child_moment_bound Finset.univ
      (fun i => loadTree T A (meanSchedule T) g (i :: u) k)
      (fun i => (U T A (i :: u) g : ℝ)) (fun i => (transition T u i : ℝ))
      (fun i => costTree T A g (i :: u) k) hd (by positivity) hc hb
      (fun i _ => by exact_mod_cast (h.transition_bounds u hu i).1)
      (fun i _ => ih (i :: u) (by simp only [List.length_cons]; omega) (by simp))

theorem rootLoad_bound (h : Feasible T) (a : ExchangeTree.Partition T A) (g : Good s) :
    let F := ∏ i : Agent s, keepMoment (transition T [] i : ℝ)
      (loadTree T A (meanSchedule T) g [i] (s.h-1))
    MomentBound (s.h+1)
      (∑ i, (transition T [] i : ℝ) * costTree T A g [i] (s.h-1)) F ∧ F.fst ≤ 2 := by
  have hu := (Rat.cast_le (K := ℝ)).mpr (U_root h A g)
  push_cast at hu
  have hh := s.depth.1
  exact root_moment_bound Finset.univ
    (fun i => loadTree T A (meanSchedule T) g [i] (s.h-1))
    (fun i => (U T A [i] g : ℝ)) (fun i => (transition T [] i : ℝ))
    (fun i => costTree T A g [i] (s.h-1)) hu
    (fun i _ => by exact_mod_cast (h.transition_bounds [] (Nat.zero_le _) i).1)
    (h := s.h) (fun i _ => by
      have hb := loadTree_bound h a g [i] (s.h-1) (by simp only [List.length_cons, List.length_nil]; omega)
        (by simp)
      rwa [Nat.sub_add_cancel hh] at hb)

end SantaClaus
