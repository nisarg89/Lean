import Lean4CStheory.Algorithms.DynamicProgramming.SubsetSum

/-! An executable adapter from the subset-sum table to the cheapest subset
cost strictly exceeding a given budget. Costs exceeding the budget are
checked individually. -/

namespace BudgetThreshold

open Lean4CStheory.Algorithms.DynamicProgramming
open Lean4CStheory.Time

private def minPresent : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some x, some y => some (min x y)

private def minExpensive (b : Nat) (costs : List Nat) : TimeM (Option Nat) :=
  match costs with
  | [] => pure none
  | c :: cs => do
    let best ← minExpensive b cs
    tick (if b < c then minPresent (some c) best else best)

private def firstReachable (table : Array Bool) (start : Nat) : Nat → TimeM (Option Nat)
  | 0 => pure none
  | fuel + 1 => do
    let _ ← tick ()
    if table[start]! then
      pure (some start)
    else
      firstReachable table (start + 1) fuel

/-- The least total cost strictly exceeding the budget, or none if all candidates fit. -/
def compute (b : Nat) (costs : List Nat) : TimeM (Option Nat) := do
  let table ← SubsetSum.buildTable (2 * b) costs
  let small ← firstReachable table (b + 1) b
  let large ← minExpensive b costs
  pure (minPresent small large)


private def IsLeast (P : Nat → Prop) : Option Nat → Prop
  | none => ∀ t, ¬ P t
  | some t => P t ∧ ∀ s, P s → t ≤ s

private theorem least_minPresent {P Q : Nat → Prop} {x y : Option Nat}
    (hx : IsLeast P x) (hy : IsLeast Q y) :
    IsLeast (fun t => P t ∨ Q t) (minPresent x y) := by
  cases x with
  | none =>
    cases y with
    | none => exact fun t h => h.elim (hx t) (hy t)
    | some b =>
      exact ⟨Or.inr hy.1, fun t h => h.elim (fun hp => (hx t hp).elim) (hy.2 t)⟩
  | some a =>
    cases y with
    | none =>
      exact ⟨Or.inl hx.1, fun t h => h.elim (hx.2 t) (fun hq => (hy t hq).elim)⟩
    | some b =>
      change IsLeast (fun t => P t ∨ Q t) (some (min a b))
      constructor
      · rcases le_total a b with hab | hba
        · exact Or.inl (by simpa only [min_eq_left hab] using hx.1)
        · exact Or.inr (by simpa only [min_eq_right hba] using hy.1)
      · intro t h
        exact h.elim (fun ht => (min_le_left a b).trans (hx.2 _ ht))
          (fun ht => (min_le_right a b).trans (hy.2 _ ht))

private theorem least_of_dominates {P Q : Nat → Prop} {result : Option Nat}
    (hsub : ∀ t, P t → Q t) (hdom : ∀ t, Q t → ∃ s, P s ∧ s ≤ t)
    (hr : IsLeast P result) : IsLeast Q result := by
  cases result with
  | none =>
    intro t ht
    obtain ⟨s, hs, _⟩ := hdom t ht
    exact hr s hs
  | some x =>
    refine ⟨hsub _ hr.1, fun t ht => ?_⟩
    obtain ⟨s, hs, hst⟩ := hdom t ht
    exact (hr.2 s hs).trans hst

private theorem minExpensive_spec (b : Nat) (costs : List Nat) :
    IsLeast (fun t => t ∈ costs ∧ b < t) (minExpensive b costs).ret := by
  induction costs with
  | nil => exact fun _ h => List.not_mem_nil h.1
  | cons c cs ih =>
    by_cases hc : b < c
    · have hcur : IsLeast (fun t => t = c ∧ b < t) (some c) :=
        ⟨⟨rfl, hc⟩, fun t h => h.1.symm.le⟩
      have h := least_minPresent hcur ih
      simp [minExpensive, hc]
      refine least_of_dominates (fun t h => ?_) (fun t h => ⟨t, ?_, le_rfl⟩) h
      · rcases h with ⟨rfl, ht⟩ | ⟨ht, hbt⟩
        · exact ⟨Or.inl rfl, ht⟩
        · exact ⟨Or.inr ht, hbt⟩
      · rcases h.1 with ht | ht
        · exact Or.inl ⟨ht, h.2⟩
        · exact Or.inr ⟨ht, h.2⟩
    · simp [minExpensive, hc]
      refine least_of_dominates (fun t h => ⟨Or.inr h.1, h.2⟩)
        (fun t h => ⟨t, ⟨?_, h.2⟩, le_rfl⟩) ih
      exact h.1.resolve_left (fun e => hc (e ▸ h.2))

private theorem firstReachable_spec (table : Array Bool) (start fuel : Nat) :
    IsLeast (fun t => start ≤ t ∧ t < start + fuel ∧ table[t]! = true)
      (firstReachable table start fuel).ret := by
  induction fuel generalizing start with
  | zero =>
    exact fun _ h => (Nat.not_lt_of_ge h.1) (by simpa using h.2.1)
  | succ fuel ih =>
    by_cases ht : table[start]! = true
    · have he : (firstReachable table start (fuel + 1)).ret = some start := by
        simp [firstReachable, ht]
      rw [he]
      exact ⟨⟨le_rfl, by omega, ht⟩, fun _ h => h.1⟩
    · have he : (firstReachable table start (fuel + 1)).ret =
          (firstReachable table (start + 1) fuel).ret := by
        simp [firstReachable, ht]
      rw [he]
      refine least_of_dominates (fun t h => ⟨by omega, by omega, h.2.2⟩)
        (fun t h => ⟨t, ⟨?_, by omega, h.2.2⟩, le_rfl⟩) (ih _)
      have hne : t ≠ start := fun e => ht (e ▸ h.2.2)
      omega

private theorem sum_le_of_sublist {xs ys : List Nat} (h : xs.Sublist ys) :
    xs.sum ≤ ys.sum := by
  induction h with
  | slnil => rfl
  | cons a _ ih => simp only [List.sum_cons]; omega
  | cons_cons a _ ih => simpa only [List.sum_cons] using Nat.add_le_add_left ih a

private theorem small_sublist (b : Nat) (xs : List Nat)
    (h : b < xs.sum) (hb : ∀ c ∈ xs, c ≤ b) :
    ∃ ys : List Nat, ys.Sublist xs ∧ b < ys.sum ∧ ys.sum ≤ 2 * b := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases ht : b < xs.sum
    · obtain ⟨ys, hs, hl, hu⟩ := ih ht (fun c hc => hb c (List.mem_cons_of_mem x hc))
      exact ⟨ys, hs.cons x, hl, hu⟩
    · refine ⟨x :: xs, List.Sublist.refl _, h, ?_⟩
      have hx := hb x (List.mem_cons_self : x ∈ x :: xs)
      simp only [List.sum_cons]
      omega

private theorem compute_isLeast (b : Nat) (costs : List Nat) :
    IsLeast (fun t => b < t ∧ SubsetSum.Reachable costs t) (compute b costs).ret := by
  let table := (SubsetSum.buildTable (2 * b) costs).ret
  have htable := (SubsetSum.buildTable_correct (2 * b) costs).2
  have small := firstReachable_spec table (b + 1) b
  have large := minExpensive_spec b costs
  have h := least_minPresent small large
  simp only [compute, TimeM.ret_bind]
  change IsLeast (fun t => b < t ∧ SubsetSum.Reachable costs t)
    (minPresent (firstReachable table (b + 1) b).ret (minExpensive b costs).ret)
  refine least_of_dominates (fun t h => ?_) (fun t h => ?_) h
  · rcases h with ⟨hl, hu, ht⟩ | ⟨ht, hb⟩
    · exact ⟨by omega, (htable t (by omega)).mp ht⟩
    · exact ⟨hb, ⟨[t], List.singleton_sublist.mpr ht, by simp⟩⟩
  · rcases h with ⟨hb, ys, hsub, hsum⟩
    by_cases hbig : ∃ a ∈ ys, b < a
    · obtain ⟨a, ha, hba⟩ := hbig
      refine ⟨a, Or.inr ⟨hsub.subset ha, hba⟩, ?_⟩
      have hle := sum_le_of_sublist (List.singleton_sublist.mpr ha)
      simpa [hsum] using hle
    · have hy : b < ys.sum := hsum ▸ hb
      obtain ⟨zs, hzs, hz, hz₂⟩ := small_sublist b ys hy
        (fun c hc => le_of_not_gt (fun h => hbig ⟨c, hc, h⟩))
      refine ⟨zs.sum, Or.inl ⟨by omega, by omega, ?_⟩, ?_⟩
      · exact (htable zs.sum hz₂).mpr ⟨zs, hzs.trans hsub, rfl⟩
      · exact hsum ▸ sum_le_of_sublist hzs

theorem compute_eq_none_iff (b : Nat) (costs : List Nat) :
    (compute b costs).ret = none ↔ costs.sum ≤ b := by
  have hmin := compute_isLeast b costs
  constructor
  · intro e
    rw [e] at hmin
    by_contra! h
    exact hmin costs.sum ⟨h, ⟨costs, List.Sublist.refl _, rfl⟩⟩
  · intro h
    cases e : (compute b costs).ret with
    | none => rfl
    | some t =>
      rw [e] at hmin
      obtain ⟨ht, ys, hys, hs⟩ := hmin.1
      exact (Nat.not_lt_of_ge ((hs ▸ sum_le_of_sublist hys).trans h)) ht |>.elim

theorem compute_eq_some_iff (b t : Nat) (costs : List Nat) :
    (compute b costs).ret = some t ↔
      b < t ∧ SubsetSum.Reachable costs t ∧
        ∀ s, b < s → SubsetSum.Reachable costs s → t ≤ s := by
  have hmin := compute_isLeast b costs
  constructor
  · intro e
    rw [e] at hmin
    exact ⟨hmin.1.1, hmin.1.2, fun s hb hs => hmin.2 s ⟨hb, hs⟩⟩
  · rintro ⟨ht, hrt, hle⟩
    cases e : (compute b costs).ret with
    | none =>
      rw [e] at hmin
      exact (hmin t ⟨ht, hrt⟩).elim
    | some s =>
      rw [e] at hmin
      exact congrArg some ((hmin.2 t ⟨ht, hrt⟩).antisymm (hle s hmin.1.1 hmin.1.2))

private theorem firstReachable_time (table : Array Bool) (start fuel : Nat) :
    (firstReachable table start fuel).time ≤ fuel := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    by_cases ht : table[start]! = true
    · simp [firstReachable, ht]
    · have h := ih (start + 1)
      simp [firstReachable, ht]
      omega

private theorem minExpensive_time (b : Nat) (costs : List Nat) :
    (minExpensive b costs).time = costs.length := by
  induction costs with
  | nil => rfl
  | cons c cs ih =>
    simp [minExpensive, ih]

theorem compute_time (b : Nat) (costs : List Nat) :
    (compute b costs).time ≤ (costs.length + 1) * (2 * b + 2) := by
  let table := (SubsetSum.buildTable (2 * b) costs).ret
  have h := firstReachable_time table (b + 1) b
  simp only [compute, TimeM.time_of_bind, SubsetSum.buildTable_time, minExpensive_time]
  change costs.length * (2 * b + 1) + ((firstReachable table (b + 1) b).time +
    (costs.length + 0)) ≤ (costs.length + 1) * (2 * b + 2)
  rw [show 2 * b + 2 = (2 * b + 1) + 1 by omega]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

end BudgetThreshold
