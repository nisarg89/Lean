import SantaClaus.Algorithm.ExchangeLP

/-! The preceding agent takes each visited good. -/
noncomputable section
namespace SantaClaus
open ExchangeTree

variable {s : ExchangeInput} {i : Agent s} {xs : List (Good s)} {e : Option (Agent s)}

def routed (s : ExchangeInput) (i : Agent s) : List (Good s) → Option (Agent s) → Prop
  | [], e => e = some i
  | g :: gs, e => match s.M g with
    | none => gs = [] ∧ e = none
    | some j => bigTrail s j gs e

def trailShares (s : ExchangeInput) (i : Agent s) :
    List (Good s) → Agent s → Good s → ℚ
  | [], _, _ => 0
  | g :: gs, j, k =>
    (if i = j ∧ g = k then 1 else 0) + trailShares s ((s.M g).getD i) gs j k

theorem bigTrail.routed (h : bigTrail s i xs e) : SantaClaus.routed s i xs e := by
  cases xs with
  | nil => exact h
  | cons g xs =>
    rw [bigTrail] at h
    exact h.2

theorem smallTrail.routed {X : Finset (Agent s)} {p : TrailSC s} (h : smallTrail s X p) :
    ∃ e, SantaClaus.routed s p.1 p.2 e ∧ ∀ j, e = some j → j ∈ X := by
  obtain ⟨_,_,g,gs,he,_,_,ht⟩ := h
  rw [he]
  cases hm : s.M g with
  | none =>
    rw [hm] at ht
    exact ⟨none, by rw [SantaClaus.routed,hm]; exact ⟨ht,rfl⟩, by simp⟩
  | some k =>
    rw [hm] at ht
    obtain ⟨e,hr,hend⟩ := ht
    exact ⟨e,by rw [SantaClaus.routed,hm]; exact hr,hend⟩

theorem trailShares_nonneg (i j : Agent s) (xs : List (Good s)) (g : Good s) :
    0 ≤ trailShares s i xs j g := by
  induction xs generalizing i with
  | nil => exact le_rfl
  | cons k xs ih =>
    rw [trailShares]
    exact add_nonneg (by split <;> norm_num) (ih _)

theorem trailShares_first (i : Agent s) (xs : List (Good s)) (g : Good s) :
    1 ≤ trailShares s i (g :: xs) i g := by
  rw [trailShares,ite_eq_left ⟨rfl,rfl⟩]
  exact le_add_of_nonneg_right (trailShares_nonneg _ _ _ _)

theorem trailShares_mem {j : Agent s} {g : Good s} (h : 0 < trailShares s i xs j g) :
    g ∈ xs := by
  induction xs generalizing i with
  | nil => simp [trailShares] at h
  | cons k xs ih =>
    rw [trailShares] at h
    by_cases he : k = g
    · exact List.mem_cons.mpr (.inl he.symm)
    rw [ite_eq_right (fun h => he h.2),zero_add] at h
    exact List.mem_cons_of_mem _ (ih h)

theorem trailShares_column (i : Agent s) (hn : xs.Nodup) (g : Good s) :
    ∑ j, trailShares s i xs j g = if g ∈ xs then 1 else 0 := by
  induction xs generalizing i with
  | nil => simp [trailShares]
  | cons k xs ih =>
    obtain ⟨hk,ht⟩ := List.nodup_cons.mp hn
    simp only [trailShares,Finset.sum_add_distrib,ih _ ht]
    by_cases he : k = g
    · subst k
      simp [hk]
    · simp [he,Ne.symm he]

theorem bigTrail.big {j : Agent s} {g : Good s} (h : bigTrail s i xs e)
    (hx : 0 < trailShares s i xs j g) : 1 / loss s ≤ s.I.v j g := by
  induction xs generalizing i with
  | nil => simp [trailShares] at hx
  | cons k xs ih =>
    rw [bigTrail] at h
    rw [trailShares] at hx
    by_cases hfirst : i = j ∧ k = g
    · obtain ⟨rfl,rfl⟩ := hfirst
      exact h.1
    rw [ite_eq_right hfirst,zero_add] at hx
    cases hm : s.M k with
    | none =>
      rw [hm] at h
      have he : xs = [] := h.2.1
      simp [he,trailShares] at hx
    | some r =>
      rw [hm,Option.getD_some] at hx
      rw [hm] at h
      exact ih h.2 hx

theorem routed.big {j : Agent s} {g : Good s} (h : routed s i xs e) (hne : i ≠ j)
    (hx : 0 < trailShares s i xs j g) : 1 / loss s ≤ s.I.v j g := by
  cases xs with
  | nil => simp [trailShares] at hx
  | cons k xs =>
    rw [routed] at h
    rw [trailShares,ite_eq_right (fun h => hne h.1),zero_add] at hx
    cases hm : s.M k with
    | none =>
      rw [hm] at h
      have he : xs = [] := h.1
      simp [he,trailShares] at hx
    | some r =>
      rw [hm,Option.getD_some] at hx
      rw [hm] at h
      exact bigTrail.big (i := r) (e := e) h hx

end SantaClaus
