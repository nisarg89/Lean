import SantaClaus.Algorithm.TrailShares

/-! Balance a trail against the goods of every original owner, counting
the free goods together under the owner none. -/
noncomputable section
namespace SantaClaus
open ExchangeTree

variable {s : ExchangeInput} {i : Agent s} {xs : List (Good s)} {e : Option (Agent s)}

def trailVisits (s : ExchangeInput) (xs : List (Good s)) (a : Option (Agent s)) : ℚ :=
  ∑ g, if s.M g = a then (if g ∈ xs then 1 else 0) else 0

theorem trailVisits_cons (g : Good s) (hx : g ∉ xs) (a : Option (Agent s)) :
    trailVisits s (g :: xs) a = (if s.M g = a then 1 else 0) + trailVisits s xs a := by
  have hh (k : Good s) :
      (if s.M k = a then (if k ∈ g :: xs then (1 : ℚ) else 0) else 0) =
        (if g = k then (if s.M g = a then 1 else 0) else 0) +
        (if s.M k = a then (if k ∈ xs then 1 else 0) else 0) := by
    by_cases he : g = k
    · subst k
      simp [hx]
    · simp [he,Ne.symm he]
  simp only [trailVisits,hh,Finset.sum_add_distrib]
  simp

theorem routed.balance (h : routed s i xs e) (hx : xs.Nodup) (j : Agent s) :
    (∑ g, trailShares s i xs j g) + (if e = some j then 1 else 0) =
      (if i = j then 1 else 0) + trailVisits s xs (some j) := by
  induction xs generalizing i with
  | nil =>
    have he : e = some i := h
    simp [he,trailShares,trailVisits]
  | cons g gs ih =>
    obtain ⟨hg,hgs⟩ := List.nodup_cons.mp hx
    have hv : (∑ k : Good s, if i = j ∧ g = k then (1 : ℚ) else 0) =
        if i = j then 1 else 0 := by by_cases ht : i = j <;> simp [ht]
    simp only [trailShares,Finset.sum_add_distrib,hv,trailVisits_cons g hg]
    rw [routed] at h
    cases hm : s.M g with
    | none =>
      rw [hm] at h
      obtain ⟨rfl,rfl⟩ := (show gs = [] ∧ e = none from h)
      simp [trailShares,trailVisits]
    | some k =>
      rw [hm] at h
      have ht := ih (i := k) (bigTrail.routed (e := e) h) hgs
      simp only [Option.getD_some,Option.some.injEq]
      linarith

theorem routed.free (h : routed s i xs e) (hx : xs.Nodup) :
    trailVisits s xs none = if e = none then 1 else 0 := by
  induction xs generalizing i with
  | nil =>
    have he : e = some i := h
    simp [he,trailVisits]
  | cons g gs ih =>
    obtain ⟨hg,hgs⟩ := List.nodup_cons.mp hx
    rw [trailVisits_cons g hg]
    rw [routed] at h
    cases hm : s.M g with
    | none =>
      rw [hm] at h
      obtain ⟨rfl,rfl⟩ := (show gs = [] ∧ e = none from h)
      simp [trailVisits]
    | some k =>
      rw [hm] at h
      simpa using ih (i := k) (bigTrail.routed (e := e) h) hgs

theorem routed.matched {a : Agent s} (h : routed s i xs (some a))
    {g : Good s} (hg : g ∈ xs) : s.M g ≠ none := by
  induction xs generalizing i with
  | nil => simp at hg
  | cons k gs ih =>
    rw [routed] at h
    cases hm : s.M k with
    | none =>
      rw [hm] at h
      exact (Option.some_ne_none a h.2).elim
    | some j =>
      rw [hm] at h
      rcases List.mem_cons.mp hg with rfl|hg
      · simp [hm]
      · exact ih (i := j) (bigTrail.routed (e := some a) h) hg

end SantaClaus
