import FairDivision.Finite.ExactFairness.SupportedTransportationLoopErase

/-!
# Short positive-entry paths

Choose a shortest walk from a reachable surplus row to a deficit row.
Loop erasure makes repeated rows impossible, so the number of transfer
arcs is smaller than the number of rows.
-/

set_option autoImplicit false

namespace FairDivision.Finite

/-- Reachability through positive entries has a vertex-simple witness
with fewer than `n` arcs. -/
theorem exists_simple_positiveWalk_of_reachable {n : ℕ}
    (K : Fin n → Fin n → ℝ) (start sink : Fin n)
    (h : Relation.ReflTransGen (PositiveArc K) start sink) :
    ∃ w : PositiveWalk K start sink,
      (start :: w.tail).Nodup ∧ w.tail.length < n := by
  classical
  obtain ⟨w₀⟩ := exists_positiveWalk_of_reachable K start sink h
  let P : ℕ → Prop := fun m =>
    ∃ w : PositiveWalk K start sink, w.tail.length = m
  have hP : ∃ m, P m := ⟨w₀.tail.length, w₀, rfl⟩
  let m := Nat.find hP
  obtain ⟨w, hw⟩ := Nat.find_spec hP
  have hnodup : (start :: w.tail).Nodup := by
    by_contra hdup
    obtain ⟨w', hshort⟩ :=
      exists_shorter_positiveWalk_of_duplicate K start sink w hdup
    have hmin : m ≤ w'.tail.length := Nat.find_min' hP ⟨w', rfl⟩
    omega
  exact ⟨w, hnodup,
    PositiveWalk.length_lt_of_nodup K start sink w hnodup⟩

end FairDivision.Finite
