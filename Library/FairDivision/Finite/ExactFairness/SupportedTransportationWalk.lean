import FairDivision.Finite.ExactFairness.SupportedTransportationReachability
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Duplicate
import Mathlib.Data.Fintype.Card

/-!
# Finite positive-entry walks

This translates the relation-closure witness from the closed-set argument
into an explicit finite sequence of positive matrix entries. The later
shortening lemma removes repeated rows before transferring mass.
-/

set_option autoImplicit false

namespace FairDivision.Finite

/-- A list of successive rows, starting at `start` and ending at `sink`,
with every consecutive matrix entry positive. -/
structure PositiveWalk {n : ℕ} (K : Fin n → Fin n → ℝ)
    (start sink : Fin n) where
  tail : List (Fin n)
  chain : List.IsChain (PositiveArc K) (start :: tail)
  ends : (start :: tail).getLast (List.cons_ne_nil _ _) = sink

/-- An explicit positive-entry walk certifies relation reachability. -/
theorem PositiveWalk.reachable {n : ℕ}
    (K : Fin n → Fin n → ℝ) (start sink : Fin n)
    (w : PositiveWalk K start sink) :
    Relation.ReflTransGen (PositiveArc K) start sink :=
  List.relationReflTransGen_of_exists_isChain_cons w.tail w.chain w.ends

/-- Two occurrences of a vertex in a list delimit a removable loop. -/
theorem duplicate_split {α : Type*} {x : α} {l : List α}
    (h : List.Duplicate x l) :
    ∃ pre middle post : List α,
      l = pre ++ x :: middle ++ x :: post := by
  induction h with
  | cons_mem hmem =>
      obtain ⟨middle, post, hs⟩ := List.mem_iff_append.mp hmem
      refine ⟨[], middle, post, ?_⟩
      simp [hs]
  | @cons_duplicate y rest h ih =>
      obtain ⟨pre, middle, post, hs⟩ := ih
      refine ⟨y :: pre, middle, post, ?_⟩
      simp [hs]

/-- A positive walk with no repeated row has fewer than `n` arcs. -/
theorem PositiveWalk.length_lt_of_nodup {n : ℕ}
    (K : Fin n → Fin n → ℝ) (start sink : Fin n)
    (w : PositiveWalk K start sink)
    (h : (start :: w.tail).Nodup) : w.tail.length < n := by
  have hcard := List.Nodup.length_le_card h
  simpa using hcard

/-- The reflexive-transitive closure used for reachable sets has a
concrete list witness. -/
theorem exists_positiveWalk_of_reachable {n : ℕ}
    (K : Fin n → Fin n → ℝ) (start sink : Fin n)
    (h : Relation.ReflTransGen (PositiveArc K) start sink) :
    Nonempty (PositiveWalk K start sink) := by
  induction h with
  | refl =>
      exact ⟨⟨[], List.isChain_singleton _, rfl⟩⟩
  | @tail mid sink h hstep ih =>
      rcases ih with ⟨w⟩
      have hchain : List.IsChain (PositiveArc K)
          ((start :: w.tail) ++ [sink]) := by
        apply w.chain.append (List.isChain_singleton sink)
        intro x hx y hy
        have hx' : x = mid := by
          have hopt := List.getLast?_eq_getLast_of_ne_nil
            (List.cons_ne_nil start w.tail)
          rw [w.ends] at hopt
          have h : mid = x := by simpa [hopt] using hx
          exact h.symm
        have hy' : y = sink := by
          have h : sink = y := by simpa using hy
          exact h.symm
        subst x
        subst y
        exact hstep
      refine ⟨⟨w.tail ++ [sink], ?_, ?_⟩⟩
      · simpa only [List.cons_append] using hchain
      · simp

end FairDivision.Finite
