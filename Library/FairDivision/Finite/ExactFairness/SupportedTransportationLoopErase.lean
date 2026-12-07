import FairDivision.Finite.ExactFairness.SupportedTransportationWalk
import Mathlib.Data.Nat.Find

/-!
# Removing repeated rows from a transfer walk

If a directed walk visits the same row twice, its intervening cycle can
be deleted without changing the first or last row. This will yield a
simple walk of fewer than `n` arcs by choosing a shortest witness.
-/

set_option autoImplicit false

namespace FairDivision.Finite

private theorem isChain_erase_loop {α : Type*} {R : α → α → Prop}
    {pre middle post : List α} {x : α}
    (h : List.IsChain R (pre ++ x :: middle ++ x :: post)) :
    List.IsChain R (pre ++ x :: post) := by
  have hleft : List.IsChain R (pre ++ [x]) := by
    have h' : List.IsChain R ((pre ++ [x]) ++ (middle ++ x :: post)) := by
      simpa [List.append_assoc, List.cons_append] using h
    exact h'.left_of_append
  have hright : List.IsChain R (x :: post) := by
    have h' : List.IsChain R ((pre ++ x :: middle) ++ (x :: post)) := by
      simpa [List.append_assoc] using h
    exact h'.right_of_append
  have hjoined : List.IsChain R (pre ++ [x] ++ post) :=
    hleft.append_overlap hright (by simp)
  simpa using hjoined

private theorem head?_erase_loop {α : Type*}
    (pre middle post : List α) (x : α) :
    (pre ++ x :: post).head? =
      (pre ++ x :: middle ++ x :: post).head? := by
  cases pre <;> simp

private theorem getLast?_erase_loop {α : Type*}
    (pre middle post : List α) (x : α) :
    (pre ++ x :: post).getLast? =
      (pre ++ x :: middle ++ x :: post).getLast? := by
  simp only [List.getLast?_append_cons]

private theorem length_erase_loop_lt {α : Type*}
    (pre middle post : List α) (x : α) :
    (pre ++ x :: post).length <
      (pre ++ x :: middle ++ x :: post).length := by
  simp only [List.length_append, List.length_cons]
  omega

/-- Repeated rows can be erased while preserving the endpoints and
positive-arc chain. -/
theorem exists_shorter_positiveWalk_of_duplicate {n : ℕ}
    (K : Fin n → Fin n → ℝ) (start sink : Fin n)
    (w : PositiveWalk K start sink)
    (hdup : ¬ (start :: w.tail).Nodup) :
    ∃ w' : PositiveWalk K start sink,
      w'.tail.length < w.tail.length := by
  obtain ⟨x, hx⟩ := List.exists_duplicate_iff_not_nodup.mpr hdup
  obtain ⟨pre, middle, post, hsplit⟩ := duplicate_split hx
  let l' := pre ++ x :: post
  have hchain : List.IsChain (PositiveArc K) l' := by
    apply isChain_erase_loop
    simpa [hsplit] using w.chain
  have hhead : l'.head? = some start := by
    rw [head?_erase_loop pre middle post x]
    rw [← hsplit]
    simp
  have hend : l'.getLast? = some sink := by
    rw [getLast?_erase_loop pre middle post x]
    rw [← hsplit]
    rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil start w.tail)]
    simp [w.ends]
  cases hl : l' with
  | nil => simp [hl] at hhead
  | cons a rest =>
      have ha : a = start := by simpa [hl] using hhead
      subst a
      have hend' : (start :: rest).getLast (List.cons_ne_nil _ _) = sink := by
        have hopt : (start :: rest).getLast? = some sink := by
          simpa [hl] using hend
        rw [List.getLast?_eq_getLast_of_ne_nil
          (List.cons_ne_nil start rest)] at hopt
        exact Option.some.inj hopt
      refine ⟨⟨rest, ?_, hend'⟩, ?_⟩
      · simpa [hl] using hchain
      · have hlt : l'.length < (start :: w.tail).length := by
          calc
            l'.length = (pre ++ x :: post).length := rfl
            _ < (pre ++ x :: middle ++ x :: post).length :=
              length_erase_loop_lt pre middle post x
            _ = (start :: w.tail).length := congrArg List.length hsplit.symm
        rw [hl] at hlt
        simpa using hlt

end FairDivision.Finite
