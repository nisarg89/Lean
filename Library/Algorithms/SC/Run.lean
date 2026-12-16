import Algorithms.SC.Bit

/-! Halting, output lengths and time budgets for the binary stack programs. -/
namespace SantaClaus
variable {S : Type} {M : Program S}

theorem pop_empty : StackAction.pop.apply [] = [] := by rfl

theorem execute_append (M : Program S) (input : Word) (xs ys : List S) :
    execute M input (xs ++ ys) = ys.foldl advance (execute M input xs) := by
  exact List.foldl_append

theorem advance_of_halted {c : Config M} (h : c.state = none) (s : S) :
    advance c s = c := by
  simp [advance, h]

theorem execute_append_of_halted {input : Word} {xs : List S}
    (h : (execute M input xs).state = none) (ys : List S) :
    execute M input (xs ++ ys) = execute M input xs := by
  rw [execute_append]
  induction ys with
  | nil => rfl
  | cons s ys ih =>
    rw [List.foldl_cons, advance_of_halted h, ih]

theorem advance_length (c : Config M) (s : S) :
    (advance c s).revOut.length ≤ c.revOut.length + 1 := by
  unfold advance
  split
  · exact Nat.le_succ _
  · simp only [List.length_append]
    generalize (M.step _ _ s).2.2 = opt
    cases opt <;> simp <;> omega

theorem execute_length (M : Program S) (input : Word) (xs : List S) :
    (execute M input xs).revOut.length ≤ xs.length := by
  induction xs using List.reverseRecOn with
  | nil => exact Nat.le_refl 0
  | append_singleton xs s ih =>
    rw [execute_append, List.foldl_cons, List.foldl_nil, List.length_append]
    exact (advance_length _ s).trans (Nat.add_le_add_right ih 1)

variable {P : Machine} {a b c : Word} {t u : ℝ}

theorem Runs.mono (h : Runs P a b t) (htu : t ≤ u) : Runs P a b u := by
  obtain ⟨n, hn, he⟩ := h
  exact ⟨n, hn.trans htu, he⟩

theorem Runs.length_le (h : Runs P a b t) : (b.length : ℝ) ≤ t := by
  obtain ⟨n, hn, _, rfl⟩ := h
  apply le_trans _ hn
  have hl := execute_length P a (List.replicate n ())
  rw [List.length_replicate] at hl
  rw [List.length_reverse]
  exact_mod_cast hl

theorem Runs.pos (h : Runs P a b t) : 0 < t := by
  obtain ⟨n, hn, hh, _⟩ := h
  cases n with
  | zero => contradiction
  | succ n => exact lt_of_lt_of_le (by positivity) hn

theorem Runs.unique (h : Runs P a b t) (k : Runs P a c u) : b = c := by
  obtain ⟨m, _, hm, rfl⟩ := h
  obtain ⟨n, _, hn, rfl⟩ := k
  have hm' := execute_append_of_halted hm (List.replicate n ())
  have hn' := execute_append_of_halted hn (List.replicate m ())
  rw [← List.replicate_add, Nat.add_comm] at hm'
  rw [← List.replicate_add] at hn'
  rw [← hm', ← hn']

end SantaClaus
