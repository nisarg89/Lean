import ArithmeticPrograms.Machines.ClockedTM2

/-!
# Structural classification of clock-input words

The same exhaustive encoding lemma is shared by the prefix and all-word
clock proofs. It is independent of the source-machine transfer phases.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.ClockedTM2

variable {A : Type} [Fintype A] [Inhabited A]

/-- Exhaustive structural cases for an arbitrary clock-input word. -/
theorem word_cases (word : List (Bool ⊕ A)) :
    (∃ (ticks : ℕ) (payload : List A), word = frame ticks payload) ∨
    (∃ ticks : ℕ, word = List.replicate ticks (.inl false)) ∨
    (∃ (ticks : ℕ) (a : A) (tail : List (Bool ⊕ A)),
      word = List.replicate ticks (.inl false) ++ .inr a :: tail) ∨
    (∃ (ticks : ℕ) («prefix» : List A) (b : Bool) (tail : List (Bool ⊕ A)),
      word = List.replicate ticks (.inl false) ++
        .inl true :: («prefix».map Sum.inr ++ .inl b :: tail)) := by
  have payload_cases : ∀ tail : List (Bool ⊕ A),
      (∃ payload : List A, tail = payload.map Sum.inr) ∨
      (∃ («prefix» : List A) (b : Bool) (rest : List (Bool ⊕ A)),
        tail = «prefix».map Sum.inr ++ .inl b :: rest) := by
    intro tail
    induction tail with
    | nil => exact Or.inl ⟨[], rfl⟩
    | cons x tail ih =>
        cases x with
        | inl b => exact Or.inr ⟨[], b, tail, rfl⟩
        | inr a =>
            rcases ih with ⟨p, rfl⟩ | ⟨p, b, rest, rfl⟩
            · exact Or.inl ⟨a :: p, rfl⟩
            · exact Or.inr ⟨a :: p, b, rest, rfl⟩
  induction word with
  | nil => exact Or.inr (Or.inl ⟨0, rfl⟩)
  | cons x rest ih =>
      cases x with
      | inr a => exact Or.inr (Or.inr (Or.inl ⟨0, a, rest, rfl⟩))
      | inl b =>
          cases b with
          | true =>
              rcases payload_cases rest with ⟨p, rfl⟩ | ⟨p, b, tail, rfl⟩
              · exact Or.inl ⟨0, p, rfl⟩
              · exact Or.inr (Or.inr (Or.inr ⟨0, p, b, tail, rfl⟩))
          | false =>
              rcases ih with ⟨ticks, p, rfl⟩ |
                ⟨ticks, rfl⟩ | ⟨ticks, a, tail, rfl⟩ |
                ⟨ticks, p, b, tail, rfl⟩
              · exact Or.inl ⟨ticks + 1, p, by simp [frame, List.replicate_succ]⟩
              · exact Or.inr (Or.inl ⟨ticks + 1, by simp [List.replicate_succ]⟩)
              · exact Or.inr (Or.inr (Or.inl
                  ⟨ticks + 1, a, tail, by simp [List.replicate_succ]⟩))
              · exact Or.inr (Or.inr (Or.inr
                  ⟨ticks + 1, p, b, tail, by simp [List.replicate_succ]⟩))

end FairDivision.Optimization.ClockedTM2
