import Lax218471.PolynomialTime

/-!
---
title: Composition of polynomial-time algorithms
type: theorem
---
Encoded polynomial-time functions can be used through their existential
machine witnesses. Their outputs have polynomially bounded encoded size,
and composition preserves polynomial time. All size measures refer to the
specified encodings; the intermediate encoding is shared by both algorithms.
-/

namespace Lax218471.Combinators

open PolynomialTime

/-- Every polynomial-time function has polynomially bounded output size. -/
axiom output_size {α β A B : Type} {ea : α → List A} {eb : β → List B} {f : α → β}
    (h : Polytime ea eb f) :
    ∃ p : Polynomial ℕ, ∀ a, (eb (f a)).length ≤ p.eval (ea a).length

/-- An existential polynomial-time algorithm realizes its encoded contract. -/
axiom graph_realizable {α β A : Type} {ea : α → List A} {eb : β → List A} {f : α → β}
    (h : Polytime ea eb f) : Nonempty (Implementation (Graph ea eb f))

/-- Sequential composition of algorithms supplied only by existence statements. -/
axiom comp {α β γ A : Type} [Fintype A] [Inhabited A]
    {ea : α → List A} {eb : β → List A} {ec : γ → List A}
    {f : α → β} {g : β → γ} (hf : Polytime ea eb f) (hg : Polytime eb ec g) :
    Polytime ea ec (g ∘ f)

end Lax218471.Combinators
