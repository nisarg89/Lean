import Mathlib.Computability.TuringMachine.Computable

/-!
---
title: Polynomial-time implementations of encoded functions and contracts
type: definition
---
Polynomial time is measured in the length of the specified input encoding.
An implementation contains an actual finite TM2 and a polynomial time bound.
A contract may restrict the valid inputs: callers must establish the contract
at every call. This permits direct use of algorithms whose correctness is
known only on well-formed encodings.
-/

namespace Lax218471.PolynomialTime

open Turing

/-- Existence of a finite machine computing an encoded function in polynomial time. -/
def Polytime {α β A B : Type} (ea : α → List A) (eb : β → List B) (f : α → β) : Prop :=
  Nonempty (TM2ComputableInPolyTime ea eb f)

/-- A finite machine and a time bound realizing every input/output pair of a contract. -/
structure Implementation {A : Type} (R : List A → List A → Prop) extends
    TM2ComputableAux A A where
  time : Polynomial ℕ
  correct : ∀ x y, R x y →
    Nonempty (TM2OutputsInTime tm (x.map inputAlphabet.symm)
      (some (y.map outputAlphabet.symm)) (time.eval x.length))

/-- The input/output relation of an encoded function. -/
def Graph {α β A : Type} (ea : α → List A) (eb : β → List A) (f : α → β)
    (x y : List A) : Prop := ∃ a, ea a = x ∧ eb (f a) = y

end Lax218471.PolynomialTime
