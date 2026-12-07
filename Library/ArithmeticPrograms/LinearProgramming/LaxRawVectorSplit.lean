import ArithmeticPrograms.LinearProgramming.LaxRawVectorAppend

/-!
# Split a successful flat raw vector parse at a known dimension

The exact LP certificate parser reads primal and dual vectors in sequence,
while the RAM reader stores their concatenation in one array.  This converse
to `readVector_append` identifies the two parses without assuming canonical
rational spellings.


-/

set_option autoImplicit false

namespace FairDivision.Optimization

open Lax109476Proofs.WordDecoding

/-- Transport the whole successful-parse witness across a dimension equality.
A dependent parser result cannot be normalized by rewriting just its index. -/
private theorem readVector_exists_cast {n m : ℕ} (e : n = m)
    {xs rest : List ℕ}
    (h : ∃ x : Fin n → ℚ, readVector n xs = some (x, rest)) :
    ∃ y : Fin m → ℚ, readVector m xs = some (y, rest) := by
  cases e
  exact h

theorem readVector_split {n m : ℕ}
    {xs rest : List ℕ} {z : Fin (n + m) → ℚ}
    (h : readVector (n + m) xs = some (z, rest)) :
    ∃ (x : Fin n → ℚ) (middle : List ℕ) (y : Fin m → ℚ),
      readVector n xs = some (x, middle) ∧
      readVector m middle = some (y, rest) ∧
      z = Fin.append x y := by
  suffices hsplit : ∃ (x : Fin n → ℚ) (middle : List ℕ) (y : Fin m → ℚ),
      readVector n xs = some (x, middle) ∧
      readVector m middle = some (y, rest) by
    obtain ⟨x, middle, y, hx, hy⟩ := hsplit
    refine ⟨x, middle, y, hx, hy, ?_⟩
    exact congrArg Prod.fst (Option.some.inj (h.symm.trans (readVector_append hx hy)))
  induction n generalizing xs with
  | zero =>
      obtain ⟨y, hy⟩ : ∃ y : Fin m → ℚ,
          readVector m xs = some (y, rest) := by
        exact readVector_exists_cast (Nat.zero_add m) ⟨z, h⟩
      exact ⟨0, xs, y, rfl, hy⟩
  | succ n ih =>
      have hparse : ∃ w : Fin ((n + m) + 1) → ℚ,
          readVector ((n + m) + 1) xs = some (w, rest) := by
        exact readVector_exists_cast (Nat.add_right_comm n 1 m) ⟨z, h⟩
      obtain ⟨w, hw⟩ := hparse
      obtain ⟨⟨q, afterHead⟩, hq, htail⟩ :=
        Option.bind_eq_some_iff.mp hw
      obtain ⟨⟨ztail, afterZ⟩, hztail, he⟩ :=
        Option.bind_eq_some_iff.mp htail
      simp only [Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at he
      obtain ⟨_, rfl⟩ := he
      obtain ⟨xTail, middle, y, hx, hy⟩ := ih hztail
      refine ⟨Fin.cons q xTail, middle, y, ?_, hy⟩
      simp [readVector, hq, hx]

end FairDivision.Optimization
