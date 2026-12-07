import ArithmeticPrograms.LinearProgramming.LaxRawVectorAppend
import Lax109476Proofs.WordDecoding

/-!
# Raw row decoder as one flat rational-vector decoder

The recursive row parser and the flat vector parser consume the same triples.
The recursive tuple below records the row-major order without relying on a
canonical spelling of any rational.  A separate list equality can identify
it with the pinned `RamMatrixStorage.flatten` representation.


-/

set_option autoImplicit false

namespace FairDivision.Optimization

open Lax109476Proofs.WordDecoding

/-- Row-major tuple assembled by appending one decoded row at a time. -/
def rawFlatRows (n : ℕ) : (m : ℕ) →
    (Fin m → Fin n → ℚ) → Fin (m * n) → ℚ
  | 0, _ => fun i => Fin.elim0 (Fin.cast (Nat.zero_mul n) i)
  | m + 1, A =>
      Fin.append (A 0) (rawFlatRows n m (Fin.tail A)) ∘
        Fin.cast ((Nat.succ_mul m n).trans (Nat.add_comm (m * n) n))

/-- Reuse the append proof's dimension transport locally; its helper is private.
The parser and the consumed word list are unchanged. -/
private theorem readVector_cast {n m : ℕ} (h : n = m)
    {xs rest : List ℕ} {x : Fin n → ℚ}
    (hx : readVector n xs = some (x, rest)) :
    readVector m xs = some ((fun i => x (Fin.cast h.symm i)), rest) := by
  cases h
  exact hx

theorem readRows_as_readVector (n m : ℕ)
    (xs rest : List ℕ) (A : Fin m → Fin n → ℚ)
    (h : readRows n m xs = some (A, rest)) :
    readVector (m * n) xs = some (rawFlatRows n m A, rest) := by
  induction m generalizing xs rest with
  | zero =>
      simp only [readRows, Option.some.injEq,
        Prod.mk.injEq] at h
      rcases h with ⟨hA, hrest⟩
      subst A
      subst rest
      have hEmpty : rawFlatRows n 0 (0 : Fin 0 → Fin n → ℚ) =
          (0 : Fin (0 * n) → ℚ) := by
        funext i
        exact Fin.elim0 (Fin.cast (Nat.zero_mul n) i)
      rw [hEmpty]
      exact readVector_cast (Nat.zero_mul n).symm
        (show readVector 0 xs = some (0, xs) from rfl)
  | succ m ih =>
      obtain ⟨⟨row, middle⟩, hrow, htail⟩ :=
        Option.bind_eq_some_iff.mp h
      obtain ⟨⟨rows, afterRows⟩, hrows, he⟩ :=
        Option.bind_eq_some_iff.mp htail
      simp only [Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hflat := readVector_append hrow (ih _ _ _ hrows)
      simpa only [rawFlatRows, Fin.cons_zero, Fin.tail_cons,
        Function.comp_def] using
        readVector_cast
          ((Nat.succ_mul m n).trans (Nat.add_comm (m * n) n)).symm hflat

end FairDivision.Optimization
