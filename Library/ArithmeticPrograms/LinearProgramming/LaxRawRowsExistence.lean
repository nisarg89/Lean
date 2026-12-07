import ArithmeticPrograms.LinearProgramming.LaxRawRowsFlat
import ArithmeticPrograms.LinearProgramming.LaxRawVectorSplit

/-!
# Successful raw row parsing iff successful flat vector parsing

The total RAM matrix reader exposes a flat vector flag. The FE pure grammar
uses recursively nested rows. Both succeed on exactly the same arbitrary
rational triples and consume the same suffix; no canonical spelling is
assumed. The value-level forward direction remains in `LaxRawRowsFlat`.


-/

set_option autoImplicit false

namespace FairDivision.Optimization

open Lax109476Proofs.WordDecoding

theorem readRows_exists_iff_flatVector
    (n m : ℕ) (xs rest : List ℕ) :
    (∃ A : Fin m → Fin n → ℚ,
      readRows n m xs = some (A, rest)) ↔
    (∃ z : Fin (m * n) → ℚ,
      readVector (m * n) xs = some (z, rest)) := by
  have transport {u v : ℕ} (e : u = v) {ys tail : List ℕ}
      (hparse : ∃ x : Fin u → ℚ, readVector u ys = some (x, tail)) :
      ∃ y : Fin v → ℚ, readVector v ys = some (y, tail) := by
    cases e
    exact hparse
  constructor
  · rintro ⟨A, hA⟩
    exact ⟨fun k => A k.divNat k.modNat,
      readRows_as_flatVector n m xs rest A hA⟩
  · intro h
    induction m generalizing xs rest with
    | zero =>
        obtain ⟨z, hz⟩ := transport (Nat.zero_mul n) h
        have hrest : xs = rest := congrArg Prod.snd (Option.some.inj hz)
        subst rest
        exact ⟨0, rfl⟩
    | succ m ih =>
        have h' : ∃ z : Fin (n + m * n) → ℚ,
            readVector (n + m * n) xs = some (z, rest) := by
          exact transport
            ((Nat.succ_mul m n).trans (Nat.add_comm (m * n) n)) h
        obtain ⟨z, hz⟩ := h'
        obtain ⟨row, middle, tail, hrow, htail, _⟩ :=
          readVector_split hz
        obtain ⟨rows, hrows⟩ :=
          ih middle rest ⟨tail, htail⟩
        exact ⟨Fin.cons row rows, by
          simp [readRows, hrow, hrows]⟩

end FairDivision.Optimization
