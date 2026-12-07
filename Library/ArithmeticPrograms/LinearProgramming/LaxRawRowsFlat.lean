import ArithmeticPrograms.LinearProgramming.LaxRawRowsAsVector
import Lax109476Proofs.RamReadMatrix
import Mathlib.Data.List.OfFn

/-!
# Raw row-major decoder agrees with the pinned flat storage order

The earlier recursive tuple uses the same row-major order as Lax's LP matrix
storage, including zero rows and zero columns.  Thus the total flat vector
reader can be used for any successful raw `readRows` parse.


-/

set_option autoImplicit false

namespace FairDivision.Optimization

open Lax109476Proofs.WordDecoding
open Lax109476Proofs.RamMatrixStorage

private theorem rawFlatRows_list (n m : ℕ)
    (A : Fin m → Fin n → ℚ) :
    List.ofFn (rawFlatRows n m A) =
      (List.ofFn fun i => List.ofFn (A i)).flatten := by
  induction m with
  | zero =>
      simp [rawFlatRows]
  | succ m ih =>
      have hcast :
          List.ofFn
            (Fin.append (A 0) (rawFlatRows n m (Fin.tail A)) ∘
              Fin.cast ((Nat.succ_mul m n).trans (Nat.add_comm (m * n) n))) =
          List.ofFn (Fin.append (A 0) (rawFlatRows n m (Fin.tail A))) := by
        simpa only [Function.comp_def] using
          (List.ofFn_congr
            ((Nat.succ_mul m n).trans (Nat.add_comm (m * n) n)).symm
            (Fin.append (A 0) (rawFlatRows n m (Fin.tail A)))).symm
      rw [rawFlatRows, hcast, List.ofFn_fin_append, ih]
      simpa only [List.ofFn_succ, List.flatten_cons, Fin.tail]

theorem rawFlatRows_eq_standard (n m : ℕ)
    (A : Fin m → Fin n → ℚ) :
    rawFlatRows n m A =
      (fun k : Fin (m * n) => A k.divNat k.modNat) := by
  apply List.ofFn_injective
  have hrows := rawFlatRows_list n m A
  have hstandard := Lax109476Proofs.RamReadMatrix.flatten_rows A
  exact hrows.trans (by simpa only [flatten] using hstandard.symm)

theorem readRows_as_flatVector (n m : ℕ)
    (xs rest : List ℕ) (A : Fin m → Fin n → ℚ)
    (h : readRows n m xs = some (A, rest)) :
    readVector (m * n) xs =
      some ((fun k : Fin (m * n) => A k.divNat k.modNat), rest) := by
  simpa only [rawFlatRows_eq_standard] using
    readRows_as_readVector n m xs rest A h

end FairDivision.Optimization
