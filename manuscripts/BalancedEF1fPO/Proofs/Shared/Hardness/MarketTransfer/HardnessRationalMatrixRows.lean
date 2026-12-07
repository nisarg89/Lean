import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPDescriptor
import Lax109476Proofs.RamMatrixRows
import Lax109476Proofs.RamReadMatrix
import Mathlib.Tactic

/-!
# Row slices of physically represented rational matrices

The public parsers and copied-allocation arithmetic use one row-major
rational array.  The existing arithmetic library consumes bounded row
slices.  This elementary conversion identifies those representations
without changing or copying the matrix.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalMatrixRows

open Lax808846Proofs.Imp
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamMatrixRows

/-- The common row-major physical rational order. -/
def flat {n m : ℕ} (v : Fin n → Fin m → ℚ) : List ℚ :=
  List.ofFn (fun t : Fin (n * m) =>
    let ig := finProdFinEquiv.symm t
    v ig.1 ig.2)

/-- The manuscript order agrees with the imported row-major array order. -/
theorem flat_eq_flatten {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    flat v = Lax109476Proofs.RamMatrixStorage.flatten v := by
  apply List.ext_getElem
  · simp [flat, Lax109476Proofs.RamMatrixStorage.flatten]
  · intro i hi hj
    simp [flat, Lax109476Proofs.RamMatrixStorage.flatten,
      finProdFinEquiv, Fin.divNat, Fin.modNat]

/-- The actual matrix serializer and the flat-array serializer agree. -/
theorem flat_encodeRows {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    (flat v).flatMap Lax109476.RationalEncoding.encodeRational =
      Lax109476Proofs.WordDecoding.encodeRows v := by
  rw [Lax109476Proofs.RamReadMatrix.encodeRows_flat]
  simp [flat, Lax109476.RationalEncoding.encodeVector,
    finProdFinEquiv, Fin.divNat, Fin.modNat]

theorem flat_length {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    (flat v).length = n * m := by simp [flat]

theorem row_index_lt {n m : ℕ}
    (i : Fin n) (g : Fin m) :
    i.val * m + g.val < n * m := by
  have hindex : (finProdFinEquiv (i, g)).val =
      i.val * m + g.val := by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  rw [← hindex]
  exact (finProdFinEquiv (i, g)).isLt

theorem flat_getElem {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (i : Fin n) (g : Fin m)
    (h : i.val * m + g.val < (flat v).length) :
    (flat v)[i.val * m + g.val] = v i g := by
  simp only [flat, List.getElem_ofFn]
  have hfin :
      (⟨i.val * m + g.val, by simpa [flat] using h⟩ :
        Fin (n * m)) = finProdFinEquiv (i, g) := by
    apply Fin.ext
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  simp only [hfin, Equiv.symm_apply_apply]

/-- No physical operation is needed to obtain a row slice. -/
theorem matrixRows_of_represents {n m : ℕ}
    (a : String) (v : Fin n → Fin m → ℚ) (σ : Env)
    (h : Represents a (flat v) σ) :
    MatrixRows a v σ := by
  rcases h with ⟨hs, hn, hd⟩
  intro i
  have hbound : i.val * m + m ≤ n * m := by
    have h := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hs, flat_length] using hbound
  · simpa [hn, flat_length] using hbound
  · simpa [hd, flat_length] using hbound
  · intro g hg
    have hgm : g < m := by simpa using hg
    let j : Fin m := ⟨g, hgm⟩
    have hidx : i.val * m + g < (flat v).length := by
      simpa [flat_length] using row_index_lt i j
    rw [hs, map_getD _ _ _ hidx, flat_getElem v i j hidx]
    simp [j]
  · intro g hg
    have hgm : g < m := by simpa using hg
    let j : Fin m := ⟨g, hgm⟩
    have hidx : i.val * m + g < (flat v).length := by
      simpa [flat_length] using row_index_lt i j
    rw [hn, map_getD _ _ _ hidx, flat_getElem v i j hidx]
    simp [j]
  · intro g hg
    have hgm : g < m := by simpa using hg
    let j : Fin m := ⟨g, hgm⟩
    have hidx : i.val * m + g < (flat v).length := by
      simpa [flat_length] using row_index_lt i j
    rw [hd, map_getD _ _ _ hidx, flat_getElem v i j hidx]
    simp [j]

end RationalMatrixRows
end FairDivision.FE.Hardness
