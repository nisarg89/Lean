import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# The original arbitrary-natural source bank and total lookup

These unchanged definitions and proofs accept arbitrary natural entries.
The historical three-tag bound stays in its facade; current finite-grid
numerators reuse the SAME bank and lookup without a three-value promise.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The finite source-tag matrix in its physical row-major array order. -/
def sourceTagArrayWords {n : ℕ}
    (sourceTag : Fin n → Fin n → ℕ) : List ℕ :=
  List.ofFn fun x : Fin (n * n) =>
    sourceTag (finProdFinEquiv.symm x).1
      (finProdFinEquiv.symm x).2

theorem sourceTagArrayWords_length {n : ℕ}
    (sourceTag : Fin n → Fin n → ℕ) :
    (sourceTagArrayWords sourceTag).length = n * n := by
  simp [sourceTagArrayWords]

/-- The RAM array offset for one source-market cell. -/
def sourceTagCellOffset {n : ℕ}
    (i h : Fin n) : Fin (n * n) :=
  finProdFinEquiv (i, h)

theorem sourceTagCellOffset_val {n : ℕ}
    (i h : Fin n) :
    (sourceTagCellOffset i h).val = n * i.val + h.val := by
  simp [sourceTagCellOffset, finProdFinEquiv]
  omega

theorem sourceTagArrayWords_get {n : ℕ}
    (sourceTag : Fin n → Fin n → ℕ)
    (i h : Fin n) :
    (sourceTagArrayWords sourceTag)[(sourceTagCellOffset i h).val]'(by
          simpa [sourceTagArrayWords_length] using
            (sourceTagCellOffset i h).isLt) =
      sourceTag i h := by
  unfold sourceTagArrayWords
  rw [List.getElem_ofFn]
  change (fun indices : Fin n × Fin n => sourceTag indices.1 indices.2)
    (finProdFinEquiv.symm (finProdFinEquiv (i, h))) = sourceTag i h
  exact congrArg (fun indices : Fin n × Fin n => sourceTag indices.1 indices.2)
    (finProdFinEquiv.symm_apply_apply (i, h))

/-- Total natural-index lookup of a square row-major source tag array. -/
def sourceTagAtNat
    (n : ℕ) (tags : List ℕ) (i h : ℕ) : ℕ :=
  (tags[i * n + h]?).getD 0

/-- A canonical source-tag array gives the exact source cell at every
valid natural index. -/
theorem sourceTagAtNat_canonical
    {n : ℕ} (sourceTag : Fin n → Fin n → ℕ)
    (i h : Fin n) :
    sourceTagAtNat n (sourceTagArrayWords sourceTag)
      i.val h.val = sourceTag i h := by
  have hoff := sourceTagCellOffset_val i h
  have hbound : i.val * n + h.val <
      (sourceTagArrayWords sourceTag).length := by
    rw [sourceTagArrayWords_length]
    simpa [hoff, Nat.mul_comm] using
      (sourceTagCellOffset i h).isLt
  unfold sourceTagAtNat
  rw [List.getElem?_eq_getElem hbound]
  simpa [hoff, Nat.mul_comm] using
    sourceTagArrayWords_get sourceTag i h

end FairDivision.FE.Hardness
