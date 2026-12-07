import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellFields
import Algorithms.Complexity.EndOfLine.Words.EndOfLineFiniteCircuit
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Flat Boolean word for a Kuhn cell

The fixed-width base and permutation fields are placed consecutively in
one End-of-Line word. This module treats only representation and exact
round-trip injectivity; validity checking and the polynomial-size
successor/predecessor circuits are separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Number of bits in the flat cell payload. -/
def kuhnCellWordBits (d q : ℕ) : ℕ :=
  (d + 1) * Nat.size q + d * Nat.size d

/-- Concatenate all least-significant-bit-first base fields, followed by
all least-significant-bit-first permutation fields. -/
def kuhnCellFieldsWord {d q : ℕ} (f : KuhnCellFields d q) :
    EOLWord (kuhnCellWordBits d q) :=
  Fin.append
    (fun ix : Fin ((d + 1) * Nat.size q) =>
      let ij := finProdFinEquiv.symm ix
      (f.base ij.1).getLsb ij.2)
    (fun ix : Fin (d * Nat.size d) =>
      let ij := finProdFinEquiv.symm ix
      (f.perm ij.1).getLsb ij.2)

/-- Distinct mathematical Kuhn cells have distinct flat payloads. -/
theorem kuhnCellFieldsWord_injective {d q : ℕ} :
    Function.Injective (kuhnCellFieldsWord (d := d) (q := q)) := by
  intro f g heq
  have hbase : f.base = g.base := by
    funext i
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let bit : Fin (Nat.size q) := ⟨j, hj⟩
    let ix : Fin ((d + 1) * Nat.size q) := finProdFinEquiv (i, bit)
    have hb := congrArg
      (fun w : EOLWord (kuhnCellWordBits d q) =>
        w (Fin.castAdd (d * Nat.size d) ix)) heq
    simpa only [kuhnCellFieldsWord, Fin.append_left, ix,
      Equiv.symm_apply_apply, Prod.fst, Prod.snd,
      BitVec.getLsbD, BitVec.getLsb] using hb
  have hperm : f.perm = g.perm := by
    funext i
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let bit : Fin (Nat.size d) := ⟨j, hj⟩
    let ix : Fin (d * Nat.size d) := finProdFinEquiv (i, bit)
    have hb := congrArg
      (fun w : EOLWord (kuhnCellWordBits d q) =>
        w (Fin.natAdd ((d + 1) * Nat.size q) ix)) heq
    simpa only [kuhnCellFieldsWord, Fin.append_right, ix,
      Equiv.symm_apply_apply, Prod.fst, Prod.snd,
      BitVec.getLsbD, BitVec.getLsb] using hb
  cases f
  cases g
  cases hbase
  cases hperm
  rfl

/-- The flat word remains injective when built from a valid Kuhn cell. -/
theorem kuhnCellWord_injective {d q : ℕ} :
    Function.Injective
      (fun c : CRNT.Analysis.SpernerN.Cell d q =>
        kuhnCellFieldsWord (kuhnCellFields c)) :=
  kuhnCellFieldsWord_injective.comp kuhnCellFields_injective

end FairDivision.FE
