import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnFieldArrayReadRAM
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellWordDecodeInverse
import Algorithms.Complexity.EndOfLine.Words.EndOfLineWordList
import Mathlib.Tactic

/-!
# Literal Kuhn cell payload to two natural arrays

The input remains the paper certificate's existing flat Boolean word. This
module does not replace it by a list of already decoded natural fields.
The two counted scans actually consume its padded coordinate and
permutation bits. All raw field tuples are admitted here; the range,
permutation, grid-sum, and partial-vertex tests are separate commands.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerKuhnCellFieldReadRAM

open FairDivision.FE Hardness.LiteralBitEmitterRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open SpernerKuhnFieldArrayReadRAM SpernerKuhnFixedWidthBitsRAM

/-- The exact natural values of the two fixed-width field arrays. -/
def baseValues {d q : ℕ} (f : KuhnCellFields d q) : List ℕ :=
  List.ofFn (fun i => (f.base i).toNat)

def permValues {d q : ℕ} (f : KuhnCellFields d q) : List ℕ :=
  List.ofFn (fun i => (f.perm i).toNat)

/-- Grouping the flat product indices introduces no change of bit order. -/
theorem fields_word {d q : ℕ} (f : KuhnCellFields d q) :
    eolWordToList (kuhnCellFieldsWord f) =
      fields q.size (baseValues f) ++ fields d.size (permValues f) := by
  let base : Fin ((d + 1) * q.size) → Bool := fun ix =>
    let ij := finProdFinEquiv.symm ix
    (f.base ij.1).getLsb ij.2
  let perm : Fin (d * d.size) → Bool := fun ix =>
    let ij := finProdFinEquiv.symm ix
    (f.perm ij.1).getLsb ij.2
  change List.ofFn (Fin.append base perm) = _
  rw [List.ofFn_fin_append]
  congr 1
  · rw [List.ofFn_mul]
    simp only [fields, baseValues, List.flatMap_def, List.map_ofFn,
      Function.comp_apply, bits_eq_ofFn]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext k
    have hindex : (⟨i.val * q.size + k.val,
        calc
          i.val * q.size + k.val < (i.val + 1) * q.size := by
            simpa only [Nat.add_mul, Nat.one_mul] using
              Nat.add_lt_add_left k.isLt (i.val * q.size)
          _ ≤ (d + 1) * q.size := Nat.mul_le_mul_right q.size i.isLt⟩ :
        Fin ((d + 1) * q.size)) = finProdFinEquiv (i, k) := by
      apply Fin.ext
      simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
    simp only [base, hindex, Equiv.symm_apply_apply, Prod.fst, Prod.snd, BitVec.getLsb]
  · rw [List.ofFn_mul]
    simp only [fields, permValues, List.flatMap_def, List.map_ofFn,
      Function.comp_apply, bits_eq_ofFn]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext k
    have hindex : (⟨i.val * d.size + k.val,
        calc
          i.val * d.size + k.val < (i.val + 1) * d.size := by
            simpa only [Nat.add_mul, Nat.one_mul] using
              Nat.add_lt_add_left k.isLt (i.val * d.size)
          _ ≤ d * d.size := Nat.mul_le_mul_right d.size i.isLt⟩ :
        Fin (d * d.size)) = finProdFinEquiv (i, k) := by
      apply Fin.ext
      simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
    simp only [perm, hindex, Equiv.symm_apply_apply, Prod.fst, Prod.snd, BitVec.getLsb]

/-- One source program serves every dimension and mesh. -/
def program : Com :=
  .seq (.assign "fields.width" (.var "kuhn.qbits"))
    (.seq (.assign "fields.count" (.add (.var "kuhn.dimension") (.lit 1)))
      (.seq (SpernerKuhnFieldArrayReadRAM.program "kuhn.base")
        (.seq (.assign "fields.width" (.var "kuhn.dbits"))
          (.seq (.assign "fields.count" (.var "kuhn.dimension"))
            (SpernerKuhnFieldArrayReadRAM.program "kuhn.perm")))))

/-- Every raw field tuple is read exactly, including tuples which the cell
validity decoder will reject. Canonical zero padding remains on the input
and will be checked by the enclosing state parser. -/
theorem program_spec {d q : ℕ} (f : KuhnCellFields d q)
    (tail : List ℕ) (B : ℕ)
    (hqB : 2 ^ (q.size + 1) < B)
    (hdB : 2 ^ (d.size + 1) < B)
    (hcount : d + 4 < B) :
    Spec B (fun σ => σ.vars "kuhn.dimension" = d ∧
      σ.vars "kuhn.qbits" = q.size ∧ σ.vars "kuhn.dbits" = d.size ∧
      σ.arrs "kuhn.base" = List.replicate (d + 1) 0 ∧
      σ.arrs "kuhn.perm" = List.replicate d 0 ∧
      σ.inp = bitWords (eolWordToList (kuhnCellFieldsWord f)) ++ tail)
      program
      (fun σ τ => τ.arrs "kuhn.base" = baseValues f ∧
        τ.arrs "kuhn.perm" = permValues f ∧ τ.inp = tail ∧
        τ.vars "kuhn.dimension" = d ∧ τ.vars "kuhn.qbits" = q.size ∧
        τ.vars "kuhn.dbits" = d.size ∧ τ.out = σ.out ∧
        (∀ a, a ≠ "kuhn.base" → a ≠ "kuhn.perm" → τ.arrs a = σ.arrs a))
      ((25 * q.size + 30) * (d + 1) + (25 * d.size + 30) * d + 22) := by
  have hb := SpernerKuhnFieldArrayReadRAM.program_spec "kuhn.base" q.size B
    (baseValues f) (bitWords (fields d.size (permValues f)) ++ tail)
    hqB (by simpa [baseValues] using (show d + 1 + 2 < B by omega))
    (by intro v hv; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv; exact (f.base i).isLt)
  have hp := SpernerKuhnFieldArrayReadRAM.program_spec "kuhn.perm" d.size B
    (permValues f) tail hdB (by simpa [permValues] using (show d + 2 < B by omega))
    (by intro v hv; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv; exact (f.perm i).isLt)
  intro σ ⟨hd, hq, hdb, hab, hap, hin⟩
  have hVar (ξ : Env) (name : String) (v : ℕ)
      (h : ξ.vars name = v) (hv : v < B) :
      (Expr.var name).evalB B ξ = some v := by
    simpa only [h] using
      (evalB_var (B := B) (σ := ξ) (x := name) (by rw [h]; exact hv))
  let υ := σ.setVar "fields.width" q.size
  let ρ := υ.setVar "fields.count" (d + 1)
  have hqsize : q.size < B := (Nat.lt_two_pow_self : q.size < 2 ^ q.size).trans
    ((Nat.pow_le_pow_right (by decide) (by omega : q.size ≤ q.size + 1)).trans_lt hqB)
  have hdsize : d.size < B := (Nat.lt_two_pow_self : d.size < 2 ^ d.size).trans
    ((Nat.pow_le_pow_right (by decide) (by omega : d.size ≤ d.size + 1)).trans_lt hdB)
  have hsetWidth : Run B (.assign "fields.width" (.var "kuhn.qbits")) σ υ 2 :=
    Run.assign (hVar σ "kuhn.qbits" q.size hq hqsize)
  have hcountExpr : (Expr.add (.var "kuhn.dimension") (.lit 1)).evalB B υ =
      some (d + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add)
        (hVar υ "kuhn.dimension" d (by simpa [υ] using hd) (by omega))
        (evalB_lit (by omega : 1 < B)) (by omega : d + 1 < B))
  have hsetCount : Run B (.assign "fields.count" (.add (.var "kuhn.dimension") (.lit 1))) υ ρ 4 :=
    Run.assign hcountExpr
  obtain ⟨θ, hbase, habθ, _, _, _, hinθ, houtθ, hframeθ⟩ := hb ρ
    ⟨by simpa [ρ, υ, baseValues] using hab, by simp [ρ, baseValues],
      by simp [ρ, υ], by simpa [ρ, υ, fields_word, bitWords, List.map_append,
        List.append_assoc] using hin⟩
  have hdθ : θ.vars "kuhn.dimension" = d :=
    (hbase.frame_var _ (by decide)).trans (by simpa [ρ, υ] using hd)
  have hdbθ : θ.vars "kuhn.dbits" = d.size :=
    (hbase.frame_var _ (by decide)).trans (by simpa [ρ, υ] using hdb)
  let κ := θ.setVar "fields.width" d.size
  let μ := κ.setVar "fields.count" d
  have hsetPermWidth : Run B (.assign "fields.width" (.var "kuhn.dbits")) θ κ 2 :=
    Run.assign (hVar θ "kuhn.dbits" d.size hdbθ hdsize)
  have hsetPermCount : Run B (.assign "fields.count" (.var "kuhn.dimension")) κ μ 2 :=
    Run.assign (hVar κ "kuhn.dimension" d (by simpa [κ] using hdθ) (by omega))
  obtain ⟨τ, hperm, hapτ, _, _, _, hinτ, houtτ, hframeτ⟩ := hp μ
    ⟨by simpa [μ, κ, permValues] using (hframeθ "kuhn.perm" (by decide)).trans hap,
      by simp [μ, permValues], by simp [μ, κ], by simpa [μ, κ] using hinθ⟩
  have hall := hsetWidth.seq (hsetCount.seq
    (hbase.seq (hsetPermWidth.seq (hsetPermCount.seq hperm))))
  refine ⟨τ, ?_, ?_, hapτ, hinτ, ?_, ?_, ?_, ?_, ?_⟩
  · exact hall.mono (by simp [baseValues, permValues]; omega)
  · rw [hframeτ "kuhn.base" (by decide)]
    simpa [μ, κ] using habθ
  · exact (hall.frame_var _ (by decide)).trans hd
  · exact (hall.frame_var _ (by decide)).trans hq
  · exact (hall.frame_var _ (by decide)).trans hdb
  · rw [houtτ, hsetPermCount.out_eq (by decide), hsetPermWidth.out_eq (by decide),
      houtθ, hsetCount.out_eq (by decide), hsetWidth.out_eq (by decide)]
  · intro a hab hap
    calc
      τ.arrs a = μ.arrs a := hframeτ a hap
      _ = θ.arrs a := rfl
      _ = ρ.arrs a := hframeθ a hab
      _ = σ.arrs a := rfl

/-- Flat-word input is parsed without assuming that it came from a cell. -/
theorem raw_word_spec {d q : ℕ} (w : EOLWord (kuhnCellWordBits d q))
    (tail : List ℕ) (B : ℕ)
    (hqB : 2 ^ (q.size + 1) < B) (hdB : 2 ^ (d.size + 1) < B)
    (hcount : d + 4 < B) :
    Spec B (fun σ => σ.vars "kuhn.dimension" = d ∧
      σ.vars "kuhn.qbits" = q.size ∧ σ.vars "kuhn.dbits" = d.size ∧
      σ.arrs "kuhn.base" = List.replicate (d + 1) 0 ∧
      σ.arrs "kuhn.perm" = List.replicate d 0 ∧
      σ.inp = bitWords (eolWordToList w) ++ tail)
      program
      (fun σ τ => τ.arrs "kuhn.base" = baseValues (kuhnCellWordFields w) ∧
        τ.arrs "kuhn.perm" = permValues (kuhnCellWordFields w) ∧
        τ.inp = tail ∧ τ.vars "kuhn.dimension" = d ∧
        τ.vars "kuhn.qbits" = q.size ∧ τ.vars "kuhn.dbits" = d.size ∧
        τ.out = σ.out ∧
        (∀ a, a ≠ "kuhn.base" → a ≠ "kuhn.perm" → τ.arrs a = σ.arrs a))
      ((25 * q.size + 30) * (d + 1) + (25 * d.size + 30) * d + 22) := by
  simpa only [kuhnCellFieldsWord_decode] using
    program_spec (kuhnCellWordFields w) tail B hqB hdB hcount

end FairDivision.FE.SpernerKuhnCellFieldReadRAM
