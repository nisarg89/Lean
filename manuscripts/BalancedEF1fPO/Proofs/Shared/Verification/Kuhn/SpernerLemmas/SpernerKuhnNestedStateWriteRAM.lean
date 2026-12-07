import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnFieldArrayWriteRAM
import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.SpernerLemmas.SpernerKuhnNestedWordListLayout
import Mathlib.Tactic

/-!
# Physical public-word writer for every local Kuhn candidate

The writer emits the source flag, padded binary face tag, actual coordinate
and forward-permutation arrays, and all common-width zero padding. Valid
candidate cells therefore use exactly the same public encoding as the
mathematical graph; no cell or selected candidate is embedded as a literal
in the machine source.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

namespace FairDivision.FE.SpernerKuhnNestedStateWriteRAM

open FairDivision.FE CRNT.Analysis.SpernerN
open Hardness.LiteralBitEmitterRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamFrame
open SpernerKuhnFixedWidthBitsRAM SpernerKuhnFieldArrayReadRAM
open SpernerKuhnCellFieldReadRAM SpernerKuhnNestedWordListLayout
open SpernerKuhnNestedCellPayloadRAM

/-- Literal source output, with every zero bit physically written. -/
def source : Com :=
  .seq (.write (.lit 1))
    (.seq (.assign "hdr.v" (.lit 0))
      (.seq (.assign "fixed.width" SpernerKuhnNestedStateReadRAM.remainder)
        SpernerKuhnFixedWidthBitsRAM.program))

/-- The cell flag and the data-dependent face tag. -/
def tag : Com :=
  .seq (.write (.lit 0))
    (.seq (.assign "hdr.v" (.var "state.face"))
      (.seq (.assign "fixed.width" (.var "kuhn.nbits"))
        SpernerKuhnFixedWidthBitsRAM.program))

def base : Com :=
  .seq (.assign "fields.width" (.var "kuhn.qbits"))
    (.seq (.assign "fields.count" (.add (.var "kuhn.dimension") (.lit 1)))
      (SpernerKuhnFieldArrayWriteRAM.program "kuhn.base"))

def perm : Com :=
  .seq (.assign "fields.width" (.var "kuhn.dbits"))
    (.seq (.assign "fields.count" (.var "kuhn.dimension"))
      (SpernerKuhnFieldArrayWriteRAM.program "kuhn.perm"))

def padding : Com :=
  .seq paddingCount
    (.seq (.assign "hdr.v" (.lit 0))
      (.seq (.assign "fixed.width" (.var "padding.count"))
        SpernerKuhnFixedWidthBitsRAM.program))

def cell : Com := .seq tag (.seq base (.seq perm padding))

/-- The actual field width and padding syntax have one uniform command. -/
def program : Com :=
  .ite (.eq (.var "state.isSource") (.lit 1)) source cell

private def context : List String :=
  ["state.face","kuhn.topDimension","kuhn.dimension","kuhn.nbits","kuhn.qbits","kuhn.dbits"]

private theorem bits_zero (w : ℕ) : bits 0 w = List.replicate w false := by
  induction w with
  | zero => rfl
  | succ w ih => simp [bits,ih,List.replicate_succ]

/-- Complete source serialization, independent of cell arrays. -/
theorem source_spec (n q B : ℕ)
    (hB : SpernerKuhnNestedStateReadRAM.wordBound n q < B) :
    Spec B (fun σ => σ.vars "kuhn.topDimension" = n ∧ σ.vars "kuhn.nbits" = n.size ∧
      σ.vars "kuhn.qbits" = q.size)
      source
      (fun σ τ => τ.out = σ.out ++ bitWords
          (kuhnRecursiveStateToList (none : KuhnRecursiveState n q)) ∧
        τ.arrs = σ.arrs ∧ τ.inp = σ.inp)
      (22 * (kuhnNestedWordBits n q - 1) + 30) := by
  obtain ⟨hn, hq, _, hwidth, _⟩ := SpernerKuhnNestedStateReadRAM.register_bounds hB
  have hw : kuhnNestedWordBits n q - 1 < B := by omega
  have hqwidth := (Lax109476Proofs.RationalSizeBounds.size_le_self q).trans_lt hq
  unfold kuhnNestedWordBits at hwidth
  have hp := SpernerKuhnFixedWidthBitsRAM.program_spec 0
    (kuhnNestedWordBits n q - 1) B (by omega)
    (by omega) hw
  intro σ hσ
  unfold source SpernerKuhnNestedStateReadRAM.remainder
  run_vcg [hp]
  all_goals simp_all [SpernerKuhnNestedStateReadRAM.remainder,source_toList,
    kuhnNestedWordBits,bits_zero,bitWords,bitWord,List.map_append,List.append_assoc]
  all_goals omega

/-- Raw field tuples are written in precisely the public nested layout,
with their own lower-dimensional permutation field widths. -/
theorem cell_fields_spec {n q : ℕ} (j : Fin n)
    (f : KuhnCellFields (j.val + 1) q) (B : ℕ)
    (hB : SpernerKuhnNestedStateReadRAM.wordBound n q < B) :
    Spec B (fun σ => σ.vars "state.face" = j.val ∧
      σ.vars "kuhn.topDimension" = n ∧ σ.vars "kuhn.dimension" = j.val + 1 ∧
      σ.vars "kuhn.nbits" = n.size ∧ σ.vars "kuhn.qbits" = q.size ∧
      σ.vars "kuhn.dbits" = (j.val + 1).size ∧
      σ.arrs "kuhn.base" = baseValues f ∧ σ.arrs "kuhn.perm" = permValues f)
      cell
      (fun σ τ => τ.out = σ.out ++ bitWords
          (rawCellList j f (List.replicate (paddingLength n q (j.val + 1)) false)) ∧
        FieldsAgree context σ τ ∧ τ.arrs = σ.arrs ∧ τ.inp = σ.inp)
      (22 * n.size + (22 * q.size + 17) * (j.val + 2) +
        (22 * (j.val + 1).size + 17) * (j.val + 1) +
        22 * paddingLength n q (j.val + 1) + 100) := by
  have hdn : j.val + 1 ≤ n := by omega
  have hdsize : (j.val + 1).size ≤ n.size := Nat.size_le_size hdn
  obtain ⟨hn4,hq,hpower,hwidth,hpayload⟩ := SpernerKuhnNestedStateReadRAM.register_bounds hB
  have hn : n < B := by omega
  have hdim : j.val + 2 < B := by omega
  have hqpow : 2 ^ q.size < B := by
    have hmult : 2 ^ q.size + 1 ≤ (n + 1) * (2 ^ q.size + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    generalize (2 : ℕ) ^ (n.size + 1) = tags at hpayload
    omega
  have hdPow : 2 ^ (j.val + 1).size < B := by
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ))
      (show (j.val + 1).size ≤ n.size + 1 by omega)
    exact hpow.trans_lt hpower
  have hqwidth : q.size < B := (Lax109476Proofs.RationalSizeBounds.size_le_self q).trans_lt hq
  have hnwidth : n.size < B :=
    (Lax109476Proofs.RationalSizeBounds.size_le_self n).trans_lt hn
  have hdwidth : (j.val + 1).size < B := hdsize.trans_lt hnwidth
  have htwo : 2 < B := by omega
  have hpad : paddingLength n q (j.val + 1) < B := by
    unfold paddingLength
    unfold kuhnNestedWordBits at hwidth
    omega
  have payload : (j.val + 2) * q.size + (j.val + 1) * (j.val + 1).size ≤
      (n + 1) * q.size + n * n.size := by
    simpa only [kuhnCellWordBits] using (kuhnCellWordBits_le_nested (q := q) j)
  unfold kuhnNestedWordBits at hwidth
  have ht := spec_with_fields context
    (SpernerKuhnFixedWidthBitsRAM.program_spec j.val n.size B htwo
      (j.isLt.trans hn) hnwidth)
    (by intro x hx; simp only [context,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by decide)
  have hb := spec_with_fields context
    (SpernerKuhnFieldArrayWriteRAM.program_spec "kuhn.base" (baseValues f) q.size B
      htwo hqwidth (by simpa [baseValues] using hdim)
      (by intro x hx; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
          exact (f.base i).isLt.trans hqpow))
    (by intro x hx; simp only [context,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by decide)
  have hp := spec_with_fields context
    (SpernerKuhnFieldArrayWriteRAM.program_spec "kuhn.perm" (permValues f) (j.val + 1).size B
      htwo hdwidth (by simpa [permValues] using (show j.val + 1 < B by omega))
      (by intro x hx; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
          exact (f.perm i).isLt.trans hdPow))
    (by intro x hx; simp only [context,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by decide)
  have hz := spec_with_fields context
    (SpernerKuhnFixedWidthBitsRAM.program_spec 0 (paddingLength n q (j.val + 1)) B
      htwo (by omega) hpad)
    (by intro x hx; simp only [context,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by decide)
  have baseLen : (baseValues f).length = j.val + 2 := by simp [baseValues]
  have permLen : (permValues f).length = j.val + 1 := by simp [permValues]
  have fieldsOutput := congrArg
    (fun xs : List Bool => List.map bitWord xs ++ List.replicate (paddingLength n q (j.val + 1)) 0)
    (SpernerKuhnCellFieldReadRAM.fields_word f).symm
  simp only [baseLen] at hb
  simp only [permLen] at hp
  intro σ hσ
  unfold cell tag base perm padding paddingCount
  run_vcg [ht,hb,hp,hz]
  all_goals simp_all [FieldsAgree,context,rawCellList,
    paddingLength,kuhnCellWordBits,bits_zero,bitWords,bitWord,
    List.map_append,List.append_assoc]
  all_goals first
  | exact by simpa only [List.map_append, List.append_assoc, paddingLength, kuhnCellWordBits] using fieldsOutput
  | skip
  all_goals simp only [Nat.add_assoc, Nat.reduceAdd] at *
  all_goals omega

/-- For an accepted geometric candidate, the writer emits its exact public
canonical state word. -/
theorem cell_spec {n q : ℕ} (j : Fin n) (c : Cell (j.val + 1) q) (B : ℕ)
    (hB : SpernerKuhnNestedStateReadRAM.wordBound n q < B) :
    Spec B (fun σ => σ.vars "state.face" = j.val ∧
      σ.vars "kuhn.topDimension" = n ∧ σ.vars "kuhn.dimension" = j.val + 1 ∧
      σ.vars "kuhn.nbits" = n.size ∧ σ.vars "kuhn.qbits" = q.size ∧
      σ.vars "kuhn.dbits" = (j.val + 1).size ∧
      σ.arrs "kuhn.base" = List.ofFn c.base ∧
      σ.arrs "kuhn.perm" = List.ofFn (fun i => (c.perm i).val))
      cell
      (fun σ τ => τ.out = σ.out ++ bitWords (kuhnRecursiveStateToList (some ⟨j,c⟩)) ∧
        FieldsAgree context σ τ ∧ τ.arrs = σ.arrs ∧ τ.inp = σ.inp)
      (22 * n.size + (22 * q.size + 17) * (j.val + 2) +
        (22 * (j.val + 1).size + 17) * (j.val + 1) +
        22 * paddingLength n q (j.val + 1) + 100) := by
  have heq : rawCellList j (kuhnCellFields c)
      (List.replicate (paddingLength n q (j.val + 1)) false) =
        kuhnRecursiveStateToList (some ⟨j,c⟩) :=
    (raw_eq_canonical_iff j _ _ c).mpr ⟨rfl,rfl⟩
  rw [←heq]
  simpa [baseValues,permValues,kuhnCellFields] using
    cell_fields_spec j (kuhnCellFields c) B hB

end FairDivision.FE.SpernerKuhnNestedStateWriteRAM
