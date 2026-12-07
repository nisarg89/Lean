import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.SpernerLemmas.SpernerKuhnNestedWordListLayout
import Mathlib.Tactic

/-!
# Literal nested-state input through source/tag dispatch

These are execution theorems for the fixed complete reader, including its
actual first tape read and internal width computations. In the cell case
the returned success bit is identified with the public list decoder. The
source case checks all remaining bits, and the invalid-tag case rejects
without decoding any payload array.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 1200000

namespace FairDivision.FE.SpernerKuhnNestedStateReadAgreement

open FairDivision.FE CRNT.Analysis.SpernerN
open Hardness.LiteralBitEmitterRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open SpernerKuhnNestedStateReadRAM SpernerKuhnNestedWordListLayout
open SpernerKuhnNestedCellPayloadRAM SpernerKuhnCellFieldReadRAM
open SpernerKuhnFixedWidthBitsRAM

/-- Full source flag dispatch, including malformed nonzero source padding. -/
theorem dispatch_source_spec (n q B : ℕ) (rest : List Bool) (tail : List ℕ)
    (hlen : rest.length = kuhnNestedWordBits n q - 1)
    (hB : wordBound n q < B) :
    Spec B (fun σ => σ.vars "kuhn.topDimension" = n ∧ σ.vars "kuhn.qbits" = q.size ∧
      σ.vars "kuhn.nbits" = n.size ∧ σ.inp = bitWords (true :: rest) ++ tail)
      dispatch
      (fun σ τ => τ.vars "state.valid" = (if rest.all Bool.not then 1 else 0) ∧
        τ.vars "state.isSource" = 1 ∧ τ.inp = tail ∧
        τ.out = σ.out ∧ τ.arrs = σ.arrs)
      (18 * rest.length + 35) := by
  have hs := Lax109476Proofs.RamFrame.spec_with_fields ["state.isSource"]
    (source_spec n q B rest tail hlen hB)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst x; decide) (by decide)
  have hcell : Spec B (fun _ => False) cell (fun _ _ => False) 0 := by
    intro _ h
    exact h.elim
  have floor : 512 ≤ wordBound n q := by
    unfold wordBound
    exact Nat.le_add_left 512 _
  intro σ hσ
  unfold dispatch
  run_vcg [hs, hcell]
  all_goals simp_all [bitWords,bitWord,Lax109476Proofs.RamFrame.FieldsAgree]
  all_goals try omega

/-- Literal false source flag and a valid tag. The fields and padding may
both be invalid, and their exact acceptance bits are retained. -/
theorem dispatch_cell_spec {n q : ℕ} (j : Fin n)
    (f : KuhnCellFields (j.val + 1) q) (padding : List Bool) (tail : List ℕ) (B : ℕ)
    (hp : padding.length = paddingLength n q (j.val + 1))
    (hB : wordBound n q < B) :
    Spec B (fun σ => σ.vars "kuhn.topDimension" = n ∧ σ.vars "kuhn.q" = q ∧
      σ.vars "kuhn.qbits" = q.size ∧ σ.vars "kuhn.nbits" = n.size ∧
      σ.arrs "kuhn.base" = List.replicate (j.val + 2) 0 ∧
      σ.arrs "kuhn.perm" = List.replicate (j.val + 1) 0 ∧
      (σ.arrs "kuhn.inverse").length = j.val + 1 ∧
      σ.inp = bitWords (rawCellList j f padding) ++ tail)
      dispatch
      (fun σ τ => τ.vars "state.valid" =
          (if (kuhnRecursiveStateFromList? n q (rawCellList j f padding)).isSome then 1 else 0) ∧
        τ.vars "state.isSource" = 0 ∧ τ.vars "state.face" = j.val ∧
        τ.vars "kuhn.dimension" = j.val + 1 ∧
        τ.arrs "kuhn.base" = baseValues f ∧ τ.arrs "kuhn.perm" = permValues f ∧
        τ.inp = tail ∧ τ.out = σ.out)
      (700 * (n + 1) ^ 2 + 100 * (n + 1) * (q.size + n.size + 1) +
        20 * kuhnNestedWordBits n q + 305) := by
  have hc := Lax109476Proofs.RamFrame.spec_with_write_frame ["state.isSource"]
    (valid_tag_spec j f padding tail B hp hB)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst x; decide)
  have hsource : Spec B (fun _ => False) source (fun _ _ => False) 0 := by
    intro _ h
    exact h.elim
  have floor : 512 ≤ wordBound n q := by
    unfold wordBound
    exact Nat.le_add_left 512 _
  intro σ hσ
  unfold dispatch
  run_vcg [hc, hsource]
  all_goals simp_all [rawCellList,bitWords,bitWord,List.map_append,List.append_assoc,
    Lax109476Proofs.RamFrame.FieldsAgree]
  all_goals try omega
  have spelling : false :: (bits j.val n.size ++ (eolWordToList (kuhnCellFieldsWord f) ++ padding)) =
      rawCellList j f padding := by simp [rawCellList, List.append_assoc]
  simp [spelling, decode_raw_success_iff j f padding hp]

/-- Widths are computed by the complete reader; the caller supplies no
precomputed bit-length register. -/
theorem program_cell_spec {n q : ℕ} (j : Fin n)
    (f : KuhnCellFields (j.val + 1) q) (padding : List Bool) (tail : List ℕ) (B : ℕ)
    (hp : padding.length = paddingLength n q (j.val + 1))
    (hB : wordBound n q < B) :
    Spec B (fun σ => σ.vars "kuhn.topDimension" = n ∧ σ.vars "kuhn.q" = q ∧
      σ.arrs "kuhn.base" = List.replicate (j.val + 2) 0 ∧
      σ.arrs "kuhn.perm" = List.replicate (j.val + 1) 0 ∧
      (σ.arrs "kuhn.inverse").length = j.val + 1 ∧
      σ.inp = bitWords (rawCellList j f padding) ++ tail)
      SpernerKuhnNestedStateReadRAM.program
      (fun σ τ => τ.vars "state.valid" =
          (if (kuhnRecursiveStateFromList? n q (rawCellList j f padding)).isSome then 1 else 0) ∧
        τ.vars "state.isSource" = 0 ∧ τ.vars "state.face" = j.val ∧
        τ.vars "kuhn.dimension" = j.val + 1 ∧
        τ.arrs "kuhn.base" = baseValues f ∧ τ.arrs "kuhn.perm" = permValues f ∧
        τ.inp = tail ∧ τ.out = σ.out)
      (700 * (n + 1) ^ 2 + 112 * (n + 1) * (q.size + n.size + 1) +
        20 * kuhnNestedWordBits n q + 330) := by
  have budget := Nat.mul_le_mul_right (q.size + n.size + 1) (show 12 ≤ 12 * (n + 1) by omega)
  have widthsCost : 12 * q.size + 12 * n.size ≤ 12 * (n + 1) * (q.size + n.size + 1) := by omega
  intro σ ⟨hn, hq, hbase, hperm, hinverse, hinput⟩
  obtain ⟨ρ, wr, hqb, hnb, hnρ, hqρ, arr, inp, out⟩ := widths_spec n q B hB σ ⟨hn,hq⟩
  obtain ⟨τ, dr, valid, isSource, face, dim, base, perm, tape, output⟩ :=
    dispatch_cell_spec j f padding tail B hp hB ρ
      ⟨hnρ, hqρ, hqb, hnb, by simpa only [arr] using hbase,
        by simpa only [arr] using hperm, by simpa only [arr] using hinverse, inp.trans hinput⟩
  refine ⟨τ, (wr.seq dr).mono ?_, valid, isSource, face, dim, base, perm, tape, output.trans out⟩
  have sum : 100 * (n + 1) * (q.size + n.size + 1) +
      12 * (n + 1) * (q.size + n.size + 1) = 112 * (n + 1) * (q.size + n.size + 1) := by ring
  omega

/-- Complete source branch with internally computed widths. -/
theorem program_source_spec (n q B : ℕ) (rest : List Bool) (tail : List ℕ)
    (hlen : rest.length = kuhnNestedWordBits n q - 1)
    (hB : wordBound n q < B) :
    Spec B (fun σ => σ.vars "kuhn.topDimension" = n ∧ σ.vars "kuhn.q" = q ∧
      σ.inp = bitWords (true :: rest) ++ tail)
      SpernerKuhnNestedStateReadRAM.program
      (fun σ τ => τ.vars "state.valid" = (if rest.all Bool.not then 1 else 0) ∧
        τ.vars "state.isSource" = 1 ∧ τ.inp = tail ∧
        τ.out = σ.out ∧ τ.arrs = σ.arrs)
      (12 * q.size + 12 * n.size + 18 * rest.length + 55) := by
  have hw := widths_spec n q B hB
  have hs := dispatch_source_spec n q B rest tail hlen hB
  intro σ hσ
  unfold SpernerKuhnNestedStateReadRAM.program
  run_vcg [hw,hs]
  all_goals simp_all
  all_goals omega

/-- The reader's source success criterion is exactly canonical source
spelling, including the source flag itself. -/
theorem source_success_iff (n q : ℕ) (rest : List Bool)
    (hlen : rest.length = kuhnNestedWordBits n q - 1) :
    rest.all Bool.not = true ↔
      true :: rest = kuhnRecursiveStateToList (none : KuhnRecursiveState n q) := by
  rw [source_toList]
  simpa [hlen] using SpernerKuhnZeroPaddingRAM.all_not_iff rest

end FairDivision.FE.SpernerKuhnNestedStateReadAgreement
