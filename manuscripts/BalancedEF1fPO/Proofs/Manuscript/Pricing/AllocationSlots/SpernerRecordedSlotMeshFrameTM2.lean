import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotMeshFrameBounds
import BalancedEF1fPO.Proofs.Manuscript.Pricing.QuadraticProgram.Construction.SpernerUniformIntegerPreprocessTM2
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Witnesses.SparseExplicitMinorLayoutCore
import ArithmeticPrograms.LinearProgramming.LaxLengthResetPrelude
import ArithmeticPrograms.Machines.LaxCanonicalDomainRamTM2
import FairDivision.Computation.Optimization.Convexity.PolytimeDomainTransport
import ArithmeticPrograms.Machines.TM2HeterogeneousComposition
import Mathlib.Tactic

/-!
# Uniform finite machine from original valuations to the computed mesh

The first concrete source clears denominators, scans V and computes the
Pareto denominator D. The second source computes the common-label Gram mesh
while retaining the integerized table. Both are one fixed source over all
agent counts and item counts in the n<=m branch.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRecordedSlotMeshFrameTM2

open FairDivision.FE FairDivision.Optimization
open SpernerRecordedSlotMeshFrameRAM
open LaxLengthResetPrelude LaxCanonicalDomainRamTM2 FiniteTM2
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RationalSizeBounds
open Lax759944.BinaryWordEncoding Lax759944Proofs.RamToTM
open Polynomial

def framed : Com := .seq lengthReset program

def layout : Lax808846Proofs.Compile.Layout := Lax109476Proofs.RamAutomaticLayout.layout framed

noncomputable def W : Polynomial ℕ := C 1000000000000000000000000000000 * (X + C 1) ^ 32 +
  C (Lax109476Proofs.RamTransfer.layoutAllowance layout + 4)

noncomputable def sourceTime : Polynomial ℕ := C 1000000000000000000000000000000 * (X + C 1) ^ 32

noncomputable def T : Polynomial ℕ := C (layout.const + 1) * sourceTime + C (3 * layout.const + 1)

theorem word_width (a : Case) :
    (wordBound a).size + 1 + Lax109476Proofs.RamTransfer.layoutAllowance layout ≤
      W.eval (bitSize (inputWords a)) := by
  have h := source_width a
  have hR : 1 ≤ bitSize (inputWords a) + 1 := by omega
  have hp := Nat.pow_le_pow_right hR (by decide : 26 ≤ 32)
  have hwide := h.trans (Nat.mul_le_mul_left 10000000000000000000000 hp)
  have hunit : 1 ≤ (bitSize (inputWords a) + 1) ^ 32 := Nat.one_le_pow _ _ (by omega)
  simp only [W, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  omega

/-- The actual table-retaining mesh producer, with no external resource or
machine correctness premise. -/
theorem finitePolytime : FinitePolytime
    (fun a : Case => encode (inputWords a)) encode outputWords := by
  apply finitePolytime_of_bounded_runs inputWords outputWords framed layout wordBound
    (fun a => 3 + runCost a) (fun _ _ => 0) W T
    (Lax109476Proofs.RamAutomaticLayout.layout_ok framed)
  · intro a
    let v := (wordBound a).size + 1
    have hb : wordBound a ≤ 2 ^ v := (Nat.lt_size_self _).le.trans
      (Nat.pow_le_pow_right (by decide) (by dsimp [v]; omega))
    have hw : v + Lax109476Proofs.RamTransfer.layoutAllowance layout ≤ simulationWordWidth W (inputWords a) := by
      have h := word_width a
      have hmaj := polynomial_eval_le_simpleMajorant W (bitSize (inputWords a))
      dsimp [simulationWordWidth, v]
      omega
    exact sparseFE_layoutFits_of_base_le_pow layout (wordBound a) v _
      (by have h := (resources a).1; omega) (by dsimp [v]; omega) hb hw
  · intro a z hz
    have hzB : z < wordBound a := all_words_bounded a z (by simpa [List.cons_append] using hz)
    have hs := Nat.size_le_size hzB.le
    have hw := word_width a
    exact (Nat.lt_size_self z).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · intro a z hz
    apply all_words_bounded a z
    simpa only [List.cons_append, List.mem_cons, List.mem_append] using
      (show z = (inputWords a).length ∨ z ∈ inputWords a ∨ z ∈ outputWords a from
        (List.mem_cons.mp hz).imp_right Or.inl)
  · intro a
    obtain ⟨τ, hr, hout⟩ := program_run a
    have hreset := lengthReset_run (wordBound a) (fun _ => 0) (inputWords a)
      (by have h := (resources a).1; omega)
    exact ⟨τ, by simpa [framed, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hreset.seq hr, hout⟩
  · intro a
    have h := source_time a
    have hR : 1 ≤ bitSize (inputWords a) + 1 := by omega
    have hp := Nat.pow_le_pow_right hR (by decide : 26 ≤ 32)
    have ht := h.trans ((Nat.mul_le_mul_left 1000000000000000000000000 hp).trans
      (Nat.mul_le_mul_right _ (by decide : 1000000000000000000000000 ≤ 1000000000000000000000000000000)))
    simp only [T, sourceTime, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    calc
      _ = layout.const * runCost a + (3 * layout.const + 1) := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_succ _) ht) _

/-- End-to-end ordinary valuation→positive mesh, V,D and integer table.
All fields are computed by the two actual fixed source programs. -/
theorem original_finitePolytime : FinitePolytime
    (fun a : Case => encode (SpernerUniformIntegerPreprocessRAM.inputWords a))
    encode outputWords := by
  have hfirst : FinitePolytime
      (fun a : Case => encode (SpernerUniformIntegerPreprocessRAM.inputWords a))
      (fun a : Case => encode (inputWords a)) (id : Case → Case) := by
    apply PolytimeDomainTransport.finiteChangeOutput SpernerUniformIntegerPreprocessTM2.finitePolytime
    intro a
    rfl
  simpa only [Function.comp_id] using TM2HeterogeneousComposition.finite_comp hfirst finitePolytime

end FairDivision.FE.SpernerRecordedSlotMeshFrameTM2
