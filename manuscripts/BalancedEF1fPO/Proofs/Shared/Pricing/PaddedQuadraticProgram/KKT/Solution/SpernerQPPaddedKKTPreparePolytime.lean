import ArithmeticPrograms.RAM.FiniteRamToTM
import ArithmeticPrograms.Machines.LaxFiniteSubstitution
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTPrepareCostPolynomial
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTPrepareRawBits
import Lax109476Proofs.RamAutomaticLayout
import Lax109476Proofs.RamTransfer
import Lax759944Proofs.ForwardRamToTM
import Mathlib.Tactic

/-!
# Axiom-free RAM and TM polynomial time for the FE padded-LP preprocessor

One fixed IMP+ command processes every physical query word list. The
conditional reader cost covers malformed words, the zero-scale mask
branch covers zero denominator caps, and the register-dimension writer
emits the canonical exact-LP input. The pinned proved RAM-to-TM transfer
then yields function-level polynomial time.


-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace FairDivision.FE.SpernerQPPaddedKKTPreparePolytime

open FairDivision.FE
open FairDivision.FE.SpernerQPPaddedKKTPrepareCommandRAM
open FairDivision.FE.SpernerQPPaddedKKTPrepareCostPolynomial
open FairDivision.FE.SpernerQPPaddedKKTPrepareValueBoundPolynomial
open Lax808846Proofs.Imp Lax808846Proofs.Transfer
open Lax759944.BinaryWordEncoding Lax759944.RamPolytime
open Polynomial

private theorem lpPolynomial_eval (L : ℕ) :
    spernerQPPaddedKKTQueryLPBitPolynomial.eval L =
      spernerQPPaddedKKTQueryLPBitCap L := by
  simp [spernerQPPaddedKKTQueryLPBitPolynomial,
    spernerQPPaddedKKTQueryLPBitCap,
    spernerQPPaddedKKTRowCount,
    spernerQPPaddedKKTSplitCount, spernerQPRowCount,
    eval_add, eval_mul, eval_pow, eval_C, eval_X]
  ring

noncomputable def wordPolynomial : Polynomial ℕ :=
  C 10 + C 128 * (X + C 4) +
    spernerQPPaddedKKTQueryLPBitPolynomial

theorem wordPolynomial_eval (L : ℕ) :
    wordPolynomial.eval L =
      10 + width L + spernerQPPaddedKKTQueryLPBitCap L := by
  simp [wordPolynomial, width, lpPolynomial_eval]

theorem wordPolynomial_positive (xs : List ℕ) :
    0 < wordPolynomial.eval (bitSize xs) := by
  rw [wordPolynomial_eval]
  omega

theorem input_output_fits (xs : List ℕ) :
    FitsInWords (wordPolynomial.eval (bitSize xs))
      ((xs.length :: xs) ++ spernerQPPaddedKKTPrepareWords xs) := by
  let L := bitSize xs
  have hinputLength : xs.length ≤ L :=
    Lax109476Proofs.WordSolverSize.length_le_bitSize xs
  have houtput := spernerQPPaddedKKTPrepareWords_bitSize_le xs
  intro v hv
  have hsize : v.size ≤
      10 + width L + spernerQPPaddedKKTQueryLPBitCap L := by
    dsimp only [L,width]
    rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · have hh := Lax109476Proofs.RationalSizeBounds.size_le_self xs.length
        omega
      · have hh := Lax109476Proofs.WordSolverSize.member_size_le hv
        omega
    · have hh := Lax109476Proofs.WordSolverSize.member_size_le hv
      omega
  rw [wordPolynomial_eval]
  exact Nat.size_le.mp hsize

theorem prepareWords_ramPolytime :
    RamPolytime spernerQPPaddedKKTPrepareWords := by
  let c := prepareWordsCommand
  let layout := Lax109476Proofs.RamAutomaticLayout.layout c
  apply Lax109476Proofs.RamTransfer.ramPolytime_of_solves
    layout c spernerQPPaddedKKTPrepareWords
    wordPolynomial costPolynomial
  · exact wordPolynomial_positive
  · exact input_output_fits
  · refine ⟨Lax109476Proofs.RamAutomaticLayout.layout_ok c, ?_, ?_⟩
    · rintro tape ⟨xs, rfl⟩
      intro v hv
      simp only [List.tail_cons]
      exact input_output_fits xs v
        (List.mem_append_left _ hv)
    · rintro tape ⟨xs, rfl⟩
      let L := bitSize xs
      let W := wordPolynomial.eval L
      let B := 2 ^ W
      have hwidth : width L ≤ W := by
        dsimp only [W]
        rw [wordPolynomial_eval]
        omega
      have hreader :
          100 * (2 ^ L + 4) ^ 2 < B := by
        have h := reader_guard_lt_wordBound xs
        exact h.trans_le
          (Nat.pow_le_pow_right (by decide) hwidth)
      have hprep : ∀ q : SpernerQPPaddedKKTQuery,
          decodeSpernerQPPaddedKKTQuery xs = some q →
          SpernerQPPaddedKKTPrepareExplicitBoundDynamicRAM.valueBound xs q < B := by
        intro q hq
        have h := valueBound_lt_wordBound xs q hq
        exact h.trans_le
          (Nat.pow_le_pow_right (by decide) hwidth)
      obtain ⟨τ, hr, hout⟩ := total_run xs B hreader hprep
      refine ⟨SpernerQPPaddedKKTRawAllocation.rawExtent xs,
        τ, ?_, hout⟩
      simp only [List.tail_cons]
      rw [costPolynomial_eval]
      exact hr.mono (totalCost_le_polynomial xs)

theorem prepareWords_finiteTuringPolytime :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      Lax759944.BinaryWordEncoding.encode
      Lax759944.BinaryWordEncoding.encode
      spernerQPPaddedKKTPrepareWords :=
  FairDivision.Optimization.FiniteRamToTM.of_ramPolytime
    prepareWords_ramPolytime

theorem prepareWords_turingPolytime :
    Lax218471.PolynomialTime.Polytime
      Lax759944.BinaryWordEncoding.encode
      Lax759944.BinaryWordEncoding.encode
      spernerQPPaddedKKTPrepareWords := by
  exact (prepareWords_finiteTuringPolytime).toPolytime

end FairDivision.FE.SpernerQPPaddedKKTPreparePolytime
