import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPhysicalArrayCapacities
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryInputSize
import Mathlib.Tactic

/-!
# Polynomial capacities of the physical StrongSperner source banks

Every physical bank is initialized with zeros.  Its capacity must be
charged by the eventual RAM-to-machine transfer, even though only the
fixed program writes the bank's contents.  The following bound covers
all raw, threshold, decoder, corrected-label, parallel, root,
preliminary, sorter, feedback, and sorting-stack arrays together.

This is
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPhysicalCapacityPolynomial

open StrongSpernerPhysicalArrayCapacities
open StrongSpernerPaperSourceSize
open StrongSpernerBitonicTaskFuel
open StrongSpernerUnaryInputCodec

/-- An explicit polynomial envelope for any one physical bank.
Extra additive terms keep the decoder and schedule capacities visible
rather than hiding them inside the final circuit size. -/
def physicalBankPolynomial (N M gates : ℕ) : ℕ :=
  let K := paperCopyCount N M
  let label := N * (10 * (M + 1) ^ 2 + 4) + gates
  rawGateBudget N M gates +
    10 * (M + 1) ^ 2 +
    label + K * label +
    N * M + N + gates + K +
    K * (N * M) + K ^ 3 +
    (6 * (K + 1) ^ 2 + 2) + 1

set_option maxHeartbeats 1000000 in
/-- All allocated physical arrays have polynomially bounded capacity.
This statement is uniform in the array name, including unused names,
whose capacity is zero. -/
theorem physicalArrayCapacity_le_parameterPolynomial
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (a : String) :
    physicalArrayCapacity C (paperPurifyGates N M) a ≤
      physicalBankPolynomial N M gates := by
  let q := paperPurifyGates N M
  let K := paperCopyCount N M
  let label := N * (10 * (M + 1) ^ 2 + 4) + gates
  have hqK : q + 1 = K :=
    paperPurifyGates_add_one N M hN hM
  have hq : q ≤ K := by omega
  have hdecoder : unaryDecoderGates M ≤
      10 * (M + 1) ^ 2 := unaryDecoderGates_le M
  have hthreshold : unaryDecoderThresholdGates M ≤
      10 * (M + 1) ^ 2 := by
    have hfull : unaryDecoderThresholdGates M ≤
        unaryDecoderGates M := by
      dsimp [unaryDecoderGates]
      omega
    omega
  have hlabel : C.correctedUnaryGates ≤ label :=
    correctedUnaryGates_le C
  have hparallel : (q + 1) * C.correctedUnaryGates ≤
      K * label := by
    rw [hqK]
    exact Nat.mul_le_mul_left K hlabel
  have hsize : Nat.size M ≤ M :=
    Lax109476Proofs.RationalSizeBounds.size_le_self M
  have hmap : N * Nat.size M ≤ N * M :=
    Nat.mul_le_mul_left N hsize
  have hraw : rawGateCount C ≤ rawGateBudget N M gates :=
    rawGateCount_le_budget C hN hM
  have hfinal : C.labelStageGates q +
      (N * paperSorterSteps (q + 1)) * 5 ≤
      rawGateBudget N M gates := by
    simpa [rawGateCount, q] using hraw
  have hbase : C.labelStageGates q ≤
      rawGateBudget N M gates := by omega
  have hroot : (11 + (N * M) * 2) + (N * M) * q ≤
      rawGateBudget N M gates := by
    dsimp [StrongSpernerCircuit.labelStageGates] at hbase
    omega
  have hinput : (q + 1) * (N * M) = K * (N * M) := by
    rw [hqK]
  have hsort : paperSorterSteps (q + 1) ≤ K ^ 3 := by
    rw [hqK]
    exact paperBitonicSteps_length_le_cube K
  have hstack : sortNodes (Nat.clog 2 (q + 1)) ≤
      6 * (K + 1) ^ 2 + 2 := by
    rw [hqK]
    exact sortNodes_clog_poly K
  change physicalArrayCapacity C q a ≤ _
  unfold physicalArrayCapacity
  dsimp [physicalBankPolynomial]
  change _ ≤ rawGateBudget N M gates +
    10 * (M + 1) ^ 2 + label + K * label +
    N * M + N + gates + K + K * (N * M) +
    K ^ 3 + (6 * (K + 1) ^ 2 + 2) + 1
  have conditionalBound (test : Prop) [Decidable test] {yes no bound : ℕ}
      (hy : yes ≤ bound) (hn : no ≤ bound) : (if test then yes else no) ≤ bound := by
    split <;> assumption
  repeat' apply conditionalBound
  all_goals omega

/-- Increasing the unary dimension envelope increases the capacity
polynomial. -/
theorem physicalBankPolynomial_mono
    {N M gates L : ℕ}
    (hN : N ≤ L) (hM : M ≤ L) (hg : gates ≤ L) :
    physicalBankPolynomial N M gates ≤
      physicalBankPolynomial L L L := by
  have hCopy : paperCopyCount N M ≤ paperCopyCount L L := by
    unfold paperCopyCount
    gcongr
  have hRaw := rawGateBudget_mono hN hM hg
  simp only [physicalBankPolynomial]
  gcongr <;> assumption

/-- No physical bank capacity grows faster than a fixed polynomial in
the actual unary public circuit word length. -/
theorem physicalArrayCapacity_le_inputPolynomial
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (a : String) :
    physicalArrayCapacity C (paperPurifyGates N M) a ≤
      physicalBankPolynomial
        (strongSpernerCircuitBits C).length
        (strongSpernerCircuitBits C).length
        (strongSpernerCircuitBits C).length := by
  let L := (strongSpernerCircuitBits C).length
  have hd := dimensions_le_word_length C
  exact (physicalArrayCapacity_le_parameterPolynomial
    C hN hM a).trans
      (physicalBankPolynomial_mono
        (show N ≤ L by omega)
        (show M ≤ L by omega)
        (show gates ≤ L by omega))

end StrongSpernerPhysicalCapacityPolynomial
end FairDivision.FE.Hardness
