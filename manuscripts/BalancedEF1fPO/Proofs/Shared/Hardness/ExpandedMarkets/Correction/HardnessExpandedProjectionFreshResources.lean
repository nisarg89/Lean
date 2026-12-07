import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedProjectionFreshRAM
import ArithmeticPrograms.Machines.PolynomialBaseProgramTM2
import Lax109476Proofs.RationalSizeBounds
import Lax759944Proofs.Encoding
import Mathlib.Tactic

/-!
# Input-derived resources for the literal copied-allocation projection

The input contains the full expanded allocation matrix. Consequently
the number of terms in a source projection block is at most the input
word count. Summing those rational coordinates requires quadratically
many bits in the input length, and the complete matrix projection has
a fixed polynomial instruction bound even when n,k,T vary on the tape.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.ProjectionFreshResources

open ProjectionFreshInputRAM ProjectionFreshRAM
open Lax759944.BinaryWordEncoding
open Lax109476.RationalEncoding
open Lax109476Proofs.WordDecoding
open Lax109476Proofs.RationalSizeBounds
open Lax109476Proofs.RationalArithmeticBounds
open Polynomial

def readHeight (L : ℕ) := 2 ^ (L + 3)

noncomputable def operandWidthPolynomial : Polynomial ℕ := (X + 1) * (X + 5) + X + 5

noncomputable def dimensionPolynomial : Polynomial ℕ := X * X + 10 * X + 30

noncomputable def exponentPolynomial : Polynomial ℕ :=
  dimensionPolynomial ^ 2 + 8 * operandWidthPolynomial + 8 * X + 200

noncomputable def base (a : Input) := FairDivision.FE.PolynomialBaseProgramTM2.base exponentPolynomial (words a)

noncomputable def readerInstructionPolynomial : Polynomial ℕ :=
  52 + (2 + ((36 * (X + 4) + 115) * (X * X) + 24)) +
    (2 + ((36 * (X + 4) + 115) * (X * X) + 24)) +
    (2 + ((36 * (X + 4) + 115) * X + 24)) +
    2 + ((36 * (X + 4) + 115) * 2 + 24) + 46

noncomputable def cutoffInstructionPolynomial : Polynomial ℕ :=
  (36 * (X + 4) + 52) + 2 + (33 * X + 18) +
    (((72 * (X + 4) + 170 + 25) + 4) * X + 6)

noncomputable def projectionInstructionPolynomial : Polynomial ℕ :=
  let S := operandWidthPolynomial
  let sumCost := 6 + ((72 * S + 165 + 4) * X + 6)
  let entryCost := sumCost + (72 * S + 82) + 6
  30 + (36 * (X + 1) + 52) + 2 + (33 * (X * X) + 18) +
    (((entryCost + 20 + 31) + 4) * (X * X) + 6)

noncomputable def instructionPolynomial : Polynomial ℕ :=
  readerInstructionPolynomial + cutoffInstructionPolynomial +
    (51 * (X * X) + 6) + projectionInstructionPolynomial +
    (33 * X + 43) + 4 +
    (2 + 2 + (35 * (X * X) + 6) + (35 * (X * X) + 6) +
      2 + (35 * X + 6) + (35 * X + 6))

/-- Every projection dimension is charged to literal matrix coordinates. -/
theorem parameters (a : Input) :
    let L := bitSize (words a)
    a.n ≤ L ∧ a.k ≤ L ∧ a.T ≤ L + 1 ∧ agents a ≤ L ∧
      agents a * agents a ≤ L ∧ a.n * a.n ≤ L ∧
      ProjectionTermOrder.rows a.k a.T ≤ L ∧
      ProjectionTermOrder.count a.k a.T ≤ L ∧ Nat.size a.d ≤ L ∧
      (words a).length ≤ L := by
  dsimp
  let L := bitSize (words a)
  let A := agents a
  let inter := 2 * a.T - 1
  have hA : A = 2 * a.k * a.n + a.n * inter := rfl
  have hLength : (words a).length ≤ L := Lax759944Proofs.Encoding.length_le_bitSize (words a)
  have hExact : (words a).length = 10 + 3 * (a.n * a.n) + 3 * (A * A) + 3 * A := by
    simp [words, A, agents, encodeRows_length, encodeVector_length, encodeRational] <;> ring
  have hDense : 10 + 3 * (a.n * a.n) + 3 * (A * A) + 3 * A ≤ L := by
    rw [← hExact]
    exact hLength
  have hA2 : A * A ≤ L := by omega
  have hn2 : a.n * a.n ≤ L := by omega
  have hOriginalBound : 2 * a.k * a.n ≤ A := by omega
  have hInterBound : a.n * inter ≤ A := by omega
  have hkTwice : a.k ≤ 2 * a.k := by omega
  have hTwoK : 0 < 2 * a.k := by have := a.copiesPositive; omega
  have hNA : a.n ≤ A := (Nat.le_mul_of_pos_left a.n hTwoK).trans hOriginalBound
  have hKOriginal : a.k ≤ 2 * a.k * a.n :=
    hkTwice.trans (Nat.le_mul_of_pos_right (2 * a.k) a.sourcePositive)
  have hKA : a.k ≤ A := hKOriginal.trans hOriginalBound
  have hIInner : inter ≤ a.n * inter := Nat.le_mul_of_pos_left inter a.sourcePositive
  have hIA : inter ≤ A := hIInner.trans hInterBound
  have hAL : A ≤ L := (Nat.le_mul_self A).trans hA2
  have hRows : ProjectionTermOrder.rows a.k a.T ≤ A := by
    change a.k + inter ≤ A
    omega
  have hCount : ProjectionTermOrder.count a.k a.T ≤ L :=
    (Nat.mul_le_mul hKA hRows).trans hA2
  have hd : Nat.size a.d ≤ L :=
    Lax109476Proofs.WordSolverSize.member_size_le (xs := words a) (by simp [words])
  refine ⟨hNA.trans hAL, hKA.trans hAL, ?_, hAL, hA2, hn2,
    hRows.trans hAL, hCount, hd, hLength⟩
  have hIL : inter ≤ L := hIA.trans hAL
  dsimp [inter] at hIL
  omega

/-- All raw matrix, vector and scalar coordinate heights follow from
canonical rational numerator/denominator words. -/
theorem source_caps (a : Input) :
    let H := readHeight (bitSize (words a))
    1 ≤ H ∧ (∀ u ∈ words a, u ≤ H) ∧
      (∀ i g, Height (a.u i g) H) ∧ (∀ i g, Height (a.x i g) H) ∧
      (∀ g, Height (a.p g) H) ∧ Height a.bmax H ∧ Height a.rho H := by
  dsimp
  let H := readHeight (bitSize (words a))
  have hWords : ∀ u ∈ words a, u ≤ H := by
    intro u hu
    exact (Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one hu).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hSc := FairDivision.FE.rationalPareto_encodeVector_height (scalarVector a) H
    (by intro u hu; rw [scalarVector_words] at hu; exact hWords u (by simp [words, hu, List.mem_append]))
  exact ⟨Nat.one_le_pow (bitSize (words a) + 3) 2 (by decide), hWords,
    CommonLPFreshQueryResources.matrix_height _ (fun u hu => hWords u (by simp [words, hu])),
    CommonLPFreshQueryResources.matrix_height _ (fun u hu => hWords u (by simp [words, hu])),
    FairDivision.FE.rationalPareto_encodeVector_height _ H (fun u hu => hWords u (by simp [words, hu])),
    by simpa [scalarVector] using hSc 0, by simpa [scalarVector] using hSc 1⟩

/-- Both imported accumulator operands have an explicit quadratic bit cap. -/
theorem operand_width (a : Input) :
    let L := bitSize (words a)
    let H := readHeight L
    Nat.size (ProjectionSumRAM.operandHeight a.k a.T H) ≤ operandWidthPolynomial.eval L ∧
    Nat.size (ProjectionEntryRAM.operandHeight a.k a.T H) ≤ operandWidthPolynomial.eval L := by
  dsimp
  let L := bitSize (words a)
  let H := readHeight L
  let S := operandWidthPolynomial.eval L
  have hS : S = (L + 1) * (L + 5) + L + 5 := by simp [S, operandWidthPolynomial]
  have hH : Nat.size H = L + 4 := by simp [H, readHeight, Nat.size_pow]
  have hTwo : Nat.size 2 = 2 := by decide
  have h2H : Nat.size (2 * H) ≤ L + 6 := by
    have h := size_mul_le 2 H
    rw [hTwo, hH] at h
    omega
  have hCount : ProjectionTermOrder.count a.k a.T ≤ L := (parameters a).2.2.2.2.2.2.2.1
  have hPow := size_pow_le (2 * H) (ProjectionTermOrder.count a.k a.T)
  have hPowBound : Nat.size ((2 * H) ^ ProjectionTermOrder.count a.k a.T) ≤ S := by
    have hMul := Nat.mul_le_mul hCount h2H
    have hPolynomial : L * (L + 6) + 1 ≤ S := by rw [hS]; nlinarith
    exact hPow.trans ((Nat.add_le_add_right hMul 1).trans hPolynomial)
  have hK : Nat.size (a.k + 1) ≤ L + 1 :=
    (size_le_self _).trans (Nat.add_le_add_right (parameters a).2.1 1)
  have hSLinear : L + 4 ≤ S := by rw [hS]; omega
  change Nat.size (ProjectionSumRAM.operandHeight a.k a.T H) ≤ S ∧
    Nat.size (ProjectionEntryRAM.operandHeight a.k a.T H) ≤ S
  unfold ProjectionSumRAM.operandHeight ProjectionEntryRAM.operandHeight
  constructor
  · rcases le_total H ((2 * H) ^ ProjectionTermOrder.count a.k a.T) with h | h
    · rw [max_eq_right h]
      exact hPowBound
    · rw [max_eq_left h, hH]
      exact hSLinear
  · rcases le_total ((2 * H) ^ ProjectionTermOrder.count a.k a.T) (a.k + 1) with h | h
    · rw [max_eq_right h]
      exact hK.trans (by omega)
    · rw [max_eq_left h]
      exact hPowBound

/-- The output writer height also has a concrete input polynomial width. -/
theorem writer_width (a : Input) :
    let L := bitSize (words a)
    Nat.size (writerHeight a (readHeight L)) ≤
      2 * operandWidthPolynomial.eval L + 2 * L + 20 := by
  dsimp
  let L := bitSize (words a)
  let H := readHeight L
  let S := operandWidthPolynomial.eval L
  let W := 2 * S + 2 * L + 20
  have hH : Nat.size H = L + 4 := by simp [H, readHeight, Nat.size_pow]
  have hH2 := size_mul_le H H
  rw [hH] at hH2
  have hEntry := size_mul_le (ProjectionEntryRAM.operandHeight a.k a.T H)
    (ProjectionEntryRAM.operandHeight a.k a.T H)
  have hOperand : Nat.size (ProjectionEntryRAM.operandHeight a.k a.T H) ≤ S :=
    (operand_width a).2
  have hd : Nat.size a.d ≤ L := (parameters a).2.2.2.2.2.2.2.2.1
  have hCap := size_add_one_le (144 * a.d)
  have hMul := size_mul_le 144 a.d
  have hConst : Nat.size 144 = 8 := by decide
  rw [hConst] at hMul
  have size_max {x y : ℕ} (hx : Nat.size x ≤ W) (hy : Nat.size y ≤ W) :
      Nat.size (max x y) ≤ W := by
    rcases le_total x y with h | h
    · simpa only [max_eq_right h] using hy
    · simpa only [max_eq_left h] using hx
  change Nat.size (writerHeight a H) ≤ W
  unfold writerHeight ProjectionEntryRAM.entryHeight
  exact size_max (size_max (by rw [hH]; dsimp [W]; omega) (by dsimp [W]; omega))
    (size_max (by dsimp [W]; omega) (by dsimp [W]; omega))

set_option maxHeartbeats 700000 in
/-- All numerical hypotheses of the full initialized projection program. -/
theorem numeric (a : Input) :
    let H := readHeight (bitSize (words a))
    let B := base a
    1 ≤ H ∧ H < B ∧ HeaderBound a B ∧ (words a).length < B ∧
      (∀ u ∈ words a, u ≤ H) ∧
      ProjectionTermIndexRAM.DimensionBound a.n a.k a.T B ∧
      a.n * a.n + a.n + 1 < B ∧ ProjectionTermOrder.count a.k a.T < B ∧
      2 * a.T + 1 < B ∧ agents a + a.n + a.k + a.n * a.k + 1 < B ∧
      2 * H ^ 2 + 3 < B ∧ 2 * (H * H) ^ 2 + 3 < B ∧
      2 * (ProjectionSumRAM.operandHeight a.k a.T H) ^ 2 + 3 < B ∧
      2 * (ProjectionEntryRAM.operandHeight a.k a.T H) ^ 2 + 3 < B ∧
      writerHeight a H < B ∧ 144 < B := by
  dsimp
  let L := bitSize (words a)
  let H := readHeight L
  let S := operandWidthPolynomial.eval L
  let D := dimensionPolynomial.eval L
  let E := exponentPolynomial.eval L
  have hE : E = D ^ 2 + 8 * S + 8 * L + 200 := by simp [E, D, S, exponentPolynomial]
  have hD : D = L * L + 10 * L + 30 := by simp [D, dimensionPolynomial]
  have hParams : a.n ≤ L ∧ a.k ≤ L ∧ a.T ≤ L + 1 ∧ agents a ≤ L ∧
      agents a * agents a ≤ L ∧ a.n * a.n ≤ L ∧ ProjectionTermOrder.rows a.k a.T ≤ L ∧
      ProjectionTermOrder.count a.k a.T ≤ L ∧ Nat.size a.d ≤ L ∧ (words a).length ≤ L :=
    parameters a
  obtain ⟨hnL, hkL, hTL, hAL, hA2L, hn2L, hRowsL, hCountL, _, hLengthL⟩ := hParams
  obtain ⟨hH, hWords, _, _, _, _, _⟩ := source_caps a
  have hHsize : Nat.size H = L + 4 := by simp [H, readHeight, Nat.size_pow]
  have hSmall (z : ℕ) (hz : Nat.size z ≤ E) : z < base a :=
    (Nat.lt_size_self z).trans_le (Nat.pow_le_pow_right (by decide) hz)
  have hDimension (z : ℕ) (hz : z ≤ D) : z < base a := by
    apply hSmall
    have hSquare : D ≤ D ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
    exact (size_le_self _).trans (by omega)
  have hHeaderBudget : agents a * agents a + a.n * a.n + 2 * a.T +
      2 * a.k * a.n + agents a + a.n + a.k + 10 ≤ D := by
    have hOriginal : 2 * a.k * a.n ≤ agents a := by
      dsimp [agents, expandedAgentCount]
      omega
    rw [hD]
    omega
  have hProjectionBudget : agents a ^ 2 + agents a + a.n + a.k +
      ProjectionTermOrder.rows a.k a.T + 2 * a.n * a.k + 1 ≤ D := by
    have hOriginal : 2 * a.n * a.k ≤ agents a := by
      have h : 2 * a.n * a.k = 2 * a.k * a.n := by ring
      rw [h]
      dsimp [agents, expandedAgentCount]
      omega
    rw [hD, pow_two]
    omega
  have hArithmetic (z : ℕ) (hz : Nat.size z ≤ 2 * S + 2 * L + 10) :
      2 * z ^ 2 + 3 < base a := by
    have hPow := size_pow_le z 2
    have hMul := size_mul_le 2 (z ^ 2)
    have hAdd := size_add_le (2 * z ^ 2) 3
    have hTwo : Nat.size 2 = 2 := by decide
    have hThree : Nat.size 3 = 2 := by decide
    rw [hTwo] at hMul
    rw [hThree] at hAdd
    apply hSmall
    omega
  have hOps : Nat.size (ProjectionSumRAM.operandHeight a.k a.T H) ≤ S ∧
      Nat.size (ProjectionEntryRAM.operandHeight a.k a.T H) ≤ S := operand_width a
  have hWriter : Nat.size (writerHeight a H) ≤ 2 * S + 2 * L + 20 := writer_width a
  have hH2 := size_mul_le H H
  rw [hHsize] at hH2
  have hNK : a.n * a.k ≤ agents a := by
    have h : 2 * a.k * a.n ≤ agents a := by simp [agents, expandedAgentCount]
    rw [Nat.mul_comm a.n a.k]
    have hTwice : a.k * a.n ≤ 2 * a.k * a.n := by rw [Nat.mul_assoc]; omega
    exact hTwice.trans h
  have hConst : Nat.size 144 = 8 := by decide
  refine ⟨hH, hSmall _ (by rw [hHsize]; omega), ?_,
    hDimension _ (by rw [hD]; omega), hWords,
    ?_, hDimension _ (by rw [hD]; omega),
    hDimension _ (by rw [hD]; omega),
    hDimension _ (by rw [hD]; omega),
    hDimension _ (by rw [hD]; omega),
    hArithmetic H (by rw [hHsize]; omega),
    hArithmetic (H * H) (by omega),
    hArithmetic (ProjectionSumRAM.operandHeight a.k a.T H) (hOps.1.trans (by omega)),
    hArithmetic (ProjectionEntryRAM.operandHeight a.k a.T H) (hOps.2.trans (by omega)),
    hSmall (writerHeight a H) (hWriter.trans (by omega)), hSmall 144 (by rw [hConst]; omega)⟩
  · exact hDimension _ hHeaderBudget
  · exact hDimension _ hProjectionBudget

/-- No arithmetic or loop runtime hypothesis remains at this endpoint. -/
theorem cost_le (a : Input) :
    ProjectionFreshRAM.programCost a (readHeight (bitSize (words a))) ≤
      instructionPolynomial.eval (bitSize (words a)) := by
  let L := bitSize (words a)
  obtain ⟨hn, hk, _, hAgents, hA2, hn2, _, hCount, _, _⟩ := parameters a
  obtain ⟨hSumWidth, hEntryWidth⟩ := operand_width a
  have hH : Nat.size (readHeight L) = L + 4 := by simp [readHeight, Nat.size_pow]
  have hK : Nat.size (a.k + 1) ≤ L + 1 :=
    (size_le_self _).trans (Nat.add_le_add_right hk 1)
  simp only [ProjectionFreshRAM.programCost, ProjectionFreshInputRAM.programCost,
    SourceCutoffPriceVectorRAM.programCost, SourceCutoffPriceVectorRAM.bodyCost,
    NormalizedPriceEntryRAM.programCost,
    RetainedProjectionFromAllocationRAM.programCost,
    RetainedProjectionMatrixRAM.programCost, RetainedProjectionMatrixRAM.bodyCost,
    RetainedProjectionEntryRAM.programCost, ProjectionEntryRAM.programCost,
    ProjectionSumRAM.programCost, ProjectionSumRAM.bodyCost, metadataCost,
    FairDivision.FE.RationalSquareDataWriterRAM.cost,
    instructionPolynomial, readerInstructionPolynomial, cutoffInstructionPolynomial,
    projectionInstructionPolynomial, eval_add, eval_mul, eval_X, eval_one, eval_ofNat]
  rw [hH]
  gcongr

end FairDivision.FE.Hardness.ProjectionFreshResources
