import BalancedEF1fPO.Proofs.Shared.Hardness.DivisibleMarkets.HardnessDivisibleRecoveryData
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedFixedScaleRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalValueOrdinaryTM2
import FairDivision.Computation.Optimization.Convexity.TypedContextCall

/-! Actual ordinary source-table/fractional-allocation recovery. Source
utilities are expanded by the shared real producer; the actual original
fractional allocation enters the common-gain LP directly. Minimal prices,
normalization and both recovery LPs are exactly the shared implementation. -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.DivisibleRecoveryTM2

open FairDivision.Optimization FiniteTM2 NaturalWordFrame
open DivisibleRecoveryData DivisibleRecoveryData.Robust FixedCopiedRecoveryFrames
open Lax759944.BinaryWordEncoding Lax109476.RationalEncoding Lax109476Proofs.WordDecoding

noncomputable def valueWords (ζ:ℚ) (a:RobustInput ζ):List ℕ:=
  expandedFixedAgentCount ζ a.source.n::encodeRows
    (expandedSquareValueRatExplicit (k := ComputedFixedRecovery.copies ζ a.source.n)
      (T := expandedRationalInterpolation ζ) (d := expandedRationalDimension ζ) a.source.u)

noncomputable def priceWords (ζ:ℚ) (a:RobustInput ζ):List ℕ:=
  ActualCommonPricesTM2.answerWords (ActualExpandedRecoveryData.common (mathInput ζ a))

def originalLengthExpr (ζ:ℚ):NaturalWordFrame.Expr:=.add sourceLengthExpr (matrixLengthExpr ζ)

def commonPlan (ζ:ℚ):Plan:=[.emitWord (agentsExpr ζ),
  .emitSlice (.add (originalLengthExpr ζ) (.literal 1)) (matrixLengthExpr ζ),
  .emitSlice sourceLengthExpr (matrixLengthExpr ζ)]

def projectionPlan (ζ:ℚ):Plan:=[.emitWord nExpr,.emitWord (kExpr ζ),
  .emitWord (.literal (expandedRationalInterpolation ζ)),.emitWord (.literal (expandedRationalDimension ζ)),
  .emitSlice (.literal 1) (.mul (.literal 3) (square nExpr)),
  .emitSlice (.add (.add (originalLengthExpr ζ) (.literal 1)) (matrixLengthExpr ζ))
    (.add (matrixLengthExpr ζ) (.add (.mul (.literal 3) (agentsExpr ζ)) (.literal 3)))]++
  literals (encodeRational (expandedRationalRho ζ))

private theorem slice_exact (pre middle post : List ℕ) (start count : ℕ)
    (hs : start = pre.length) (hc : count = middle.length) :
    (((pre ++ middle) ++ post).drop start).take count = middle := by
  subst start
  subst count
  simp [List.append_assoc]

private theorem words_length (ζ : ℚ) (a : RobustInput ζ) :
    (words ζ a).length = 1 + 3 * (a.source.n * a.source.n) +
      3 * (expandedFixedAgentCount ζ a.source.n * expandedFixedAgentCount ζ a.source.n) := by
  simp [words, encodeRows_length, Nat.mul_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem values_length (ζ : ℚ) (a : RobustInput ζ) :
    (valueWords ζ a).length = 1 +
      3 * (expandedFixedAgentCount ζ a.source.n * expandedFixedAgentCount ζ a.source.n) := by
  simp [valueWords, encodeRows_length, expandedFixedAgentCount, Nat.add_comm, Nat.mul_assoc]

private theorem counts (ζ : ℚ) (a : RobustInput ζ) (xs : List ℕ) (h : xs.getD 0 0 = a.source.n) :
    (agentsExpr ζ).eval xs = expandedFixedAgentCount ζ a.source.n ∧
    sourceLengthExpr.eval xs = 1 + 3 * (a.source.n * a.source.n) ∧
    (matrixLengthExpr ζ).eval xs =
      3 * (expandedFixedAgentCount ζ a.source.n * expandedFixedAgentCount ζ a.source.n) ∧
    (originalLengthExpr ζ).eval xs = (words ζ a).length := by
  obtain ⟨_, hA, _, hU, _, hM⟩ := FixedCopiedRecoveryFrames.counts_eval ζ a.source.n xs h
  exact ⟨hA, hU, hM, by simp only [originalLengthExpr, Expr.eval, hU, hM, words_length]⟩

theorem values_finitePolytime {ζ : ℚ} (hζ : 0 < ζ) : FinitePolytime
    (fun a : RobustInput ζ => encode (words ζ a)) encode (valueWords ζ) := by
  have hp : FinitePolytime (fun a : RobustInput ζ => encode (words ζ a))
      (fun a : ExpandedRationalValueFreshTM2.Source => encode (ExpandedRationalValueOrdinaryTM2.words a))
      RobustInput.source := by
    apply NaturalWordFrame.finitePolytime_of_valid (words ζ) ExpandedRationalValueOrdinaryTM2.words
      RobustInput.source FixedCopiedRecoveryFrames.sourcePlan
    · intro a
      obtain ⟨_, hU, _, _⟩ := counts ζ a (words ζ a) (by simp [words])
      simp only [FixedCopiedRecoveryFrames.sourcePlan, valid_cons, valid_nil, Piece.Valid,
        Expr.eval, zero_add, and_true, hU, words_length]
      omega
    · intro a
      obtain ⟨_, hU, _, _⟩ := counts ζ a (words ζ a) (by simp [words])
      let pre := ExpandedRationalValueOrdinaryTM2.words a.source
      have hpre : pre.length = 1 + 3 * (a.source.n * a.source.n) := by
        simp [pre, ExpandedRationalValueOrdinaryTM2.words, encodeRows_length, Nat.add_comm, Nat.mul_assoc]
      simp only [FixedCopiedRecoveryFrames.sourcePlan, output_cons, output_nil, Piece.output,
        Expr.eval, List.drop_zero, List.append_nil, hU, ← hpre]
      change (pre ++ encodeRows a.allocation).take pre.length = pre
      simp
  have h := LaxFiniteSubstitution.comp hp
    (ExpandedRationalValueOrdinaryTM2.ordinary_values_finiteTuringPolytime
      (expandedRationalDimension ζ) (expandedRationalInterpolation ζ) (expandedRationalCopyCoefficient ζ)
      (expandedRationalDimension_spec hζ).1 (expandedRationalInterpolation_pos ζ))
  exact PolytimeDomainTransport.finiteChangeOutput h (fun _ => rfl)

theorem prices_finitePolytime {ζ : ℚ} (hζ : 0 < ζ) : FinitePolytime
    (fun a : RobustInput ζ => encode (words ζ a)) encode (priceWords ζ) := by
  have hr := TypedContextCall.finitePolytime_words (words ζ) (valueWords ζ) (values_finitePolytime hζ)
  have hp : FinitePolytime (fun a : RobustInput ζ => encode (words ζ a ++ valueWords ζ a))
      (fun a : ActualCommonDualTM2.Input => encode (ActualCommonDualTM2.inputWords a))
      (fun a => ActualExpandedRecoveryData.common (mathInput ζ a)) := by
    apply NaturalWordFrame.finitePolytime_of_valid _ _ _ (commonPlan ζ)
    · intro a
      obtain ⟨_, hU, hM, hOrig⟩ := counts ζ a (words ζ a ++ valueWords ζ a) (by simp [words])
      simp only [commonPlan, valid_cons, valid_nil, Piece.Valid, Expr.eval, hU, hM, hOrig,
        List.length_append, values_length, words_length, and_true, true_and]
      omega
    · intro a
      let A := expandedFixedAgentCount ζ a.source.n
      let u := ExpandedRationalValueOrdinaryTM2.words a.source
      let w := encodeRows (expandedSquareValueRatExplicit (k := ComputedFixedRecovery.copies ζ a.source.n)
        (T := expandedRationalInterpolation ζ) (d := expandedRationalDimension ζ) a.source.u)
      let x := encodeRows a.allocation
      let xs := words ζ a ++ valueWords ζ a
      obtain ⟨hA, hU, hM, hOrig⟩ := counts ζ a xs (by simp [xs, words])
      have hu : u.length = 1 + 3 * (a.source.n * a.source.n) := by
        simp [u, ExpandedRationalValueOrdinaryTM2.words, encodeRows_length, Nat.add_comm, Nat.mul_assoc]
      have hw : w.length = 3 * (A * A) := by
        simp [w, A, encodeRows_length, expandedFixedAgentCount, Nat.mul_assoc]
      have hx : x.length = 3 * (A * A) := by simp [x, A, encodeRows_length, Nat.mul_assoc]
      have hsW : (originalLengthExpr ζ).eval xs + 1 = (words ζ a ++ [A]).length := by
        simp only [hOrig, List.length_append, List.length_singleton]
      have hSliceW : (xs.drop ((originalLengthExpr ζ).eval xs + 1)).take
          ((matrixLengthExpr ζ).eval xs) = w := by
        simpa only [xs, valueWords, A, w, List.append_nil, List.append_assoc,
          List.cons_append, List.nil_append] using
          slice_exact (words ζ a ++ [A]) w [] _ _ hsW (hM.trans hw.symm)
      have hSliceX : (xs.drop (sourceLengthExpr.eval xs)).take ((matrixLengthExpr ζ).eval xs) = x := by
        simpa only [xs, u, x, words, ExpandedRationalValueOrdinaryTM2.words,
          List.cons_append, List.append_assoc] using
          slice_exact u x (valueWords ζ a) _ _ (hU.trans hu.symm) (hM.trans hx.symm)
      change output (commonPlan ζ) xs = A :: (w ++ x)
      simp only [commonPlan, output_cons, output_nil, Piece.output, Expr.eval, hA,
        hSliceW, hSliceX, List.cons_append, List.nil_append, List.append_nil, A]
  change FinitePolytime (fun a : RobustInput ζ => encode (words ζ a)) encode
    (fun a => ActualCommonPricesTM2.answerWords (ActualExpandedRecoveryData.common (mathInput ζ a)))
  have result := LaxFiniteSubstitution.comp (LaxFiniteSubstitution.comp hr hp)
    ActualCommonPricesTM2.actual_prices_finiteTuringPolytime
  exact result

private theorem priceWords_layout (ζ : ℚ) (a : RobustInput ζ) :
    priceWords ζ a = valueWords ζ a ++ encodeRows a.allocation ++
      encodeVector (ActualExpandedRecoveryData.projection (mathInput ζ a)).p ++
      encodeRational (ActualExpandedRecoveryData.projection (mathInput ζ a)).bmax := by
  rw [priceWords, ActualCommonPricesTM2.answerWords_eq]
  rfl

set_option maxHeartbeats 2000000 in
theorem projected_finitePolytime {ζ : ℚ} (hζ : 0 < ζ) : FinitePolytime
    (fun a : RobustInput ζ => encode (words ζ a))
    (fun a : ActualProjectedRecoveryTM2.Input => encode (ActualProjectedRecoveryTM2.inputWords a))
    (successfulInput hζ) := by
  have hr := TypedContextCall.finitePolytime_words (words ζ) (priceWords ζ) (prices_finitePolytime hζ)
  have hp : FinitePolytime (fun a : RobustInput ζ => encode (words ζ a ++ priceWords ζ a))
      (fun a : ActualProjectedRecoveryTM2.Input => encode (ActualProjectedRecoveryTM2.inputWords a))
      (successfulInput hζ) := by
    apply NaturalWordFrame.finitePolytime_of_valid _ _ _ (projectionPlan ζ)
    · intro a
      let xs := words ζ a ++ priceWords ζ a
      have hn : xs.getD 0 0 = a.source.n := by simp [xs, words]
      obtain ⟨hA, hU, hM, hOrig⟩ := counts ζ a xs hn
      have hPriceLength : (encodeVector (ActualExpandedRecoveryData.projection (mathInput ζ a)).p).length =
          3 * expandedFixedAgentCount ζ a.source.n := by rw [encodeVector_length]; rfl
      have hLen : xs.length = (words ζ a).length +
          (1 + 3 * (expandedFixedAgentCount ζ a.source.n * expandedFixedAgentCount ζ a.source.n)) +
          3 * (expandedFixedAgentCount ζ a.source.n * expandedFixedAgentCount ζ a.source.n) +
          3 * expandedFixedAgentCount ζ a.source.n + 3 := by
        simp only [xs, priceWords_layout, List.length_append, values_length, encodeRows_length,
          hPriceLength, encodeRational, List.length_cons, List.length_nil, Nat.mul_assoc]
        omega
      change Valid xs (projectionPlan ζ)
      simp only [projectionPlan, List.cons_append, List.nil_append, valid_cons, literals_valid,
        Piece.Valid, Expr.eval, square, nExpr, hA, hM, hOrig, hn, hLen, true_and, and_true]
      rw [words_length]
      omega
    · intro a
      let xs := words ζ a ++ priceWords ζ a
      let w := valueWords ζ a
      let x := encodeRows a.allocation
      let p := encodeVector (ActualExpandedRecoveryData.projection (mathInput ζ a)).p
      let b := encodeRational (ActualExpandedRecoveryData.projection (mathInput ζ a)).bmax
      let tail := (x ++ p) ++ b
      have hn : xs.getD 0 0 = a.source.n := by simp [xs, words]
      obtain ⟨hA, hU, hM, hOrig⟩ := counts ζ a xs hn
      have hk := (FixedCopiedRecoveryFrames.counts_eval ζ a.source.n xs hn).1
      have hSliceU : (xs.drop 1).take (3 * (a.source.n * a.source.n)) = encodeRows a.source.u := by
        simpa only [xs, words, List.append_assoc, List.cons_append, List.nil_append] using
          slice_exact [a.source.n] (encodeRows a.source.u) (encodeRows a.allocation ++ priceWords ζ a)
            1 (3 * (a.source.n * a.source.n)) rfl (by rw [encodeRows_length, Nat.mul_assoc])
      have hs : (originalLengthExpr ζ).eval xs + 1 + (matrixLengthExpr ζ).eval xs =
          (words ζ a ++ w).length := by
        simp only [hOrig, hM, List.length_append, w, values_length]
        omega
      have hPriceLength : p.length = 3 * expandedFixedAgentCount ζ a.source.n := by
        change (encodeVector (ActualExpandedRecoveryData.projection (mathInput ζ a)).p).length = _
        rw [encodeVector_length]
        rfl
      have hm : (matrixLengthExpr ζ).eval xs + (3 * (agentsExpr ζ).eval xs + 3) = tail.length := by
        have hb : b.length = 3 := rfl
        simp only [hM, hA, tail, x, List.length_append, encodeRows_length, Nat.mul_assoc,
          hPriceLength, hb, Nat.add_assoc]
      have hSliceTail : (xs.drop ((originalLengthExpr ζ).eval xs + 1 + (matrixLengthExpr ζ).eval xs)).take
          ((matrixLengthExpr ζ).eval xs + (3 * (agentsExpr ζ).eval xs + 3)) = tail := by
        simpa only [xs, w, tail, x, p, b, priceWords_layout, List.append_assoc, List.append_nil] using
          slice_exact (words ζ a ++ w) tail [] _ _ hs hm
      change output (projectionPlan ζ) xs = ProjectionFreshInputRAM.words
        (ActualExpandedRecoveryData.projection (mathInput ζ a))
      simp only [projectionPlan, List.cons_append, List.nil_append, output_cons, Piece.output,
        Expr.eval, square, nExpr, hn, hk, hSliceU, hSliceTail, List.cons_append,
        List.nil_append, literals_output]
      simp only [ProjectionFreshInputRAM.words, ActualExpandedRecoveryData.projection, mathInput,
        tail, x, p, b, List.append_assoc, List.cons_append, List.nil_append]
  exact LaxFiniteSubstitution.comp hr hp

theorem finitePolytime {ζ:ℚ} (hζ:0<ζ):FinitePolytime
    (fun a:RobustInput ζ=>encode (words ζ a)) (id:List Bool→List Bool) (DivisibleRecoveryData.Robust.answerBits hζ) := by
  change FinitePolytime (fun a : RobustInput ζ => encode (words ζ a)) id
    (ActualProjectedRecoveryTM2.answerBits ∘ successfulInput hζ)
  exact TM2HeterogeneousComposition.finite_comp
    (projected_finitePolytime hζ) ActualProjectedRecoveryTM2.answer_finiteTuringPolytime

end FairDivision.FE.Hardness.DivisibleRecoveryTM2
