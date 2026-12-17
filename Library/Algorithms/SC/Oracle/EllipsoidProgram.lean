import Algorithms.SC.Oracle.Compile
import Algorithms.SC.Oracle.Ellipsoid
import Algorithms.SC.LPWriter
import Algorithms.SC.WordOps
import ArithmeticPrograms.Rational.RationalWordSumFP
import Lax109476Proofs.RamEllipsoidStep
import Lax109476Proofs.RamEllipsoidBitBounds
import Lax109476Proofs.LexicographicMinima
import ArithmeticPrograms.RAM.FiniteRamToTM
import ArithmeticPrograms.WordPrograms.FiniteNaturalWordFP
import Lax109476Proofs.RamAutomaticLayout
import Lax109476Proofs.RamReadMatrix
import Lax109476Proofs.RamReadBody
import Lax109476Proofs.RamTransfer
import Lax109476Proofs.RamWriteVector
import Lax759944Proofs.Encoding

/-! S10. Compile a uniform bounded search around a costed callback.
Opaque valuations remain behind the same word oracle as the callback. -/
noncomputable section

namespace SantaClaus.Oracle

open scoped Matrix
open Lax109476.LinearProgram Lax109476.RationalCertificates
open Lax109476Proofs.LexicographicMinima
open Complexity FairDivision.Optimization UniformLaxProgramFP RationalWordOpsFP

def repairInput {d : ℕ} (z : Point d) (rows : List (ShortRow d)) : Word :=
  pack [List.replicate d false, List.replicate rows.length false, pointWord z,
    pack (rows.map rowWord)]

private def repairGram {d : ℕ} (rows : List (ShortRow d)) :
    Matrix (Fin rows.length) (Fin rows.length) ℚ :=
  repairMatrix rows * (repairMatrix rows).transpose

private def splitColumns {k : ℕ} (G : Matrix (Fin k) (Fin k) ℚ) :
    Matrix (Fin k) (Fin (k + k)) ℚ :=
  fun i => Fin.addCases (G i) (fun j => -G i j)

private def unsplitPoint {k : ℕ} (x : Point (k + k)) : Point k :=
  fun i => x (Fin.castAdd k i) - x (Fin.natAdd k i)

private theorem splitColumns_mulVec {k : ℕ} (G : Matrix (Fin k) (Fin k) ℚ)
    (x : Point (k + k)) : splitColumns G *ᵥ x = G *ᵥ unsplitPoint x := by
  funext i
  simp [-Fin.natAdd_eq_addNat, Matrix.mulVec, dotProduct, splitColumns, unsplitPoint, Fin.sum_univ_add,
    mul_add, mul_neg, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem repairGram_det {d : ℕ} {rows : List (ShortRow d)}
    (h : RepairIndependent rows) : IsUnit (repairGram rows).det := by
  let A := repairMatrix rows
  change LinearIndependent ℚ A.transpose.col at h
  apply isUnit_iff_ne_zero.mpr
  simpa [repairGram, A] using Lax109476Proofs.StandardForm.gram_det_ne_zero A.transpose h

private def repairLP {d : ℕ} (z : Point d) (rows : List (ShortRow d)) :
    Lax109476.LinearProgram.Program ℚ (rows.length + rows.length) (rows.length + rows.length) :=
  equationProgram (splitColumns (repairGram rows)) (repairResidual z rows)

private theorem repairLP_feasible {d : ℕ} (z : Point d) (rows : List (ShortRow d))
    (h : RepairIndependent rows) : IsFeasible (toReal (repairLP z rows)) := by
  let u := (repairGram rows)⁻¹ *ᵥ repairResidual z rows
  let x : Point (rows.length + rows.length) :=
    Fin.addCases (fun i => max (u i) 0) (fun i => max (-u i) 0)
  have hdiff : unsplitPoint x = u := by
    funext i
    simp only [unsplitPoint, x, Fin.addCases_left, Fin.addCases_right]
    rcases le_total 0 (u i) with h' | h'
    · rw [max_eq_left h', max_eq_right (neg_nonpos.mpr h'), sub_zero]
    · rw [max_eq_right h', max_eq_left (neg_nonneg.mpr h')]
      ring
  refine ⟨realVector x, (cast_standard_feasible _ _ _).mp ?_⟩
  refine ⟨?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [x]
    · simp [-Fin.natAdd_eq_addNat, x]
  · rw [splitColumns_mulVec, hdiff]
    change repairGram rows *ᵥ (repairGram rows)⁻¹ *ᵥ repairResidual z rows = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (repairGram_det h), Matrix.one_mulVec]

private theorem repairLP_bounded {d : ℕ} (z : Point d) (rows : List (ShortRow d)) :
    IsBoundedAbove (toReal (repairLP z rows)) := by
  refine ⟨0, fun x _ => ?_⟩
  simp [primalValue, toReal, repairLP, equationProgram]

private theorem repairLP_unsplit {d : ℕ} (z : Point d) (rows : List (ShortRow d))
    (h : RepairIndependent rows) (x : Point (rows.length + rows.length))
    (hx : PrimalFeasible (toReal (repairLP z rows)) (realVector x)) :
    z + (repairMatrix rows).transpose *ᵥ unsplitPoint x = repairPoint z rows := by
  have he := ((cast_standard_feasible _ _ x).mpr hx).2
  rw [splitColumns_mulVec] at he
  have hunique : unsplitPoint x = (repairGram rows)⁻¹ *ᵥ repairResidual z rows := by
    rw [← he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (repairGram_det h), Matrix.one_mulVec]
  rw [hunique]
  rfl

private def repairDimension (w : Word) : ℕ := (fieldAt w 0).length
private def repairCount (w : Word) : ℕ := (fieldAt w 1).length

private def repairCenterEntry (w : Word) (i : ℕ) : Word :=
  rationalFields (fieldAt (fieldAt w 2) i)

private def repairCoefficient (w : Word) (j i : ℕ) : Word :=
  rationalFields (fieldAt (fieldAt (fieldAt (fieldAt w 3) j) 0) i)

private def repairRightEntry (w : Word) (j : ℕ) : Word :=
  rationalFields (fieldAt (fieldAt (fieldAt w 3) j) 1)

private theorem repairDimension_fp : UnaryFn repairDimension :=
  UnaryFn.length (fieldAt_fp id_mem_FP (UnaryFn.const 0))

private theorem repairCount_fp : UnaryFn repairCount :=
  UnaryFn.length (fieldAt_fp id_mem_FP (UnaryFn.const 1))

private theorem repairCenterEntry_fp {w : Word → Word} {i : Word → ℕ} (hw : w ∈ FP)
    (hi : UnaryFn i) : (fun x => repairCenterEntry (w x) (i x)) ∈ FP :=
  mem_FP_comp (fieldAt_fp (fieldAt_fp hw (UnaryFn.const 2)) hi) rationalFields_fp

private theorem repairCoefficient_fp {w : Word → Word} {j i : Word → ℕ} (hw : w ∈ FP)
    (hj : UnaryFn j) (hi : UnaryFn i) : (fun x => repairCoefficient (w x) (j x) (i x)) ∈ FP :=
  mem_FP_comp (fieldAt_fp (fieldAt_fp (fieldAt_fp (fieldAt_fp hw (UnaryFn.const 3)) hj)
    (UnaryFn.const 0)) hi) rationalFields_fp

private theorem repairRightEntry_fp {w : Word → Word} {j : Word → ℕ} (hw : w ∈ FP)
    (hj : UnaryFn j) : (fun x => repairRightEntry (w x) (j x)) ∈ FP :=
  mem_FP_comp (fieldAt_fp (fieldAt_fp (fieldAt_fp hw (UnaryFn.const 3)) hj)
    (UnaryFn.const 1)) rationalFields_fp

private theorem repairDimension_exact {d : ℕ} (z : Point d) (rows : List (ShortRow d)) :
    repairDimension (repairInput z rows) = d := by
  simp [repairDimension, repairInput, fieldAt_pack]

private theorem repairCount_exact {d : ℕ} (z : Point d) (rows : List (ShortRow d)) :
    repairCount (repairInput z rows) = rows.length := by
  simp [repairCount, repairInput, fieldAt_pack]

private theorem repairCenterEntry_exact {d : ℕ} (z : Point d) (rows : List (ShortRow d))
    (i : Fin d) : repairCenterEntry (repairInput z rows) i = rat (z i) := by
  simp [repairCenterEntry, repairInput, fieldAt_pack, pointWord, fieldAt_tab, rationalFields_ratBits]

private theorem repairCoefficient_exact {d : ℕ} (z : Point d) (rows : List (ShortRow d))
    (j : Fin rows.length) (i : Fin d) :
    repairCoefficient (repairInput z rows) j i = rat (repairMatrix rows j i) := by
  simp [repairCoefficient, repairInput, fieldAt_pack, j.isLt, rowWord, pointWord, fieldAt_tab,
    rationalFields_ratBits, repairMatrix]

private theorem repairRightEntry_exact {d : ℕ} (z : Point d) (rows : List (ShortRow d))
    (j : Fin rows.length) : repairRightEntry (repairInput z rows) j = rat ((rows.get j).rhs : ℚ) := by
  simp [repairRightEntry, repairInput, fieldAt_pack, j.isLt, rowWord, rationalFields_ratBits]

private theorem repairSum_exact {count : Word → ℕ} {term : Word → Word} (w : Word)
    {k : ℕ} (f : Fin k → ℚ) (hc : count w = k)
    (hterm : ∀ i : Fin k, term (child w i) = rat (f i)) :
    RationalWordSumFP.sum count term w = rat (∑ i, f i) := by
  let g (i : ℕ) : ℚ := if hi : i < k then f ⟨i, hi⟩ else 0
  have hsum := RationalWordSumFP.sum_exact (k := count) (entry := term) w g (by
    intro i hi
    rw [hc] at hi
    simpa [g, hi] using hterm ⟨i, hi⟩)
  rw [hsum, hc, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [g, i.isLt]

private theorem repairChild_fp {w : Word → Word} {i : Word → ℕ} (hw : w ∈ FP)
    (hi : UnaryFn i) : (fun z => child (w z) (i z)) ∈ FP :=
  Cobham.pairFn_mem_FP hw hi.mem_FP

private def repairGramTerm (w : Word) : Word :=
  let input := pairFst (pairFst (pairFst w))
  let i := (pairSnd (pairFst (pairFst w))).length
  let j := (pairSnd (pairFst w)).length
  let k := (pairSnd w).length
  run .mul (repairCoefficient input i k) (repairCoefficient input j k)

private def repairGramWord : Word → Word :=
  RationalWordSumFP.sum (fun w => repairDimension (pairFst (pairFst w))) repairGramTerm

private theorem repairGramWord_fp : repairGramWord ∈ FP := by
  have hf := Cobham.fstBlock_mem_FP
  have hff := mem_FP_comp hf hf
  have hin := mem_FP_comp hff hf
  exact RationalWordSumFP.sum_fp (repairDimension_fp.comp hff) (by
    exact run_mem_FP .mul (repairCoefficient_fp hin (UnaryFn.index.comp hff) UnaryFn.index)
      (repairCoefficient_fp hin (UnaryFn.index.comp hf) UnaryFn.index))

private def repairResidualTerm (w : Word) : Word :=
  let input := pairFst (pairFst w)
  let j := (pairSnd (pairFst w)).length
  let i := (pairSnd w).length
  run .mul (repairCoefficient input j i) (repairCenterEntry input i)

private def repairDotWord : Word → Word :=
  RationalWordSumFP.sum (fun w => repairDimension (pairFst w)) repairResidualTerm

private def repairResidualWord (w : Word) : Word :=
  run .sub (repairRightEntry (pairFst w) (pairSnd w).length) (repairDotWord w)

private theorem repairResidualWord_fp : repairResidualWord ∈ FP := by
  have hf := Cobham.fstBlock_mem_FP
  have hff := mem_FP_comp hf hf
  have hdot : repairDotWord ∈ FP := RationalWordSumFP.sum_fp (repairDimension_fp.comp hf) (by
    exact run_mem_FP .mul (repairCoefficient_fp hff (UnaryFn.index.comp hf) UnaryFn.index)
      (repairCenterEntry_fp hff UnaryFn.index))
  exact run_mem_FP .sub (repairRightEntry_fp hf UnaryFn.index) hdot

private def repairOffset (k i : ℕ) : ℕ := if i < k then i else i - k

private theorem repairOffset_fp {k i : Word → ℕ} (hk : UnaryFn k) (hi : UnaryFn i) :
    UnaryFn (fun w => repairOffset (k w) (i w)) :=
  UnaryFn.ite (FPPred.lt hi hk) hi (hi.sub hk)

private theorem repairOffset_left {k : ℕ} (i : Fin k) :
    repairOffset k (Fin.castAdd k i).val = i.val := by
  exact ite_eq_left i.isLt

private theorem repairOffset_right {k : ℕ} (i : Fin k) :
    repairOffset k (Fin.natAdd k i).val = i.val := by
  change (if k + i.val < k then k + i.val else k + i.val - k) = i.val
  rw [ite_eq_right (by omega)]
  omega

private theorem repairChild_first (w : Word) (i : ℕ) : pairFst (child w i) = w := by
  simp [child]

private theorem repairChild_index (w : Word) (i : ℕ) : (pairSnd (child w i)).length = i := by
  simp [child]

private theorem repairGramWord_exact {d : ℕ} (z : Point d) (rows : List (ShortRow d))
    (i j : Fin rows.length) :
    repairGramWord (child (child (repairInput z rows) i) j) = rat (repairGram rows i j) := by
  unfold repairGramWord repairGram
  rw [Matrix.mul_apply]
  apply repairSum_exact _ (fun g : Fin d => repairMatrix rows i g * repairMatrix rows j g)
  · simp [repairChild_first, repairDimension_exact]
  · intro g
    simp [repairGramTerm, repairChild_first, repairChild_index, repairCoefficient_exact,
      run_rat, Op.eval]

private theorem repairResidualWord_exact {d : ℕ} (z : Point d) (rows : List (ShortRow d))
    (j : Fin rows.length) :
    repairResidualWord (child (repairInput z rows) j) = rat (repairResidual z rows j) := by
  have hdot : repairDotWord (child (repairInput z rows) j) = rat ((rows.get j).value z) := by
    unfold repairDotWord ShortRow.value
    apply repairSum_exact _ (fun i : Fin d => ((rows.get j).coeff i : ℚ) * z i)
    · simp [repairChild_first, repairDimension_exact]
    · intro i
      simp [repairResidualTerm, repairChild_first, repairChild_index, repairCoefficient_exact,
        repairCenterEntry_exact, run_rat, Op.eval, repairMatrix]
  simp [repairResidualWord, repairResidual, hdot, repairChild_first, repairChild_index,
    repairRightEntry_exact, run_rat, Op.eval]

private def repairMatWord (w : Word) : Word :=
  let input := pairFst (pairFst w)
  let i := (pairSnd (pairFst w)).length
  let j := (pairSnd w).length
  let k := repairCount input
  let entry := repairGramWord (child (child input (repairOffset k i)) (repairOffset k j))
  let neg := run .sub (rat 0) entry
  if i < k then (if j < k then entry else neg) else (if j < k then neg else entry)

private def repairBiasWord (w : Word) : Word :=
  let input := pairFst w
  let i := (pairSnd w).length
  let k := repairCount input
  let entry := repairResidualWord (child input (repairOffset k i))
  if i < k then entry else run .sub (rat 0) entry

private theorem repairMatWord_fp : repairMatWord ∈ FP := by
  have hf := Cobham.fstBlock_mem_FP
  have hw := mem_FP_comp hf hf
  have hi := UnaryFn.index.comp hf
  have hj := UnaryFn.index
  have hk := repairCount_fp.comp hw
  have he := mem_FP_comp
    (repairChild_fp (repairChild_fp hw (repairOffset_fp hk hi)) (repairOffset_fp hk hj)) repairGramWord_fp
  have hn := run_mem_FP .sub (constFn_mem_FP (rat 0)) he
  exact (FPPred.lt hi hk).ite_mem_FP ((FPPred.lt hj hk).ite_mem_FP he hn)
    ((FPPred.lt hj hk).ite_mem_FP hn he)

private theorem repairBiasWord_fp : repairBiasWord ∈ FP := by
  have hf := Cobham.fstBlock_mem_FP
  have hi := UnaryFn.index
  have hk := repairCount_fp.comp hf
  have he := mem_FP_comp (repairChild_fp hf (repairOffset_fp hk hi)) repairResidualWord_fp
  exact (FPPred.lt hi hk).ite_mem_FP he (run_mem_FP .sub (constFn_mem_FP (rat 0)) he)

private def repairWriter : LPWriter where
  rows w := repairCount w + repairCount w
  cols w := repairCount w + repairCount w
  A := repairMatWord
  b := repairBiasWord
  c := fun _ => rat 0
  rows_fp := repairCount_fp.add repairCount_fp
  cols_fp := repairCount_fp.add repairCount_fp
  A_fp := repairMatWord_fp
  b_fp := repairBiasWord_fp
  c_fp := constFn_mem_FP _

private theorem repairWriter_represents {d : ℕ} (z : Point d) (rows : List (ShortRow d)) :
    repairWriter.Represents (repairInput z rows) (repairLP z rows) := by
  have hright (i : Fin rows.length) : ¬rows.length + i.val < rows.length := by omega
  have hleftA (i : Fin rows.length) :
      (repairLP z rows).A (Fin.castAdd rows.length i) = splitColumns (repairGram rows) i := by
    dsimp only [repairLP, equationProgram]
    exact Fin.addCases_left (motive := fun _ : Fin (rows.length + rows.length) =>
      Fin (rows.length + rows.length) → ℚ)
      (left := splitColumns (repairGram rows)) (right := fun i j => -splitColumns (repairGram rows) i j) i
  have hrightA (i : Fin rows.length) :
      (repairLP z rows).A (Fin.natAdd rows.length i) =
        fun j => -splitColumns (repairGram rows) i j := by
    dsimp only [repairLP, equationProgram]
    exact Fin.addCases_right (motive := fun _ : Fin (rows.length + rows.length) =>
      Fin (rows.length + rows.length) → ℚ)
      (left := splitColumns (repairGram rows)) (right := fun i j => -splitColumns (repairGram rows) i j) i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [repairWriter, repairCount_exact]
  · simp [repairWriter, repairCount_exact]
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp [-Fin.natAdd_eq_addNat, repairWriter, repairMatWord, repairChild_first,
        repairChild_index, repairCount_exact, repairOffset,
        repairGramWord_exact, i.isLt, j.isLt, hright, hleftA, hrightA, splitColumns,
        run_rat, Op.eval]
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [-Fin.natAdd_eq_addNat, repairWriter, repairBiasWord, repairChild_first,
        repairChild_index, repairCount_exact, repairOffset,
        repairResidualWord_exact, i.isLt, hright, repairLP, equationProgram, run_rat, Op.eval]
  · intro i
    rfl

private def repairPrimalDelta (w : Word) : Word :=
  let reply := repairWriter.reply ∘ pairFst
  let left := OptimalPrimalWordFP.read (fun v => (pairSnd v).length) reply w
  let right := OptimalPrimalWordFP.read (fun v => repairCount (pairFst v) + (pairSnd v).length) reply w
  run .sub left right

private theorem repairPrimalDelta_fp : repairPrimalDelta ∈ FP := by
  have hk := repairCount_fp.comp Cobham.fstBlock_mem_FP
  have hr := mem_FP_comp Cobham.fstBlock_mem_FP repairWriter.reply_fp
  exact run_mem_FP .sub (OptimalPrimalWordFP.read_fp UnaryFn.index hr)
    (OptimalPrimalWordFP.read_fp (hk.add UnaryFn.index) hr)

private def repairCorrectionTerm (w : Word) : Word :=
  let input := pairFst (pairFst w)
  let i := (pairSnd (pairFst w)).length
  let j := (pairSnd w).length
  run .mul (repairCoefficient input j i) (repairPrimalDelta (child input j))

private def repairCorrectionWord : Word → Word :=
  RationalWordSumFP.sum (fun w => repairCount (pairFst w)) repairCorrectionTerm

private def repairOutputEntry (w : Word) : Word :=
  recoverRat (run .add (repairCenterEntry (pairFst w) (pairSnd w).length) (repairCorrectionWord w))

private theorem repairOutputEntry_fp : repairOutputEntry ∈ FP := by
  have hf := Cobham.fstBlock_mem_FP
  have hff := mem_FP_comp hf hf
  have hterm : repairCorrectionTerm ∈ FP := by
    have hdelta := mem_FP_comp (repairChild_fp hff UnaryFn.index) repairPrimalDelta_fp
    exact run_mem_FP .mul (repairCoefficient_fp hff UnaryFn.index (UnaryFn.index.comp hf))
      hdelta
  have hsum := RationalWordSumFP.sum_fp (repairCount_fp.comp hf) hterm
  exact mem_FP_comp (run_mem_FP .add (repairCenterEntry_fp hf UnaryFn.index) hsum) recoverRat_fp

private def encodeRepair : Word → Word :=
  emit repairDimension (fun w => frame (repairOutputEntry w))

private theorem encodeRepair_fp : encodeRepair ∈ FP :=
  emit_fp repairDimension_fp (frame_fp repairOutputEntry_fp)

-- uses: LPWriter.primal_optimal LPWriter.primal_fp
theorem repairPoint_fp :
    ∃ encodeRepair : Word → Word, encodeRepair ∈ Complexity.FP ∧
      ∀ {d : ℕ} (z : Point d) (rows : List (ShortRow d)),
      RepairIndependent rows → encodeRepair (repairInput z rows) = pointWord (repairPoint z rows) := by
  refine ⟨encodeRepair, encodeRepair_fp, ?_⟩
  intro d z rows hind
  let w := repairInput z rows
  obtain ⟨x, _, hopt, hcoord⟩ := repairWriter.primal_optimal
    (repairWriter_represents z rows) (repairLP_feasible z rows hind) (repairLP_bounded z rows)
  have hproj := repairLP_unsplit z rows hind x hopt.1
  have hdelta (j : Fin rows.length) : repairPrimalDelta (child w j) = rat (unsplitPoint x j) := by
    have hl := hcoord (fun _ => j.val) (Fin.castAdd rows.length j) rfl
    have hr := hcoord (fun _ => rows.length + j.val) (Fin.natAdd rows.length j) rfl
    simp only [LPWriter.coord, OptimalPrimalWordFP.read, RationalWordInputsFP.readAt] at hl hr
    simp only [repairPrimalDelta, OptimalPrimalWordFP.read, RationalWordInputsFP.readAt,
      repairChild_first, repairChild_index, Function.comp_apply]
    rw [show repairCount w = rows.length from repairCount_exact z rows, hl, hr, run_rat]
    rfl
  have hout (i : Fin d) :
      repairOutputEntry (child w i) =
        ratBits ((z + (repairMatrix rows).transpose *ᵥ unsplitPoint x) i) := by
    have hc : repairCorrectionWord (child w i) =
        rat (∑ j, repairMatrix rows j i * unsplitPoint x j) := by
      apply repairSum_exact _ (fun j => repairMatrix rows j i * unsplitPoint x j)
      · simp [w, repairChild_first, repairCount_exact]
      · intro j
        simp only [repairCorrectionTerm, repairChild_first, repairChild_index, hdelta, w,
          repairCoefficient_exact, run_rat, Op.eval]
    simp only [repairOutputEntry, repairChild_first, repairChild_index, hc, w,
      repairCenterEntry_exact, run_rat, recoverRat_rat, Op.eval]
    rfl
  rw [← hproj]
  apply emit_frames _ _ w _ (repairDimension_exact z rows) hout

def EllipsoidState.word {d : ℕ} (state : EllipsoidState d) : Word :=
  pack [tab (fun i => pointWord (state.1 i)), pointWord state.2]

def ellipsoidStepInput {d : ℕ} (step : ℕ) (state : EllipsoidState d)
    (row : ShortRow d) : Word :=
  pack [List.replicate d false, List.replicate step false, state.word, rowWord row]

end SantaClaus.Oracle

namespace SantaClaus.Oracle.NativeEllipsoid

open scoped Matrix
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476.RationalEncoding Lax109476.RationalCertificates
open Lax109476Proofs
open Lax109476Proofs.RamRationalArrays Lax109476Proofs.RationalArithmeticBounds
open Lax759944.BinaryWordEncoding Lax759944Proofs.Encoding
open FairDivision.Optimization
open Polynomial

private structure Input where
  d : ℕ
  k : ℕ
  shape : Matrix (Fin d) (Fin d) ℚ
  center : Point d
  normal : Point d
  dimension : 2 ≤ d
  positive : 0 < normal ⬝ᵥ (shape *ᵥ normal)

private def Input.words (a : Input) : List ℕ :=
  a.d :: a.k :: (WordDecoding.encodeRows a.shape ++ encodeVector a.center ++
    encodeVector a.normal ++ List.replicate a.k 0)

private def Input.shiftedShape (a : Input) : Matrix (Fin a.d) (Fin a.d) ℚ :=
  EllipsoidCenter.roundedStepShape a.d a.shape a.normal (2 ^ (2 * a.k + 3 * a.d + 9))
    (EllipsoidIteration.stepAccuracy a.d)

private def Input.shiftedCenter (a : Input) : Point a.d :=
  EllipsoidCenter.roundedCenter a.d a.shape a.normal a.center (2 ^ (2 * a.k + 3 * a.d + 9))

private def Input.output (a : Input) : List ℕ :=
  WordDecoding.encodeRows (fun i j => a.shiftedShape i j) ++ encodeVector a.shiftedCenter

private def readDim : Com := RamInput.safeRead "ell.dimension"
private def readStep : Com := RamInput.safeRead "iter.k"
private def shapeRead : Com := RamReadArray.readArray "ell.shape"
private def centerRead : Com := RamReadArray.readArray "ell.center"
private def normalRead : Com := RamReadArray.readArray "ell.normal"
private def shapeWrite : Com := RamWriteVector.writePrefix "ell.nextshape"
private def centerWrite : Com := RamWriteVector.writePrefix "ell.nextcenter"
private def dimExpr : Expr := .var "ell.dimension"
private def squareExpr : Expr := .bin .mul dimExpr dimExpr
private def setShapeSize : Com := .assign "vec.n" squareExpr
private def setVectorSize : Com := .assign "vec.n" dimExpr
private def setShapeOutput : Com := .assign "output.count" squareExpr
private def setVectorOutput : Com := .assign "output.count" dimExpr
private def prepare : Com :=
  .seq RamInput.startInput (.seq readDim (.seq readStep (.seq setShapeSize
    (.seq shapeRead (.seq setVectorSize (.seq centerRead normalRead))))))
private def update := RamEllipsoidStep.ellipsoidStep
private def exportState : Com :=
  .seq setShapeOutput (.seq shapeWrite (.seq setVectorOutput centerWrite))
private def program : Com := .seq prepare (.seq update exportState)

private def extents (d : ℕ) (name : String) : ℕ :=
  if name ∈ ["ell.shape.s", "ell.shape.n", "ell.shape.d",
      "ell.nextshape.s", "ell.nextshape.n", "ell.nextshape.d"] then d * d
  else if name ∈ ["ell.center.s", "ell.center.n", "ell.center.d",
      "ell.normal.s", "ell.normal.n", "ell.normal.d", "ell.nextcenter.s", "ell.nextcenter.n",
      "ell.nextcenter.d", "ell.u.s", "ell.u.n", "ell.u.d"] then d
  else if name ∈ ["ell.coeff.s", "ell.coeff.n", "ell.coeff.d"] then 5
  else 0

private def Input.inputEnv (a : Input) : Env :=
  initEnv (extents a.d) (a.words.length :: a.words)

private theorem inputExtents (a : Input) :
    RamEllipsoidStep.Extents "ell.shape" (a.d * a.d) a.inputEnv ∧
    RamEllipsoidStep.Extents "ell.center" a.d a.inputEnv ∧
    RamEllipsoidStep.Extents "ell.normal" a.d a.inputEnv ∧
    RamEllipsoidStep.Workspace a.d a.inputEnv := by
  unfold RamEllipsoidStep.Workspace RamEllipsoidStep.Extents
  repeat' apply And.intro
  all_goals
    intro s hs
    simp at hs
    rcases hs with rfl | rfl | rfl <;> simp [Input.inputEnv, initEnv, extents]

private theorem dimension_expr {B d : ℕ} {σ : Env} (dim : σ.vars "ell.dimension" = d)
    (bound : d < B) : dimExpr.evalB B σ = some d := by
  rw [← dim]
  exact evalB_var (dim ▸ bound)

private theorem square_expr {B d : ℕ} {σ : Env} (dim : σ.vars "ell.dimension" = d)
    (bound : d < B) (squareBound : d * d < B) :
    squareExpr.evalB B σ = some (d * d) := by
  exact evalB_bin (dimension_expr dim bound) (dimension_expr dim bound) squareBound

private theorem words_length (a : Input) :
    a.words.length = 2 + 3 * a.d * a.d + 3 * a.d + 3 * a.d + a.k := by
  simp only [Input.words, List.length_cons, List.length_append, List.length_replicate,
    WordDecoding.encodeVector_length]
  rw [show (WordDecoding.encodeRows a.shape).length = 3 * a.d * a.d from
    WordDecoding.encodeRows_length a.d a.d a.shape]
  omega

private theorem size_domination (a : Input) : a.d ≤ bitSize a.words ∧ a.k ≤ bitSize a.words := by
  have h := words_length a
  have h' := length_le_bitSize a.words
  omega

private theorem inputWordBound (a : Input) (v : ℕ) (member : v ∈ a.words.length :: a.words) :
    v < 2 ^ (bitSize a.words + 1) := by
  rcases List.mem_cons.mp member with rfl | inner
  · exact length_lt_two_pow_bitSize_add_one a.words
  · exact mem_lt_two_pow_bitSize_add_one inner

private theorem height_of_encoding {q : ℚ} {M : ℕ}
    (all : ∀ z ∈ encodeRational q, z ≤ M) : Height q M := by
  exact ⟨all _ (by simp [encodeRational]), all _ (by simp [encodeRational])⟩

private theorem heightOfVector {d : ℕ} (x : Point d) {M : ℕ}
    (all : ∀ z ∈ encodeVector x, z ≤ M) (i : Fin d) : Height (x i) M := by
  apply height_of_encoding
  intro z hz
  apply all z
  exact List.mem_flatMap.mpr ⟨x i, List.mem_ofFn.mpr ⟨i, rfl⟩, hz⟩

private theorem heightOfMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) {M : ℕ}
    (all : ∀ z ∈ WordDecoding.encodeRows A, z ≤ M) (i j : Fin d) : Height (A i j) M := by
  apply heightOfVector (A i) _ j
  intro z hz
  exact all z (List.mem_flatten.mpr ⟨encodeVector (A i), List.mem_ofFn.mpr ⟨i, rfl⟩, hz⟩)


private def prepareCost (d M : ℕ) :=
  3 + 9 + 9 + 4 + ((36 * M.size + 115) * (d * d) + 24) + 2 +
    ((36 * M.size + 115) * d + 24) + ((36 * M.size + 115) * d + 24)

private theorem prepare_spec (a : Input) (B M : ℕ) (hB : 2 < B) (hM : 1 ≤ M)
    (hMB : M < B) (hd : a.d < B) (hdd : a.d * a.d < B)
    (input : ∀ z ∈ a.words.length :: a.words, z < B) (words : ∀ z ∈ a.words, z ≤ M) :
    ∃ τ, Run B prepare a.inputEnv τ (prepareCost a.d M) ∧
      Represents "ell.shape" (RamMatrixStorage.flatten a.shape) τ ∧
      Represents "ell.center" (List.ofFn a.center) τ ∧
      Represents "ell.normal" (List.ofFn a.normal) τ ∧
      RamEllipsoidStep.Workspace a.d τ ∧ τ.vars "ell.dimension" = a.d ∧
      τ.vars "vec.n" = a.d ∧ τ.vars "iter.k" = a.k := by
  let extra := List.replicate a.k 0
  let normals := encodeVector a.normal ++ extra
  let centers := encodeVector a.center ++ normals
  let shapes := WordDecoding.encodeRows a.shape ++ centers
  have hwords : a.words = a.d :: a.k :: shapes := by
    simp only [Input.words, shapes, centers, normals, extra, List.append_assoc]
  have source := initEnv_inpBounded (extents a.d) input
  obtain ⟨σ₁, run₁, i₁, len₁, v₁, safe₁, bodyBound⟩ :=
    RamInput.startInput_spec B a.words (by omega) a.inputEnv ⟨rfl, source⟩
  rw [hwords] at i₁ len₁ bodyBound
  obtain ⟨σ₂, run₂, d₂, i₂, len₂, v₂⟩ := RamInput.safeRead_spec B "ell.dimension"
    (a.d :: a.k :: shapes) 1 (by omega) bodyBound le_rfl (by decide) (by decide)
    σ₁ ⟨i₁, len₁, v₁, safe₁⟩
  have safe₂ := run₂.inpBounded safe₁
  simp only [List.headD_cons, List.tail_cons, List.length_cons, Nat.add_sub_cancel,
    List.cons_ne_nil, ite_false] at d₂ i₂ len₂ v₂
  have z₂ : (a.k :: shapes).length < B := by simp at bodyBound ⊢; omega
  obtain ⟨σ₃, run₃, k₃, i₃, len₃, v₃⟩ := RamInput.safeRead_spec B "iter.k"
    (a.k :: shapes) 1 (by omega) z₂ le_rfl (by decide) (by decide)
    σ₂ ⟨i₂, len₂, v₂, safe₂⟩
  have safe₃ := run₃.inpBounded safe₂
  simp only [List.headD_cons, List.tail_cons, List.length_cons, Nat.add_sub_cancel,
    List.cons_ne_nil, ite_false] at k₃ i₃ len₃ v₃
  let σ₄ := σ₃.setVar "vec.n" (a.d * a.d)
  have d₃ := (run₃.frame_var "ell.dimension" (by decide)).trans d₂
  have run₄ : Run B setShapeSize σ₃ σ₄ 4 := Run.assign (square_expr d₃ hd hdd)
  have prefixRun : Run B (.seq RamInput.startInput (.seq readDim (.seq readStep setShapeSize)))
      a.inputEnv σ₄ (3 + (9 + (9 + 4))) :=
    run₁.seq (run₂.seq (run₃.seq run₄))
  obtain ⟨exShape, exCenter, exNormal, exWorkspace⟩ := inputExtents a
  have es := RamAdvanceState.extents_of_run prefixRun "ell.shape" (a.d * a.d) exShape
  have shapesBound : shapes.length < B := by simp at bodyBound; omega
  have shapeWords : ∀ z ∈ shapes, z ≤ M := fun z hz =>
    words z (by rw [hwords]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
  obtain ⟨σ₅, run₅, A₅, i₅, len₅, v₅, safe₅, _⟩ :=
    RamReadMatrix.readRows_valid_spec B M a.d a.d "ell.shape" a.shape centers hB hMB hM hdd
      shapesBound shapeWords σ₄ ⟨es ".s" (by simp), es ".n" (by simp), es ".d" (by simp),
        i₃, len₃, v₃, safe₃, by simp [σ₄]⟩
  let prefix₅ := prefixRun.seq run₅
  have d₅ := (run₅.frame_var "ell.dimension" (by decide)).trans (by simpa [σ₄] using d₃)
  let σ₆ := σ₅.setVar "vec.n" a.d
  have run₆ : Run B setVectorSize σ₅ σ₆ 2 := Run.assign (dimension_expr d₅ hd)
  let prefix₆ := prefix₅.seq run₆
  have ec := RamAdvanceState.extents_of_run prefix₆ "ell.center" a.d exCenter
  have centerBound : centers.length < B := lt_of_le_of_lt (by simp [shapes]) shapesBound
  have centerWords : ∀ z ∈ centers, z ≤ M := fun z hz => shapeWords z (List.mem_append_right _ hz)
  obtain ⟨σ₇, run₇, c₇, i₇, len₇, v₇, safe₇, _⟩ :=
    RamReadArray.readArray_valid_spec B M a.d "ell.center" centers a.center normals hB hMB hM hd
      centerBound centerWords (WordDecoding.readVector_encode _ _ _) σ₆
      ⟨ec ".s" (by simp), ec ".n" (by simp), ec ".d" (by simp), i₅, len₅,
        v₅, safe₅, by simp [σ₆]⟩
  let prefix₇ := prefix₆.seq run₇
  have en := RamAdvanceState.extents_of_run prefix₇ "ell.normal" a.d exNormal
  have normalBound : normals.length < B := lt_of_le_of_lt (by simp [centers]) centerBound
  have normalWords : ∀ z ∈ normals, z ≤ M := fun z hz => centerWords z (List.mem_append_right _ hz)
  obtain ⟨σ₈, run₈, a₈, _, _, _, _, n₈⟩ :=
    RamReadArray.readArray_valid_spec B M a.d "ell.normal" normals a.normal extra hB hMB hM hd
      normalBound normalWords (WordDecoding.readVector_encode _ _ _) σ₇
      ⟨en ".s" (by simp), en ".n" (by simp), en ".d" (by simp), i₇, len₇,
        v₇, safe₇, by
          rw [run₇.frame_var "vec.n" (by decide)]
          simp [σ₆]⟩
  have total : Run B prepare a.inputEnv σ₈ (prepareCost a.d M) := by
    exact (run₁.seq (run₂.seq (run₃.seq (run₄.seq (run₅.seq (run₆.seq (run₇.seq run₈))))))).mono
      (by unfold prepareCost; omega)
  have tail : Run B (.seq setVectorSize (.seq centerRead normalRead)) σ₅ σ₈
      (2 + (((36 * M.size + 115) * a.d + 24) + ((36 * M.size + 115) * a.d + 24))) :=
    run₆.seq (run₇.seq run₈)
  have A₈ := RamReadBody.represents_frame "ell.shape" _ A₅ tail (by
    intro s hs
    simp at hs
    rcases hs with rfl | rfl | rfl <;> decide)
  have c₈ := RamReadBody.represents_frame "ell.center" _ c₇ run₈ (by
    intro s hs
    simp at hs
    rcases hs with rfl | rfl | rfl <;> decide)
  have dim := (tail.frame_var "ell.dimension" (by decide)).trans d₅
  have afterStep := run₄.seq (run₅.seq tail)
  have iter := (afterStep.frame_var "iter.k" (by decide)).trans k₃
  exact ⟨σ₈, total, A₈, c₈, a₈,
    RamAdvanceState.workspace_of_run total a.d exWorkspace, dim, n₈, iter⟩


private def Input.heightBits (a : Input) : ℕ := bitSize a.words + 1
private def Input.heightCap (a : Input) : ℕ := 2 ^ a.heightBits
private def Input.magnitude (a : Input) : ℕ :=
  2 ^ RamEllipsoidBitBounds.magnitudeExponent a.d a.heightBits a.k
private def Input.impWidth (a : Input) : ℕ :=
  RamEllipsoidBitBounds.wordWidth a.d a.heightBits a.k

private theorem height_le_magnitude (a : Input) : a.heightCap ≤ a.magnitude := by
  unfold Input.heightCap Input.magnitude
  apply Nat.pow_le_pow_right (by decide)
  unfold RamEllipsoidBitBounds.magnitudeExponent RamEllipsoidBitBounds.formExponent
  have first : a.heightBits ≤ (2 * a.heightBits + 1) * (a.d + 1) :=
    (show a.heightBits ≤ 2 * a.heightBits + 1 by omega).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have second : (2 * a.heightBits + 1) * (a.d + 1) ≤
      (2 * ((2 * a.heightBits + 1) * (a.d + 1)) + 1) * (a.d + 1) :=
    (show (2 * a.heightBits + 1) * (a.d + 1) ≤ _ by omega).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  omega

private theorem Input.heights (a : Input) :
    (∀ i j, Height (a.shape i j) a.heightCap) ∧
    (∀ i, Height (a.center i) a.heightCap) ∧
    (∀ i, Height (a.normal i) a.heightCap) := by
  have all : ∀ z ∈ a.words, z ≤ a.heightCap := fun z hz =>
    (inputWordBound a z (List.mem_cons_of_mem _ hz)).le
  exact ⟨heightOfMatrix a.shape (fun z hz => all z (by simp [Input.words, hz])),
    heightOfVector a.center (fun z hz => all z (by simp [Input.words, hz])),
    heightOfVector a.normal (fun z hz => all z (by simp [Input.words, hz]))⟩

private def noWriteDecidable (c : Com) : Decidable c.NoWrite := by
  induction c with
  | skip | assign | store | read | write => simp only [Com.NoWrite]; infer_instance
  | seq _ _ hl hr | ite _ _ _ hl hr =>
    letI := hl
    letI := hr
    simp only [Com.NoWrite]
    infer_instance
  | «while» _ _ ih => exact ih

private theorem prefixNoWrite : (Com.seq prepare update).NoWrite := by
  exact of_decide_eq_true (inst := noWriteDecidable (Com.seq prepare update)) rfl

private def exportCost (d : ℕ) : ℕ := 4 + (35 * (d * d) + 6) + 2 + (35 * d + 6)

private theorem export_spec (a : Input) (B M : ℕ)
    (hB : 1 < B) (hMB : M < B) (hdB : a.d < B) (hddB : a.d * a.d < B)
    (shapeHeight : ∀ i j, Height (a.shiftedShape i j) M)
    (centerHeight : ∀ i, Height (a.shiftedCenter i) M) (σ : Env)
    (hasShape : Represents "ell.nextshape" (RamMatrixStorage.flatten a.shiftedShape) σ)
    (hasCenter : Represents "ell.nextcenter" (List.ofFn a.shiftedCenter) σ)
    (dim : σ.vars "ell.dimension" = a.d) :
    ∃ τ, Run B exportState σ τ (exportCost a.d) ∧ τ.out = σ.out ++ a.output := by
  let shape := RamMatrixStorage.flatten a.shiftedShape
  let center := List.ofFn a.shiftedCenter
  let σ₁ := σ.setVar "output.count" (a.d * a.d)
  have r₁ : Run B setShapeOutput σ σ₁ 4 := Run.assign (square_expr dim hdB hddB)
  have allA : ∀ q ∈ shape, Height q M := by
    simp only [shape, RamMatrixStorage.flatten, List.mem_ofFn]
    rintro _ ⟨i, rfl⟩
    exact shapeHeight i.divNat i.modNat
  obtain ⟨σ₂, r₂, out₂⟩ := RamWriteVector.writePrefix_spec B M (a.d * a.d) "ell.nextshape" shape
    hB hMB hddB (by simp [shape]) allA σ₁
    ⟨by simpa only [σ₁, Represents, arrs_setVar] using hasShape, by simp [σ₁]⟩
  have d₂ := (r₂.frame_var "ell.dimension" (by decide)).trans (by simpa [σ₁] using dim)
  let σ₃ := σ₂.setVar "output.count" a.d
  have r₃ : Run B setVectorOutput σ₂ σ₃ 2 := Run.assign (dimension_expr d₂ hdB)
  have center₂ := RamReadBody.represents_frame "ell.nextcenter" _ hasCenter (r₁.seq r₂)
    (by
      intro s hs
      simp at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  have allC : ∀ q ∈ center, Height q M := by
    simp only [center, List.mem_ofFn]
    rintro _ ⟨i, rfl⟩
    exact centerHeight i
  obtain ⟨τ, r₄, out₄⟩ := RamWriteVector.writePrefix_spec B M a.d "ell.nextcenter" center
    hB hMB hdB (by simp [center]) allC σ₃
    ⟨by simpa only [σ₃, Represents, arrs_setVar] using center₂, by simp [σ₃]⟩
  refine ⟨τ, (r₁.seq (r₂.seq (r₃.seq r₄))).mono (by unfold exportCost; omega), ?_⟩
  have takeA : shape.take (a.d*a.d) = shape := List.take_of_length_le (by simp [shape])
  have takeC : center.take a.d = center := List.take_of_length_le (by simp [center])
  have rows : shape.flatMap encodeRational = WordDecoding.encodeRows a.shiftedShape := by
    exact (RamReadMatrix.encodeRows_flat (fun i j => a.shiftedShape i j)).symm
  rw [out₄, takeC, show σ₃.out = σ₂.out from rfl, out₂, takeA, rows]
  simp only [Input.output, σ₁, center, encodeVector, Env.setVar, List.append_assoc]


private def Input.impTime (a : Input) : ℕ :=
  prepareCost a.d a.magnitude + RamEllipsoidStep.stepCost a.d a.heightCap a.magnitude +
    exportCost a.d

set_option maxRecDepth 10000 in
private theorem run_program (a : Input) :
    (∀ z ∈ a.words.length :: a.words, z < 2 ^ a.impWidth) ∧
    (∀ z ∈ a.output, z < 2 ^ a.impWidth) ∧
    ∃ τ, Run (2 ^ a.impWidth) program a.inputEnv τ a.impTime ∧ τ.out = a.output := by
  let B := 2 ^ a.impWidth
  let M := a.magnitude
  let H := a.heightCap
  let S := RamShapeCoordinate.shapeCap (RamEllipsoidCoefficients.coefficientCap M)
  obtain ⟨dimMagnitude, formMagnitude, gridMagnitude, epsMagnitude⟩ :=
    RamEllipsoidBitBounds.magnitude_parameters a.d a.heightBits a.k
  have guard : 2 * S ^ 2 + 3 < B :=
    RamEllipsoidBitBounds.wordWidth_sufficient a.d a.heightBits a.k a.impWidth le_rfl
  obtain ⟨_, mag_lt, square_lt, dim_lt, _⟩ :=
    RamEllipsoidWordBounds.unified_word_bounds B M a.d a.dimension dimMagnitude guard
  rw [pow_two] at square_lt
  have big : 2 < B := by omega
  have hM : 1 ≤ M := Nat.one_le_pow _ _ (by decide)
  have hH : 1 ≤ H := Nat.one_le_pow _ _ (by decide)
  have input : ∀ z ∈ a.words.length :: a.words, z < B := fun z hz =>
    ((inputWordBound a z hz).le.trans (height_le_magnitude a)).trans_lt mag_lt
  have words : ∀ z ∈ a.words, z ≤ M := fun z hz =>
    (inputWordBound a z (List.mem_cons_of_mem _ hz)).le.trans (height_le_magnitude a)
  obtain ⟨σ, r₁, A, c, v, workspace, d₁, vn, k₁⟩ :=
    prepare_spec a B M big hM mag_lt dim_lt square_lt input words
  obtain ⟨hShape, hCenter, hNormal⟩ := a.heights
  obtain ⟨τ, r₂, nextCenter, nextShape, _, _, _, _⟩ :=
    RamEllipsoidStep.ellipsoidStep_spec B a.d H M a.k a.shape a.normal a.center a.dimension hH
      hShape hNormal hCenter a.positive dimMagnitude formMagnitude gridMagnitude epsMagnitude
      guard σ ⟨A, v, c, workspace, vn, k₁⟩
  have d₂ := (r₂.frame_var "ell.dimension" (by decide)).trans d₁
  have hS : S < B := by nlinarith only [guard]
  obtain ⟨newCenterHeight,newShapeHeight⟩ :=
    RamEllipsoidStoredBounds.step_stored_bounds a.d H M a.k a.shape a.normal a.center
      hH hShape hNormal hCenter ((Nat.le_mul_self a.d).trans dimMagnitude)
      formMagnitude gridMagnitude epsMagnitude
  obtain ⟨υ, r₃, out₃⟩ := export_spec a B S (by omega) hS dim_lt square_lt
    newShapeHeight newCenterHeight τ nextShape nextCenter d₂
  have no : τ.out = [] := (r₁.seq r₂).out_eq prefixNoWrite
  have result : υ.out = a.output := by rw [out₃, no, List.nil_append]
  have output : ∀ z ∈ a.output, z < B := by
    intro z hz
    have digit (q : ℚ) (small : Height q S) (w : ℕ) (hw : w ∈ encodeRational q) : w < B := by
      simp only [encodeRational, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · split <;> omega
      · exact small.1.trans_lt hS
      · exact small.2.trans_lt hS
    rcases List.mem_append.mp (show z ∈ WordDecoding.encodeRows (fun i j => a.shiftedShape i j) ++
      encodeVector a.shiftedCenter from hz) with hz | hz
    · rw [RamReadMatrix.encodeRows_flat] at hz
      obtain ⟨q, hq, hzq⟩ := List.mem_flatMap.mp hz
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
      exact digit _ (newShapeHeight j.divNat j.modNat) _ hzq
    · obtain ⟨q, hq, hzq⟩ := List.mem_flatMap.mp hz
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
      exact digit _ (newCenterHeight j) _ hzq
  refine ⟨input, output, υ, ?_, result⟩
  change Run B (.seq prepare (.seq RamEllipsoidStep.ellipsoidStep exportState)) a.inputEnv υ a.impTime
  simpa only [Input.impTime, Nat.add_assoc, M, H] using r₁.seq (r₂.seq r₃)


private theorem magnitude_le (a : Input) :
    RamEllipsoidBitBounds.magnitudeExponent a.d a.heightBits a.k ≤ 40 * a.heightBits ^ 3 := by
  let h := a.heightBits
  obtain ⟨md,mk⟩ := size_domination a
  have hpos : 1 ≤ h := by unfold h Input.heightBits; omega
  have dn : a.d + 1 ≤ h := by unfold h Input.heightBits; omega
  have kn : a.k ≤ h := by unfold h Input.heightBits; omega
  have h2 : h ≤ h ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < h) (by decide : 1 ≤ 2)
  have h3 : h ^ 2 ≤ h ^ 3 := Nat.pow_le_pow_right (by omega : 0 < h) (by decide : 2 ≤ 3)
  have first : (2 * h + 1) * (a.d + 1) ≤ 3 * h ^ 2 := by
    calc
      _ ≤ (3 * h) * h := Nat.mul_le_mul (by omega) dn
      _ = _ := by ring
  have second : (2 * ((2 * h + 1) * (a.d + 1)) + 1) * (a.d + 1) ≤ 7 * h ^ 3 := by
    calc
      _ ≤ (7 * h ^ 2) * h := Nat.mul_le_mul (by omega) dn
      _ = _ := by ring
  have sq : a.d * a.d ≤ h ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  unfold RamEllipsoidBitBounds.magnitudeExponent RamEllipsoidBitBounds.formExponent
  change (2 * ((2 * h + 1) * (a.d + 1)) + 1) * (a.d + 1) +
    a.d * a.d + 2 * a.k + 5 * a.d + 13 ≤ 40 * h ^ 3
  omega

private theorem imp_width_le (a : Input) : a.impWidth ≤ 3000 * a.heightBits ^ 3 := by
  have h := magnitude_le a
  have hp : 1 ≤ a.heightBits ^ 3 := Nat.one_le_pow _ _ (by unfold Input.heightBits; omega)
  unfold Input.impWidth RamEllipsoidBitBounds.wordWidth
  omega

private def stepCap (n p q : ℕ) : ℕ :=
  (144 * ((n + 1) * (2 * p + 3) + 1) + 220) * n ^ 2 +
    (144 * ((n + 1) * (2 * ((n + 1) * (2 * p + 3) + 1) + 3) + 1) + 292) * n +
    (2880 * q + 7559) * n + (14976 * q + 36767) * (n * n) + 582 * q + 1000

private theorem imp_time_le (a : Input) : a.impTime ≤ 10000000 * a.heightBits ^ 5 := by
  let h := a.heightBits
  have hpos : 1 ≤ h := by unfold h Input.heightBits; omega
  have hd : a.d ≤ h := by
    have := (size_domination a).1
    unfold h Input.heightBits
    omega
  have hp : a.heightCap.size ≤ 2*h := by rw [Input.heightCap, Nat.size_pow]; change h + 1 ≤ _; omega
  have hq : a.magnitude.size ≤ 41*h^3 := by
    rw [Input.magnitude, Nat.size_pow]
    have hm := magnitude_le a
    have hs : 1 ≤ h ^ 3 := Nat.one_le_pow _ _ (by omega)
    change _ ≤ 41 * a.heightBits ^ 3
    change 1 ≤ a.heightBits ^ 3 at hs
    omega
  have step : RamEllipsoidStep.stepCost a.d a.heightCap a.magnitude ≤
      stepCap a.d a.heightCap.size a.magnitude.size := RamEllipsoidStep.stepCost_polynomial _ _ _
  have first : a.impTime ≤ prepareCost h (2 ^ (40*h^3)) + stepCap h (2*h) (41*h^3) + exportCost h := by
    have prep : prepareCost a.d a.magnitude ≤ prepareCost h (2 ^ (40*h^3)) := by
      unfold prepareCost
      rw [Input.magnitude, Nat.size_pow, Nat.size_pow]
      have hg : RamEllipsoidBitBounds.magnitudeExponent a.d a.heightBits a.k ≤ 40 * h ^ 3 :=
        magnitude_le a
      gcongr
    have st : stepCap a.d a.heightCap.size a.magnitude.size ≤ stepCap h (2*h) (41*h^3) := by
      unfold stepCap
      gcongr
    have output : exportCost a.d ≤ exportCost h := by unfold exportCost; gcongr
    exact Nat.add_le_add (Nat.add_le_add prep (step.trans st)) output
  have h1 : h ≤ h ^ 5 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < h) (by decide : 1 ≤ 5)
  have h2 : h ^ 2 ≤ h ^ 5 := Nat.pow_le_pow_right (by omega : 0 < h) (by decide : 2 ≤ 5)
  have h3 : h ^ 3 ≤ h ^ 5 := Nat.pow_le_pow_right (by omega : 0 < h) (by decide : 3 ≤ 5)
  have h4 : h ^ 4 ≤ h ^ 5 := Nat.pow_le_pow_right (by omega : 0 < h) (by decide : 4 ≤ 5)
  have h5 : 1 ≤ h ^ 5 := Nat.one_le_pow _ _ (by omega)
  change a.impTime ≤ 10000000 * h ^ 5
  apply first.trans
  unfold prepareCost stepCap exportCost
  rw [Nat.size_pow]
  ring_nf
  omega

private def nativeLayout := RamAutomaticLayout.layout program

private def wordPolynomial : Polynomial ℕ :=
  C 3000 * (X + 1) ^ 3 + C (RamTransfer.layoutAllowance nativeLayout)

private def timePolynomial : Polynomial ℕ :=
  C (nativeLayout.const * 10000000 + 1) * (X + 1) ^ 5

private theorem nativePolytime :
    FiniteTM2.FinitePolytime (fun a : Input => encode a.words) encode Input.output := by
  let machine := Lax808846Proofs.Compile.compileProgram nativeLayout program
  apply FiniteRamToTM.of_uniform_current_runs Input.words id Input.output machine
    wordPolynomial timePolynomial
  intro a
  have envelope : a.impWidth + RamTransfer.layoutAllowance nativeLayout ≤
      wordPolynomial.eval (bitSize a.words) := by
    simpa [wordPolynomial, Input.heightBits] using
      Nat.add_le_add_right (imp_width_le a) (RamTransfer.layoutAllowance nativeLayout)
  obtain ⟨input, output, τ, run, correct⟩ := run_program a
  constructor
  · intro z hz
    have small : z < 2 ^ a.impWidth := (List.mem_append.mp hz).elim (input z) (output z)
    exact small.trans_le (Nat.pow_le_pow_right (by decide) (by omega : a.impWidth ≤ _))
  · intro w hw
    have positive : 0 < a.impWidth := by unfold Input.impWidth RamEllipsoidBitBounds.wordWidth; omega
    have layout : nativeLayout.FitsWords (2 ^ a.impWidth) w :=
      RamTransfer.layout_fits positive (envelope.trans hw)
    obtain ⟨u, ule, derivation⟩ := run
    obtain ⟨t, time, exactRun⟩ := Lax808846Proofs.Simulation.compileProgram_runsTo
      layout (RamAutomaticLayout.layout_ok program) input derivation
    refine ⟨t, time.trans ?_, by simpa only [machine, correct, id_eq] using exactRun⟩
    have time' := imp_time_le a
    have h : 1 ≤ a.heightBits ^ 5 := Nat.one_le_pow _ _ (by unfold Input.heightBits; omega)
    simp only [timePolynomial, eval_mul, eval_add, eval_C, eval_X, eval_pow, eval_one]
    change _ ≤ (nativeLayout.const * 10000000 + 1) * a.heightBits ^ 5
    calc
      _ ≤ nativeLayout.const * (10000000 * a.heightBits ^ 5) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (ule.trans time')) 1
      _ ≤ _ := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        omega


open Complexity UniformLaxProgramFP RationalWordOpsFP
open Lax109476Proofs.EllipsoidPrecision

private def sourceDimension (w : Word) : ℕ := (fieldAt w 0).length
private def sourceStep (w : Word) : ℕ := (fieldAt w 1).length

private def sourceHeader (size : Word → ℕ) (w : Word) : Word :=
  binaryField (natBits (size w))

private theorem header_fp {size : Word → ℕ} (h : UnaryFn size) :
    sourceHeader size ∈ FP :=
  mem_FP_comp (bits_mem_FP h) binaryField_fp

private theorem sourceDimension_fp : UnaryFn sourceDimension :=
  UnaryFn.length (fieldAt_fp id_mem_FP (UnaryFn.const 0))

private theorem sourceStep_fp : UnaryFn sourceStep :=
  UnaryFn.length (fieldAt_fp id_mem_FP (UnaryFn.const 1))

private def sourceShape (w : Word) : Word := fieldAt (fieldAt w 2) 0
private def sourceCenter (w : Word) : Word := fieldAt (fieldAt w 2) 1
private def sourceNormal (w : Word) : Word := fieldAt (fieldAt w 3) 0

private theorem sourceShape_fp : sourceShape ∈ FP :=
  fieldAt_fp (fieldAt_fp id_mem_FP (UnaryFn.const 2)) (UnaryFn.const 0)

private theorem sourceCenter_fp : sourceCenter ∈ FP :=
  fieldAt_fp (fieldAt_fp id_mem_FP (UnaryFn.const 2)) (UnaryFn.const 1)

private theorem sourceNormal_fp : sourceNormal ∈ FP :=
  fieldAt_fp (fieldAt_fp id_mem_FP (UnaryFn.const 3)) (UnaryFn.const 0)

private def shapeAt (w : Word) : Word :=
  let n := sourceDimension (pairFst w)
  let j := (pairSnd w).length
  rationalFields (fieldAt (fieldAt (sourceShape (pairFst w)) (j / n)) (j % n))

private theorem shapeAt_fp : shapeAt ∈ FP := by
  have dim := sourceDimension_fp.comp Cobham.fstBlock_mem_FP
  have shape := mem_FP_comp Cobham.fstBlock_mem_FP sourceShape_fp
  let cell (w : Word) :=
    fieldAt (fieldAt (sourceShape (pairFst w)) ((pairSnd w).length / sourceDimension (pairFst w)))
      ((pairSnd w).length % sourceDimension (pairFst w))
  have cell_fp : cell ∈ FP :=
    fieldAt_fp (fieldAt_fp shape (UnaryFn.index.div dim)) (UnaryFn.index.mod dim)
  change (rationalFields ∘ cell) ∈ FP
  exact mem_FP_comp cell_fp rationalFields_fp

private def sourceMatrix (w : Word) : Word :=
  emit (fun v => sourceDimension v * sourceDimension v) shapeAt w

private theorem sourceMatrix_fp : sourceMatrix ∈ FP :=
  emit_fp (sourceDimension_fp.mul sourceDimension_fp) shapeAt_fp

private def emitVector (read : Word → Word) (w : Word) : Word :=
  emit sourceDimension (fun v =>
    rationalFields (fieldAt (read (pairFst v)) (pairSnd v).length)) w

private theorem emitVector_fp {read : Word → Word} (h : read ∈ FP) :
    emitVector read ∈ FP := by
  let cell (w : Word) := fieldAt (read (pairFst w)) (pairSnd w).length
  have cell_fp : cell ∈ FP :=
    fieldAt_fp (mem_FP_comp Cobham.fstBlock_mem_FP h) UnaryFn.index
  exact emit_fp sourceDimension_fp
    (show (rationalFields ∘ cell) ∈ FP from mem_FP_comp cell_fp rationalFields_fp)

private def padding (w : Word) : Word := emit sourceStep (fun _ => chunk [0]) w

private theorem padding_fp : padding ∈ FP :=
  emit_fp sourceStep_fp (constFn_mem_FP _)

private def prepareWord (w : Word) : Word :=
  sourceHeader sourceDimension w ++ sourceHeader sourceStep w ++ sourceMatrix w ++
    emitVector sourceCenter w ++ emitVector sourceNormal w ++ padding w

private theorem prepareWord_fp : prepareWord ∈ FP :=
  Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP
      (Cobham.appendFn_mem_FP
        (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (header_fp sourceDimension_fp)
          (header_fp sourceStep_fp)) sourceMatrix_fp) (emitVector_fp sourceCenter_fp))
      (emitVector_fp sourceNormal_fp)) padding_fp

private theorem chunk_append (a b : List ℕ) : chunk (a ++ b) = chunk a ++ chunk b := by
  simp [chunk, BooleanWordCodecsTM2.encodeSymbols, Lax759944.BinaryWordEncoding.encode,
    List.flatMap_append]

private theorem child_blocks (w : Word) (i : ℕ) :
    pairFst (child w i) = w ∧ (pairSnd (child w i)).length = i := by
  simp [child]

private theorem source_d_exact {d : ℕ} (k : ℕ) (state : EllipsoidState d) (row : ShortRow d) :
    sourceDimension (ellipsoidStepInput k state row) = d := by
  simp [sourceDimension, ellipsoidStepInput, fieldAt_pack]

private theorem source_k_exact {d : ℕ} (k : ℕ) (state : EllipsoidState d) (row : ShortRow d) :
    sourceStep (ellipsoidStepInput k state row) = k := by
  simp [sourceStep, ellipsoidStepInput, fieldAt_pack]

private theorem matrix_exact {d : ℕ} (k : ℕ) (state : EllipsoidState d) (row : ShortRow d) :
    sourceMatrix (ellipsoidStepInput k state row) =
      chunk (WordDecoding.encodeRows (fun i j => state.1 i j)) := by
  let w := ellipsoidStepInput k state row
  unfold sourceMatrix
  rw [RamReadMatrix.encodeRows_flat]
  apply OptimalPrimalWordFP.emit_vector (x := fun i : Fin (d*d) => state.1 i.divNat i.modNat)
  · simp [source_d_exact]
  · intro j
    simp only [shapeAt, child_blocks, source_d_exact]
    have raw : sourceShape w = tab (fun i : Fin d => pointWord (state.1 i)) := by
      simp [w, sourceShape, ellipsoidStepInput, EllipsoidState.word, fieldAt_pack]
    change rationalFields (fieldAt (fieldAt (sourceShape w) (j.divNat).val) (j.modNat).val) = _
    rw [raw, fieldAt_tab, pointWord, fieldAt_tab, rationalFields_ratBits]

private theorem vector_exact {d : ℕ} (w : Word) (read : Word → Word) (x : Point d)
    (dimension : sourceDimension w = d) (values : read w = pointWord x) :
    emitVector read w = chunk (encodeVector x) := by
  apply OptimalPrimalWordFP.emit_vector _ _ _ x dimension
  intro j
  simp only [child_blocks, values, pointWord, fieldAt_tab, rationalFields_ratBits]

private theorem padding_exact {w : Word} {k : ℕ} (hk : sourceStep w = k) :
    padding w = chunk (List.replicate k 0) := by
  unfold padding emit
  rw [hk]
  clear hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ', chunk_append]
    rfl

private def asNative {d : ℕ} (k : ℕ) (state : EllipsoidState d) (row : ShortRow d)
    (dimension : 2 ≤ d)
    (positive : let a : Point d := fun i => (row.coeff i : ℚ); 0 < a ⬝ᵥ (state.1 *ᵥ a)) : Input :=
  ⟨d, k, state.1, state.2, fun i => (row.coeff i : ℚ), dimension, positive⟩

private theorem prepareWord_exact {d : ℕ} (k : ℕ) (state : EllipsoidState d) (row : ShortRow d)
    (dimension : 2 ≤ d) (positive : let a : Point d := fun i => (row.coeff i : ℚ);
      0 < a ⬝ᵥ (state.1 *ᵥ a)) :
    prepareWord (ellipsoidStepInput k state row) = chunk ((asNative k state row dimension positive).words) := by
  let w := ellipsoidStepInput k state row
  have hc : sourceCenter w = pointWord state.2 := by
    simp [w, sourceCenter, ellipsoidStepInput, EllipsoidState.word, fieldAt_pack]
  have hn : sourceNormal w = pointWord (fun i => (row.coeff i : ℚ)) := by
    simp [w, sourceNormal, ellipsoidStepInput, rowWord, fieldAt_pack]
  have hD := source_d_exact k state row
  have hK := source_k_exact k state row
  unfold prepareWord sourceHeader
  rw [hD, hK, binaryField_bits, binaryField_bits, matrix_exact,
    vector_exact w _ _ hD hc, vector_exact w _ _ hD hn, padding_exact hK]
  simp [Input.words, asNative, ← chunk_append, List.append_assoc]


private def Input.flatOutput (a : Input) : Fin (a.d * a.d + a.d) → ℚ :=
  Fin.addCases (fun i => a.shiftedShape i.divNat i.modNat) a.shiftedCenter

private theorem Input.flatOutput_exact (a : Input) : a.output = encodeVector a.flatOutput := by
  rw [Input.output, RamReadMatrix.encodeRows_flat, RamWriteVector.encodeVector_split]
  simp [Input.flatOutput]

private def resultDimension (w : Word) : ℕ := (pairFst w).length
private theorem resultDimension_fp : UnaryFn resultDimension :=
  UnaryFn.length Cobham.fstBlock_mem_FP

private def coordinate (input : Word → Word) (idx : Word → ℕ) : Word → Word :=
  recoverRat ∘ RationalWordInputsFP.readAt (fun w => 3 * idx w) input

private theorem coordinate_fp {input : Word → Word} {idx : Word → ℕ}
    (inputFP : input ∈ FP) (indexFP : UnaryFn idx) : coordinate input idx ∈ FP :=
  mem_FP_comp (RationalWordInputsFP.readAt_fp ((UnaryFn.const 3).mul indexFP) inputFP) recoverRat_fp

private theorem coordinate_exact {input : Word → Word} {idx : Word → ℕ} (w : Word)
    (a : Input) (j : Fin (a.d * a.d + a.d)) (words : input w = chunk a.output)
    (offset : idx w = j.val) : coordinate input idx w = ratBits (a.flatOutput j) := by
  rw [a.flatOutput_exact] at words
  have rational : RationalWordInputsFP.readAt (fun w => 3 * idx w) input w =
      rat (a.flatOutput j) := by
    apply RationalWordInputsFP.readAt_agrees w (encodeVector a.flatOutput) _ (3 * j.val) words
      (by rw [offset])
    · rw [WordDecoding.encodeVector_length]
      have := j.isLt
      omega
    · exact FixedBlockWordSlices.vector_slice a.flatOutput j
  exact (congrArg recoverRat rational).trans (recoverRat_rat _)

private def shapeResultWords (w : Word) : Word := pairSnd (pairFst (pairFst w))
private def shapeResultIndex (w : Word) : ℕ :=
  resultDimension (pairFst (pairFst w)) * (pairSnd (pairFst w)).length + (pairSnd w).length
private def shapeResultEntry := coordinate shapeResultWords shapeResultIndex
private def shapeResultRow (w : Word) : Word :=
  emit (fun v => resultDimension (pairFst v)) (fun v => frame (shapeResultEntry v)) w
private def shapeResult (w : Word) : Word :=
  emit resultDimension (fun v => frame (shapeResultRow v)) w

private theorem shapeResult_fp : shapeResult ∈ FP := by
  have first := Cobham.fstBlock_mem_FP
  have input : shapeResultWords ∈ FP := mem_FP_comp (mem_FP_comp first first) Cobham.sndBlock_mem_FP
  have dimension : UnaryFn (fun w => resultDimension (pairFst (pairFst w))) :=
    resultDimension_fp.comp (mem_FP_comp first first)
  have idx : UnaryFn shapeResultIndex :=
    (dimension.mul (UnaryFn.index.comp first)).add UnaryFn.index
  exact emit_fp resultDimension_fp (frame_fp (emit_fp (resultDimension_fp.comp first)
    (frame_fp (coordinate_fp input idx))))

private def centerResultWords (w : Word) : Word := pairSnd (pairFst w)
private def centerResultIndex (w : Word) : ℕ :=
  let n := resultDimension (pairFst w)
  n * n + (pairSnd w).length
private def centerResultEntry := coordinate centerResultWords centerResultIndex
private def centerResult (w : Word) : Word :=
  emit resultDimension (fun v => frame (centerResultEntry v)) w

private theorem centerResult_fp : centerResult ∈ FP := by
  have dimension := resultDimension_fp.comp Cobham.fstBlock_mem_FP
  have input : centerResultWords ∈ FP :=
    mem_FP_comp Cobham.fstBlock_mem_FP Cobham.sndBlock_mem_FP
  have idx : UnaryFn centerResultIndex := (dimension.mul dimension).add UnaryFn.index
  exact emit_fp resultDimension_fp (frame_fp (coordinate_fp input idx))

private def restoreState (w : Word) : Word := pack [shapeResult w, centerResult w]

private theorem restoreState_fp : restoreState ∈ FP := by
  apply mem_FP_of_eq (Cobham.appendFn_mem_FP (frame_fp shapeResult_fp) (frame_fp centerResult_fp))
  intro w
  simp [restoreState, pack]

private theorem restoreState_exact (a : Input) (w : Word)
    (dim : resultDimension w = a.d) (answer : pairSnd w = chunk a.output) :
    restoreState w = (show EllipsoidState a.d from (a.shiftedShape, a.shiftedCenter)).word := by
  have shape : shapeResult w = tab (fun i => pointWord (a.shiftedShape i)) := by
    apply emit_frames _ _ w _ dim
    intro i
    apply emit_frames _ _ _ _ (by simp [child_blocks, dim])
    intro j
    let square : Fin (a.d * a.d) := finProdFinEquiv (i, j)
    let atCol : Fin (a.d * a.d + a.d) := square.castAdd a.d
    have index : shapeResultIndex (child (child w i.val) j.val) = atCol.val := by
      simp only [shapeResultIndex, child_blocks, dim]
      change a.d * i.val + j.val = j.val + a.d * i.val
      exact Nat.add_comm _ _
    have words : shapeResultWords (child (child w i.val) j.val) = chunk a.output := by
      simpa only [shapeResultWords, child_blocks] using answer
    have val : a.flatOutput atCol = a.shiftedShape i j := by
      have eq : (finProdFinEquiv.symm square : Fin a.d × Fin a.d) = (i, j) :=
        finProdFinEquiv.symm_apply_apply _
      rw [finProdFinEquiv_symm_apply] at eq
      rcases Prod.mk.inj eq with ⟨hi,hj⟩
      simp only [Input.flatOutput, atCol, Fin.addCases_left, hi, hj]
    exact (coordinate_exact _ a atCol words index).trans (congrArg ratBits val)
  have center : centerResult w = pointWord a.shiftedCenter := by
    apply emit_frames _ _ w _ dim
    intro j
    let atCol : Fin (a.d * a.d + a.d) := Fin.natAdd (a.d * a.d) j
    have index : centerResultIndex (child w j.val) = atCol.val := by
      simp only [centerResultIndex, child_blocks, dim]
      rfl
    have words : centerResultWords (child w j.val) = chunk a.output := by
      simpa only [centerResultWords, child_blocks] using answer
    have val : a.flatOutput atCol = a.shiftedCenter j := Fin.addCases_right j
    exact (coordinate_exact _ a atCol words index).trans (congrArg ratBits val)
  simp [restoreState, EllipsoidState.word, shape, center]

private theorem nativeBoolean :
    ∃ f : Word → Word, f ∈ FP ∧ ∀ a : Input, f (chunk a.words) = chunk a.output := by
  obtain ⟨native⟩ := nativePolytime
  exact ⟨FiniteNaturalWordFP.symbolRun native, FiniteNaturalWordFP.symbolRun_mem_FP native,
    fun a => FiniteNaturalWordFP.symbolRun_agreement native a⟩

private theorem performed_word (f : Word → Word)
    (agrees : ∀ a : Input, f (chunk a.words) = chunk a.output)
    {d : ℕ} (step : ℕ) (state : EllipsoidState d) (row : ShortRow d) (hd : 2 ≤ d)
    (hp : let a : Point d := fun i => (row.coeff i : ℚ); 0 < a ⬝ᵥ (state.1 *ᵥ a)) :
    restoreState (pair (fieldAt (ellipsoidStepInput step state row) 0)
      (f (prepareWord (ellipsoidStepInput step state row)))) = (ellipsoidStep step state row).word := by
  let args := asNative step state row hd hp
  let w := ellipsoidStepInput step state row
  let combined := pair (fieldAt w 0) (f (prepareWord w))
  have size : resultDimension combined = args.d := by
    simp [w, combined, resultDimension, args, asNative, ellipsoidStepInput, fieldAt_pack]
  have nativeExact : pairSnd combined = chunk args.output := by
    change pairSnd (pair (fieldAt w 0) (f (prepareWord w))) = _
    rw [pairSnd_pair, show prepareWord w = chunk args.words from prepareWord_exact step state row hd hp]
    exact agrees args
  have grid : gridDenominator (2 * step + 2) (2 * d + 4) d = 2 ^ (2 * step + 3 * d + 9) := by
    unfold gridDenominator
    congr 1
    omega
  have eq : (show EllipsoidState args.d from (args.shiftedShape, args.shiftedCenter)) =
      ellipsoidStep step state row := by
    ext
    · simp only [args, asNative, Input.shiftedShape, ellipsoidStep, grid]
    · simp only [args, asNative, Input.shiftedCenter, ellipsoidStep, grid]
  change restoreState combined = _
  rw [restoreState_exact args combined size nativeExact, eq]
  rfl

set_option maxHeartbeats 700000 in
theorem ellipsoidStep_fp_verified :
    ∃ performStep : Word → Word, performStep ∈ Complexity.FP ∧
      ∀ {d : ℕ} (step : ℕ) (state : EllipsoidState d) (row : ShortRow d),
      2 ≤ d →
      (let a : Point d := fun i => (row.coeff i : ℚ); 0 < a ⬝ᵥ (state.1 *ᵥ a)) →
      performStep (ellipsoidStepInput step state row) = (ellipsoidStep step state row).word := by
  obtain ⟨f, fp, agrees⟩ := nativeBoolean
  let joint (w : Word) := pair (fieldAt w 0) (f (prepareWord w))
  have onNative : (f ∘ prepareWord) ∈ FP :=
    mem_FP_comp (f := prepareWord) (g := f) prepareWord_fp fp
  have dimFP : (fun w => fieldAt w 0) ∈ FP :=
    fieldAt_fp (f := id) id_mem_FP (UnaryFn.const 0)
  have hFP : joint ∈ FP :=
    mem_FP_pair (a := fun w => fieldAt w 0) (b := f ∘ prepareWord) dimFP onNative
  have resultFP : (restoreState ∘ joint) ∈ FP :=
    mem_FP_comp (f := joint) (g := restoreState) hFP restoreState_fp
  refine ⟨restoreState ∘ joint, resultFP, ?_⟩
  intro d step state row hd hp
  have exactWord := @performed_word f agrees d step state row hd hp
  simpa only [Function.comp_apply, joint] using exactWord

end SantaClaus.Oracle.NativeEllipsoid

namespace SantaClaus.Oracle

open scoped Matrix
open Complexity FairDivision.Optimization UniformLaxProgramFP RationalWordOpsFP

-- uses: Lax109476Proofs.RamEllipsoidStep.ellipsoidStep_spec Lax109476Proofs.RamEllipsoidBitBounds.wordWidth_sufficient
theorem ellipsoidStep_fp :
    ∃ performStep : Word → Word, performStep ∈ Complexity.FP ∧
      ∀ {d : ℕ} (step : ℕ) (state : EllipsoidState d) (row : ShortRow d),
      2 ≤ d →
      (let a : Point d := fun i => (row.coeff i : ℚ); 0 < a ⬝ᵥ (state.1 *ᵥ a)) →
      performStep (ellipsoidStepInput step state row) = (ellipsoidStep step state row).word := by
  exact NativeEllipsoid.ellipsoidStep_fp_verified

structure SearchFamily (Problem : Type) where
  dim : Problem → ℕ
  system : (p : Problem) → ShortSystem (dim p)
  Output : Problem → Type
  publicProblem : Problem → Word
  outputWord : (p : Problem) → Output p → Word
  oracle : Problem → WordOracle
  callback : (p : Problem) → Decision (system p) (Output p)

def SearchFamily.callbackInput {Problem : Type} (family : SearchFamily Problem)
    (p : Problem) (x : Point (family.dim p)) : Word :=
  pack [family.publicProblem p, pointWord x]

def SearchFamily.searchInput {Problem : Type} (family : SearchFamily Problem)
    (p : Problem) : Word :=
  pack [family.publicProblem p, (family.system p).publicWord]

def SearchFamily.CallbackRuns {Problem : Type} (family : SearchFamily Problem)
    (program : OracleProgram) (queryBudget : Problem → ℕ) (timeBudget : Problem → ℕ → ℕ) : Prop :=
  ∀ (p : Problem) (x : Point (family.dim p)) (pointCap : ℕ),
    (pointWord x).length ≤ pointCap →
    ∃ q ≤ queryBudget p,
      OracleRuns program (family.oracle p) (family.callbackInput p x)
        ((family.callback p x).word (family.outputWord p)) q (timeBudget p pointCap : ℝ)

private theorem searchPack_fp {fs : List (Word → Word)} (hfs : ∀ f ∈ fs, f ∈ FP) :
    (fun w => pack (fs.map (fun f => f w))) ∈ FP := by
  induction fs with
  | nil => exact constFn_mem_FP []
  | cons f fs ih =>
    exact Cobham.appendFn_mem_FP (frame_fp (hfs f (by simp)))
      (ih fun g hg => hfs g (by simp [hg]))

private theorem searchField_fp {f : Word → Word} (hf : f ∈ FP) (i : ℕ) :
    (fun w => fieldAt (f w) i) ∈ FP := fieldAt_fp hf (UnaryFn.const i)

/-- The original-dimensional prefix of a padded callback point. -/
private def projectWord (dim : Word → ℕ) : Word → Word :=
  emit (dim ∘ pairFst) (fun w => frame (fieldAt (pairSnd (pairFst w)) (pairSnd w).length))

private theorem projectWord_fp {dim : Word → ℕ} (h : UnaryFn dim) : projectWord dim ∈ FP := by
  have hp := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.sndBlock_mem_FP
  exact emit_fp (h.comp Cobham.fstBlock_mem_FP) (frame_fp (fieldAt_fp hp UnaryFn.index))

private theorem projectWord_exact {dim : Word → ℕ} {d : ℕ} (header : Word) (x : Point (d + 2))
    (h : dim header = d) :
    projectWord dim (pair header (pointWord x)) = pointWord (projectPoint x) := by
  apply emit_frames _ _ _ _ (by simpa using h)
  intro i
  have hcast : (Fin.castAdd 2 i : Fin (d + 2)).val = i.val := rfl
  simp only [repairChild_first, repairChild_index, pairSnd_pair, pointWord, projectPoint]
  rw [← hcast, fieldAt_tab]

private theorem searchPack2_fp {f g : Word → Word} (hf : f ∈ FP) (hg : g ∈ FP) :
    (fun w => pack [f w, g w]) ∈ FP := by
  simpa only [pack, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
    Cobham.appendFn_mem_FP (frame_fp hf) (frame_fp hg)

private def padRowWord (w : Word) : Word :=
  pack [fieldAt w 0 ++ pack [ratBits 0, ratBits 0], fieldAt w 1]

private theorem padRowWord_fp : padRowWord ∈ FP := by
  have hleft := Cobham.appendFn_mem_FP (searchField_fp id_mem_FP 0)
    (constFn_mem_FP (pack [ratBits 0, ratBits 0]))
  have hright := searchField_fp id_mem_FP 1
  unfold padRowWord
  exact searchPack2_fp hleft hright

private theorem padRowWord_exact {d : ℕ} (r : ShortRow d) :
    padRowWord (rowWord r) = rowWord (padRow r) := by
  have hcast (h : d ≤ d + 2) (i : Fin d) : Fin.castLE h i = Fin.castAdd 2 i := Fin.ext rfl
  have heq : List.ofFn (fun i => ratBits ((padRow r).coeff i : ℚ)) =
      List.ofFn (fun i => ratBits (r.coeff i : ℚ)) ++ [ratBits 0, ratBits 0] := by
    rw [List.ofFn_add]
    simp [padRow, hcast, List.ofFn_succ]
  have h0 : fieldAt (rowWord r) 0 = pointWord (fun i => (r.coeff i : ℚ)) :=
    fieldAt_pack _ _ (by simp)
  have h1 : fieldAt (rowWord r) 1 = ratBits (r.rhs : ℚ) :=
    fieldAt_pack _ _ (by simp)
  rw [padRowWord, h0, h1]
  simp only [rowWord, pointWord, tab, heq, pack, List.flatMap_append]
  rfl

private theorem searchPack3_fp {f g h : Word → Word} (hf : f ∈ FP) (hg : g ∈ FP)
    (hh : h ∈ FP) : (fun w => pack [f w, g w, h w]) ∈ FP :=
  searchPack_fp (fs := [f, g, h]) (by simp [hf, hg, hh])

private theorem searchPack4_fp {f g h i : Word → Word} (hf : f ∈ FP) (hg : g ∈ FP)
    (hh : h ∈ FP) (hi : i ∈ FP) : (fun w => pack [f w, g w, h w, i w]) ∈ FP :=
  searchPack_fp (fs := [f, g, h, i]) (by simp [hf, hg, hh, hi])

private def controllerRepairState {d : ℕ} (instanceWord : Word) (ε : ℚ) (z : Point d)
    (rows : List (ShortRow d)) : Word := pack [instanceWord, ratBits ε, repairInput z rows]

private def controllerRepairInput (w : Word) : Word := fieldAt w 2

private def controllerOriginalDim (w : Word) : ℕ := repairDimension (controllerRepairInput w) - 2

private def controllerRepairPrepare (solve : Word → Word) (w : Word) : Word :=
  let y := solve (controllerRepairInput w)
  pack [w, pack [fieldAt w 0, projectWord controllerOriginalDim (pair w y)]]

private theorem controllerRepairInput_fp : controllerRepairInput ∈ FP :=
  searchField_fp id_mem_FP 2

set_option maxHeartbeats 3000000 in
private theorem controllerRepairPrepare_fp {solve : Word → Word} (hsolve : solve ∈ FP) :
    controllerRepairPrepare solve ∈ FP := by
  let x : Word → Word := fun w => pair w (solve (controllerRepairInput w))
  let projected : Word → Word := projectWord controllerOriginalDim ∘ x
  have hy := mem_FP_comp (f := controllerRepairInput) (g := solve) controllerRepairInput_fp hsolve
  have hpair : x ∈ FP := Cobham.pairFn_mem_FP id_mem_FP hy
  have hdim : UnaryFn controllerOriginalDim :=
    (repairDimension_fp.comp controllerRepairInput_fp).sub (UnaryFn.const 2)
  have hproj : projected ∈ FP := mem_FP_comp (f := x) (g := projectWord controllerOriginalDim)
    hpair (projectWord_fp (dim := controllerOriginalDim) hdim)
  have hpub := searchField_fp (f := id) id_mem_FP 0
  have hpacket := searchPack2_fp (f := fun w => fieldAt w 0) (g := projected) hpub hproj
  have h := searchPack2_fp (f := id) id_mem_FP hpacket
  exact mem_FP_of_eq (g := controllerRepairPrepare solve) h (fun _ => rfl)

private theorem controllerRepairPrepare_exact {solve : Word → Word}
    (hsolve : ∀ {d : ℕ} (z : Point d) (rows : List (ShortRow d)),
      RepairIndependent rows → solve (repairInput z rows) = pointWord (repairPoint z rows))
    {d : ℕ} (instanceWord : Word) (ε : ℚ) (z : Point (d + 2)) (rows : List (ShortRow (d + 2)))
    (hrows : RepairIndependent rows) :
    controllerRepairPrepare solve (controllerRepairState instanceWord ε z rows) =
      pack [controllerRepairState instanceWord ε z rows,
        pack [instanceWord, pointWord (projectPoint (repairPoint z rows))]] := by
  let carry := controllerRepairState instanceWord ε z rows
  have hin : controllerRepairInput carry = repairInput z rows := by
    simp [carry, controllerRepairInput, controllerRepairState, fieldAt_pack]
  have hpub : fieldAt carry 0 = instanceWord := by
    simp [carry, controllerRepairState, fieldAt_pack]
  have hdim : controllerOriginalDim carry = d := by
    simp [controllerOriginalDim, hin, repairDimension_exact]
  change controllerRepairPrepare solve carry =
    pack [carry, pack [instanceWord, pointWord (projectPoint (repairPoint z rows))]]
  simp only [controllerRepairPrepare, hin, hpub, hsolve _ _ hrows, projectWord_exact _ _ hdim]

private def controllerRepairEncode {d : ℕ} {Output : Type} (encode : Output → Word) :
    RepairStop d Output → Word
  | .centralCut row => pack [[true], rowWord row]
  | .output out => pack [[false], pack [[true], encode out]]
  | .infeasible | .exhausted => pack [[false], pack [[false]]]

private def controllerCutInput (w : Word) : Word :=
  let input := controllerRepairInput (fieldAt w 0)
  let cut := padRowWord (fieldAt (fieldAt w 1) 1)
  pack [fieldAt input 0, [false], fieldAt input 2, pack [cut]]

private theorem controllerCutInput_fp : controllerCutInput ∈ FP := by
  have hu := searchField_fp id_mem_FP 0
  have hi := mem_FP_comp hu controllerRepairInput_fp
  have hc := mem_FP_comp (searchField_fp (searchField_fp id_mem_FP 1) 1) padRowWord_fp
  exact searchPack4_fp (searchField_fp hi 0) (constFn_mem_FP [false]) (searchField_fp hi 2)
    (by simpa [pack] using frame_fp hc)

private theorem controllerCutInput_exact {d : ℕ} (instanceWord : Word) (ε : ℚ)
    (z : Point (d + 2)) (rows : List (ShortRow (d + 2))) (row : ShortRow d) :
    controllerCutInput (pack [controllerRepairState instanceWord ε z rows,
      pack [[false], rowWord row]]) = repairInput z [padRow row] := by
  simp [controllerCutInput, controllerRepairInput, controllerRepairState, repairInput,
    fieldAt_pack, padRowWord_exact]

open scoped Classical in
private def controllerZeroNormal (w : Word) : Prop :=
  ∀ i < repairDimension (controllerCutInput w),
    let g := repairCoefficient (controllerCutInput w) 0 i
    RationalWordOrderFP.le g (rat 0) ∧ RationalWordOrderFP.le (rat 0) g

private theorem controllerZeroNormal_fp : FPPred controllerZeroNormal := by
  have hd := repairDimension_fp.comp controllerCutInput_fp
  have hw := mem_FP_comp Cobham.fstBlock_mem_FP controllerCutInput_fp
  have hc := repairCoefficient_fp hw (UnaryFn.const 0) UnaryFn.index
  have hz := constFn_mem_FP (rat 0)
  have ht := (RationalWordOrderFP.le_pred hc hz).and (RationalWordOrderFP.le_pred hz hc)
  apply (FPPred.forall_lt hd ht).of_iff
  intro w
  simp [controllerZeroNormal]

private theorem controllerZeroNormal_exact {d : ℕ} (instanceWord : Word) (ε : ℚ)
    (z : Point (d + 2)) (rows : List (ShortRow (d + 2))) (row : ShortRow d) :
    controllerZeroNormal (pack [controllerRepairState instanceWord ε z rows,
      pack [[false], rowWord row]]) ↔ (padRow row).coeff = 0 := by
  rw [controllerZeroNormal, controllerCutInput_exact, repairDimension_exact]
  have hc (i : Fin (d + 2)) :
      repairCoefficient (repairInput z [padRow row]) 0 i = rat ((padRow row).coeff i : ℚ) :=
    repairCoefficient_exact z [padRow row] ⟨0, by simp⟩ i
  constructor
  · intro h
    funext i
    have hi := h i i.isLt
    simp only [hc i, RationalWordOrderFP.le_exact] at hi
    have he : ((padRow row).coeff i : ℚ) = 0 := le_antisymm hi.1 hi.2
    exact_mod_cast he
  · intro h i hi
    change RationalWordOrderFP.le (repairCoefficient (repairInput z [padRow row]) 0 i) (rat 0) ∧
      RationalWordOrderFP.le (rat 0) (repairCoefficient (repairInput z [padRow row]) 0 i)
    rw [hc ⟨i, hi⟩, h]
    simp [RationalWordOrderFP.le_exact]

private def controllerCentralCut (w : Word) : Prop :=
  let residual := repairResidualWord (child (controllerCutInput w) 0)
  let ε := rationalFields (fieldAt (fieldAt w 0) 1)
  ¬ RationalWordOrderFP.le (rat 0) (run .add residual ε)

private theorem controllerCentralCut_fp : FPPred controllerCentralCut := by
  have hd := mem_FP_comp (repairChild_fp controllerCutInput_fp (UnaryFn.const 0)) repairResidualWord_fp
  have he := mem_FP_comp (searchField_fp (searchField_fp id_mem_FP 0) 1) rationalFields_fp
  exact (RationalWordOrderFP.le_pred (constFn_mem_FP (rat 0)) (run_mem_FP .add hd he)).not

private theorem controllerCentralCut_exact {d : ℕ} (instanceWord : Word) (ε : ℚ)
    (z : Point (d + 2)) (rows : List (ShortRow (d + 2))) (row : ShortRow d) :
    controllerCentralCut (pack [controllerRepairState instanceWord ε z rows,
      pack [[false], rowWord row]]) ↔ ((padRow row).rhs : ℚ) + ε < (padRow row).value z := by
  have hr : repairResidualWord (child (repairInput z [padRow row]) 0) =
      rat (((padRow row).rhs : ℚ) - (padRow row).value z) :=
    repairResidualWord_exact z [padRow row] ⟨0, by simp⟩
  unfold controllerCentralCut
  rw [controllerCutInput_exact, hr]
  have he : fieldAt (fieldAt (pack [controllerRepairState instanceWord ε z rows,
    pack [[false], rowWord row]]) 0) 1 = ratBits ε := by
    simp [controllerRepairState, fieldAt_pack]
  simp only [he, rationalFields_ratBits, run_rat, RationalWordOrderFP.le_exact, not_le, Op.eval]
  constructor <;> intro h <;> linarith only [h]

private def controllerRepairAppend (w : Word) : Word :=
  let carry := fieldAt w 0
  let input := controllerRepairInput carry
  let cut := padRowWord (fieldAt (fieldAt w 1) 1)
  let next := pack [fieldAt input 0, false :: fieldAt input 1, fieldAt input 2,
    frame cut ++ fieldAt input 3]
  pack [fieldAt carry 0, fieldAt carry 1, next]

set_option maxHeartbeats 800000 in
private theorem controllerRepairAppend_fp : controllerRepairAppend ∈ FP := by
  have hw := searchField_fp id_mem_FP 0
  have hi := mem_FP_comp hw controllerRepairInput_fp
  have hc := mem_FP_comp (searchField_fp (searchField_fp id_mem_FP 1) 1) padRowWord_fp
  have hnext := searchPack4_fp (searchField_fp hi 0)
    (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) (searchField_fp hi 1))
    (searchField_fp hi 2) (Cobham.appendFn_mem_FP (frame_fp hc) (searchField_fp hi 3))
  have h := searchPack3_fp (searchField_fp hw 0) (searchField_fp hw 1) hnext
  refine mem_FP_of_eq h ?_
  intro w
  rfl

private theorem controllerRepairAppend_exact {d : ℕ} (instanceWord : Word) (ε : ℚ)
    (z : Point (d + 2)) (rows : List (ShortRow (d + 2))) (row : ShortRow d) :
    controllerRepairAppend (pack [controllerRepairState instanceWord ε z rows,
      pack [[false], rowWord row]]) = controllerRepairState instanceWord ε z (padRow row :: rows) := by
  simp [controllerRepairAppend, controllerRepairState, controllerRepairInput, repairInput, fieldAt_pack,
    padRowWord_exact]
  rfl

open scoped Classical in
private def controllerRepairClassify (w : Word) : Word :=
  let report := fieldAt w 1
  if fieldAt report 0 = [true] then oracleLoopDone (pack [[false], report])
  else if controllerZeroNormal w then oracleLoopDone (pack [[false], pack [[false]]])
  else if controllerCentralCut w then
    oracleLoopDone (pack [[true], padRowWord (fieldAt report 1)])
  else oracleLoopNext (controllerRepairAppend w)

set_option maxHeartbeats 800000 in
private theorem controllerRepairClassify_fp : controllerRepairClassify ∈ FP := by
  classical
  let reply (w : Word) := fieldAt w 1
  have hreply : reply ∈ FP := searchField_fp id_mem_FP 1
  have htag := FPWordPredicates.wordEq (searchField_fp hreply 0) (constFn_mem_FP [true])
  have hdone {f : Word → Word} (hf : f ∈ FP) : (fun w => oracleLoopDone (f w)) ∈ FP :=
    searchPack2_fp (constFn_mem_FP [false]) hf
  have hcontinue : (fun w => oracleLoopNext (controllerRepairAppend w)) ∈ FP :=
    searchPack2_fp (constFn_mem_FP [true]) controllerRepairAppend_fp
  have hcut := mem_FP_comp (searchField_fp hreply 1) padRowWord_fp
  unfold controllerRepairClassify
  exact htag.ite_mem_FP (hdone (searchPack2_fp (constFn_mem_FP [false]) hreply))
    (controllerZeroNormal_fp.ite_mem_FP (constFn_mem_FP _) (controllerCentralCut_fp.ite_mem_FP
      (hdone (searchPack2_fp (constFn_mem_FP [true]) hcut)) hcontinue))


private def controllerNatWord (w : Word) : Word := pack [[false], w, [true]]

private def controllerUnaryRat (n : Word → ℕ) (w : Word) : Word :=
  controllerNatWord (natBits (n w))

private def controllerPower (n : Word → ℕ) (f : Word → Word) (w : Word) : Word :=
  recoverRat (RationalWordFoldFP.fold true n (fun v => rationalFields (f (pairFst v))) w)

private def controllerFactorial (n : Word → ℕ) (w : Word) : Word :=
  recoverRat (RationalWordFoldFP.fold true n
    (fun v => rationalFields (controllerUnaryRat (fun t => (pairSnd t).length + 1) v)) w)

open scoped Classical in
private def controllerMax (a b : Word) : Word := if ratLE a b then b else a

private def controllerPaddedDim (w : Word) : ℕ := (fieldAt w 0).length + 2

private def controllerMagnitude (w : Word) : Word :=
  controllerMax (ratBits 1) (controllerMax (controllerNatWord (fieldAt w 1))
    (controllerNatWord (fieldAt w 2)))

private def controllerDimRat := controllerUnaryRat controllerPaddedDim
private def controllerDimSuccRat := controllerUnaryRat (fun w => controllerPaddedDim w + 1)

private def controllerScale (w : Word) : Word :=
  ratOp .mul (ratOp .mul (ratBits 2) (controllerDimSuccRat w))
    (ratOp .add (controllerNatWord (fieldAt w 1)) (ratBits 1))

private def controllerScaleGram (w : Word) : Word :=
  ratOp .mul (controllerDimRat w) (controllerPower (fun _ => 2) controllerMagnitude w)

private def controllerGram (w : Word) : Word :=
  ratOp .mul (controllerFactorial controllerPaddedDim w)
    (controllerPower controllerPaddedDim controllerScaleGram w)

private def controllerGrowthBase (w : Word) : Word :=
  ratOp .mul (controllerPower (fun _ => 3) controllerDimRat w)
    (controllerPower (fun _ => 2) controllerMagnitude w)

private def controllerGrowth (w : Word) : Word :=
  ratOp .add (ratBits 1) (ratOp .mul (controllerGrowthBase w) (controllerGram w))

private def controllerDenominator (w : Word) : Word :=
  ratOp .mul
    (ratOp .mul
      (ratOp .mul (ratBits 2) (controllerPower (fun u => controllerPaddedDim u + 1) controllerGrowth w))
      (ratOp .add (ratBits 1) (ratOp .mul (controllerDimRat w) (controllerGram w))))
    (controllerPower controllerPaddedDim controllerGram w)

private def controllerEps (w : Word) : Word :=
  pack [[false], [true], fieldAt (controllerDenominator w) 1]

private def controllerRadiusProduct (w : Word) : Word :=
  ratOp .mul (ratOp .mul (ratOp .mul (controllerDenominator w) (controllerDimSuccRat w))
    (controllerMagnitude w)) (controllerScale w)

private def controllerRadius (w : Word) : ℕ := (fieldAt (controllerRadiusProduct w) 1).length

private def controllerSteps (w : Word) : ℕ :=
  4 * (controllerPaddedDim w + 1) * (controllerRadius w * controllerPaddedDim w + 1)


private theorem controllerNatWord_fp : controllerNatWord ∈ FP :=
  searchPack3_fp (constFn_mem_FP [false]) id_mem_FP (constFn_mem_FP [true])

private theorem controllerNatWord_exact (n : ℕ) : controllerNatWord (natBits n) = ratBits (n : ℚ) := by
  simp [controllerNatWord, ratBits, show natBits 1 = [true] from rfl,
    not_lt_of_ge (Nat.cast_nonneg (α := ℚ) n)]

private theorem controllerUnaryRat_fp {n : Word → ℕ} (hn : UnaryFn n) :
    controllerUnaryRat n ∈ FP :=
  mem_FP_comp (Complexity.bits_mem_FP hn) controllerNatWord_fp

private theorem controllerPower_fp {n : Word → ℕ} {f : Word → Word} (hn : UnaryFn n) (hf : f ∈ FP) :
    controllerPower n f ∈ FP := by
  have h := mem_FP_comp (RationalWordFoldFP.fold_fp true hn
    (mem_FP_comp (mem_FP_comp Cobham.fstBlock_mem_FP hf) rationalFields_fp)) recoverRat_fp
  exact mem_FP_of_eq h (fun _ => rfl)

private theorem controllerPower_exact {n : Word → ℕ} {f : Word → Word} {w : Word} {a : ℚ}
    (ha : f w = ratBits a) : controllerPower n f w = ratBits (a ^ n w) := by
  unfold controllerPower
  rw [RationalWordFoldFP.fold_exact true w (fun _ => a) (by
    intro i _
    simp only [repairChild_first, ha, rationalFields_ratBits])]
  simp [recoverRat_rat]

private theorem controllerFactorial_fp {n : Word → ℕ} (hn : UnaryFn n) :
    controllerFactorial n ∈ FP := by
  have h := mem_FP_comp (RationalWordFoldFP.fold_fp true hn (mem_FP_comp
    (controllerUnaryRat_fp (UnaryFn.index.add (UnaryFn.const 1))) rationalFields_fp)) recoverRat_fp
  exact mem_FP_of_eq h (fun _ => rfl)

private theorem controllerFactorial_exact (n : Word → ℕ) (w : Word) :
    controllerFactorial n w = ratBits ((n w).factorial : ℚ) := by
  have hprod (k : ℕ) : ∏ i ∈ Finset.range k, ((i : ℚ) + 1) = (k.factorial : ℚ) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring
  unfold controllerFactorial
  rw [RationalWordFoldFP.fold_exact true w (fun i => (i : ℚ) + 1) (by
    intro i _
    simp [controllerUnaryRat, repairChild_index, controllerNatWord_exact, rationalFields_ratBits])]
  simp only [ite_true, recoverRat_rat, hprod]

private theorem controllerMax_fp {a b : Word → Word} (ha : a ∈ FP) (hb : b ∈ FP) :
    (fun w => controllerMax (a w) (b w)) ∈ FP := by
  classical
  unfold controllerMax
  exact (ratLE_fp ha hb).ite_mem_FP hb ha

private theorem controllerMax_exact (a b : ℚ) :
    controllerMax (ratBits a) (ratBits b) = ratBits (max a b) := by
  rw [controllerMax, max_def]
  simp only [ratLE_exact]
  split_ifs <;> rfl

private theorem controllerPaddedDim_fp : UnaryFn controllerPaddedDim :=
  (UnaryFn.length (searchField_fp id_mem_FP 0)).add (UnaryFn.const 2)

private theorem controllerDimSucc_fp : UnaryFn (fun w => controllerPaddedDim w + 1) :=
  controllerPaddedDim_fp.add (UnaryFn.const 1)

private theorem controllerMagnitude_fp : controllerMagnitude ∈ FP := by
  unfold controllerMagnitude
  have hbox := mem_FP_comp (searchField_fp id_mem_FP 1) controllerNatWord_fp
  have hbound := mem_FP_comp (searchField_fp id_mem_FP 2) controllerNatWord_fp
  exact controllerMax_fp (constFn_mem_FP _) (controllerMax_fp hbox hbound)

private theorem controllerDimRat_fp : controllerDimRat ∈ FP :=
  controllerUnaryRat_fp controllerPaddedDim_fp

private theorem controllerDimSuccRat_fp : controllerDimSuccRat ∈ FP :=
  controllerUnaryRat_fp controllerDimSucc_fp

private theorem controllerScale_fp : controllerScale ∈ FP := by
  unfold controllerScale
  have hbox := mem_FP_comp (searchField_fp id_mem_FP 1) controllerNatWord_fp
  exact ratOp_fp .mul (ratOp_fp .mul (constFn_mem_FP _) controllerDimSuccRat_fp)
    (ratOp_fp .add hbox (constFn_mem_FP _))

private theorem controllerScaleGram_fp : controllerScaleGram ∈ FP := by
  unfold controllerScaleGram
  exact ratOp_fp .mul controllerDimRat_fp (controllerPower_fp (UnaryFn.const 2) controllerMagnitude_fp)

private theorem controllerGram_fp : controllerGram ∈ FP := by
  unfold controllerGram
  exact ratOp_fp .mul (controllerFactorial_fp controllerPaddedDim_fp)
    (controllerPower_fp controllerPaddedDim_fp controllerScaleGram_fp)

private theorem controllerGrowthBase_fp : controllerGrowthBase ∈ FP := by
  unfold controllerGrowthBase
  exact ratOp_fp .mul (controllerPower_fp (UnaryFn.const 3) controllerDimRat_fp)
    (controllerPower_fp (UnaryFn.const 2) controllerMagnitude_fp)

private theorem controllerGrowth_fp : controllerGrowth ∈ FP := by
  unfold controllerGrowth
  exact ratOp_fp .add (constFn_mem_FP _) (ratOp_fp .mul controllerGrowthBase_fp controllerGram_fp)

private theorem controllerDenominator_fp : controllerDenominator ∈ FP := by
  unfold controllerDenominator
  have hleft := ratOp_fp .mul (constFn_mem_FP (ratBits 2))
    (controllerPower_fp controllerDimSucc_fp controllerGrowth_fp)
  have hmiddle := ratOp_fp .add (constFn_mem_FP (ratBits 1))
    (ratOp_fp .mul controllerDimRat_fp controllerGram_fp)
  have hright := controllerPower_fp controllerPaddedDim_fp controllerGram_fp
  exact ratOp_fp .mul (ratOp_fp .mul hleft hmiddle) hright

private theorem controllerEps_fp : controllerEps ∈ FP := by
  unfold controllerEps
  exact searchPack3_fp (constFn_mem_FP _) (constFn_mem_FP _) (searchField_fp controllerDenominator_fp 1)

private theorem controllerRadiusProduct_fp : controllerRadiusProduct ∈ FP := by
  unfold controllerRadiusProduct
  exact ratOp_fp .mul (ratOp_fp .mul (ratOp_fp .mul controllerDenominator_fp controllerDimSuccRat_fp)
    controllerMagnitude_fp) controllerScale_fp

private theorem controllerRadius_fp : UnaryFn controllerRadius :=
  UnaryFn.length (searchField_fp controllerRadiusProduct_fp 1)

private theorem controllerSteps_fp : UnaryFn controllerSteps :=
  ((UnaryFn.const 4).mul controllerDimSucc_fp).mul
    ((controllerRadius_fp.mul controllerPaddedDim_fp).add (UnaryFn.const 1))

private theorem controllerPaddedDim_exact {d : ℕ} (sys : ShortSystem d) :
    controllerPaddedDim sys.publicWord = d + 2 := by
  simp [controllerPaddedDim, ShortSystem.publicWord, fieldAt_pack]

private theorem paddedMagnitude_exact {d : ℕ} (sys : ShortSystem d) :
    (padSystem sys).magnitude = sys.magnitude := by
  have hbox : sys.box ≤ sys.magnitude := (le_max_left _ _).trans (le_max_right _ _)
  have hone : 1 ≤ sys.magnitude := le_max_left _ _
  change max 1 (max sys.box sys.magnitude) = sys.magnitude
  rw [max_eq_right hbox, max_eq_right hone]

private theorem controllerBox_exact {d : ℕ} (sys : ShortSystem d) :
    controllerNatWord (fieldAt sys.publicWord 1) = ratBits (sys.box : ℚ) := by
  simp [ShortSystem.publicWord, fieldAt_pack, controllerNatWord_exact]

private theorem controllerBound_exact {d : ℕ} (sys : ShortSystem d) :
    controllerNatWord (fieldAt sys.publicWord 2) = ratBits (sys.bound : ℚ) := by
  simp [ShortSystem.publicWord, fieldAt_pack, controllerNatWord_exact]

private theorem controllerMagnitude_exact {d : ℕ} (sys : ShortSystem d) :
    controllerMagnitude sys.publicWord = ratBits ((padSystem sys).magnitude : ℚ) := by
  rw [controllerMagnitude, controllerBox_exact, controllerBound_exact, controllerMax_exact,
    controllerMax_exact, paddedMagnitude_exact]
  simp [ShortSystem.magnitude, Nat.cast_max]

private theorem controllerDimRat_exact {d : ℕ} (sys : ShortSystem d) :
    controllerDimRat sys.publicWord = ratBits ((d + 2 : ℕ) : ℚ) := by
  simp [controllerDimRat, controllerUnaryRat, controllerPaddedDim_exact, controllerNatWord_exact]

private theorem controllerDimSuccRat_exact {d : ℕ} (sys : ShortSystem d) :
    controllerDimSuccRat sys.publicWord = ratBits (((d + 2) + 1 : ℕ) : ℚ) := by
  simp [controllerDimSuccRat, controllerUnaryRat, controllerPaddedDim_exact, controllerNatWord_exact]

private theorem controllerScale_exact {d : ℕ} (sys : ShortSystem d) :
    controllerScale sys.publicWord = ratBits (ellipsoidScale (padSystem sys) : ℚ) := by
  rw [controllerScale, controllerDimSuccRat_exact, controllerBox_exact]
  simp [ratOp_exact, Op.eval, ellipsoidScale, padSystem]

private theorem controllerScaleGram_exact {d : ℕ} (sys : ShortSystem d) :
    controllerScaleGram sys.publicWord =
      ratBits ((d + 2) * (padSystem sys).magnitude ^ 2 : ℕ) := by
  rw [controllerScaleGram, controllerDimRat_exact, controllerPower_exact (controllerMagnitude_exact sys)]
  simp [ratOp_exact, Op.eval]

private theorem controllerGram_exact {d : ℕ} (sys : ShortSystem d) :
    controllerGram sys.publicWord = ratBits (gramBound (padSystem sys) : ℚ) := by
  rw [controllerGram, controllerFactorial_exact, controllerPower_exact (controllerScaleGram_exact sys)]
  simp [controllerPaddedDim_exact, ratOp_exact, Op.eval, gramBound]

private theorem controllerGrowthBase_exact {d : ℕ} (sys : ShortSystem d) :
    controllerGrowthBase sys.publicWord = ratBits (((d + 2) ^ 3 * (padSystem sys).magnitude ^ 2 : ℕ) : ℚ) := by
  rw [controllerGrowthBase, controllerPower_exact (controllerDimRat_exact sys),
    controllerPower_exact (controllerMagnitude_exact sys)]
  simp [ratOp_exact, Op.eval]

private theorem controllerGrowth_exact {d : ℕ} (sys : ShortSystem d) :
    controllerGrowth sys.publicWord = ratBits (repairGrowth (padSystem sys) : ℚ) := by
  rw [controllerGrowth, controllerGrowthBase_exact, controllerGram_exact]
  simp [ratOp_exact, Op.eval, repairGrowth]

private theorem controllerDenominator_exact {d : ℕ} (sys : ShortSystem d) :
    controllerDenominator sys.publicWord = ratBits (repairDenominator (padSystem sys) : ℚ) := by
  rw [controllerDenominator, controllerPower_exact (controllerGrowth_exact sys),
    controllerPower_exact (controllerGram_exact sys), controllerGram_exact, controllerDimRat_exact]
  simp [controllerPaddedDim_exact, ratOp_exact, Op.eval, repairDenominator]

private theorem controllerEps_exact {d : ℕ} (sys : ShortSystem d) :
    controllerEps sys.publicWord = ratBits (repairEps (padSystem sys)) := by
  let n := repairDenominator (padSystem sys)
  have hn : 0 < n := by
    simpa [n, repairEps] using repairEps_pos (padSystem sys)
  have hq : 0 < (n : ℚ)⁻¹ := inv_pos.mpr (by exact_mod_cast hn)
  have hf : fieldAt (ratBits (n : ℚ)) 1 = natBits n := by
    simp [ratBits, fieldAt_pack]
  rw [controllerEps, controllerDenominator_exact, hf]
  change pack [[false], [true], natBits n] = ratBits (1 / (n : ℚ))
  simp [one_div, ratBits, Rat.inv_natCast_num_of_pos hn, Rat.inv_natCast_den_of_pos hn,
    (not_lt_of_ge hq.le), show natBits 1 = [true] from rfl]

private theorem controllerRadiusProduct_exact {d : ℕ} (sys : ShortSystem d) :
    controllerRadiusProduct sys.publicWord =
      ratBits (((repairDenominator (padSystem sys) * (d + 2 + 1) *
        (padSystem sys).magnitude * ellipsoidScale (padSystem sys)) : ℕ) : ℚ) := by
  rw [controllerRadiusProduct, controllerDenominator_exact, controllerDimSuccRat_exact,
    controllerMagnitude_exact, controllerScale_exact]
  simp [ratOp_exact, Op.eval]

private theorem controllerSteps_exact {d : ℕ} (sys : ShortSystem d) :
    controllerSteps sys.publicWord = searchSteps sys := by
  have hnum (n : ℕ) : (fieldAt (ratBits (n : ℚ)) 1).length = n.size := by
    simp [ratBits, fieldAt_pack, natBits, Nat.size_eq_bits_len]
  unfold controllerSteps controllerRadius searchSteps Lax109476Proofs.EllipsoidSequence.thresholdSteps radiusBits
  rw [controllerPaddedDim_exact, controllerRadiusProduct_exact, hnum]


private theorem controllerRepairClassify_output (carry out : Word) :
    controllerRepairClassify (pack [carry, pack [[true], out]]) =
      oracleLoopDone (pack [[false], pack [[true], out]]) := by
  simp [controllerRepairClassify, fieldAt_pack]

open scoped Classical in
private theorem controllerRepairClassify_cut {d : ℕ} (instanceWord : Word) (ε : ℚ)
    (z : Point (d + 2)) (rows : List (ShortRow (d + 2))) (row : ShortRow d) :
    controllerRepairClassify (pack [controllerRepairState instanceWord ε z rows,
      pack [[false], rowWord row]]) =
      if (padRow row).coeff = 0 then oracleLoopDone (pack [[false], pack [[false]]])
      else if ((padRow row).rhs : ℚ) + ε < (padRow row).value z then
        oracleLoopDone (pack [[true], rowWord (padRow row)])
      else oracleLoopNext (controllerRepairState instanceWord ε z (padRow row :: rows)) := by
  let w := pack [controllerRepairState instanceWord ε z rows, pack [[false], rowWord row]]
  have hreport : fieldAt w 1 = pack [[false], rowWord row] := by simp [w, fieldAt_pack]
  have htag : fieldAt (pack [[false], rowWord row]) 0 ≠ [true] := by simp [fieldAt_pack]
  have hrow : fieldAt (pack [[false], rowWord row]) 1 = rowWord row := by simp [fieldAt_pack]
  have hz := controllerZeroNormal_exact instanceWord ε z rows row
  have hc := controllerCentralCut_exact instanceWord ε z rows row
  have hn := controllerRepairAppend_exact instanceWord ε z rows row
  change controllerRepairClassify w = _
  unfold controllerRepairClassify
  simp only [hreport, htag, ite_false, hrow, w, hz, hc, hn, padRowWord_exact]


private theorem controllerFalseWord_fp {n : Word → ℕ} (hn : UnaryFn n) :
    (fun w => List.replicate (n w) false) ∈ FP := by
  apply mem_FP_of_eq (flatMap_range_mem_FP (constFn_mem_FP [false]) hn.mem_FP)
  intro w
  simp only [List.length_replicate]
  generalize n w = k
  induction k with
  | zero => rfl
  | succ k ih => 
    rw [List.range_succ, List.flatMap_append, ih]
    simp [List.replicate_succ']

private def controllerZeroPoint (w : Word) : Word :=
  emit controllerPaddedDim (fun _ => frame (ratBits 0)) w

private def controllerZeroPointRow (w : Word) : Word :=
  let count (v : Word) := controllerPaddedDim (pairFst v)
  emit count (fun u => frame (ratBits
    (if (pairSnd (pairFst u)).length = (pairSnd u).length then 1 else 0))) w

private def controllerOneShape : Word → Word :=
  emit controllerPaddedDim (fun w => frame (controllerZeroPointRow w))

private theorem controllerZeroPoint_fp : controllerZeroPoint ∈ FP := by
  unfold controllerZeroPoint
  exact emit_fp controllerPaddedDim_fp (constFn_mem_FP _)

private theorem controllerZeroPointRow_fp : controllerZeroPointRow ∈ FP := by
  unfold controllerZeroPointRow
  have hi := UnaryFn.index.comp Cobham.fstBlock_mem_FP
  have he := (FPPred.eq hi UnaryFn.index).ite_mem_FP
    (constFn_mem_FP (frame (ratBits 1))) (constFn_mem_FP (frame (ratBits 0)))
  apply emit_fp (controllerPaddedDim_fp.comp Cobham.fstBlock_mem_FP)
  apply mem_FP_of_eq he
  intro w
  split_ifs <;> rfl

private theorem controllerOneShape_fp : controllerOneShape ∈ FP :=
  emit_fp controllerPaddedDim_fp (frame_fp controllerZeroPointRow_fp)

private theorem controllerZeroPoint_exact {d : ℕ} (sys : ShortSystem d) :
    controllerZeroPoint sys.publicWord = pointWord (0 : Point (d + 2)) := by
  unfold controllerZeroPoint pointWord
  apply emit_frames _ _ _ _ (controllerPaddedDim_exact sys)
  intro i
  rfl

private theorem controllerOneShape_exact {d : ℕ} (sys : ShortSystem d) :
    controllerOneShape sys.publicWord =
      tab (fun i => pointWord ((1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℚ) i)) := by
  unfold controllerOneShape
  apply emit_frames _ _ _ _ (controllerPaddedDim_exact sys)
  intro i
  unfold controllerZeroPointRow pointWord
  apply emit_frames _ _ _ _ (by simp [repairChild_first, controllerPaddedDim_exact])
  intro j
  simp only [repairChild_first, repairChild_index, Matrix.one_apply, Fin.ext_iff]

private def controllerSearchState {d : ℕ} (instanceWord : Word) (sys : ShortSystem d)
    (fuel k : ℕ) (state : EllipsoidState (d + 2)) : Word :=
  pack [instanceWord, List.replicate (d + 2) false, ratBits (repairEps (padSystem sys)),
    ratBits (ellipsoidScale (padSystem sys) : ℚ), List.replicate fuel false, List.replicate k false,
    state.word]

private def controllerSearchStart (w : Word) : Word :=
  let header := fieldAt w 1
  let steps := controllerSteps header
  let state := pack [fieldAt w 0, List.replicate (controllerPaddedDim header) false,
    controllerEps header, controllerScale header, List.replicate steps false, [],
    pack [controllerOneShape header, controllerZeroPoint header]]
  oracleLoopInput (steps + 1) state

private theorem controllerSearchStart_fp : controllerSearchStart ∈ FP := by
  let header (w : Word) := fieldAt w 1
  have hh : header ∈ FP := searchField_fp id_mem_FP 1
  have hsteps := controllerSteps_fp.comp hh
  have hd := controllerFalseWord_fp (controllerPaddedDim_fp.comp hh)
  have he : (fun w => controllerEps (header w)) ∈ FP :=
    mem_FP_comp (f := header) (g := controllerEps) hh controllerEps_fp
  have hscale : (fun w => controllerScale (header w)) ∈ FP :=
    mem_FP_comp (f := header) (g := controllerScale) hh controllerScale_fp
  have hcount := controllerFalseWord_fp hsteps
  have hshape := mem_FP_comp hh controllerOneShape_fp
  have hcenter := mem_FP_comp hh controllerZeroPoint_fp
  have hinit : (fun w => pack [controllerOneShape (header w), controllerZeroPoint (header w)]) ∈ FP :=
    searchPack2_fp hshape hcenter
  have hin : (fun w => fieldAt w 0) ∈ FP := searchField_fp id_mem_FP 0
  let state : Word → Word := fun w => pack [fieldAt w 0, List.replicate (controllerPaddedDim (header w)) false,
    controllerEps (header w), controllerScale (header w), List.replicate (controllerSteps (header w)) false,
    [], pack [controllerOneShape (header w), controllerZeroPoint (header w)]]
  have hstate : state ∈ FP := searchPack_fp (fs := [fun w => fieldAt w 0,
    fun w => List.replicate (controllerPaddedDim (header w)) false,
    fun w => controllerEps (header w), fun w => controllerScale (header w),
    fun w => List.replicate (controllerSteps (header w)) false, fun _ => [],
    fun w => pack [controllerOneShape (header w), controllerZeroPoint (header w)]])
    (by simp [hin, hd, he, hscale, hcount, hinit, constFn_mem_FP])
  unfold controllerSearchStart oracleLoopInput
  exact searchPack2_fp (Complexity.bits_mem_FP (hsteps.add (UnaryFn.const 1))) hstate

private theorem controllerSearchStart_exact {d : ℕ} (instanceWord : Word) (sys : ShortSystem d) :
    controllerSearchStart (pack [instanceWord, sys.publicWord]) =
      oracleLoopInput (searchSteps sys + 1) (controllerSearchState instanceWord sys (searchSteps sys) 0 (1, 0)) := by
  simp [controllerSearchStart, fieldAt_pack, controllerSteps_exact, controllerPaddedDim_exact,
    controllerEps_exact, controllerScale_exact, controllerOneShape_exact, controllerZeroPoint_exact,
    controllerSearchState, EllipsoidState.word]


private def controllerOuterDim (w : Word) : ℕ := (fieldAt w 1).length

private theorem controllerOuterDim_fp : UnaryFn controllerOuterDim :=
  UnaryFn.length (searchField_fp id_mem_FP 1)

private def controllerScaledEntry (w : Word) : Word :=
  let carry := pairFst w
  let scale := fieldAt carry 3
  let center := fieldAt (fieldAt carry 6) 1
  ratOp .mul scale (fieldAt center (pairSnd w).length)

private def controllerScaledCenter : Word → Word :=
  emit controllerOuterDim (fun w => frame (controllerScaledEntry w))

private theorem controllerScaledCenter_fp : controllerScaledCenter ∈ FP := by
  have hcarry := Cobham.fstBlock_mem_FP
  have hz := searchField_fp (searchField_fp hcarry 6) 1
  have hcenter := fieldAt_fp hz UnaryFn.index
  have hentry : controllerScaledEntry ∈ FP :=
    ratOp_fp .mul (searchField_fp hcarry 3) hcenter
  exact emit_fp controllerOuterDim_fp (frame_fp hentry)

private theorem controllerScaledCenter_exact {d : ℕ} (instanceWord : Word) (sys : ShortSystem d)
    (fuel k : ℕ) (state : EllipsoidState (d + 2)) :
    controllerScaledCenter (controllerSearchState instanceWord sys fuel k state) =
      pointWord (fun i => (ellipsoidScale (padSystem sys) : ℚ) * state.2 i) := by
  unfold controllerScaledCenter pointWord
  apply emit_frames _ _ _ _ (by simp [controllerOuterDim, controllerSearchState, fieldAt_pack])
  intro i
  simp [controllerScaledEntry, repairChild_first, repairChild_index, controllerSearchState,
    EllipsoidState.word, fieldAt_pack, pointWord, fieldAt_tab, ratOp_exact, Op.eval]

private def controllerRoundPrepare (w : Word) : Word :=
  let input := pack [fieldAt w 1, [], controllerScaledCenter w, []]
  let prepare := pack [fieldAt w 0, fieldAt w 2, input]
  pack [w, oracleLoopInput (controllerOuterDim w + 1) prepare]

private theorem controllerRoundPrepare_fp : controllerRoundPrepare ∈ FP := by
  have hinput := searchPack4_fp (searchField_fp id_mem_FP 1) (constFn_mem_FP [])
    controllerScaledCenter_fp (constFn_mem_FP [])
  have hprepare := searchPack3_fp (searchField_fp id_mem_FP 0) (searchField_fp id_mem_FP 2) hinput
  have hcount := Complexity.bits_mem_FP (controllerOuterDim_fp.add (UnaryFn.const 1))
  have h := searchPack2_fp id_mem_FP (searchPack2_fp hcount hprepare)
  exact mem_FP_of_eq h (fun _ => rfl)

private theorem controllerRoundPrepare_exact {d : ℕ} (instanceWord : Word) (sys : ShortSystem d)
    (fuel k : ℕ) (state : EllipsoidState (d + 2)) :
    controllerRoundPrepare (controllerSearchState instanceWord sys fuel k state) =
      pack [controllerSearchState instanceWord sys fuel k state,
        oracleLoopInput (d + 3)
          (controllerRepairState instanceWord (repairEps (padSystem sys))
            (fun i => (ellipsoidScale (padSystem sys) : ℚ) * state.2 i) [])] := by
  simp only [controllerRoundPrepare, controllerScaledCenter_exact]
  simp [controllerOuterDim, controllerSearchState, fieldAt_pack, controllerRepairState, repairInput]
  rfl

private def controllerOuterCutInput (w : Word) : Word :=
  let carry := fieldAt w 0
  let cut := fieldAt (fieldAt w 1) 1
  pack [fieldAt carry 1, fieldAt carry 5, fieldAt carry 6, cut]

private theorem controllerOuterCutInput_fp : controllerOuterCutInput ∈ FP := by
  have hc := searchField_fp id_mem_FP 0
  unfold controllerOuterCutInput
  exact searchPack4_fp (searchField_fp hc 1) (searchField_fp hc 5) (searchField_fp hc 6)
    (searchField_fp (searchField_fp id_mem_FP 1) 1)

private def controllerOuterNext (step : Word → Word) (w : Word) : Word :=
  let carry := fieldAt w 0
  let updated := step (controllerOuterCutInput w)
  pack [fieldAt carry 0, fieldAt carry 1, fieldAt carry 2, fieldAt carry 3,
    (fieldAt carry 4).drop 1, false :: fieldAt carry 5, updated]

private theorem searchPack7_fp {a b c d e f g : Word → Word}
    (ha : a ∈ FP) (hb : b ∈ FP) (hc : c ∈ FP) (hd : d ∈ FP)
    (he : e ∈ FP) (hf : f ∈ FP) (hg : g ∈ FP) :
    (fun w => pack [a w, b w, c w, d w, e w, f w, g w]) ∈ FP :=
  searchPack_fp (fs := [a, b, c, d, e, f, g]) (by simp [ha, hb, hc, hd, he, hf, hg])

private theorem searchCons_fp (b : Bool) {f : Word → Word} (hf : f ∈ FP) :
    (fun w => b :: f w) ∈ FP := by
  have h := Cobham.appendFn_mem_FP (a := fun _ => [b]) (b := f) (constFn_mem_FP [b]) hf
  exact mem_FP_of_eq h (fun _ => rfl)

private theorem controllerOuterNext_fp {step : Word → Word} (hstep : step ∈ FP) :
    controllerOuterNext step ∈ FP := by
  let slot (i : ℕ) (w : Word) := fieldAt (fieldAt w 0) i
  let dropFuel (w : Word) := (slot 4 w).drop 1
  let addStep (w : Word) := false :: slot 5 w
  let update := step ∘ controllerOuterCutInput
  have hslot (i : ℕ) : slot i ∈ FP := searchField_fp (searchField_fp id_mem_FP 0) i
  have hd : dropFuel ∈ FP := drop_mem_FP (hslot 4) (UnaryFn.const 1)
  have ha : addStep ∈ FP := searchCons_fp false (f := slot 5) (hslot 5)
  have hu : update ∈ FP :=
    mem_FP_comp (f := controllerOuterCutInput) (g := step) controllerOuterCutInput_fp hstep
  have hpack := searchPack7_fp (a := slot 0) (b := slot 1) (c := slot 2) (d := slot 3)
    (e := dropFuel) (f := addStep) (g := update) (hslot 0) (hslot 1) (hslot 2) (hslot 3) hd ha hu
  exact mem_FP_of_eq (g := controllerOuterNext step) hpack (fun _ => rfl)

open scoped Classical in
private def controllerRoundReturn (step : Word → Word) (w : Word) : Word :=
  if fieldAt (fieldAt w 1) 0 = [true] then oracleLoopNext (controllerOuterNext step w)
  else oracleLoopDone (fieldAt (fieldAt w 1) 1)

private theorem controllerRoundReturn_fp {step : Word → Word} (hstep : step ∈ FP) :
    controllerRoundReturn step ∈ FP := by
  have hreport := searchField_fp id_mem_FP 1
  have htag := FPWordPredicates.wordEq (searchField_fp hreport 0) (constFn_mem_FP [true])
  have hnext := searchPack2_fp (constFn_mem_FP [true]) (controllerOuterNext_fp hstep)
  have hdone := searchPack2_fp (constFn_mem_FP [false]) (searchField_fp hreport 1)
  unfold controllerRoundReturn
  exact htag.ite_mem_FP hnext hdone

private theorem controllerOuterCutInput_exact {d : ℕ} (instanceWord : Word) (sys : ShortSystem d)
    (fuel k : ℕ) (state : EllipsoidState (d + 2)) (row : ShortRow (d + 2)) :
    controllerOuterCutInput (pack [controllerSearchState instanceWord sys fuel k state,
      pack [[true], rowWord row]]) = ellipsoidStepInput k state row := by
  simp [controllerOuterCutInput, controllerSearchState, ellipsoidStepInput, fieldAt_pack]

private theorem controllerRoundReturn_continue {step : Word → Word}
    (hstep : ∀ {d : ℕ} (k : ℕ) (state : EllipsoidState d) (row : ShortRow d),
      2 ≤ d → (let a : Point d := fun i => (row.coeff i : ℚ); 0 < a ⬝ᵥ (state.1 *ᵥ a)) →
      step (ellipsoidStepInput k state row) = (ellipsoidStep k state row).word)
    {d : ℕ} (instanceWord : Word) (sys : ShortSystem d)
    (fuel k : ℕ) (state : EllipsoidState (d + 2)) (row : ShortRow (d + 2))
    (hrow : let a : Point (d + 2) := fun i => (row.coeff i : ℚ); 0 < a ⬝ᵥ (state.1 *ᵥ a)) :
    controllerRoundReturn step (pack [controllerSearchState instanceWord sys (fuel + 1) k state,
      pack [[true], rowWord row]]) =
      oracleLoopNext (controllerSearchState instanceWord sys fuel (k + 1) (ellipsoidStep k state row)) := by
  have hupdate := hstep k state row (by omega) hrow
  have htag : fieldAt (fieldAt (pack [controllerSearchState instanceWord sys (fuel + 1) k state,
    pack [[true], rowWord row]]) 1) 0 = [true] := by simp [fieldAt_pack]
  simp only [controllerRoundReturn, htag, ite_true, controllerOuterNext, controllerOuterCutInput_exact, hupdate]
  simp [controllerSearchState, fieldAt_pack, List.replicate_succ]

private theorem controllerRoundReturn_done {step : Word → Word} (carry result : Word) :
    controllerRoundReturn step (pack [carry, pack [[false], result]]) = oracleLoopDone result := by
  simp [controllerRoundReturn, fieldAt_pack]

open scoped Classical in
private def controllerRoundSelect (w : Word) : Word :=
  if fieldAt w 4 = [] then branchInput true w else branchInput false w

private theorem controllerRoundSelect_fp : controllerRoundSelect ∈ FP := by
  have h := FPWordPredicates.wordEq (searchField_fp id_mem_FP 4) (constFn_mem_FP [])
  unfold controllerRoundSelect branchInput
  exact h.ite_mem_FP (searchPack2_fp (constFn_mem_FP [true]) id_mem_FP)
    (searchPack2_fp (constFn_mem_FP [false]) id_mem_FP)

private theorem controllerRoundSelect_exact {d : ℕ} (instanceWord : Word) (sys : ShortSystem d)
    (fuel k : ℕ) (state : EllipsoidState (d + 2)) :
    controllerRoundSelect (controllerSearchState instanceWord sys fuel k state) =
      branchInput (decide (fuel = 0)) (controllerSearchState instanceWord sys fuel k state) := by
  cases fuel <;> simp [controllerRoundSelect, controllerSearchState, fieldAt_pack]


private theorem repairLoop_current_probe {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) (z : Point d) (fuel : ℕ) (rows : List (ShortRow d)) :
    repairPoint z rows ∈ (repairLoop callback z (fuel + 1) rows).2 := by
  cases h : callback (repairPoint z rows) with
  | output out => simp [repairLoop, h]
  | cut row hvalid hviol =>
    simp only [repairLoop, h]
    split_ifs <;> simp

private theorem repairInitialInvariant {d : ℕ} (sys : ShortSystem d) (z : Point d) :
    RepairInvariant sys z [] := by
  refine ⟨?_, by simp, by simp⟩
  exact (linearIndependent_empty_type :
    LinearIndependent ℚ (fun i : Fin 0 => repairMatrix ([] : List (ShortRow d)) i))

private theorem oracleTrace_outputLength {P : OracleProgram} {oracle : WordOracle} {M : Machine}
    {i o : Word} {calls : List OracleCall} {n : ℕ} (h : OracleTrace P oracle M i o calls n) :
    o.length ≤ n := by
  induction h with
  | done hr => omega
  | ask hr hreply hmore ih => omega

private theorem oracleRuns_outputLength {P : OracleProgram} {oracle : WordOracle}
    {i o : Word} {q : ℕ} {t : ℝ} (h : OracleRuns P oracle i o q t) :
    (o.length : ℝ) ≤ t := by
  obtain ⟨_, _, htrace, _, ht⟩ := h
  exact (by exact_mod_cast oracleTrace_outputLength htrace : (o.length : ℝ) ≤ _).trans ht


private def controllerCost (base : ℝ) (coefficient degree : ℕ) : ℝ :=
  (coefficient : ℝ) * base ^ degree

private theorem controllerCost_add {base x y : ℝ} {A B a b : ℕ} (hbase : 1 ≤ base)
    (hx : x ≤ controllerCost base A a) (hy : y ≤ controllerCost base B b) :
    x + y + 1 ≤ controllerCost base (A + B + 1) (a + b) := by
  have ha : base ^ a ≤ base ^ (a + b) := pow_le_pow_right₀ hbase (Nat.le_add_right _ _)
  have hb : base ^ b ≤ base ^ (a + b) := pow_le_pow_right₀ hbase (Nat.le_add_left _ _)
  have hone : 1 ≤ base ^ (a + b) := one_le_pow₀ hbase
  unfold controllerCost at *
  push_cast
  calc
    x + y + 1 ≤ (A : ℝ) * base ^ (a + b) + (B : ℝ) * base ^ (a + b) + base ^ (a + b) :=
      add_le_add (add_le_add (hx.trans (mul_le_mul_of_nonneg_left ha (by positivity)))
        (hy.trans (mul_le_mul_of_nonneg_left hb (by positivity)))) hone
    _ = _ := by ring

private theorem controllerCost_pow {base x : ℝ} {A a : ℕ} (hx₀ : 0 ≤ x)
    (hx : x ≤ controllerCost base A a) (C c : ℕ) :
    controllerCost x C c ≤ controllerCost base (C * A ^ c) (a * c) := by
  unfold controllerCost at *
  calc
    (C : ℝ) * x ^ c ≤ (C : ℝ) * ((A : ℝ) * base ^ a) ^ c :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx₀ hx _) (by positivity)
    _ = _ := by push_cast; rw [mul_pow, ← pow_mul]; ring

private theorem controllerPackPair_length (a b : Word) :
    (pack [a,b]).length = 2 * a.length + 2 * b.length + 2 := by
  simp [pack, frame]
  omega

private theorem controllerInput_length_le {F : Word → Word} (hF : F ∈ FP) :
    ∃ C k : ℕ, ∀ u : Word, ((F u).length : ℝ) ≤
      controllerCost (u.length + 1 : ℝ) C k := by
  obtain ⟨M,C,k,hM⟩ := runs_of_fp hF
  exact ⟨C,k,fun u => (hM u).length_le⟩


private theorem controllerRetainedBody_compile {prepare classify : Word → Word}
    (hprepare : prepare ∈ FP) (hclassify : classify ∈ FP)
    (callback : OracleProgram) :
    ∃ body : OracleProgram, ∃ C k : ℕ, ∀ oracle carry input answer q t,
      prepare carry = pack [carry, input] →
      OracleRuns callback oracle input answer q t →
      OracleRuns body oracle carry (classify (pack [carry, answer])) q
        (controllerCost (carry.length + t + 1) C k) := by
  obtain ⟨p0, A, a, hp0⟩ := OracleProgram.implementPure hprepare
  obtain ⟨p1, B, b, hp1⟩ := OracleProgram.retain callback
  obtain ⟨p2, D, e, hp2⟩ := OracleProgram.implementPure hclassify
  obtain ⟨p01, E, f, hp01⟩ := OracleProgram.seq p0 p1
  obtain ⟨body, F, g, hfinal⟩ := OracleProgram.seq p01 p2
  let B' := B * (1 + A + 1) ^ b
  let b' := (1 + a) * b
  let D' := D * 3 ^ e
  let E' := E * (A + B' + 1) ^ f
  let f' := (a + b') * f
  refine ⟨body, F * (E' + D' + 1) ^ g, (f' + e) * g, ?_⟩
  intro oracle carry input answer q t he hcall
  let L : ℝ := carry.length + t + 1
  let t₀ := controllerCost (carry.length + 1 : ℝ) A a
  let t₁ := controllerCost (t + carry.length + input.length + 1) B b
  let t₂ := controllerCost ((pack [carry, answer]).length + 1 : ℝ) D e
  have hout := oracleRuns_outputLength hcall
  have ht : 0 ≤ t := (by positivity : (0 : ℝ) ≤ answer.length).trans hout
  have hL : 1 ≤ L := by dsimp only [L]; linarith [show 0 ≤ (carry.length : ℝ) by positivity]
  have h0 : OracleRuns p0 oracle carry (pack [carry, input]) 0 t₀ := by
    simpa only [he, t₀, controllerCost] using hp0 oracle carry
  have h1 : OracleRuns p1 oracle (pack [carry, input]) (pack [carry, answer]) q t₁ :=
    hp1 oracle carry input answer q t hcall
  have h2 : OracleRuns p2 oracle (pack [carry, answer])
      (classify (pack [carry, answer])) 0 t₂ :=
    hp2 oracle (pack [carry, answer])
  have hin : (input.length : ℝ) ≤ t₀ := by
    have hsize := oracleRuns_outputLength h0
    rw [controllerPackPair_length] at hsize
    push_cast at hsize
    linarith [show 0 ≤ (input.length : ℝ) by positivity, show 0 ≤ (carry.length : ℝ) by positivity]
  have ht₀ : t₀ ≤ controllerCost L A a := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by dsimp only [L]; linarith) _
  have hret : t + carry.length + input.length + 1 ≤ controllerCost L (1 + A + 1) (1 + a) := by
    have hself : L ≤ controllerCost L 1 1 := by simp [controllerCost]
    have hsum := controllerCost_add hL hself ht₀
    dsimp only [L] at hsum
    linarith only [hin, hsum]
  have ht₁ : t₁ ≤ controllerCost L B' b' :=
    controllerCost_pow (by positivity) hret B b
  have hcls : ((pack [carry, answer]).length + 1 : ℝ) ≤ controllerCost L 3 1 := by
    rw [controllerPackPair_length]
    push_cast
    simp only [controllerCost, Nat.cast_ofNat, pow_one, L]
    linarith [show 0 ≤ (carry.length : ℝ) by positivity]
  have ht₂ : t₂ ≤ controllerCost L D' e := by
    simpa [D', Nat.one_mul] using controllerCost_pow (by positivity) hcls D e
  have hseq := hp01 oracle carry (pack [carry, input]) (pack [carry, answer]) 0 q t₀ t₁ h0 h1
  have hseq' : OracleRuns p01 oracle carry (pack [carry, answer]) q (controllerCost L E' f') := by
    simp only [Nat.zero_add] at hseq
    apply hseq.mono
    exact controllerCost_pow (by dsimp [t₀, t₁, controllerCost]; positivity)
      (controllerCost_add hL ht₀ ht₁) E f
  have hend := hfinal oracle carry (pack [carry, answer]) _ q 0 _ t₂ hseq' h2
  simp only [Nat.add_zero] at hend
  apply hend.mono
  have hE : 0 ≤ controllerCost L E' f' := by
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_trans (by norm_num) hL) _)
  have ht₂pos : 0 ≤ t₂ := by dsimp [t₂, controllerCost]; positivity
  exact controllerCost_pow (by linarith only [hE, ht₂pos])
    (controllerCost_add hL (show controllerCost L E' f' ≤ _ from le_rfl) ht₂) F g


private theorem controllerBranch_compile {select : Word → Word} (hselect : select ∈ FP)
    (yes no : OracleProgram) :
    ∃ body : OracleProgram, ∃ C k : ℕ, ∀ oracle carry input answer takeTrue q t,
      select carry = branchInput takeTrue input →
      OracleRuns (if takeTrue then yes else no) oracle input answer q t →
      OracleRuns body oracle carry answer q (controllerCost (carry.length + t + 1) C k) := by
  obtain ⟨selector, A, a, hs⟩ := runs_of_fp hselect
  obtain ⟨body, B, b, hb⟩ := OracleProgram.branch selector yes no
  refine ⟨body, B * (A + 1 + 1) ^ b, (a + 1) * b, ?_⟩
  intro oracle carry input answer takeTrue q t he hrun
  let u := controllerCost (carry.length + 1 : ℝ) A a
  let L : ℝ := carry.length + t + 1
  have ht : 0 ≤ t := (by positivity : (0 : ℝ) ≤ answer.length).trans (oracleRuns_outputLength hrun)
  have hL : 1 ≤ L := by dsimp only [L]; linarith [show 0 ≤ (carry.length : ℝ) by positivity]
  have hsel : Runs selector carry (branchInput takeTrue input) u := by
    simpa only [he, u, controllerCost] using hs carry
  have hu : u ≤ controllerCost L A a := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by dsimp only [L]; linarith) _
  have ht' : t ≤ controllerCost L 1 1 := by
    simp only [controllerCost, Nat.cast_one, one_mul, pow_one, L]
    linarith [show 0 ≤ (carry.length : ℝ) by positivity]
  have hr := hb oracle carry input answer takeTrue q u t hsel hrun
  apply hr.mono
  exact controllerCost_pow (by dsimp [u, controllerCost]; positivity) (controllerCost_add hL hu ht') B b

private theorem controllerPrepend_compile {prepare : Word → Word} (hprepare : prepare ∈ FP)
    (program : OracleProgram) :
    ∃ body : OracleProgram, ∃ C k : ℕ, ∀ oracle carry answer q t,
      OracleRuns program oracle (prepare carry) answer q t →
      OracleRuns body oracle carry answer q (controllerCost (carry.length + t + 1) C k) := by
  obtain ⟨p0, A, a, hp0⟩ := OracleProgram.implementPure hprepare
  obtain ⟨body, B, b, hb⟩ := OracleProgram.seq p0 program
  refine ⟨body, B * (A + 1 + 1) ^ b, (a + 1) * b, ?_⟩
  intro oracle carry answer q t hrun
  let u := controllerCost (carry.length + 1 : ℝ) A a
  let L : ℝ := carry.length + t + 1
  have ht : 0 ≤ t := (by positivity : (0 : ℝ) ≤ answer.length).trans (oracleRuns_outputLength hrun)
  have hL : 1 ≤ L := by dsimp only [L]; linarith [show 0 ≤ (carry.length : ℝ) by positivity]
  have hsel : OracleRuns p0 oracle carry (prepare carry) 0 u := hp0 oracle carry
  have hu : u ≤ controllerCost L A a := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by dsimp only [L]; linarith) _
  have ht' : t ≤ controllerCost L 1 1 := by
    simp only [controllerCost, Nat.cast_one, one_mul, pow_one, L]
    linarith [show 0 ≤ (carry.length : ℝ) by positivity]
  have hr := hb oracle carry (prepare carry) answer 0 q u t hsel hrun
  simp only [Nat.zero_add] at hr
  apply hr.mono
  exact controllerCost_pow (by dsimp [u, controllerCost]; positivity) (controllerCost_add hL hu ht') B b


private theorem controllerCost_increase {base : ℝ} {A B a b : ℕ}
    (hbase : 1 ≤ base) (hA : A ≤ B) (ha : a ≤ b) :
    controllerCost base A a ≤ controllerCost base B b :=
  mul_le_mul (by exact_mod_cast hA) (pow_le_pow_right₀ hbase ha)
    (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)

private theorem controllerChoice_compile {select prepare classify : Word → Word}
    (hselect : select ∈ FP) (hprepare : prepare ∈ FP) (hclassify : classify ∈ FP)
    (finish : Word) (callback : OracleProgram) :
    ∃ body : OracleProgram, ∃ C k : ℕ,
      (∀ oracle carry, select carry = branchInput true carry →
        OracleRuns body oracle carry finish 0 (controllerCost (carry.length + 1 : ℝ) C k)) ∧
      (∀ oracle carry input answer q t, select carry = branchInput false carry →
        prepare carry = pack [carry, input] →
        OracleRuns callback oracle input answer q t →
        OracleRuns body oracle carry (classify (pack [carry, answer])) q
          (controllerCost (carry.length + t + 1) C k)) := by
  obtain ⟨stop, A₀, a₀, hstop⟩ := OracleProgram.implementPure (constFn_mem_FP finish)
  obtain ⟨advance, A₁, a₁, hadvance⟩ := controllerRetainedBody_compile hprepare hclassify callback
  obtain ⟨body, B, b, hbranch⟩ := controllerBranch_compile hselect stop advance
  let C₀ := B * (1 + A₀ + 1) ^ b
  let C₁ := B * (1 + A₁ + 1) ^ b
  let k₀ := (1 + a₀) * b
  let k₁ := (1 + a₁) * b
  have hwrap (carry : Word) {base : ℝ} (hbase : 1 ≤ base) (hcarry : (carry.length : ℝ) ≤ base)
      (A a : ℕ) :
      controllerCost (carry.length + controllerCost base A a + 1) B b ≤
        controllerCost base (B * (1 + A + 1) ^ b) ((1 + a) * b) := by
    have hcarry' : (carry.length : ℝ) ≤ controllerCost base 1 1 := by simpa [controllerCost] using hcarry
    have hsum := controllerCost_add hbase hcarry' (show controllerCost base A a ≤ controllerCost base A a from le_rfl)
    apply controllerCost_pow _ hsum
    have hc : 0 ≤ controllerCost base A a := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
    linarith [show 0 ≤ (carry.length : ℝ) by positivity]
  refine ⟨body, C₀ + C₁, k₀ + k₁, ?_, ?_⟩
  · intro oracle carry htag
    let L : ℝ := carry.length + 1
    have hcall : OracleRuns (if true then stop else advance) oracle carry finish 0
        (controllerCost L A₀ a₀) := by
      simpa only [ite_true, L, controllerCost] using hstop oracle carry
    have hL : 1 ≤ L := by dsimp only [L]; linarith [show 0 ≤ (carry.length : ℝ) by positivity]
    have hcarry : (carry.length : ℝ) ≤ L := by dsimp [L]; linarith
    have hr := hbranch oracle carry carry finish true 0 _ htag hcall
    apply hr.mono
    exact (hwrap carry hL hcarry A₀ a₀).trans
      (controllerCost_increase hL (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  · intro oracle carry input answer q t htag he hcall
    let L : ℝ := carry.length + t + 1
    have hcall' : OracleRuns (if false then stop else advance) oracle carry
        (classify (pack [carry, answer])) q (controllerCost L A₁ a₁) := by
      simpa only [Bool.false_eq_true, ite_false] using hadvance oracle carry input answer q t he hcall
    have ht : 0 ≤ t := (by positivity : (0 : ℝ) ≤ answer.length).trans (oracleRuns_outputLength hcall)
    have hL : 1 ≤ L := by dsimp only [L]; linarith [show 0 ≤ (carry.length : ℝ) by positivity]
    have hcarry : (carry.length : ℝ) ≤ L := by dsimp only [L]; linarith
    have hr := hbranch oracle carry carry _ false q _ htag hcall'
    apply hr.mono
    exact (hwrap carry hL hcarry A₁ a₁).trans
      (controllerCost_increase hL (Nat.le_add_left _ _) (Nat.le_add_left _ _))


open scoped Classical in
private def controllerRepairTransition {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) (encode : Output → Word) (instanceWord : Word)
    (z : Point (d + 2)) (rows : List (ShortRow (d + 2))) : Word :=
  let ε := repairEps (padSystem sys)
  match callback (projectPoint (repairPoint z rows)) with
  | .output out => oracleLoopDone (controllerRepairEncode encode (.output out : RepairStop (d + 2) Output))
  | .cut row _ _ =>
    let r := padRow row
    if r.coeff = 0 then oracleLoopDone (controllerRepairEncode encode (.infeasible : RepairStop (d + 2) Output))
    else if (r.rhs : ℚ) + ε < r.value z then oracleLoopDone (controllerRepairEncode encode (.centralCut r))
    else oracleLoopNext (controllerRepairState instanceWord ε z (r :: rows))

private theorem controllerRepairTrace {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) (encode : Output → Word) (oracle : WordOracle)
    (body : OracleProgram) (instanceWord : Word) (z : Point (d + 2))
    (cap queryBound : ℕ) (timeBound : ℝ) (ht : 0 ≤ timeBound)
    (hbody : ∀ rows : List (ShortRow (d + 2)), RepairInvariant (padSystem sys) z rows →
      (pointWord (projectPoint (repairPoint z rows))).length ≤ cap →
      let carry := controllerRepairState instanceWord (repairEps (padSystem sys)) z rows
      ∃ q ≤ queryBound, OracleRuns body oracle carry
        (controllerRepairTransition callback encode instanceWord z rows) q timeBound)
    (fuel : ℕ) (rows : List (ShortRow (d + 2)))
    (hinv : RepairInvariant (padSystem sys) z rows) (hfuel : rows.length + fuel = d + 3)
    (hcap : ∀ x ∈ (repairLoop (padDecision callback) z fuel rows).2,
      (pointWord (projectPoint x)).length ≤ cap) :
    ∃ q ≤ fuel * queryBound, ∃ t ≤ (fuel : ℝ) * timeBound,
      OracleLoopTrace body oracle fuel
        (controllerRepairState instanceWord (repairEps (padSystem sys)) z rows)
        (controllerRepairEncode encode (repairLoop (padDecision callback) z fuel rows).1) q t := by
  induction fuel generalizing rows with
  | zero =>
    have hrows := hinv.2.1
    omega
  | succ fuel ih =>
    let ε := repairEps (padSystem sys)
    let y := repairPoint z rows
    have hy := hcap y (repairLoop_current_probe (padDecision callback) z fuel rows)
    obtain ⟨q, hq, hr⟩ := hbody rows hinv hy
    have hqStop : q ≤ (fuel + 1) * queryBound := by
      rw [Nat.add_mul, one_mul]
      omega
    have htStop : timeBound ≤ ((fuel + 1 : ℕ) : ℝ) * timeBound := by
      exact le_mul_of_one_le_left ht (by exact_mod_cast Nat.succ_pos fuel)
    cases h : callback (projectPoint (repairPoint z rows)) with
    | output out =>
      have hstep : controllerRepairTransition callback encode instanceWord z rows =
          oracleLoopDone (controllerRepairEncode encode (.output out : RepairStop (d + 2) Output)) := by
        simp [controllerRepairTransition, h]
      have hstop : (repairLoop (padDecision callback) z (fuel + 1) rows).1 = .output out := by
        simp [repairLoop, padDecision, h]
      rw [hstop]
      rw [hstep] at hr
      exact ⟨q, hqStop, timeBound, htStop, .done hr⟩
    | cut row hvalid hviol =>
      let r := padRow row
      by_cases hz : (padRow row).coeff = 0
      · have hstep : controllerRepairTransition callback encode instanceWord z rows =
            oracleLoopDone (controllerRepairEncode encode (.infeasible : RepairStop (d + 2) Output)) := by
          simp [controllerRepairTransition, h, hz]
        have hstop : (repairLoop (padDecision callback) z (fuel + 1) rows).1 = .infeasible := by
          simp [repairLoop, padDecision, h, hz]
        rw [hstop]
        rw [hstep] at hr
        exact ⟨q, hqStop, timeBound, htStop, .done hr⟩
      · by_cases hc : ((padRow row).rhs : ℚ) + repairEps (padSystem sys) < (padRow row).value z
        · have hstep : controllerRepairTransition callback encode instanceWord z rows =
              oracleLoopDone (controllerRepairEncode encode (.centralCut r)) := by
            simp [controllerRepairTransition, h, hz, hc, r]
          have hstop : (repairLoop (padDecision callback) z (fuel + 1) rows).1 = .centralCut r := by
            simp [repairLoop, padDecision, h, hz, hc, r]
          rw [hstop]
          rw [hstep] at hr
          exact ⟨q, hqStop, timeBound, htStop, .done hr⟩
        · have hstep : controllerRepairTransition callback encode instanceWord z rows =
              oracleLoopNext (controllerRepairState instanceWord ε z (r :: rows)) := by
            simp [controllerRepairTransition, h, hz, hc, r, ε]
          have hrec : repairLoop (padDecision callback) z (fuel + 1) rows =
              let later := repairLoop (padDecision callback) z fuel (r :: rows)
              (later.1, y :: later.2) := by
            simp [repairLoop, padDecision, h, hz, hc, r, y]
          have hv : (padSystem sys).ValidRow r := Or.inl ⟨row, hvalid, rfl⟩
          have hviol' : r.Violated y := by
            change (row.rhs : ℚ) < r.value y
            rw [show r = padRow row from rfl, padRow_value]
            exact hviol
          have hcenter : r.value z ≤ (r.rhs : ℚ) + repairEps (padSystem sys) := le_of_not_gt hc
          have hinv' := repairInvariant_extend hinv hv hviol' hcenter
          have hfuel' : (r :: rows).length + fuel = d + 3 := by simp; omega
          have hcap' (x : Point (d + 2)) (hx : x ∈ (repairLoop
              (padDecision callback) z fuel (r :: rows)).2) : (pointWord (projectPoint x)).length ≤ cap := by
            apply hcap x
            rw [hrec]
            exact List.mem_cons_of_mem _ hx
          obtain ⟨q', hq', t', ht', htrace⟩ := ih (r :: rows) hinv' hfuel' hcap'
          rw [hstep] at hr
          rw [hrec]
          refine ⟨q + q', ?_, timeBound + t', ?_, .next hr htrace⟩
          · rw [Nat.add_mul, one_mul]
            omega
          · push_cast
            nlinarith only [ht']


private theorem controllerRepairTransition_exact {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) (encode : Output → Word) (instanceWord : Word)
    (z : Point (d + 2)) (rows : List (ShortRow (d + 2))) :
    let carry := controllerRepairState instanceWord (repairEps (padSystem sys)) z rows
    let answer := (callback (projectPoint (repairPoint z rows))).word encode
    controllerRepairClassify (pack [carry, answer]) = controllerRepairTransition callback encode instanceWord z rows := by
  cases hc : callback (projectPoint (repairPoint z rows)) with
  | output out =>
    simpa only [hc, CutOrOutput.word, controllerRepairTransition, controllerRepairEncode] using
      controllerRepairClassify_output (controllerRepairState instanceWord (repairEps (padSystem sys)) z rows)
        (encode out)
  | cut row hrow hr =>
    simpa only [hc, CutOrOutput.word, controllerRepairTransition, controllerRepairEncode] using
      controllerRepairClassify_cut instanceWord (repairEps (padSystem sys)) z rows row

private theorem controllerOracleRuns_nonnegative {P : OracleProgram} {oracle : WordOracle}
    {i o : Word} {q : ℕ} {t : ℝ} (h : OracleRuns P oracle i o q t) : 0 ≤ t :=
  (by positivity : (0 : ℝ) ≤ o.length).trans (oracleRuns_outputLength h)

private theorem controllerLoopTrace_nonnegative {P : OracleProgram} {oracle : WordOracle}
    {fuel : ℕ} {i o : Word} {q : ℕ} {t : ℝ} (h : OracleLoopTrace P oracle fuel i o q t) : 0 ≤ t := by
  induction h with
  | done hr => exact controllerOracleRuns_nonnegative hr
  | next hr _ ih => exact add_nonneg (controllerOracleRuns_nonnegative hr) ih


private theorem controllerRepairProgram_compile {solve : Word → Word}
    (hsolve_fp : solve ∈ FP)
    (hsolve : ∀ {d : ℕ} (z : Point d) (rows : List (ShortRow d)),
      RepairIndependent rows → solve (repairInput z rows) = pointWord (repairPoint z rows))
    (program : OracleProgram) :
    ∃ repair : OracleProgram, ∃ C k : ℕ, ∀ {d : ℕ} {sys : ShortSystem d} {Output : Type}
      (callback : Decision sys Output) (encode : Output → Word) (oracle : WordOracle)
      (instanceWord : Word) (z : Point (d + 2)) (cap queryBound : ℕ) (callbackTime base : ℝ),
      1 ≤ base → 0 ≤ callbackTime → (d + 3 : ℝ) ≤ base →
      (∀ x : Point d, (pointWord x).length ≤ cap →
        ∃ q ≤ queryBound, OracleRuns program oracle (pack [instanceWord, pointWord x])
          ((callback x).word encode) q callbackTime) →
      (∀ rows : List (ShortRow (d + 2)), RepairInvariant (padSystem sys) z rows →
        (controllerRepairState instanceWord (repairEps (padSystem sys)) z rows).length +
          callbackTime + 1 ≤ base) →
      (let initial := controllerRepairState instanceWord (repairEps (padSystem sys)) z []
       ((oracleLoopInput (d + 3) initial).length : ℝ) + 1 ≤ base) →
      (∀ x ∈ (repairCenter (padDecision callback) z).2, (pointWord (projectPoint x)).length ≤ cap) →
      ∃ q ≤ (d + 3) * queryBound, OracleRuns repair oracle
        (oracleLoopInput (d + 3) (controllerRepairState instanceWord (repairEps (padSystem sys)) z []))
        (controllerRepairEncode encode (repairCenter (padDecision callback) z).1) q
        (controllerCost base C k) := by

  obtain ⟨body, A, a, hbody⟩ := controllerRetainedBody_compile
    (controllerRepairPrepare_fp hsolve_fp) controllerRepairClassify_fp program
  obtain ⟨repair, B, b, hloop⟩ := OracleProgram.boundedLoop body
  refine ⟨repair, B * (A + 1 + 1) ^ b, ((a + 1) + 1) * b, ?_⟩
  intro d sys Output callback encode oracle instanceWord z cap queryBound T L hL hT hdim hcall hcarry hinput hcap
  let ε := repairEps (padSystem sys)
  let initial := controllerRepairState instanceWord ε z []
  let perCall := controllerCost L A a
  have hperCall : 0 ≤ perCall := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  have hstep (rows : List (ShortRow (d + 2))) (hinv : RepairInvariant (padSystem sys) z rows)
      (hy : (pointWord (projectPoint (repairPoint z rows))).length ≤ cap) :
      ∃ q ≤ queryBound, OracleRuns body oracle (controllerRepairState instanceWord ε z rows)
        (controllerRepairTransition callback encode instanceWord z rows) q perCall := by
    let y := projectPoint (repairPoint z rows)
    let carry := controllerRepairState instanceWord ε z rows
    let input := pack [instanceWord, pointWord y]
    let answer := (callback y).word encode
    obtain ⟨q, hq, hr⟩ := hcall y hy
    have he : controllerRepairPrepare solve carry = pack [carry, input] :=
      controllerRepairPrepare_exact hsolve instanceWord ε z rows hinv.1
    have hrun := hbody oracle carry input answer q T he hr
    have hword : controllerRepairClassify (pack [carry, answer]) =
        controllerRepairTransition callback encode instanceWord z rows :=
      controllerRepairTransition_exact callback encode instanceWord z rows
    rw [hword] at hrun
    refine ⟨q, hq, hrun.mono ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (hcarry rows hinv) _
  have hstart : RepairInvariant (padSystem sys) z [] := repairInitialInvariant (padSystem sys) z
  obtain ⟨q, hq, t, ht, htrace⟩ := controllerRepairTrace callback encode oracle body instanceWord z
    cap queryBound perCall hperCall hstep (d + 3) [] hstart (by simp) hcap
  have hrun := hloop oracle (d + 3) initial _ q t htrace
  have ht' : t ≤ controllerCost L A (a + 1) := by
    refine ht.trans ?_
    change ((d + 3 : ℕ) : ℝ) * ((A : ℝ) * L ^ a) ≤ (A : ℝ) * L ^ (a + 1)
    calc
      _ ≤ L * ((A : ℝ) * L ^ a) :=
        mul_le_mul_of_nonneg_right (by push_cast; exact hdim)
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
      _ = _ := by rw [pow_succ]; ring
  have hi : ((oracleLoopInput (d + 3) initial).length : ℝ) + 1 ≤ controllerCost L 1 1 := by
    simpa [controllerCost, initial, ε] using hinput
  have hsum := controllerCost_add hL ht' hi
  have hL' : 0 ≤ t + (oracleLoopInput (d + 3) initial).length + 1 := by
    linarith [controllerLoopTrace_nonnegative htrace,
      show 0 ≤ ((oracleLoopInput (d + 3) initial).length : ℝ) by positivity]
  refine ⟨q, hq, hrun.mono ?_⟩
  exact controllerCost_pow hL' (by linarith only [hsum]) B b


private def controllerSearchOutput {Output : Type} (encode : Output → Word) : Option Output → Word
  | some out => pack [[true], encode out]
  | none => pack [[false]]

private theorem controllerSearchOutput_exact {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) (encode : Output → Word) :
    controllerSearchOutput encode (rawSearch callback).1 = (boundedSearch callback).1.word encode := by
  have hwire (result : Option Output) (hnone : result = none → ¬ ∃ x, sys.Feasible x) :
      controllerSearchOutput encode result =
        (match h : result with
          | some out => (SearchResult.output out : SearchResult sys Output)
          | none => .infeasible (hnone h)).word encode := by
    cases result <;> rfl
  exact hwire (rawSearch callback).1 (rawSearch_none_infeasible callback)

private theorem ellipsoidLoop_current_probes {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) (fuel k : ℕ) (state : EllipsoidState d) {x : Point d}
    (hx : x ∈ (repairCenter callback (fun i => (ellipsoidScale sys : ℚ) * state.2 i)).2) :
    x ∈ (ellipsoidLoop callback (fuel + 1) k state).2 := by
  unfold ellipsoidLoop
  dsimp only
  cases (repairCenter callback (fun i => (ellipsoidScale sys : ℚ) * state.2 i)).1 <;>
    first | exact hx | exact List.mem_append_left _ hx

private def controllerRoundTransition {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) (encode : Output → Word) (instanceWord : Word)
    (fuel k : ℕ) : Word :=
  let z : Point (d + 2) := fun i =>
    (ellipsoidScale (padSystem sys) : ℚ) * (searchStateAt callback k).2 i
  match (repairCenter (padDecision callback) z).1 with
  | .centralCut _ =>
      oracleLoopNext (controllerSearchState instanceWord sys fuel (k + 1) (searchStateAt callback (k + 1)))
  | .output out => oracleLoopDone (controllerSearchOutput encode (some out))
  | .infeasible | .exhausted => oracleLoopDone (controllerSearchOutput encode none)

private theorem controllerOuterTrace {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) (encode : Output → Word) (oracle : WordOracle)
    (body : OracleProgram) (instanceWord : Word) (N cap queryBound : ℕ)
    (timeBound : ℝ) (ht : 0 ≤ timeBound)
    (hzero : OracleRuns body oracle (controllerSearchState instanceWord sys 0 N (searchStateAt callback N))
      (oracleLoopDone (controllerSearchOutput encode none)) 0 timeBound)
    (hbody : ∀ fuel k, fuel + 1 + k = N →
      (∀ x ∈ (repairCenter (padDecision callback) (fun i =>
        (ellipsoidScale (padSystem sys) : ℚ) * (searchStateAt callback k).2 i)).2,
        (pointWord (projectPoint x)).length ≤ cap) →
      ∃ q ≤ queryBound, OracleRuns body oracle
        (controllerSearchState instanceWord sys (fuel + 1) k (searchStateAt callback k))
        (controllerRoundTransition callback encode instanceWord fuel k) q timeBound)
    (fuel k : ℕ) (hk : fuel + k = N)
    (hcap : ∀ x ∈ (ellipsoidLoop (padDecision callback) fuel k (searchStateAt callback k)).2,
      (pointWord (projectPoint x)).length ≤ cap) :
    ∃ q ≤ fuel * queryBound, ∃ t ≤ ((fuel + 1 : ℕ) : ℝ) * timeBound,
      OracleLoopTrace body oracle (fuel + 1)
        (controllerSearchState instanceWord sys fuel k (searchStateAt callback k))
        (controllerSearchOutput encode (ellipsoidLoop (padDecision callback) fuel k
          (searchStateAt callback k)).1) q t := by
  induction fuel generalizing k with
  | zero =>
    have he : k = N := by omega
    subst k
    refine ⟨0, by simp, timeBound, by simp, .done hzero⟩
  | succ fuel ih =>
    let cb := padDecision callback
    let state := searchStateAt callback k
    let z : Point (d + 2) := fun i => (ellipsoidScale (padSystem sys) : ℚ) * state.2 i
    have hfront (x : Point (d + 2)) (hx : x ∈ (repairCenter cb z).2) :
        (pointWord (projectPoint x)).length ≤ cap :=
      hcap x (ellipsoidLoop_current_probes cb fuel k state hx)
    obtain ⟨q, hq, hr⟩ := hbody fuel k hk hfront
    have hqStop : q ≤ (fuel + 1) * queryBound := by
      rw [Nat.add_mul, one_mul]
      omega
    have htStop : timeBound ≤ (((fuel + 1) + 1 : ℕ) : ℝ) * timeBound := by
      exact le_mul_of_one_le_left ht (by exact_mod_cast Nat.succ_pos (fuel + 1))
    cases h : (repairCenter (padDecision callback) (fun i =>
      (ellipsoidScale (padSystem sys) : ℚ) * (searchStateAt callback k).2 i)).1 with
    | output out =>
      simp only [controllerRoundTransition, h] at hr
      simp only [ellipsoidLoop, h]
      exact ⟨q, hqStop, timeBound, htStop, .done hr⟩
    | infeasible =>
      simp only [controllerRoundTransition, h] at hr
      simp only [ellipsoidLoop, h]
      exact ⟨q, hqStop, timeBound, htStop, .done hr⟩
    | exhausted =>
      simp only [controllerRoundTransition, h] at hr
      simp only [ellipsoidLoop, h]
      exact ⟨q, hqStop, timeBound, htStop, .done hr⟩
    | centralCut row =>
      have hnext := searchStateAt_succ callback k row h
      have hcap' : ∀ x ∈ (ellipsoidLoop cb fuel (k + 1) (searchStateAt callback (k + 1))).2,
          (pointWord (projectPoint x)).length ≤ cap := by
        intro x hx
        apply hcap x
        simp only [ellipsoidLoop, h, ← hnext]
        exact List.mem_append_right _ hx
      obtain ⟨q', hq', t', ht', htrace⟩ := ih (k + 1) (by omega) hcap'
      simp only [controllerRoundTransition, h] at hr
      simp only [ellipsoidLoop, h, ← hnext]
      refine ⟨q + q', ?_, timeBound + t', ?_, .next hr htrace⟩
      · rw [Nat.add_mul, one_mul]
        omega
      · push_cast at ht' ⊢
        nlinarith only [ht']


private theorem controllerRoundTransition_exact {performStep : Word → Word}
    (hstep : ∀ {d : ℕ} (k : ℕ) (state : EllipsoidState d) (row : ShortRow d),
      2 ≤ d →
      (let a : Point d := fun i => (row.coeff i : ℚ); 0 < a ⬝ᵥ (state.1 *ᵥ a)) →
      performStep (ellipsoidStepInput k state row) = (ellipsoidStep k state row).word)
    {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) (encode : Output → Word) (instanceWord : Word) (fuel k : ℕ) :
    let state := searchStateAt callback k
    let z : Point (d + 2) := fun i => (ellipsoidScale (padSystem sys) : ℚ) * state.2 i
    let carry := controllerSearchState instanceWord sys (fuel + 1) k state
    controllerRoundReturn performStep
      (pack [carry, controllerRepairEncode encode (repairCenter (padDecision callback) z).1]) =
        controllerRoundTransition callback encode instanceWord fuel k := by
  let state := searchStateAt callback k
  let carry := controllerSearchState instanceWord sys (fuel + 1) k state
  let z : Point (d + 2) := fun i => (ellipsoidScale (padSystem sys) : ℚ) * state.2 i
  let cb := padDecision callback
  have hv := (repairCenter_spec cb z).2
  change controllerRoundReturn performStep (pack [carry, controllerRepairEncode encode
    (repairCenter cb z).1]) = _
  cases h : (repairCenter cb z).1 with
  | output out =>
    have h' : (repairCenter (padDecision callback) (fun i =>
      (ellipsoidScale (padSystem sys) : ℚ) * (searchStateAt callback k).2 i)).1 =
      .output out := h
    simpa only [controllerRoundTransition, h', h, controllerRepairEncode, controllerSearchOutput] using
      controllerRoundReturn_done (step := performStep) carry (pack [[true], encode out])
  | infeasible =>
    have h' : (repairCenter (padDecision callback) (fun i =>
      (ellipsoidScale (padSystem sys) : ℚ) * (searchStateAt callback k).2 i)).1 =
      .infeasible := h
    simpa only [controllerRoundTransition, h', h, controllerRepairEncode, controllerSearchOutput] using
      controllerRoundReturn_done (step := performStep) carry (pack [[false]])
  | exhausted =>
    have h' : (repairCenter (padDecision callback) (fun i =>
      (ellipsoidScale (padSystem sys) : ℚ) * (searchStateAt callback k).2 i)).1 =
      .exhausted := h
    simpa only [controllerRoundTransition, h', h, controllerRepairEncode, controllerSearchOutput] using
      controllerRoundReturn_done (step := performStep) carry (pack [[false]])
  | centralCut row =>
    rw [h] at hv
    have hp := searchStateAt_form_pos callback k row hv.2.1
    have hn := searchStateAt_succ callback k row h
    have he := controllerRoundReturn_continue hstep instanceWord sys fuel k state row hp
    have h' : (repairCenter (padDecision callback) (fun i =>
      (ellipsoidScale (padSystem sys) : ℚ) * (searchStateAt callback k).2 i)).1 =
      .centralCut row := h
    simpa only [controllerRoundTransition, h', h, controllerRepairEncode, ← hn, state, carry] using he


private theorem controllerFrame_length (w : Word) : (frame w).length = 2 * w.length + 1 := by
  simp [frame]
  omega

private theorem controllerPack_lengthBound {ws : List Word} {B : ℕ}
    (h : ∀ w ∈ ws, w.length ≤ B) : (pack ws).length ≤ ws.length * (2 * B + 1) := by
  induction ws with
  | nil => simp [pack]
  | cons w ws ih =>
    have hw := h w (by simp)
    have hws := ih (fun u hu => h u (by simp [hu]))
    change (frame w ++ pack ws).length ≤ (ws.length + 1) * (2 * B + 1)
    rw [List.length_append, controllerFrame_length, Nat.add_mul, one_mul]
    omega

private theorem controllerTab_lengthBound {d : ℕ} (cells : Fin d → Word) {B : ℕ}
    (h : ∀ i, (cells i).length ≤ B) : (tab cells).length ≤ d * (2 * B + 1) := by
  have hh : ∀ w ∈ List.ofFn cells, w.length ≤ B := List.forall_mem_ofFn_iff.mpr h
  simpa only [tab, List.length_ofFn] using controllerPack_lengthBound hh

private theorem controllerFP_lengthBound {f : Word → Word} (hf : f ∈ FP) :
    ∃ A a : ℕ, ∀ w, (f w).length ≤ A * (w.length + 1) ^ a := by
  obtain ⟨A, a, h⟩ := controllerInput_length_le hf
  refine ⟨A, a, fun w => ?_⟩
  have hw := h w
  unfold controllerCost at hw
  exact_mod_cast hw

private theorem controllerStateWord_lengthBound {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (cb : Decision sys Output) (k L : ℕ) (hk : k ≤ searchSteps sys) (hL : sys.publicSize ≤ L) :
    (searchStateAt cb k).word.length ≤ 5000000000000 * L ^ 7 := by
  obtain ⟨hs, hd, _, hsteps⟩ := boundedSearch_publicBounds sys
  have hL₁ := hs.trans hL
  have hd' : d + 2 ≤ 3 * L := by omega
  have hstep : k ≤ 1000000000 * L ^ 5 :=
    hk.trans (hsteps.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _)))
  have hL5 : L ≤ L ^ 5 := Nat.le_self_pow (by decide) _
  have hL6 : L ≤ L ^ 6 := Nat.le_self_pow (by decide) _
  have hL7 : L ≤ L ^ 7 := Nat.le_self_pow (by decide) _
  have hheight : 60 + 6 * k + 14 * (d + 2) ≤ 7000000000 * L ^ 5 := by
    nlinarith only [hstep, hd', hL5, hL₁]
  let state := searchStateAt cb k
  let B := 29000000000 * L ^ 5
  obtain ⟨hsh, hce⟩ := searchStateAt_coordinateBounds cb k
  have hshape (i j : Fin (d + 2)) : (ratBits (state.1 i j)).length ≤ B := by
    have h := hsh i j
    dsimp only [B]
    nlinarith only [hheight, h, hL5, hL₁]
  have hcenter (i : Fin (d + 2)) : (ratBits (state.2 i)).length ≤ B := by
    have h := hce i
    dsimp only [B]
    nlinarith only [hheight, h, hL5, hL₁]
  have hpoint (x : Point (d + 2)) (hx : ∀ i, (ratBits (x i)).length ≤ B) :
      (pointWord x).length ≤ 200000000000 * L ^ 6 := by
    calc
      _ ≤ (d + 2) * (2 * B + 1) := controllerTab_lengthBound (fun i => ratBits (x i)) hx
      _ ≤ (3 * L) * (58000000001 * L ^ 5) := by
        apply Nat.mul_le_mul hd'
        dsimp only [B]
        nlinarith only [hL5, hL₁]
      _ ≤ _ := by nlinarith only [show 0 ≤ L ^ 6 from Nat.zero_le _]
  have hfullShape : (tab fun i => pointWord (state.1 i)).length ≤ 1300000000000 * L ^ 7 := by
    calc
      _ ≤ (d + 2) * (2 * (200000000000 * L ^ 6) + 1) :=
        controllerTab_lengthBound _ (fun i => hpoint _ (hshape i))
      _ ≤ (3 * L) * (400000000001 * L ^ 6) := by
        apply Nat.mul_le_mul hd'
        nlinarith only [hL6, hL₁]
      _ ≤ _ := by nlinarith only [show 0 ≤ L ^ 7 from Nat.zero_le _]
  have hfullCenter := hpoint state.2 hcenter
  have hL67 : L ^ 6 ≤ L ^ 7 := Nat.pow_le_pow_right hL₁ (by decide)
  change (pack [tab fun i => pointWord (state.1 i), pointWord state.2]).length ≤ _
  rw [controllerPackPair_length]
  nlinarith only [hfullShape, hfullCenter, hL67, hL7, hL₁]

private theorem controllerSearchCarry_lengthBound :
    ∃ C k : ℕ, ∀ {d : ℕ} {sys : ShortSystem d} {Output : Type}
      (callback : Decision sys Output) (instanceWord : Word) (fuel step L : ℕ),
      sys.publicSize ≤ L → instanceWord.length ≤ L →
      fuel ≤ searchSteps sys → step ≤ searchSteps sys →
      (controllerSearchState instanceWord sys fuel step (searchStateAt callback step)).length ≤ C * L ^ k := by
  obtain ⟨A, a, hε⟩ := controllerFP_lengthBound controllerEps_fp
  obtain ⟨D, b, hscale⟩ := controllerFP_lengthBound controllerScale_fp
  let C := A + D + 6000000000000
  let k := a + b + 7
  refine ⟨21 * C, k, ?_⟩
  intro d sys Output cb instanceWord fuel step L hsz hinst hf hk
  obtain ⟨hs, hd, _, hsteps⟩ := boundedSearch_publicBounds sys
  have hL := hs.trans hsz
  have hk7 : 7 ≤ k := by dsimp only [k]; omega
  have hk5 : 5 ≤ k := by omega
  have ha : a ≤ k := by dsimp only [k]; omega
  have hb : b ≤ k := by dsimp only [k]; omega
  have hpow : L ≤ L ^ k := Nat.le_self_pow (by omega) _
  have hδ : (ratBits (repairEps (padSystem sys))).length ≤ C * L ^ k := by
    rw [← controllerEps_exact sys]
    exact (hε sys.publicWord).trans (Nat.mul_le_mul (by dsimp [C]; omega)
      ((Nat.pow_le_pow_left hsz _).trans (Nat.pow_le_pow_right hL ha)))
  have hR : (ratBits (ellipsoidScale (padSystem sys) : ℚ)).length ≤ C * L ^ k := by
    rw [← controllerScale_exact sys]
    exact (hscale sys.publicWord).trans (Nat.mul_le_mul (by dsimp [C]; omega)
      ((Nat.pow_le_pow_left hsz _).trans (Nat.pow_le_pow_right hL hb)))
  have hdim : d + 2 ≤ C * L ^ k := by
    have hu : d + 2 ≤ 3 * L := by omega
    exact hu.trans (Nat.mul_le_mul (by dsimp [C]; omega) hpow)
  have hstep : searchSteps sys ≤ C * L ^ k :=
    hsteps.trans (Nat.mul_le_mul (by dsimp [C]; omega)
      ((Nat.pow_le_pow_left hsz _).trans (Nat.pow_le_pow_right hL hk5)))
  have hstate : (searchStateAt cb step).word.length ≤ C * L ^ k :=
    (controllerStateWord_lengthBound cb step L hk hsz).trans
      (Nat.mul_le_mul (by dsimp [C]; omega) (Nat.pow_le_pow_right hL hk7))
  have hinstance : instanceWord.length ≤ C * L ^ k := by
    have hC : 1 ≤ C := by dsimp [C]; omega
    have hm := Nat.mul_le_mul_right (L ^ k) hC
    rw [one_mul] at hm
    exact hinst.trans (hpow.trans hm)
  unfold controllerSearchState
  have hl := controllerPack_lengthBound
    (ws := [instanceWord, List.replicate (d + 2) false, ratBits (repairEps (padSystem sys)),
      ratBits (ellipsoidScale (padSystem sys) : ℚ), List.replicate fuel false,
      List.replicate step false, (searchStateAt cb step).word])
    (B := C * L ^ k) (by
      simp [hinstance, hdim, hδ, hR, hf.trans hstep, hk.trans hstep, hstate])
  have hprod : 1 ≤ C * L ^ k := one_le_mul_of_one_le_of_one_le (by dsimp [C]; omega) (one_le_pow₀ hL)
  simp only [List.length_cons, List.length_nil] at hl
  nlinarith only [hl, hprod]

private theorem controllerRepairCarry_lengthBound :
    ∃ C k : ℕ, ∀ {d : ℕ} {sys : ShortSystem d} {Output : Type}
      (callback : Decision sys Output) (instanceWord : Word) (fuel step L : ℕ)
      (rows : List (ShortRow (d + 2))),
      sys.publicSize ≤ L → instanceWord.length ≤ L →
      fuel ≤ searchSteps sys → step ≤ searchSteps sys →
      let state := searchStateAt callback step
      let z : Point (d + 2) := fun i => (ellipsoidScale (padSystem sys) : ℚ) * state.2 i
      RepairInvariant (padSystem sys) z rows →
      (controllerRepairState instanceWord (repairEps (padSystem sys)) z rows).length ≤ C * L ^ k := by
  obtain ⟨S, s, hstate⟩ := controllerSearchCarry_lengthBound
  obtain ⟨Z, a, hcenter⟩ := controllerFP_lengthBound controllerScaledCenter_fp
  obtain ⟨E, e, hε⟩ := controllerFP_lengthBound controllerEps_fp
  obtain ⟨R, r, hrow⟩ := ShortSystem.rowWordBound
  let centerC := Z * (S + 1) ^ a
  let rowC := R * 10 ^ r
  let C := centerC + E + 6 * rowC + 12
  let k := s * a + e + r + 1
  refine ⟨108 * C, k, ?_⟩
  intro d sys Output cb instanceWord fuel step L rows hsz hinst hf hk
  let state := searchStateAt cb step
  let z : Point (d + 2) := fun i => (ellipsoidScale (padSystem sys) : ℚ) * state.2 i
  change RepairInvariant (padSystem sys) z rows →
    (controllerRepairState instanceWord (repairEps (padSystem sys)) z rows).length ≤ 108 * C * L ^ k
  intro hrows
  obtain ⟨hs, hd, hpad, _⟩ := boundedSearch_publicBounds sys
  have hL := hs.trans hsz
  have hd' : d + 2 ≤ 3 * L := by omega
  have hn : rows.length ≤ 3 * L := hrows.2.1.trans hd'
  have hsa : s * a ≤ k := by dsimp only [k]; omega
  have he : e ≤ k := by dsimp only [k]; omega
  have hr : r + 1 ≤ k := by dsimp only [k]; omega
  have hpow : L ≤ L ^ k := Nat.le_self_pow (by dsimp [k]; omega) _
  have hδ : (ratBits (repairEps (padSystem sys))).length ≤ C * L ^ k := by
    rw [← controllerEps_exact sys]
    exact (hε sys.publicWord).trans (Nat.mul_le_mul (by dsimp [C]; omega)
      ((Nat.pow_le_pow_left hsz _).trans (Nat.pow_le_pow_right hL he)))
  have hcenter' : (pointWord z).length ≤ centerC * L ^ (s * a) := by
    rw [← controllerScaledCenter_exact instanceWord sys fuel step state]
    have hstart := hstate cb instanceWord fuel step L hsz hinst hf hk
    have h1 : 1 ≤ L ^ s := one_le_pow₀ hL
    have hsucc :
        (controllerSearchState instanceWord sys fuel step state).length + 1 ≤ (S + 1) * L ^ s := by
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add hstart h1
    calc
      _ ≤ Z * ((controllerSearchState instanceWord sys fuel step state).length + 1) ^ a :=
        hcenter _
      _ ≤ Z * ((S + 1) * L ^ s) ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsucc _)
      _ = _ := by rw [mul_pow, ← pow_mul]; simp only [centerC]; ring
  have hrow' (row : ShortRow (d + 2)) (hmem : row ∈ rows) : (rowWord row).length ≤ rowC * L ^ r := by
    have hpublic : (padSystem sys).publicSize ≤ 10 * L := hpad.trans (Nat.mul_le_mul_left _ hsz)
    calc
      _ ≤ R * (padSystem sys).publicSize ^ r := hrow _ (hrows.2.2 row hmem).1
      _ ≤ R * (10 * L) ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpublic _)
      _ = _ := by rw [mul_pow]; simp only [rowC]; ring
  have hrowsPack : (pack (rows.map rowWord)).length ≤ (6 * rowC + 3) * L ^ (r + 1) := by
    have hpack := controllerPack_lengthBound (ws := rows.map rowWord) (B := rowC * L ^ r) (by
      intro w hw
      obtain ⟨row, hmem, rfl⟩ := List.mem_map.mp hw
      exact hrow' row hmem)
    simp only [List.length_map] at hpack
    have h1 : 1 ≤ L ^ r := one_le_pow₀ hL
    calc
      _ ≤ rows.length * (2 * (rowC * L ^ r) + 1) := hpack
      _ ≤ (3 * L) * ((2 * rowC + 1) * L ^ r) := by
        apply Nat.mul_le_mul hn
        rw [Nat.add_mul, one_mul]
        nlinarith only [h1]
      _ = _ := by rw [pow_succ]; ring
  have hDim : d + 2 ≤ C * L ^ k := hd'.trans (Nat.mul_le_mul (by dsimp [C]; omega) hpow)
  have hCount : rows.length ≤ C * L ^ k := hn.trans (Nat.mul_le_mul (by dsimp [C]; omega) hpow)
  have hCenter : (pointWord z).length ≤ C * L ^ k :=
    hcenter'.trans (Nat.mul_le_mul (by dsimp [C]; omega) (Nat.pow_le_pow_right hL hsa))
  have hRows : (pack (rows.map rowWord)).length ≤ C * L ^ k :=
    hrowsPack.trans (Nat.mul_le_mul (by dsimp [C]; omega) (Nat.pow_le_pow_right hL hr))
  have hprod : 1 ≤ C * L ^ k := one_le_mul_of_one_le_of_one_le (by dsimp [C]; omega) (one_le_pow₀ hL)
  have hInput : (repairInput z rows).length ≤ 12 * (C * L ^ k) := by
    have hb := controllerPack_lengthBound
      (ws := [List.replicate (d + 2) false, List.replicate rows.length false,
        pointWord z, pack (rows.map rowWord)]) (B := C * L ^ k)
      (by simp [hDim, hCount, hCenter, hRows])
    simp only [List.length_cons, List.length_nil] at hb
    unfold repairInput
    nlinarith only [hb, hprod]
  have hInst : instanceWord.length ≤ 12 * (C * L ^ k) := by
    have hc : 1 ≤ C := by dsimp [C]; omega
    nlinarith only [hinst, hpow, Nat.mul_le_mul_right (L ^ k) hc]
  have hδ' : (ratBits (repairEps (padSystem sys))).length ≤ 12 * (C * L ^ k) := by
    omega
  have hb := controllerPack_lengthBound
    (ws := [instanceWord, ratBits (repairEps (padSystem sys)), repairInput z rows])
    (B := 12 * (C * L ^ k)) (by simp [hInst, hδ', hInput])
  simp only [List.length_cons, List.length_nil] at hb
  change (pack [instanceWord, ratBits (repairEps (padSystem sys)), repairInput z rows]).length ≤ _
  nlinarith only [hb, hprod]

set_option maxHeartbeats 7000000 in
/-- The same finite search program works for all problem instances. The
query count depends on the callback query cap and the public short-system
size. The callback's word-time bound appears only in the time bound. -/
-- uses: repairPoint_fp ellipsoidStep_fp boundedSearch_resourceBounds
-- uses: OracleProgram.implementPure OracleProgram.branch OracleProgram.seq OracleProgram.retain OracleProgram.boundedLoop
theorem runSearch {Problem : Type} (family : SearchFamily Problem) (callback : OracleProgram)
    (queryBudget : Problem → ℕ) (timeBudget : Problem → ℕ → ℕ)
    (hr : family.CallbackRuns callback queryBudget timeBudget) :
    ∃ program : OracleProgram, ∃ C k : ℕ, 0 < C ∧ ∀ p : Problem,
      let systemSize := (family.system p).publicSize
      let pointCap := C * systemSize ^ k
      let result := (boundedSearch (family.callback p)).1
      ∃ q ≤ pointCap * queryBudget p,
        OracleRuns program (family.oracle p) (family.searchInput p)
          (result.word (family.outputWord p)) q
          ((C : ℝ) * ((family.searchInput p).length + timeBudget p pointCap + 1 : ℝ) ^ k) := by
  obtain ⟨solve, hsolveFP, hsolve⟩ := repairPoint_fp
  obtain ⟨performStep, hstepFP, hstep⟩ := ellipsoidStep_fp
  obtain ⟨repair, C₁, k₁, hrepair⟩ := controllerRepairProgram_compile hsolveFP hsolve callback
  obtain ⟨round, C₂, k₂, hroundZero, hround⟩ := controllerChoice_compile controllerRoundSelect_fp
    controllerRoundPrepare_fp (controllerRoundReturn_fp hstepFP) (oracleLoopDone (pack [[false]])) repair
  obtain ⟨outer, C₃, k₃, houter⟩ := OracleProgram.boundedLoop round
  obtain ⟨program, C₄, k₄, hprogram⟩ := controllerPrepend_compile controllerSearchStart_fp outer
  obtain ⟨S, s, hoverallState⟩ := controllerSearchCarry_lengthBound
  obtain ⟨R, r, hrepairState⟩ := controllerRepairCarry_lengthBound
  obtain ⟨I, i, hinitial⟩ := controllerFP_lengthBound controllerSearchStart_fp
  obtain ⟨Q, qDegree, hqueries⟩ := boundedSearch_resourceBounds
  let repairBase := 2 * R + 12
  let repairDegree := r + 1
  let repairTime := C₁ * repairBase ^ k₁
  let repairTimeDegree := repairDegree * k₁
  let roundTime := C₂ * (S + repairTime + 1) ^ k₂
  let roundDegree := (s + repairTimeDegree) * k₂
  let totalRoundTime := 1000000001 * roundTime
  let totalRoundDegree := 5 + roundDegree
  let outerTime := C₃ * (totalRoundTime + I + 1) ^ k₃
  let outerDegree := (totalRoundDegree + i) * k₃
  let totalTime := C₄ * (1 + outerTime + 1) ^ k₄
  let totalDegree := (1 + outerDegree) * k₄
  let C := Q + totalTime + 1
  let k := qDegree + totalDegree
  refine ⟨program, C, k, by dsimp [C]; omega, ?_⟩
  intro p
  let d := family.dim p
  let sys := family.system p
  let cb := family.callback p
  let encode := family.outputWord p
  let oracle := family.oracle p
  let instanceWord := family.publicProblem p
  let cap := C * sys.publicSize ^ k
  let T := timeBudget p cap
  let N := searchSteps sys
  let input := family.searchInput p
  let W := input.length + T + 1
  let L : ℝ := W
  obtain ⟨hs₁, hd, _, hN⟩ := boundedSearch_publicBounds sys
  have hPublic : sys.publicSize ≤ W := by
    change sys.publicWord.length + 1 ≤ (pack [instanceWord, sys.publicWord]).length + T + 1
    rw [controllerPackPair_length]
    omega
  have hInstance : instanceWord.length ≤ W := by
    change instanceWord.length ≤ (pack [instanceWord, sys.publicWord]).length + T + 1
    rw [controllerPackPair_length]
    omega
  have hW : 1 ≤ W := by dsimp only [W]; omega
  have hL : 1 ≤ L := by
    dsimp only [L]
    exact_mod_cast hW
  have hT₀ : (0 : ℝ) ≤ T := by positivity
  have hT : (T : ℝ) + 1 ≤ L := by
    dsimp only [L, W]
    push_cast
    linarith [show 0 ≤ (input.length : ℝ) by positivity]
  have hinputL : (input.length : ℝ) + 1 ≤ L := by
    dsimp only [L, W]
    push_cast
    linarith
  have hdW : d + 3 ≤ 4 * W := by omega
  have hdL : ((d + 3 : ℕ) : ℝ) ≤ 4 * L := by
    dsimp only [L]
    exact_mod_cast hdW
  have hcap : Q * sys.publicSize ^ qDegree ≤ cap := by
    exact Nat.mul_le_mul (by dsimp [C]; omega)
      (Nat.pow_le_pow_right hs₁ (by dsimp [k]; omega))
  have hcount : N * (d + 3) ≤ cap := (hqueries cb).1.trans hcap
  have hcapAll (x : Point d) (hx : x ∈ (boundedSearch cb).2) : (pointWord x).length ≤ cap :=
    ((hqueries cb).2 x hx).trans hcap
  have hState (fuel j : ℕ) (hf : fuel ≤ N) (hj : j ≤ N) :
      ((controllerSearchState instanceWord sys fuel j (searchStateAt cb j)).length : ℝ) ≤
        controllerCost L S s := by
    dsimp only [controllerCost, L]
    exact_mod_cast hoverallState (sys := sys) cb instanceWord fuel j W hPublic hInstance hf hj
  let repairL := controllerCost L repairBase repairDegree
  have hLrepair : L ≤ L ^ repairDegree := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ repairDegree by dsimp [repairDegree]; omega)
  have honeRepair : 1 ≤ L ^ repairDegree := one_le_pow₀ hL
  have hRpos : 0 ≤ (R : ℝ) * L ^ repairDegree :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  have hrepairL : 1 ≤ repairL := by
    unfold repairL controllerCost
    push_cast
    have hh : (1 : ℝ) ≤ (repairBase : ℝ) := by
      exact_mod_cast (show 1 ≤ repairBase by dsimp [repairBase]; omega)
    exact one_le_mul_of_one_le_of_one_le hh honeRepair
  have hdimRepair : (d + 3 : ℝ) ≤ repairL := by
    dsimp only [repairL, controllerCost, repairBase]
    push_cast
    push_cast at hdL
    nlinarith only [hdL, hLrepair, honeRepair, hRpos]
  have hRoundTime {carry : Word} {t : ℝ} (hc : (carry.length : ℝ) ≤ controllerCost L S s)
      (ht₀ : 0 ≤ t) (ht : t ≤ controllerCost L repairTime repairTimeDegree) :
      controllerCost (carry.length + t + 1) C₂ k₂ ≤ controllerCost L roundTime roundDegree :=
    controllerCost_pow (by positivity) (controllerCost_add hL hc ht) C₂ k₂
  let perRound := controllerCost L roundTime roundDegree
  have hperRound : 0 ≤ perRound := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  let endCarry := controllerSearchState instanceWord sys 0 N (searchStateAt cb N)
  have hzero : OracleRuns round oracle endCarry (oracleLoopDone (controllerSearchOutput encode none))
      0 perRound := by
    have htag : controllerRoundSelect endCarry = branchInput true endCarry :=
      controllerRoundSelect_exact instanceWord sys 0 N (searchStateAt cb N)
    have hz := hroundZero oracle endCarry htag
    apply hz.mono
    have hbudget := hRoundTime (carry := endCarry) (t := 0)
      (hState 0 N (Nat.zero_le _) le_rfl) le_rfl
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
    simpa only [add_zero] using hbudget
  have hroundRun (fuel j : ℕ) (hj : fuel + 1 + j = N)
      (hpoints : ∀ x ∈ (repairCenter (padDecision cb) (fun i =>
        (ellipsoidScale (padSystem sys) : ℚ) * (searchStateAt cb j).2 i)).2,
        (pointWord (projectPoint x)).length ≤ cap) :
      ∃ q ≤ (d + 3) * queryBudget p,
        OracleRuns round oracle (controllerSearchState instanceWord sys (fuel + 1) j (searchStateAt cb j))
          (controllerRoundTransition cb encode instanceWord fuel j) q perRound := by
    let state := searchStateAt cb j
    let z : Point (d + 2) := fun i => (ellipsoidScale (padSystem sys) : ℚ) * state.2 i
    let carry := controllerSearchState instanceWord sys (fuel + 1) j state
    let repairCarry (rows : List (ShortRow (d + 2))) :=
      controllerRepairState instanceWord (repairEps (padSystem sys)) z rows
    let repairIn := oracleLoopInput (d + 3) (repairCarry [])
    let repairOut := controllerRepairEncode encode (repairCenter (padDecision cb) z).1
    have hlen (rows : List (ShortRow (d + 2))) (hinv : RepairInvariant (padSystem sys) z rows) :
        ((repairCarry rows).length : ℝ) ≤ controllerCost L R r := by
      have hfuel : fuel + 1 ≤ searchSteps sys := by change fuel + 1 ≤ N; omega
      have hstep : j ≤ searchSteps sys := by change j ≤ N; omega
      dsimp only [controllerCost, L, repairCarry, z, state]
      exact_mod_cast hrepairState (sys := sys) cb instanceWord (fuel + 1) j W rows hPublic hInstance
        hfuel hstep hinv
    have hlen' (rows : List (ShortRow (d + 2))) (hinv : RepairInvariant (padSystem sys) z rows) :
        ((repairCarry rows).length : ℝ) ≤ controllerCost L R repairDegree :=
      (hlen rows hinv).trans (controllerCost_increase hL le_rfl (by dsimp [repairDegree]; omega))
    have hbound (rows : List (ShortRow (d + 2))) (hinv : RepairInvariant (padSystem sys) z rows) :
        (repairCarry rows).length + (T : ℝ) + 1 ≤ repairL := by
      have h := hlen' rows hinv
      dsimp only [repairL, controllerCost, repairBase] at h ⊢
      push_cast
      linarith only [h, hT, hLrepair, honeRepair, hRpos]
    have hstartLen : (repairIn.length : ℝ) + 1 ≤ repairL := by
      have hcarry0 := hlen' [] (repairInitialInvariant (padSystem sys) z)
      have hbits : (natBits (d + 3)).length ≤ d + 3 := by
        have h := Nat.size_le.mpr (Nat.lt_two_pow_self (n := d + 3))
        simpa [natBits, Nat.size_eq_bits_len] using h
      have hbits' : ((natBits (d + 3)).length : ℝ) ≤ ((d + 3 : ℕ) : ℝ) := by exact_mod_cast hbits
      dsimp only [repairIn, oracleLoopInput, repairL, controllerCost, repairBase] at hcarry0 ⊢
      rw [controllerPackPair_length]
      push_cast at hdL hbits' ⊢
      linarith only [hcarry0, hbits', hdL, hLrepair, honeRepair]
    have hCall (x : Point d) (hx : (pointWord x).length ≤ cap) :
        ∃ q ≤ queryBudget p, OracleRuns callback oracle (pack [instanceWord, pointWord x])
          ((cb x).word encode) q (T : ℝ) := hr p x cap hx
    obtain ⟨q, hq, hrep⟩ := hrepair cb encode oracle instanceWord z cap (queryBudget p)
      T repairL hrepairL hT₀ hdimRepair hCall hbound hstartLen hpoints
    have hprep : controllerRoundPrepare carry = pack [carry, repairIn] :=
      controllerRoundPrepare_exact instanceWord sys (fuel + 1) j state
    have htag : controllerRoundSelect carry = branchInput false carry := by
      simpa only [Nat.succ_ne_zero, decide_false] using
        controllerRoundSelect_exact instanceWord sys (fuel + 1) j state
    have hh : controllerRoundReturn performStep (pack [carry, repairOut]) =
        controllerRoundTransition cb encode instanceWord fuel j :=
      controllerRoundTransition_exact hstep cb encode instanceWord fuel j
    have hstepRun := hround oracle carry repairIn repairOut q (controllerCost repairL C₁ k₁)
      htag hprep hrep
    rw [hh] at hstepRun
    refine ⟨q, hq, hstepRun.mono ?_⟩
    have htr : controllerCost repairL C₁ k₁ ≤ controllerCost L repairTime repairTimeDegree :=
      controllerCost_pow (by linarith only [hrepairL]) (show repairL ≤ repairL from le_rfl) C₁ k₁
    exact hRoundTime (hState (fuel + 1) j (by omega) (by omega))
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith only [hrepairL]) _)) htr
  have hFirstCap : ∀ x ∈ (ellipsoidLoop (padDecision cb) N 0 (searchStateAt cb 0)).2,
      (pointWord (projectPoint x)).length ≤ cap := by
    intro x hx
    apply hcapAll
    change projectPoint x ∈ (rawSearch cb).2
    exact List.mem_map.mpr ⟨x, by simpa only [searchStateAt_zero] using hx, rfl⟩
  obtain ⟨q, hq, t, ht, htrace⟩ := controllerOuterTrace cb encode oracle round instanceWord N cap
    ((d + 3) * queryBudget p) perRound hperRound hzero hroundRun N 0 (by simp) hFirstCap
  let start := oracleLoopInput (N + 1) (controllerSearchState instanceWord sys N 0 (searchStateAt cb 0))
  have hstart : controllerSearchStart input = start := by
    simpa only [start, input, SearchFamily.searchInput, instanceWord, sys, N, searchStateAt_zero]
      using controllerSearchStart_exact instanceWord sys
  have hanswer : controllerSearchOutput encode (ellipsoidLoop (padDecision cb) N 0 (searchStateAt cb 0)).1 =
      (boundedSearch cb).1.word encode := by
    simpa only [searchStateAt_zero, rawSearch, N] using controllerSearchOutput_exact cb encode
  rw [hanswer] at htrace
  have hS : (start.length : ℝ) ≤ controllerCost L I i := by
    rw [← hstart]
    have hI : (((controllerSearchStart input).length : ℕ) : ℝ) ≤
        controllerCost (input.length + 1 : ℝ) I i := by
      unfold controllerCost
      exact_mod_cast hinitial input
    exact hI.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hinputL _) (Nat.cast_nonneg _))
  have hN' : N + 1 ≤ 1000000001 * W ^ 5 := by
    have hsteps := hN.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hPublic _))
    have hpow : 1 ≤ W ^ 5 := one_le_pow₀ hW
    nlinarith only [hsteps, hpow]
  have hNF : ((N + 1 : ℕ) : ℝ) ≤ controllerCost L 1000000001 5 := by
    dsimp only [controllerCost, L]
    exact_mod_cast hN'
  have htFinal : t ≤ controllerCost L totalRoundTime totalRoundDegree := by
    calc
      _ ≤ ((N + 1 : ℕ) : ℝ) * perRound := ht
      _ ≤ controllerCost L 1000000001 5 * perRound := mul_le_mul_of_nonneg_right hNF hperRound
      _ = _ := by
        dsimp only [perRound, controllerCost, totalRoundTime, totalRoundDegree]
        push_cast
        rw [pow_add]
        ring
  have hout := houter oracle (N+1) (controllerSearchState instanceWord sys N 0 (searchStateAt cb 0))
    ((boundedSearch cb).1.word encode) q t htrace
  have hout' : OracleRuns outer oracle start ((boundedSearch cb).1.word encode) q
      (controllerCost L outerTime outerDegree) := by
    apply hout.mono
    exact controllerCost_pow (by linarith [controllerLoopTrace_nonnegative htrace,
      show 0 ≤ (start.length : ℝ) by positivity])
      (controllerCost_add hL htFinal hS) C₃ k₃
  rw [← hstart] at hout'
  have hrun := hprogram oracle input ((boundedSearch cb).1.word encode) q
    (controllerCost L outerTime outerDegree) hout'
  have hinput' : (input.length : ℝ) ≤ controllerCost L 1 1 := by
    simp only [controllerCost, Nat.cast_one, one_mul, pow_one]
    linarith only [hinputL]
  have hrunTime : controllerCost (input.length + controllerCost L outerTime outerDegree + 1) C₄ k₄ ≤
      controllerCost L totalTime totalDegree := by
    have hOuterTime : 0 ≤ controllerCost L outerTime outerDegree :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
    exact controllerCost_pow (by positivity) (controllerCost_add hL hinput'
      (show controllerCost L outerTime outerDegree ≤ _ from le_rfl)) C₄ k₄
  have hfinalTime : controllerCost L totalTime totalDegree ≤ controllerCost L C k :=
    controllerCost_increase hL (by dsimp [C]; omega) (by dsimp [k]; omega)
  have hq' : q ≤ cap * queryBudget p := by
    rw [← Nat.mul_assoc] at hq
    exact hq.trans (Nat.mul_le_mul_right _ hcount)
  refine ⟨q, hq', hrun.mono ?_⟩
  simpa only [controllerCost, L, W, Nat.cast_add, Nat.cast_one] using hrunTime.trans hfinalTime

end SantaClaus.Oracle
