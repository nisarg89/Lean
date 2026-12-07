import BalancedEF1fPO.Proofs.Shared.Hardness.DivisibleMarkets.HardnessDivisiblePublicRelations
import Algorithms.Complexity.BooleanCircuits.HardnessBooleanBitIOCoreTM2
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedFixedTimePolynomial
import ArithmeticPrograms.Machines.PolynomialBaseProgramTM2
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessIMPWordBoundMonotone
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedCanonicalFixedGapArraysRAM
import ArithmeticPrograms.WordPrograms.FiniteNaturalWordFP

/-!
# Actual public square sources for divisible goods and chores

The common source parser, fixed-scale calculation, finite category arrays
and integer public writer are reused literally. The sole supply setting is
`copy.Q := 1` before the shared array backend. Thus the result has A agents
and A unit-supply divisible items; no integral allocation or rounding appears.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.DivisibleSourceTM2

open FairDivision.Optimization FiniteTM2 TM2HeterogeneousComposition
open LiteralBitEmitterRAM BooleanPairFrameTM2
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open ExpandedCanonicalArraysFromWordRAM ExpandedPhysicalArrayContract Polynomial

abbrev Input := ExpandedCanonicalFixedGapFiniteTM2.Input

def inputBits (a : Input):=FairDivision.FE.rationalInstanceBits a.values

def inputWords (a : Input):=bitWords (inputBits a)

def goodsBits (ζ:ℚ) (a:Input):=FairDivision.FE.rationalInstanceBits (DivisiblePublicRelations.goodsTable ζ a.values)

def choresBits (ζ:ℚ) (a:Input):=FairDivision.FE.rationalInstanceBits (DivisiblePublicRelations.choresTable ζ a.values)

def arrays (ζ:ℚ) : Com:=.seq ExpandedCanonicalSourceTagsRAM.readCanonicalSourceTagArray
  (.seq (ExpandedFixedGapScaleRAM.setupFixedGap ζ)
    (.seq (.assign "copy.Q" (.lit 1)) ExpandedPhysicalArrayWorkspaceRAM.preparePhysicalArrays))

def program (chores:Bool) (ζ:ℚ) : Com:=.seq (arrays ζ)
  (if chores then ExpandedChoresInstanceWriterRAM.emitInstance "copy.tags" "copy.rows"
    else ExpandedGoodsInstanceWriterRAM.emitInstance "copy.tags" "copy.rows")

def extent (ζ:ℚ) (a:Input) (name:String):ℕ:=
  if name∈["fe.v.s","fe.v.n","fe.v.d","source.tags"] then a.n*a.n
  else if name∈["copy.tags","copy.rows"] then (expandedFixedAgentCount ζ a.n)^2 else 0

def outputBits (chores:Bool) (ζ:ℚ) (a:Input):=if chores then choresBits ζ a else goodsBits ζ a

def cost (ζ:ℚ) (a:Input):ℕ:=
  let A:=expandedFixedAgentCount ζ a.n
  canonicalSourceTagCost a.values+68+172*(A*A)+62+
    (80*A.size+54+(56+23*ExpandedTagEntryEmitterRAM.entryRuler (expandedRationalInterpolation ζ))*(A*A))

private theorem bits_cast_columns {n m m' : ℕ} (e : m' = m) (v : Fin n → Fin m → ℚ) :
    rationalInstanceBits (fun i (z : Fin m') => v i (Fin.cast e z)) = rationalInstanceBits v := by
  subst m'
  rfl

private theorem bits_one_copy {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    rationalInstanceBits (fun i (z : Fin (m*1)) => v i (finProdFinEquiv.symm z).1) =
      rationalInstanceBits v := by
  refine Eq.trans ?_ (bits_cast_columns (Nat.mul_one m) v)
  apply congrArg rationalInstanceBits
  funext i z
  apply congrArg (v i)
  apply Fin.ext
  simp [finProdFinEquiv, Fin.divNat]

private theorem source_Q_one (ζ:ℚ) (a:Input) (chores:Bool) :
    (if chores then expandedCopiedChoresIntegerWord
      (k:=ComputedFixedRecovery.copies ζ a.n) (T:=expandedRationalInterpolation ζ)
      (d:=expandedRationalDimension ζ) (Q:=1) (expandedRationalInterpolation_pos ζ) a.values
    else expandedCopiedGoodsIntegerWord
      (k:=ComputedFixedRecovery.copies ζ a.n) (T:=expandedRationalInterpolation ζ)
      (d:=expandedRationalDimension ζ) (Q:=1) (expandedRationalInterpolation_pos ζ) a.values)=outputBits chores ζ a := by
  cases chores
  · exact bits_one_copy (DivisiblePublicRelations.goodsTable ζ a.values)
  · exact bits_one_copy (DivisiblePublicRelations.choresTable ζ a.values)

/-- Genuine initialized source run at the old shared sufficient word bound.
Every Q=1 guard is the same or weaker than its existing copied counterpart. -/
theorem source_spec (chores:Bool) (ζ:ℚ) (a:Input) :
    Spec (expandedFixedWordBound ζ a.values)
      (fun σ=>σ=initEnv (extent ζ a) ((inputWords a).length::inputWords a))
      (program chores ζ) (fun _ τ=>τ.out=bitWords (outputBits chores ζ a)) (cost ζ a) := by
  let n:=a.n
  let k:=ComputedFixedRecovery.copies ζ n
  let T:=expandedRationalInterpolation ζ
  let d:=expandedRationalDimension ζ
  let A:=expandedFixedAgentCount ζ n
  let B:=expandedFixedWordBound ζ a.values
  have hT:0<T:=expandedRationalInterpolation_pos ζ
  have hk:0<k:=ComputedFixedRecovery.copies_pos ζ n
  rcases expandedFixedWordBound_guards ζ a.values with
    ⟨hnB,hdB,hTB,hCB,hEB,hDB,hnplusB,hnsqB,htwiceTB,hinterpLenB,hinterpCountB,
      hcopyQuadB,hcopyInnerB,hkB,htwoCopiesB,hAB,hA2B,hrepCoreB,hEplusB,hQB,
      hbodyB,htableB,hnWidthB,hnHeaderB,hheadersB,hcountB,hOuter,hN,hTableWord,
      horiginalsB,htwiceB,huniversalB,hgoodLimitB,hMB,hNB,hfourTB,hcap⟩
  have hB:2<B:=expandedFixedWordBound_gt_two ζ a.values
  have hRead:=ExpandedCanonicalSourceTagsRAM.readCanonicalSourceTagArray_spec B a.values a.promise
    hN hB hnB hbodyB hnWidthB hnHeaderB hheadersB hcountB htableB hTableWord
  have hScale:=ExpandedFixedGapScaleRAM.setupFixedGap_spec ζ a.values
  have hPhysical:=ExpandedPhysicalArrayWorkspaceRAM.preparePhysicalArrays_spec (Q:=1)
    hT hk (by decide) a.values B hB hAB (by simpa using hAB) (by simpa [pow_two] using hA2B)
    (by omega) hdB hnB hkB hTB hcountB horiginalsB htwiceB hinterpLenB hinterpCountB
    huniversalB hgoodLimitB hfourTB
  have hWriters:=twoPhysicalInstanceWriters_spec (d:=d) (Q:=1) hT hk (by decide) a.values a.promise
    B "copy.tags" "copy.rows" hcap hAB (by simpa using hAB) (by simpa [pow_two] using hA2B)
  intro σ hσ
  subst σ
  have hInputBound:(initEnv (extent ζ a) ((inputWords a).length::inputWords a)).InpBounded B:=by
    intro w hw
    change w∈(inputWords a).length::inputWords a at hw
    rcases List.mem_cons.mp hw with rfl|hw
    · simpa [inputWords,inputBits,bitWords] using hbodyB
    · rcases List.mem_map.mp hw with ⟨b,hb,rfl⟩
      cases b <;> simp [bitWord] <;> omega
  obtain ⟨υ,hRunRead,hTags,hnυ,hRawCount,hVecN,hInputυ,hOutυ⟩:=hRead _ (by
    refine ⟨?_,?_,?_,?_,?_,hInputBound⟩ <;> simp [initEnv,extent,inputWords,inputBits,bitWords])
  obtain ⟨θ,hRunScale,hdθ,hTθ,hkθ,hQθ,hAθ,hArrays,hInput,hOutput⟩:=hScale υ hnυ
  let κ:=θ.setVar "copy.Q" 1
  have hOne:Run B (.assign "copy.Q" (.lit 1)) θ κ 2:=Run.assign (evalB_lit (by omega))
  have hsourceκ:κ.arrs "source.tags"=rationalSourceTagArray a.values:=by
    change θ.arrs "source.tags"=rationalSourceTagArray a.values
    rw [hArrays]
    exact hTags
  have htagsLenκ:(κ.arrs "copy.tags").length=A*A:=by
    change (θ.arrs "copy.tags").length=A*A
    rw [hArrays,hRunRead.frame_arr "copy.tags" (by decide)]
    simp [initEnv,extent,A,n,pow_two]
  have hrowsLenκ:(κ.arrs "copy.rows").length=A*A:=by
    change (θ.arrs "copy.rows").length=A*A
    rw [hArrays,hRunRead.frame_arr "copy.rows" (by decide)]
    simp [initEnv,extent,A,n,pow_two]
  have hnκ:κ.vars "copy.n"=n:=by
    simpa [κ] using (hRunScale.frame_var "copy.n" (by simp [ExpandedFixedGapScaleRAM.setupFixedGap, ExpandedFixedScaleRAM.setupFixedScales, Com.wvars])).trans hnυ
  have hkκ:κ.vars "copy.k"=k:=by simpa [κ,k] using hkθ
  have hTκ:κ.vars "copy.T"=T:=by simpa [κ,T] using hTθ
  have hdκ:κ.vars "copy.d"=d:=by simpa [κ,d] using hdθ
  have hQκ:κ.vars "copy.Q"=1:=by simp [κ]
  have hOutκ:κ.out=[]:=by simp [κ,hOutput,hOutυ,initEnv]
  obtain ⟨η,hRunArrays,hTagsη,hRowsη,hTη,hCountη,hRowη,hColη,hOutη⟩:=hPhysical κ
    ⟨hsourceκ,by simpa using htagsLenκ,by simpa using hrowsLenκ,hnκ,hkκ,hTκ,hdκ,hQκ⟩
  obtain ⟨τG,τC,hG,hOutG,hC,hOutC⟩:=hWriters η
    hTagsη hRowsη hTη hCountη hRowη hColη
  let c := canonicalSourceTagCost a.values
  let w := 56 + 23 * ExpandedTagEntryEmitterRAM.entryRuler T
  let K := (c + (64 + (2 + (172 * (A * (A * 1)) + 62)))) +
    (40*A.size + 40*(A*1).size + 54 + w * (A*(A*1)))
  have hcost : K ≤ cost ζ a := by
    change (c + (64 + (2 + (172 * (A * (A * 1)) + 62)))) +
        (40*A.size + 40*(A*1).size + 54 + w * (A*(A*1))) ≤
      c + 68 + 172*(A*A) + 62 + (80*A.size + 54 + w*(A*A))
    simp only [Nat.mul_one]
    omega
  cases chores
  · have run : Run B (program false ζ) _ τG K :=
      (hRunRead.seq (hRunScale.seq (hOne.seq hRunArrays))).seq hG
    refine ⟨τG,run.mono hcost,?_⟩
    change τG.out = bitWords (outputBits false ζ a)
    rw [hOutG,hOutη,hOutκ,List.nil_append]
    exact congrArg bitWords (source_Q_one ζ a false)
  · have run : Run B (program true ζ) _ τC K :=
      (hRunRead.seq (hRunScale.seq (hOne.seq hRunArrays))).seq hC
    refine ⟨τC,run.mono hcost,?_⟩
    change τC.out = bitWords (outputBits true ζ a)
    rw [hOutC,hOutη,hOutκ,List.nil_append]
    exact congrArg bitWords (source_Q_one ζ a true)

noncomputable def exponent (ζ:ℚ):Polynomial ℕ:=expandedFixedReductionWidthPolynomial ζ+100

noncomputable def instructions (ζ:ℚ):Polynomial ℕ:=expandedFixedReductionTimePolynomial ζ+100

private theorem finite_numeric (chores:Bool) (ζ:ℚ) :
    FinitePolytime (fun a:Input=>Lax759944.BinaryWordEncoding.encode (inputWords a))
      (fun a=>Lax759944.BinaryWordEncoding.encode (bitWords (outputBits chores ζ a))) (id:Input→Input) := by
  apply PolynomialBaseProgramTM2.finitePolytime_of_spec inputWords (fun a=>bitWords (outputBits chores ζ a))
    id (program chores ζ) (extent ζ) (exponent ζ) (instructions ζ) (cost ζ)
  · intro a; simp [exponent]
  · intro a
    have h:=source_spec chores ζ a
    have hRaise : expandedFixedWordBound ζ a.values≤
        PolynomialBaseProgramTM2.base (exponent ζ) (inputWords a):=by
      have hwidth:=expandedFixedWordBound_width_polynomial ζ a.values
      apply (Nat.lt_size_self _).le.trans
      apply Nat.pow_le_pow_right (by decide)
      have hlen:=Lax759944Proofs.Encoding.length_le_bitSize (inputWords a)
      have lenBound : (FairDivision.FE.rationalInstanceBits a.values).length ≤ Lax759944.BinaryWordEncoding.bitSize (inputWords a) := by
        simpa only [inputWords,inputBits,bitWords,List.length_map] using hlen
      have hm:=Lax218471Proofs.PolynomialBounds.eval_mono (expandedFixedReductionWidthPolynomial ζ) lenBound
      simp [PolynomialBaseProgramTM2.base,exponent]
      omega
    intro σ hσ
    obtain ⟨τ,hr,hOut⟩:=h σ hσ
    exact ⟨τ,IMPWordBoundMonotone.Run.monoBound hRaise hr,hOut⟩
  · intro a w hw
    have hlen:=Lax759944Proofs.Encoding.length_le_bitSize (inputWords a)
    rcases List.mem_cons.mp hw with rfl|hw
    · have hExp:Lax759944.BinaryWordEncoding.bitSize (inputWords a)≤
          (exponent ζ).eval (Lax759944.BinaryWordEncoding.bitSize (inputWords a)):=by
        simp [exponent,expandedFixedReductionWidthPolynomial] <;> omega
      apply hlen.trans_lt
      simpa only [PolynomialBaseProgramTM2.base] using
        (Nat.lt_two_pow_self (n:=Lax759944.BinaryWordEncoding.bitSize (inputWords a))).trans_le
          (Nat.pow_le_pow_right (by decide) hExp)
    · rcases List.mem_map.mp hw with ⟨b,hb,rfl⟩
      cases b <;> simp [bitWord,PolynomialBaseProgramTM2.base,exponent] <;> positivity
  · intro a
    have hc:=fixedReductionCost_polynomial ζ a.values
    have hparser:=ExpandedCanonicalFixedPolynomialRAM.canonicalSourceTagCost_le_sourceTagCost a.values
    have hQ:0<expandedFixedReplicationCount ζ a.n:=by
      unfold expandedFixedReplicationCount
      exact replicationCount_pos _ _ _
    have lenBound : (FairDivision.FE.rationalInstanceBits a.values).length ≤ Lax759944.BinaryWordEncoding.bitSize (inputWords a) := by
      simpa only [inputWords,inputBits,bitWords,List.length_map] using Lax759944Proofs.Encoding.length_le_bitSize (inputWords a)
    have hm:=Lax218471Proofs.PolynomialBounds.eval_mono (expandedFixedReductionTimePolynomial ζ) lenBound
    have hAgents : expandedFixedAgentCount ζ a.n ≤
        expandedFixedAgentCount ζ a.n * expandedFixedReplicationCount ζ a.n :=
      Nat.le_mul_of_pos_right _ hQ
    have hAgentSize := Nat.size_le_size hAgents
    have hCells := Nat.mul_le_mul_left (expandedFixedAgentCount ζ a.n) hAgents
    have hWeightedCells := Nat.mul_le_mul_left
      (56 + 23 * ExpandedTagEntryEmitterRAM.entryRuler
        (expandedRationalInterpolation ζ)) hCells
    dsimp only at hc
    unfold cost instructions
    simp only [eval_add,eval_ofNat]
    nlinarith

/-- Actual complete Boolean source, with the original finite alphabets. -/
theorem finitePolytime (chores:Bool) (ζ:ℚ) :
    FinitePolytime inputBits (outputBits chores ζ) (id:Input→Input) := by
  simpa [inputWords,Function.comp_def,id] using finite_comp
    (finite_comp (encode_bits_finitePolytime inputBits) (finite_numeric chores ζ))
    (decode_bits_finitePolytime (outputBits chores ζ))

noncomputable section

def computer (chores:Bool) (ζ:ℚ):=Classical.choice (finitePolytime chores ζ)

def sourceBits (chores:Bool) (ζ:ℚ):=FiniteTM2Totalization.total (computer chores ζ)

theorem source_mem_FP (chores:Bool) (ζ:ℚ):sourceBits chores ζ∈Complexity.FP := by
  obtain ⟨M⟩:=FiniteTM2Totalization.total_finitePolytime (computer chores ζ)
  letI:∀k,Fintype (M.tm.Γ k):=M.workingAlphabetFinite
  exact Complexity.MathlibTM2.mem_FP M.toTM2ComputableInPolyTime

theorem source_on_canonical (chores:Bool) (ζ:ℚ) (a:Input):
    sourceBits chores ζ (inputBits a)=outputBits chores ζ a :=
  FiniteTM2Totalization.total_agreement (computer chores ζ) a

end

end FairDivision.FE.Hardness.DivisibleSourceTM2
