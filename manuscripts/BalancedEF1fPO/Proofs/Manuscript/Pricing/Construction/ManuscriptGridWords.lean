import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotMeshFrameTM2
import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotIntegerMeshBudget
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicValuationRowsFP
import ArithmeticPrograms.WordPrograms.FiniteNaturalWordFP
import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.ManuscriptParameterWords
import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.ManuscriptVertexBankSoundness
import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.ManuscriptVertexWords
import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.ManuscriptColourWords
import Algorithms.Complexity.Kuhn.WordPrograms.KuhnMeshFrame
import BalancedEF1fPO.Proofs.Manuscript.Pricing.QuadraticProgram.KKT.SpernerRationalQPInteriorAtSimplex
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.BarycentricWords
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.ProductTableWords

/-! The ordinary manuscript value and vertex packets of its computed finite grid. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace FairDivision.FE.MixedManna.ManuscriptGridWords
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP
open CRNT.Analysis.SpernerN SpernerND SpernerUniformIntegerPreprocessRAM SpernerRetainedCommonGuarantees
open FairDivision.FE.MixedManna.Interval BoundedLaxFieldsFP
open Lax109476Proofs.WordDecoding Lax759944.BinaryWordEncoding Lax109476.RationalEncoding
open UniformLaxProgramFP

abbrev W := List Bool
abbrev Original := SpernerPublicAllocationRelation.Instance
abbrev meshScale := SpernerRecordedSlotMeshFrameRAM.q
abbrev original := ManuscriptVertexBankSoundness.original

private def valuationsPlan : NaturalWordFrame.Plan :=
  [.emitSlice (.literal 2) (.sub .length (.literal 2))]

private noncomputable def normalized : W → W :=
  NaturalWordFrame.source valuationsPlan ∘ ProductTableWords.output ∘ SpernerPublicValuationRowsFP.run

private theorem normalized_fp : normalized ∈ FP :=
  mem_FP_comp (mem_FP_comp SpernerPublicValuationRowsFP.run_mem_FP ProductTableWords.physical.2)
    (NaturalWordFrame.source_mem_FP valuationsPlan)

private theorem normalized_exact (a : Case) :
    normalized (SpernerPublicAllocationRelation.source (original a)) = block (encodeRows (scaled a)) := by
  let input : DivisibleUniformRuntime.Input := ⟨n a, Nat.succ_pos a.d, ⟨a.m,a.values⟩⟩
  have positive : 0 < input.table.m := by
    change 0 < a.m
    have := a.enoughItems
    omega
  have raw : SpernerPublicValuationRowsFP.run (SpernerPublicAllocationRelation.source (original a)) =
      ComparisonRawInput.raw input := SpernerPublicValuationRowsFP.run_on_source _
  have act := (ProductTableWords.correct input positive).2
  let xs := encodeRows (scaled a)
  have hframe := NaturalWordFrame.source_on_words valuationsPlan ([n a,a.m] ++ xs) (by
    simp [valuationsPlan,NaturalWordFrame.Valid,NaturalWordFrame.Piece.Valid,NaturalWordFrame.Expr.eval]
    omega)
  unfold normalized
  simp only [Function.comp_apply,raw,act]
  change NaturalWordFrame.source valuationsPlan (block ([n a,a.m] ++ xs)) = block xs
  apply hframe.trans
  apply congrArg block
  simp [valuationsPlan,NaturalWordFrame.output,NaturalWordFrame.Piece.output,NaturalWordFrame.Expr.eval]

private def rationalFieldPlan (i : ℕ) : NaturalWordFrame.Plan :=
  [.emitWord (.literal 0), .emitWord (.cell i), .emitWord (.literal 1)]

private noncomputable def rationalField (i : ℕ) := NaturalWordFrame.source (rationalFieldPlan i)

private theorem rationalField_fp (i : ℕ) : rationalField i ∈ FP :=
  NaturalWordFrame.source_mem_FP (rationalFieldPlan i)

private theorem rationalField_exact (i : ℕ) (xs : List ℕ) :
    rationalField i (block xs) = rat (xs.getD i 0 : ℚ) := by
  have run := NaturalWordFrame.source_on_words (rationalFieldPlan i) xs (by
    simp [rationalFieldPlan,NaturalWordFrame.Valid,NaturalWordFrame.Piece.Valid])
  calc
    _ = block (NaturalWordFrame.output (rationalFieldPlan i) xs) := run
    _ = block [0, xs.getD i 0, 1] := by
      simp [rationalFieldPlan,NaturalWordFrame.output,NaturalWordFrame.Piece.output,NaturalWordFrame.Expr.eval]
    _ = FoldedWordLinear.natRat (xs.getD i 0) := by
      simp [FoldedWordLinear.natRat,field,block,BooleanWordCodecsTM2.encodeSymbols,encode,List.flatMap_append]
    _ = _ := FoldedWordLinear.nat_word _

private noncomputable def meshWord (z : W) := readField 3 z

private theorem meshWord_fp : meshWord ∈ FP := NaturalWordFrame.source_mem_FP _

private theorem meshWord_exact (xs : List ℕ) : meshWord (block xs) = block [xs.getD 3 0] := by
  simpa [meshWord,readField,block,encode,NaturalWordFrame.output,NaturalWordFrame.Piece.output,
    NaturalWordFrame.Expr.eval] using
    NaturalWordFrame.source_on_words [.emitWord (.cell 3)] xs (by
      simp [NaturalWordFrame.Valid,NaturalWordFrame.Piece.Valid])

private noncomputable def agents (z : W) := get 0 z
private noncomputable def items (z : W) := get 4 z
private noncomputable def quota (z : W) := items z / agents z
private noncomputable def dimension (z : W) := agents z - 1

private theorem dimensions : UnaryFn agents ∧ UnaryFn items ∧ UnaryFn quota ∧ UnaryFn dimension :=
  ⟨get_unary 0,get_unary 4,(get_unary 4).div (get_unary 0),(get_unary 0).sub (UnaryFn.const 1)⟩

private noncomputable def paramField : ManuscriptParameterWords.Field → W → W
  | .agents => fun z => FoldedWordLinear.natRat (agents z)
  | .items => fun z => FoldedWordLinear.natRat (items z)
  | .quota => fun z => FoldedWordLinear.natRat (quota z)
  | .predecessor => fun z => FoldedWordLinear.natRat (dimension z)
  | .value => rationalField 1
  | .gap => rationalField 2

private theorem paramField_fp (f : ManuscriptParameterWords.Field) : paramField f ∈ FP := by
  cases f
  · exact FoldedWordLinear.nat_fp dimensions.1
  · exact FoldedWordLinear.nat_fp dimensions.2.1
  · exact FoldedWordLinear.nat_fp dimensions.2.2.1
  · exact FoldedWordLinear.nat_fp dimensions.2.2.2
  · exact rationalField_fp 1
  · exact rationalField_fp 2

private noncomputable def radius (headers : W) :=
  run .add (run .mul (rat 4) (rationalField 1 headers)) (rat 1)

private theorem radius_fp : radius ∈ FP :=
  run_mem_FP .add (run_mem_FP .mul (constFn_mem_FP _) (rationalField_fp 1)) (constFn_mem_FP _)

private noncomputable def barycentricRequest (native : W → W) (z : W) :=
  let headers := native (pairFst z)
  pair (pair (List.replicate (agents headers) true)
    (pair (rat 0) (rationalField 3 headers))) (pairSnd z)

private noncomputable def barycentric (native : W → W) :=
  BarycentricWords.output ∘ barycentricRequest native

private theorem barycentric_fp {native : W → W} (h : native ∈ FP) : barycentric native ∈ FP := by
  have headers : (native ∘ pairFst) ∈ FP :=
    mem_FP_comp (f := pairFst) (g := native) Cobham.fstBlock_mem_FP h
  have nw : (fun z => List.replicate (agents ((native ∘ pairFst) z)) true) ∈ FP :=
    (dimensions.1.comp headers).mem_FP
  have qw : (rationalField 3 ∘ (native ∘ pairFst)) ∈ FP :=
    mem_FP_comp (f := native ∘ pairFst) (g := rationalField 3) headers (rationalField_fp 3)
  have floor : (fun _ : W => rat 0) ∈ FP := constFn_mem_FP _
  have fields := mem_FP_pair nw (mem_FP_pair floor qw)
  have request : barycentricRequest native ∈ FP :=
    mem_FP_of_eq (g := barycentricRequest native) (mem_FP_pair fields Cobham.sndBlock_mem_FP)
      (fun _ => rfl)
  exact mem_FP_comp (f := barycentricRequest native) (g := BarycentricWords.output)
    request BarycentricWords.output_fp

private noncomputable def param := RationalWordFormulaFP.word paramField

private noncomputable def makeVertex (native : W → W) (z : W) :=
  let headers := native (pairFst z)
  let body := pair (List.replicate (agents headers) true) (pair (List.replicate (items headers) true)
    (pair [] (pair (pair (radius headers) (param ManuscriptParameterWords.lam headers))
      (pair (barycentric native z) (normalized (pairFst z))))))
  pair (pair body (param ManuscriptParameterWords.rho headers))
    (pair (param ManuscriptParameterWords.eps headers) (param ManuscriptParameterWords.delta headers))

private theorem makeVertex_fp {native : W → W} (h : native ∈ FP) : makeVertex native ∈ FP := by
  have headers := mem_FP_comp Cobham.fstBlock_mem_FP h
  have p (f : ManuscriptParameterWords.F) : (fun z => param f (native (pairFst z))) ∈ FP :=
    mem_FP_comp headers (ManuscriptParameterWords.physical paramField paramField_fp f)
  have d := (dimensions.1.comp headers).mem_FP
  have m := (dimensions.2.1.comp headers).mem_FP
  have fields := mem_FP_pair (mem_FP_comp headers radius_fp) (p ManuscriptParameterWords.lam)
  have data := mem_FP_pair (barycentric_fp h) (mem_FP_comp Cobham.fstBlock_mem_FP normalized_fp)
  exact mem_FP_pair
    (mem_FP_pair (mem_FP_pair d (mem_FP_pair m (mem_FP_pair (constFn_mem_FP []) (mem_FP_pair fields data))))
      (p ManuscriptParameterWords.rho))
    (mem_FP_pair (p ManuscriptParameterWords.eps) (p ManuscriptParameterWords.delta))

private noncomputable def nativeFrom {out : Case → List ℕ}
    (machine : FiniteTM2.FiniteComputer (fun a : Case => encode (inputWords a)) encode out) :=
  FiniteNaturalWordFP.symbolRun machine ∘ SpernerPublicRationalReaderTM2.run

private theorem nativeFrom_fp {out : Case → List ℕ}
    (machine : FiniteTM2.FiniteComputer (fun a : Case => encode (inputWords a)) encode out) :
    nativeFrom machine ∈ FP :=
  mem_FP_comp (f := SpernerPublicRationalReaderTM2.run) (g := FiniteNaturalWordFP.symbolRun machine)
    SpernerPublicRationalReaderTM2.run_mem_FP (FiniteNaturalWordFP.symbolRun_mem_FP machine)

private theorem nativeFrom_exact {out : Case → List ℕ}
    (machine : FiniteTM2.FiniteComputer (fun a : Case => encode (inputWords a)) encode out) (a : Case) :
    nativeFrom machine (SpernerPublicAllocationRelation.source (original a)) = block (out a) := by
  change FiniteNaturalWordFP.symbolRun machine
    (SpernerPublicRationalReaderTM2.run (rationalInstanceBits (original a).values)) = _
  rw [SpernerPublicRationalReaderTM2.run_on_input]
  exact FiniteNaturalWordFP.symbolRun_agreement machine a

private def words (a : Case) (q : ℕ) (tail : List ℕ) : List ℕ :=
  [n a,V a,D a,q,a.m,n a * a.m] ++ tail

private theorem dimensions_exact (a : Case) (q : ℕ) (tail : List ℕ) (span : n a * a.m ≤ tail.length) :
    agents (block (words a q tail)) = n a ∧ items (block (words a q tail)) = a.m := by
  let xs := words a q tail
  have h1 : 0 < n a := Nat.succ_pos a.d
  have hm : 0 < a.m := h1.trans_le a.enoughItems
  have size : n a * a.m ≤ (block xs).length := by
    have hl : tail.length ≤ xs.length := by simp [words,xs]; omega
    have hb := Lax759944Proofs.Encoding.length_le_bitSize xs
    have hs : bitSize xs ≤ (block xs).length := by
      rw [block,BooleanWordCodecsTM2.encodeSymbols_length]
      change bitSize xs ≤ 2 * bitSize xs
      omega
    exact span.trans (hl.trans (hb.trans hs))
  exact ⟨get_agrees 0 xs ((Nat.le_mul_of_pos_right _ hm).trans size),
    get_agrees 4 xs ((Nat.le_mul_of_pos_left _ h1).trans size)⟩

private noncomputable def frameFor (native : W → W) (x : W) :=
  pair x (pair (List.replicate (dimension (native x)) true) (meshWord (native x)))

private theorem frameFor_fp {native : W → W} (hf : native ∈ FP) : frameFor native ∈ FP :=
  KuhnMeshFrame.pack_fp id_mem_FP (dimensions.2.2.2.comp hf)
    (mem_FP_comp (f := native) (g := meshWord) hf meshWord_fp)

private theorem frameFor_exact (a : Case) (q : ℕ) (tail : List ℕ)
    (span : n a * a.m ≤ tail.length) (native : W → W)
    (exactNative : native (SpernerPublicAllocationRelation.source (original a)) =
      block (words a q tail)) :
    let src := SpernerPublicAllocationRelation.source (original a)
    frameFor native src = KuhnMeshFrame.pack src a.d q := by
  have hd : dimension (block (words a q tail)) = a.d := by
    rw [dimension, (dimensions_exact a q tail span).1]
    simp [n]
  simp only [frameFor, exactNative, hd, meshWord_exact, KuhnMeshFrame.pack]
  simp [words]

private theorem makeVertex_exact (a : Case) {q : ℕ} (hq : 0 < q) (p : Pt a.d q)
    (tail : List ℕ) (span : n a * a.m ≤ tail.length) (native : W → W)
    (exactNative : native (SpernerPublicAllocationRelation.source (original a)) = block (words a q tail)) :
    let src := SpernerPublicAllocationRelation.source (original a)
    makeVertex native (pair src (block (List.ofFn p.1))) =
      ManuscriptVertexWords.input (V a) (SpernerRetainedCommonGuarantees.lam a)
        (SpernerRetainedCommonGuarantees.rho a) (SpernerRetainedCommonGuarantees.eps a)
        (SpernerRetainedCommonGuarantees.delta a) (kuhnRationalGridPoint p) (scaled a) := by
  let h := block (words a q tail)
  obtain ⟨ha,hm⟩ := dimensions_exact a q tail span
  have ha' : agents h = n a := ha
  have hm' : items h = a.m := hm
  have f (f : ManuscriptParameterWords.Field) : paramField f h = rat (ManuscriptParameterWords.value a f) := by
    cases f <;> simp only [paramField, ManuscriptParameterWords.value, ha', hm', quota, dimension,
      FoldedWordLinear.nat_word] <;> simp [h,rationalField_exact,words]
  obtain ⟨pr,pd,pl,pe⟩ := ManuscriptParameterWords.exact a h paramField f
  have r : radius h = rat (4 * (V a : ℚ) + 1) := by
    simp [radius,h,rationalField_exact,words,run_rat,Op.eval]
  have w : BarycentricWords.weights 0 p = kuhnRationalGridPoint p := by
    funext i
    simp [BarycentricWords.weights,kuhnRationalGridPoint]
  have exactWeights := (BarycentricWords.spells hq 0 p).trans (congrArg (fun z => block (encodeVector z)) w)
  have physicalWeights : barycentric native (pair (SpernerPublicAllocationRelation.source (original a))
      (block (List.ofFn p.1))) = block (encodeVector (kuhnRationalGridPoint p)) := by
    have qword : rationalField 3 (block (words a q tail)) = rat (q : ℚ) := by
      simp [rationalField_exact,words]
    simpa only [barycentric, barycentricRequest, Function.comp_apply, pairFst_pair, pairSnd_pair,
      exactNative, ha, qword, BarycentricWords.input, n] using exactWeights
  simp only [makeVertex,pairFst_pair,exactNative,← show h=block (words a q tail) by rfl]
  rw [show agents h = n a from ha,show items h=a.m from hm,r,physicalWeights,normalized_exact]
  simp only [param,pr,pd,pl,pe,ManuscriptVertexWords.input,FoldedQueryWords.input,FoldedNativeInput.source,
    List.replicate_zero, n]

private theorem weightedAtGrid (a : Case) {q : ℕ} (hq : 0 < q) (p : Pt a.d q) (i : Fin (n a)) (g : Fin a.m) :
    |spernerRationalWeight (n a) (rho a) (kuhnRationalGridPoint p) i * scaled a i g| ≤ (V a : ℚ) := by
  let inst := SpernerUniformIntegerPreprocessRAM.«instance» a
  let wr : stdSimplex ℝ (Fin (n a)) := ⟨realize p, realize_mem_stdSimplex hq p⟩
  have cast (j : Fin (n a)) : (kuhnRationalGridPoint p j : ℝ) = wr.1 j := by
    simp [wr,kuhnRationalGridPoint,realize]
  obtain ⟨nonnegative,unit⟩ := spernerRationalWeight_bounds_at_simplex
    (Nat.succ_pos a.d) (rho a) (SpernerActualManuscriptColoring.rho_pos inst)
    (SpernerActualManuscriptColoring.rho_upper inst) (kuhnRationalGridPoint p) wr cast i
  change 0 ≤ spernerRationalWeight (n a) (rho a) (kuhnRationalGridPoint p) i at nonnegative
  rw [abs_mul, abs_of_nonneg nonnegative]
  exact (mul_le_mul_of_nonneg_right unit (abs_nonneg _)).trans (by
    simpa only [one_mul] using scaled_value_bound a i g)

private theorem gridBank (a : Case) {q : ℕ} (hq : 0 < q)
    (observe owner : Pt a.d q → W)
    (point : ∀ p : Pt a.d q,
      ∃ Q : SpernerRationalLabelQuery (scaled a) (rho a) (eps a) (lam a) (box a)
          (kuhnRationalGridPoint p),
        Nonempty (SpernerRationalQPKKT (scaled a) (rho a) (box a) (lam a)
          (kuhnRationalGridPoint p) Q.dual) ∧
        owner p = allocationBits Q.allocation.1 ∧
        Interval.LabelSource.Spells (observe p) (scaled a) Q.allocation.1
          (spernerRationalWeight (n a) (rho a) (kuhnRationalGridPoint p)) (delta a))
    (fine : SpernerRecordedSlotCommonLP.mesh (scaled a) (rho a) (eps a) (lam a)
      (box a) membershipGamma (delta a) ≤ q) :
    ∃ top : SpernerColoring a.d q,
      (∀ p : Pt a.d q,
        List.replicate (ManuscriptColourWords.colour (observe p)) true = List.replicate (top.color p).val true) ∧
      ∀ c : Cell a.d q, isPanchromatic top.color c.simplexVerts →
        ∃ k, SpernerPublicAllocationRelation.relation
          (SpernerPublicAllocationRelation.source (original a))
          (owner (c.vertex k)) := by
  classical
  let inst := SpernerUniformIntegerPreprocessRAM.«instance» a
  let family : SpernerRationalGridQueryFamily (d := a.d) (q := q)
      (scaled a) (rho a) (eps a) (lam a) (box a) :=
    ⟨fun p => Classical.choose (point p)⟩
  have support := family.support_of_margin hq a.enoughItems (scaled a) (V a : ℚ)
    (rho a) membershipGamma (eps a) (delta a) (lam a) (box a)
    (Nat.cast_nonneg _) (scaled_value_bound a)
    (SpernerActualManuscriptColoring.rho_pos inst).le membershipGamma_pos.le
    (SpernerActualManuscriptColoring.rho_upper inst)
    (SpernerActualManuscriptColoring.eps_pos inst).le (SpernerActualManuscriptColoring.delta_pos inst).le
    (by unfold box; positivity)
    (by simpa [box, inst, rho, eps, delta, SpernerUniformIntegerPreprocessRAM.«instance»]
      using SpernerActualManuscriptColoring.boundary_margin inst)
  let top := family.topColoring a.enoughItems membershipGamma (delta a) support
  refine ⟨top,?_,?_⟩
  · intro p
    have observation := (Classical.choose_spec (point p)).2.2
    have eq := ManuscriptColourWords.exact (Nat.succ_pos a.d) a.enoughItems
      (observe p) (scaled a) (rho a) (delta a) (kuhnRationalGridPoint p)
      (family.query p).allocation observation
    exact congrArg (fun k : ℕ => List.replicate k true) eq
  · intro c rainbow
    have kkt (p : Pt a.d q) :
        Nonempty (SpernerRationalQPKKT (scaled a) (rho a) (box a) (lam a)
          (kuhnRationalGridPoint p) (family.query p).dual) :=
      (Classical.choose_spec (point p)).1
    obtain ⟨k, accepted⟩ :=
      ManuscriptVertexBankSoundness.accepts a hq c family kkt rainbow fine
    refine ⟨k,?_⟩
    rw [(Classical.choose_spec (point (c.vertex k))).2.1]
    exact accepted


private theorem fineMesh (a : Case) :
    SpernerRecordedSlotCommonLP.mesh (scaled a) (rho a) (eps a) (lam a)
      (box a) membershipGamma (delta a) ≤
        SpernerRecordedSlotIntegerMeshBudget.mesh (n a) a.m (V a) (D a) := by
  let inst := SpernerUniformIntegerPreprocessRAM.«instance» a
  obtain ⟨hr,hd,hl,he⟩ := SpernerRecordedSlotIntegerMeshBudget.parameters_exact a
  change SpernerRecordedSlotCommonLP.mesh (scaled a) (SpernerActualManuscriptColoring.rho inst)
    (SpernerActualManuscriptColoring.eps inst) (SpernerActualManuscriptColoring.lam inst)
    (box a) membershipGamma (SpernerActualManuscriptColoring.delta inst) ≤ _
  rw [hr,he,hl,hd]
  simpa [n, box, SpernerRecordedSlotIntegerMeshBudget.radiusQ] using
    SpernerRecordedSlotIntegerMeshBudget.mesh_dominates
      (Nat.succ_pos a.d) (scaled a) (V a) (D a) (SpernerRecordedSlotIntegerMeshBudget.scaled_integral a)

private theorem gridFP {native : W → W} (hf : native ∈ FP) :
    frameFor native ∈ FP ∧
      (fun z => List.replicate
        (ManuscriptColourWords.colour (ManuscriptVertexWords.observed (makeVertex native z))) true) ∈ FP ∧
      (ManuscriptVertexWords.owners ∘ makeVertex native) ∈ FP := by
  have vertexFP := makeVertex_fp hf
  have observedFP := mem_FP_comp (f := makeVertex native) (g := ManuscriptVertexWords.observed)
    vertexFP ManuscriptVertexWords.physical.1
  exact ⟨frameFor_fp hf, (ManuscriptColourWords.physical.comp observedFP).mem_FP,
    mem_FP_comp (f := makeVertex native) (g := ManuscriptVertexWords.owners)
      vertexFP ManuscriptVertexWords.physical.2⟩

attribute [local irreducible] makeVertex ManuscriptVertexWords.observed ManuscriptVertexWords.owners

private theorem vertexAtGrid (a : Case) {q : ℕ} (hq : 0 < q) (p : Pt a.d q)
    (tail : List ℕ) (span : n a * a.m ≤ tail.length) (native : W → W)
    (exactNative : native (SpernerPublicAllocationRelation.source (original a)) = block (words a q tail)) :
    let src := SpernerPublicAllocationRelation.source (original a)
    let z := makeVertex native (pair src (block (List.ofFn p.1)))
    ∃ Q : SpernerRationalLabelQuery (scaled a) (rho a) (eps a) (lam a) (box a)
        (kuhnRationalGridPoint p),
      Nonempty (SpernerRationalQPKKT (scaled a) (rho a) (box a) (lam a)
        (kuhnRationalGridPoint p) Q.dual) ∧
      ManuscriptVertexWords.owners z = allocationBits Q.allocation.1 ∧
      LabelSource.Spells (ManuscriptVertexWords.observed z) (scaled a) Q.allocation.1
        (spernerRationalWeight (n a) (rho a) (kuhnRationalGridPoint p)) (delta a) := by
  dsimp only
  rw [makeVertex_exact a hq p tail span native exactNative]
  let inst := SpernerUniformIntegerPreprocessRAM.«instance» a
  exact ManuscriptVertexWords.exact (Nat.succ_pos a.d)
    (V a : ℚ) (lam a) (rho a) (eps a) (delta a) (kuhnRationalGridPoint p) (scaled a)
    (Nat.cast_nonneg _) (SpernerActualManuscriptColoring.lam_pos inst)
    (SpernerActualManuscriptColoring.eps_pos inst).le (weightedAtGrid a hq p)

private theorem gridSolve (a : Case) {q : ℕ} (hq : 0 < q) (tail : List ℕ)
    (span : n a * a.m ≤ tail.length) (native : W → W)
    (exactNative : native (SpernerPublicAllocationRelation.source (original a)) = block (words a q tail))
    (fine : SpernerRecordedSlotCommonLP.mesh (scaled a) (rho a) (eps a) (lam a)
      (box a) membershipGamma (delta a) ≤ q) :
    let src := SpernerPublicAllocationRelation.source (original a)
    ∃ top : SpernerColoring a.d q,
      (∀ p : Pt a.d q, List.replicate (ManuscriptColourWords.colour
        (ManuscriptVertexWords.observed (makeVertex native (pair src (block (List.ofFn p.1)))))) true =
        List.replicate (top.color p).val true) ∧
      ∀ c : Cell a.d q, isPanchromatic top.color c.simplexVerts →
        ∃ k, SpernerPublicAllocationRelation.relation src
          (ManuscriptVertexWords.owners (makeVertex native (pair src (block (List.ofFn (c.vertex k).1))))) :=
  gridBank a hq
    (fun p => ManuscriptVertexWords.observed (makeVertex native
      (pair (SpernerPublicAllocationRelation.source (original a)) (block (List.ofFn p.1)))))
    (fun p => ManuscriptVertexWords.owners (makeVertex native
      (pair (SpernerPublicAllocationRelation.source (original a)) (block (List.ofFn p.1)))))
    (fun p => vertexAtGrid a hq p tail span native exactNative) fine

private noncomputable def meshComputer :
    FiniteTM2.FiniteComputer (fun a : Case => encode (inputWords a))
      encode SpernerRecordedSlotMeshFrameRAM.outputWords :=
  Classical.choice SpernerRecordedSlotMeshFrameTM2.original_finitePolytime

private noncomputable def native : W → W :=
  nativeFrom meshComputer

private theorem native_exact (a : Case) :
    native (SpernerPublicAllocationRelation.source (original a)) =
      block (words a (meshScale a) (SpernerRecordedSlotMeshFrameRAM.payload a)) :=
  nativeFrom_exact meshComputer a

private theorem payload_span (a : Case) :
    n a * a.m ≤ (SpernerRecordedSlotMeshFrameRAM.payload a).length := by
  rw [SpernerRecordedSlotMeshFrameRAM.payload_length]
  omega

private theorem mesh_positive (a : Case) : 0 < meshScale a :=
  SpernerRecordedSlotIntegerMeshBudget.mesh_pos (n a) a.m (V a) (D a)

noncomputable def frame : W → W := frameFor native

noncomputable def vertex : W → W := makeVertex native

noncomputable def colour (z : W) :=
  List.replicate (ManuscriptColourWords.colour (ManuscriptVertexWords.observed (vertex z))) true

noncomputable def owners := ManuscriptVertexWords.owners ∘ vertex

theorem physical : frame ∈ FP ∧ colour ∈ FP ∧ owners ∈ FP :=
  gridFP (nativeFrom_fp meshComputer)

theorem exact_frame (a : Case) :
    frame (SpernerPublicAllocationRelation.source (original a)) =
      KuhnMeshFrame.pack (SpernerPublicAllocationRelation.source (original a)) a.d (meshScale a) :=
  frameFor_exact a (meshScale a) (SpernerRecordedSlotMeshFrameRAM.payload a)
    (payload_span a) native (native_exact a)

theorem exact_vertex (a : Case) (p : Pt a.d (meshScale a)) :
    let src := SpernerPublicAllocationRelation.source (original a)
    vertex (pair src (block (List.ofFn p.1))) =
      ManuscriptVertexWords.input (V a) (SpernerRetainedCommonGuarantees.lam a)
        (SpernerRetainedCommonGuarantees.rho a) (SpernerRetainedCommonGuarantees.eps a)
        (SpernerRetainedCommonGuarantees.delta a) (kuhnRationalGridPoint p) (scaled a) :=
  makeVertex_exact a (mesh_positive a) p (SpernerRecordedSlotMeshFrameRAM.payload a)
    (payload_span a) native (native_exact a)

theorem solves (a : Case) :
    let src := SpernerPublicAllocationRelation.source (original a)
    let q := meshScale a
    0 < q ∧ ∃ top : SpernerColoring a.d q,
      (∀ p : Pt a.d q, colour (pair src (block (List.ofFn p.1))) = List.replicate (top.color p).val true) ∧
      ∀ c : Cell a.d q, SpernerND.isPanchromatic top.color c.simplexVerts →
        ∃ k, SpernerPublicAllocationRelation.relation src (owners (pair src (block (List.ofFn (c.vertex k).1)))) :=
  ⟨mesh_positive a,
    gridSolve a (mesh_positive a) (SpernerRecordedSlotMeshFrameRAM.payload a)
      (payload_span a) native (native_exact a) (fineMesh a)⟩

end FairDivision.FE.MixedManna.ManuscriptGridWords
