import AdditamentCore.Proofs.Computation.Complexity

/-! The threshold, input staging, and initialization of the voting RAM. -/

set_option autoImplicit false

namespace AdditamentPB.SearchRAM

open OAI.Optimization.LinearProgramming

private def readThresholdBlock : RAM.Block :=
  .straight ([.addrCopy Address.outerThreshold Address.inputEnd] ++
    List.replicate 32 (.incr Address.outerThreshold Address.outerThreshold) ++
    [.load Scalar.firstInfeasible Address.outerThreshold, .const Scalar.zero 0])

/-- The input copy and scalar threshold available to either return or initialize the main loop. -/
structure StagedThreshold {n m : ℕ} (E : RationalElection n m) (source phase : RAM.Memory ℚ) : Prop where
  voters : phase.index Address.voters = n
  candidates : phase.index Address.candidates = m
  stageBase : phase.index Address.stageBase = stagedInputBase n m
  stageDestination : phase.index Address.stageDestination = stagedInputBase n m + (1+m+n*m)
  stageLength : phase.index Address.stageLength = (1+m+n*m)-1
  data : ∀ j < 1+m+n*m, phase.data (stagedInputBase n m+j) = source.data j
  threshold : phase.data Scalar.firstInfeasible = source.data (ThresholdRAM.resultAddress n m)
  zero : phase.data Scalar.zero = 0

private theorem eval_straight_append {P : RAM.Memory ℚ → Prop} (left right : List RAM.Instr)
    {s t u : RAM.Memory ℚ} {k l : ℕ}
    (h₁ : RAM.Block.Eval P (.straight left) s k t)
    (h₂ : RAM.Block.Eval P (.straight right) t l u) :
    RAM.Block.Eval P (.straight (left ++ right)) s (k+l) u := by
  induction left generalizing s k with
  | nil =>
      cases h₁ with
      | skip _ => simpa using h₂
  | cons a left ih =>
      cases h₁ with
      | seq ha hb =>
          simpa only [List.cons_append, RAM.Block.straight, Nat.add_assoc] using ha.seq (ih hb)

/-- Stage the original encoding and load the threshold before the program's branch. -/
theorem stageAndLoad_correct {n m : ℕ} (E : RationalElection n m) (P : ℚ → Prop)
    (s : RAM.Memory ℚ) (hs : s.AllData P) (hz : P 0)
    (hn : s.index Address.voters = n) (hm : s.index Address.candidates = m) :
    ∃ t, RAM.Block.Eval (RAM.Memory.AllData P) (.seq stageInputBlock readThresholdBlock)
      s ((n+1)*(4*m+6)+137+7*((1+m+n*m)-1)+35) t ∧ StagedThreshold E s t := by
  let len := 1+m+n*m
  let base := stagedInputBase n m
  obtain ⟨u,eU,hULen,hUB,hUDest,hUN,hUM,hUData,_,hUThreshold,hULength⟩ := stageInputBlock_correct P s n m hs hn hm
  let v := u.putIndex Address.outerThreshold (u.index Address.inputEnd)
  have hv : v.AllData P := eU.safe_end
  have eV := RAM.Block.Eval.op_addrCopy u Address.outerThreshold Address.inputEnd eU.safe_end hv
  obtain ⟨w,eW,hWD,hWPtr,hWIndex⟩ := incrRepeated_correct P v hv Address.outerThreshold 32
  have hPtr : w.index Address.outerThreshold = len+32 := by
    have hvPtr : v.index Address.outerThreshold = len := by simp [v,hULen,len]
    rw [hWPtr,hvPtr]
  let x := w.putData Scalar.firstInfeasible (w.data (w.index Address.outerThreshold))
  let t := x.putData Scalar.zero 0
  have hw := eW.safe_end
  have hx : x.AllData P := hw.putData _ (hw _)
  have ht : t.AllData P := hx.putData _ hz
  have eX := RAM.Block.Eval.op_load w Scalar.firstInfeasible Address.outerThreshold hw hx
  have eT := RAM.Block.Eval.op_const x Scalar.zero 0 hx ht
  have eTail : RAM.Block.Eval (RAM.Memory.AllData P)
      (.straight [.load Scalar.firstInfeasible Address.outerThreshold, .const Scalar.zero 0]) w 2 t :=
    eX.seq (eT.seq (RAM.Block.Eval.skip ht))
  have eRead : RAM.Block.Eval (RAM.Memory.AllData P) readThresholdBlock u 35 t :=
    eV.seq (eval_straight_append _ _ eW eTail)
  have hIndex (r : ℕ) (hr : r ≠ Address.outerThreshold) : t.index r = u.index r := by
    simpa [t,x,v,hr] using hWIndex r hr
  have hAddress : len+32 = ThresholdRAM.resultAddress n m := by
    unfold len ThresholdRAM.resultAddress
    omega
  have hRead : w.data (w.index Address.outerThreshold) = s.data (ThresholdRAM.resultAddress n m) := by
    rw [hPtr,hWD,show v.data (len+32) = u.data (len+32) from rfl,hUThreshold,hAddress]
  refine ⟨t,eU.seq eRead,(hIndex _ (by decide)).trans hUN,(hIndex _ (by decide)).trans hUM,
    (hIndex _ (by decide)).trans hUB,(hIndex _ (by decide)).trans hUDest,(hIndex _ (by decide)).trans hULength,
    ?_,?_,?_⟩
  · intro j hj
    have h1 : base+j ≠ Scalar.zero := by unfold base stagedInputBase Scalar.zero; omega
    have h2 : base+j ≠ Scalar.firstInfeasible := by unfold base stagedInputBase Scalar.firstInfeasible; omega
    rw [show t.data (base+j) = w.data (base+j) by simp [t,x,h1,h2],hWD]
    exact hUData j hj
  · simpa [t,x,Scalar.firstInfeasible,Scalar.zero] using hRead
  · simp [t]

private theorem seq_eval_associate {P : RAM.Memory ℚ → Prop} {a b c : RAM.Block}
    {s t u : RAM.Memory ℚ} {k l : ℕ}
    (h₁ : RAM.Block.Eval P (.seq a b) s k t) (h₂ : RAM.Block.Eval P c t l u) :
    RAM.Block.Eval P (.seq a (.seq b c)) s (k+l) u := by
  cases h₁ with
  | seq ha hb => simpa only [Nat.add_assoc] using ha.seq (hb.seq h₂)

/-- The zero-threshold branch of the existing machine writes all selected indicators. -/
theorem afterThreshold_fullFit_eval {n m : ℕ} (E : RationalElection n m)
    (P : ℚ → Prop) (s : RAM.Memory ℚ) (hs : s.AllData P) (h₀ : P 0) (h₁ : P 1)
    (hn : s.index Address.voters = n) (hm : s.index Address.candidates = m)
    (hThreshold : s.data (ThresholdRAM.resultAddress n m) = 0) :
    ∃ (steps : ℕ) (out : RAM.Memory ℚ),
      steps ≤ (n+1)*(4*m+6)+137+7*((1+m+n*m)-1)+5*m+37 ∧
      RAM.Block.Eval (RAM.Memory.AllData P) afterThresholdBlock s steps out ∧
      ∀ c : Fin m, out.data c.val = 1 := by
  obtain ⟨u,eU,hU⟩ := stageAndLoad_correct E P s hs h₀ hn hm
  obtain ⟨out,k,hk,eOut,hOut,_⟩ := returnAllBlock_correct P u m eU.safe_end h₁ hU.candidates E.candidates_pos
  have htest : (RAM.Cond.scalarLT Scalar.zero Scalar.firstInfeasible).test u = false := by
    simp [RAM.Cond.test,hU.zero,hU.threshold,hThreshold]
  let pre := (n+1)*(4*m+6)+137+7*((1+m+n*m)-1)+35
  have he : RAM.Block.Eval (RAM.Memory.AllData P) afterThresholdBlock s (pre+(1+k)) out := by
    unfold afterThresholdBlock
    exact seq_eval_associate eU (RAM.Block.Eval.branchFalse htest eOut)
  exact ⟨pre+(1+k),out,by dsimp [pre]; omega,he,fun c => hOut c.val c.isLt⟩

private def fitScalar {n m : ℕ} (E : RationalElection n m) (x : ℚ) : Prop :=
  RAM.ratBits x ≤ RAM.polyBound 128 1 (E.inputBits+E.budget) ∧
    (E.unitCosts → RAM.ratBits x ≤ RAM.polyBound 128 1 E.inputBits)

private theorem fitScalar_const {n m : ℕ} (E : RationalElection n m) (x : ℚ)
    (hx : RAM.ratBits x ≤ 3) : fitScalar E x := by
  simp only [fitScalar,RAM.polyBound,pow_one]
  exact ⟨by omega,fun _ => by omega⟩

private def literalMaximum (p : RAM.Program) : ℕ := (p.map addressConstant).foldr max 0

private theorem addressConstant_le_literalMaximum {p : RAM.Program} {i : RAM.Instr}
    (hi : i ∈ p) : addressConstant i ≤ literalMaximum p := by
  induction p with
  | nil => simp at hi
  | cons j js ih =>
      simp only [literalMaximum,List.map_cons,List.foldr_cons]
      rcases List.mem_cons.mp hi with rfl | h
      · exact Nat.le_max_left ..
      · exact (ih h).trans (Nat.le_max_right ..)

private theorem fitStepBound (n m k l : ℕ) (hk : k ≤ RAM.polyBound 200 2 (n+m))
    (hl : l ≤ (n+1)*(4*m+6)+137+7*((1+m+n*m)-1)+5*m+37) :
    k+l+1 ≤ RAM.polyBound 400 2 (n+m) := by
  let N := n+m
  have hn : n ≤ N := by dsimp [N]; omega
  have hm : m ≤ N := by dsimp [N]; omega
  have hp := Nat.mul_le_mul hn hm
  have hprod : (n+1)*(4*m+6) ≤ (N+1)*(4*N+6) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hl' : l ≤ (N+1)*(4*N+6)+174+7*(N+N*N)+5*N := by omega
  change k+l+1 ≤ 400*(N+1)^2
  change k ≤ 200*(N+1)^2 at hk
  nlinarith only [hk,hl']

private theorem fitAddressWidth {C count steps size : ℕ} (hCount : count ≤ size)
    (hSteps : steps ≤ RAM.polyBound 400 2 count) {val j : ℕ}
    (hVal : val ≤ C+count+j) (hj : j ≤ steps) : val.log2 ≤ RAM.polyBound (C+512) 2 size := by
  have hSteps' : steps ≤ RAM.polyBound 400 2 size := hSteps.trans (by unfold RAM.polyBound; gcongr)
  let z := (size+1)^2
  have hC : C ≤ C*z := Nat.le_mul_of_pos_right _ (by unfold z; positivity)
  have hSize : size ≤ z := by unfold z; nlinarith
  have hv' : val ≤ C*z+512*z := by
    change steps ≤ 400*z at hSteps'
    omega
  refine (Nat.log2_le_self _).trans ?_
  simpa only [RAM.polyBound,Nat.add_mul,z] using hv'

private theorem fitScalarWidth (C size : ℕ) : RAM.polyBound 128 1 size ≤ RAM.polyBound (C+512) 2 size := by
  simp only [RAM.polyBound,pow_one]
  exact Nat.mul_le_mul (by omega) (by nlinarith)

/-- The exact fixed program satisfies Appendix D on elections whose projects all fit. -/
theorem program_correct_of_fullFit :
    ∃ sizeC : ℕ, ∀ {n m : ℕ} (E : RationalElection n m), E.costList.sum ≤ E.budget →
      ∃ (steps : ℕ) (tr : Fin (steps+1) → RAM.State ℚ),
        RAMReturns program E steps tr Finset.univ ∧
        E.toElection.additamentCorePlus .hare 1 Finset.univ ∧
        E.toElection.additamentCore .droop 1 Finset.univ ∧
        steps ≤ RAM.polyBound 400 2 (E.inputBits+E.budget) ∧
        (∀ k, RAM.scalarBound (RAM.polyBound sizeC 2 (E.inputBits+E.budget)) (tr k) ∧
          ∀ a, ((tr k).index a).log2 ≤ RAM.polyBound sizeC 2 (E.inputBits+E.budget)) ∧
        (E.unitCosts →
          steps ≤ RAM.polyBound 400 2 (n+m) ∧
          ∀ k, RAM.scalarBound (RAM.polyBound sizeC 2 E.inputBits) (tr k) ∧
            ∀ a, ((tr k).index a).log2 ≤ RAM.polyBound sizeC 2 E.inputBits) := by
  let C := literalMaximum program
  refine ⟨C+512,?_⟩
  intro n m E hFit
  obtain ⟨k,s,eThreshold,hThreshold,_,hIndex,hThresholdOps,hThresholdStrong⟩ :=
    ThresholdRAM.thresholdBlock_correct_cheap E (Or.inl hFit)
  have hThresholdZero : s.data (ThresholdRAM.resultAddress n m) = 0 := by
    have hnone := (BudgetThreshold.compute_eq_none_iff E.budget E.costList).mpr hFit
    rw [hThreshold,hnone]
    rfl
  let P := fitScalar E
  have eThreshold' : RAM.Block.Eval (RAM.Memory.AllData P) ThresholdRAM.thresholdBlock E.ramStart.memory k s :=
    ThresholdRAM.eval_weaken eThreshold (fun v h a => ⟨h.1 a,fun hu => (h.2.2 hu).1 a⟩)
  have h₀ : P 0 := fitScalar_const E 0 (by decide)
  have h₁ : P 1 := fitScalar_const E 1 (by decide)
  have hN : s.index Address.voters = n := (hIndex _ (Or.inl (by decide))).trans rfl
  have hM : s.index Address.candidates = m := (hIndex _ (Or.inl (by decide))).trans rfl
  obtain ⟨l,t,hl,eAfter,hdata⟩ := afterThreshold_fullFit_eval E P s eThreshold'.safe_end h₀ h₁ hN hM hThresholdZero
  obtain ⟨tr,htrace₀,hHalt,hMemory,hSafe⟩ := RAM.Block.Eval.halted_trace (tag := 0) (eThreshold'.seq eAfter)
  let steps := k+l+1
  have hTrace : RAM.Trace program E.ramStart steps tr := htrace₀
  have hStrong : steps ≤ RAM.polyBound 400 2 (n+m) := fitStepBound n m k l hThresholdStrong hl
  have hNM : n+m ≤ E.inputBits := by
    have hNProd : n ≤ n*m := by simpa using Nat.mul_le_mul_left n E.candidates_pos
    have hLen := ThresholdRAM.ramInput_length_le_bits E
    omega
  have hGeneral : steps ≤ RAM.polyBound 400 2 (E.inputBits+E.budget) := hStrong.trans (by
    have hh : n+m ≤ E.inputBits+E.budget := by omega
    unfold RAM.polyBound
    gcongr)
  have hInit (a : ℕ) : E.ramStart.index a ≤ C+(n+m) := by
    rcases a with _ | _ | a
    · change n ≤ _
      omega
    · change m ≤ _
      omega
    · change 0 ≤ _
      omega
  have hBounds := trace_index_growth program hTrace (C+(n+m)) hInit
    (fun i hi => (addressConstant_le_literalMaximum hi).trans (Nat.le_add_right _ _))
  have hRun : RAMReturns program E steps tr Finset.univ := by
    refine ⟨hTrace,hHalt,?_⟩
    intro c
    change (tr (Fin.last steps)).memory.data c.val = _
    rw [hMemory,hdata c]
    simp
  obtain ⟨W,hW,hHare,hDroop⟩ := rationalSearch_correct E
  have hWU : W = Finset.univ := by
    rw [rationalSearch,if_pos hFit] at hW
    exact (Option.some.inj hW).symm
  subst W
  refine ⟨steps,tr,hRun,hHare,hDroop,hGeneral,?_,?_⟩
  · intro j
    have hSize : n+m ≤ E.inputBits+E.budget := by omega
    exact ⟨fun a => (hSafe j a).1.trans (fitScalarWidth C _), fun a =>
      fitAddressWidth hSize hStrong (hBounds j a) (Nat.le_of_lt_succ j.isLt)⟩
  · intro hu
    refine ⟨hStrong,?_⟩
    intro j
    exact ⟨fun a => ((hSafe j a).2 hu).trans (fitScalarWidth C _), fun a =>
      fitAddressWidth hNM hStrong (hBounds j a) (Nat.le_of_lt_succ j.isLt)⟩

/-- The scalar bound shared by initialization and the entry point of the main loop. -/
def FrontEndScalarBound {n m : ℕ} (E : RationalElection n m) (x : ℚ) : Prop :=
  EF1FPO.V5RamSize.Height (1024*(E.inputBits+E.budget+1)) x ∧
    (E.unitCosts → EF1FPO.V5RamSize.Height (1024*(E.inputBits+1)) x)

private theorem countScalar_correct (P : ℚ → Prop) (s : RAM.Memory ℚ) (counter size store count : ℕ)
    (hs : s.AllData P) (hCS : counter ≠ size) (hStore : store ≠ Scalar.one)
    (hSize : s.index size = count) (hZero : s.data store = 0) (hOne : s.data Scalar.one = 1)
    (hSmall : ∀ j ≤ count, P (j : ℚ)) :
    ∃ t, RAM.Block.Eval (RAM.Memory.AllData P) (.forRange counter size
      (.op (.add store store Scalar.one))) s (4*count+2) t ∧
      t.data store = (count : ℚ) ∧
      (∀ a, a ≠ store → t.data a = s.data a) ∧
      (∀ a, a ≠ counter → t.index a = s.index a) := by
  let Safe := RAM.Memory.AllData P
  let I (j : ℕ) (v : RAM.Memory ℚ) := Safe v ∧ v.index counter = j ∧ v.data store = (j : ℚ) ∧
    (∀ a, a ≠ store → v.data a = s.data a) ∧ (∀ a, a ≠ counter → v.index a = s.index a)
  have hInit : I 0 (s.putIndex counter 0) := by
    refine ⟨hs,by simp,?_,fun _ _ => rfl,fun a ha => by simp [ha]⟩
    simpa using hZero
  obtain ⟨t,e,_,_,ht,hd,hi⟩ := RAM.Block.Eval.forRange_invariant_exact
    (body := .op (.add store store Scalar.one)) counter size count 1 I s hs hInit
    (fun _ v h => ⟨h.1,h.2.1,(h.2.2.2.2 _ hCS.symm).trans hSize⟩)
    (by
      intro j hj v ⟨hv,hvCounter,hvStore,hvData,hvIndex⟩
      let u := v.putData store (v.data store+v.data Scalar.one)
      have hVOne : v.data Scalar.one = 1 := (hvData _ hStore.symm).trans hOne
      have hVal : v.data store+v.data Scalar.one = ((j+1 : ℕ) : ℚ) := by
        rw [hvStore,hVOne]
        exact (Nat.cast_succ j).symm
      have hu : Safe u := hv.putData _ (hVal.symm ▸ hSmall (j+1) (Nat.succ_le_of_lt hj))
      have eU := RAM.Block.Eval.op_add v store store Scalar.one hv hu
      refine ⟨u,eU,hu,?_,?_,?_,?_⟩
      · simp [u,hvCounter]
      · simp [u,hVal]
      · intro a ha
        simpa [u,ha] using hvData a ha
      · intro a ha
        simpa [u,ha] using hvIndex a ha)
  have hk : count*(1+3)+2 = 4*count+2 := by omega
  exact ⟨t,by simpa only [hk] using e,ht,hd,hi⟩

/-- Convert the two array dimensions into scalar counts without changing the staged input. -/
theorem dimensionScalars_correct {n m : ℕ} (P : ℚ → Prop) (s : RAM.Memory ℚ)
    (hs : s.AllData P) (hn : s.index Address.voters = n) (hm : s.index Address.candidates = m)
    (hSmall : ∀ j ≤ n+m+1, P (j : ℚ)) :
    ∃ t, RAM.Block.Eval (RAM.Memory.AllData P) dimensionScalars s (4*(n+m)+8) t ∧
      t.data Scalar.voters = (n : ℚ) ∧ t.data Scalar.candidates = (m : ℚ) ∧
      t.data Scalar.zero = 0 ∧ t.data Scalar.one = 1 ∧
      (∀ a, a ≠ Scalar.zero → a ≠ Scalar.one → a ≠ Scalar.voters → a ≠ Scalar.candidates →
        t.data a = s.data a) ∧
      (∀ a, a ≠ Address.row → a ≠ Address.column → t.index a = s.index a) := by
  let a := s.putData Scalar.zero 0
  let b := a.putData Scalar.one 1
  let c := b.putData Scalar.voters 0
  let u := c.putData Scalar.candidates 0
  have h0 : P 0 := by exact hSmall 0 (by omega)
  have h1 : P 1 := by exact hSmall 1 (by omega)
  have ha : a.AllData P := hs.putData _ h0
  have hb : b.AllData P := ha.putData _ h1
  have hc : c.AllData P := hb.putData _ h0
  have hu : u.AllData P := hc.putData _ h0
  have eA := RAM.Block.Eval.op_const s Scalar.zero 0 hs ha
  have eB := RAM.Block.Eval.op_const a Scalar.one 1 ha hb
  have eC := RAM.Block.Eval.op_const b Scalar.voters 0 hb hc
  have eU := RAM.Block.Eval.op_const c Scalar.candidates 0 hc hu
  have ePre : RAM.Block.Eval (RAM.Memory.AllData P)
      (.straight [.const Scalar.zero 0,.const Scalar.one 1,.const Scalar.voters 0,.const Scalar.candidates 0]) s 4 u :=
    eA.seq (eB.seq (eC.seq (eU.seq (RAM.Block.Eval.skip hu))))
  have huOne : u.data Scalar.one = 1 := by simp [u,c,b,Scalar.one,Scalar.voters,Scalar.candidates]
  have huN : u.data Scalar.voters = 0 := by simp [u,c,Scalar.voters,Scalar.candidates]
  have huM : u.data Scalar.candidates = 0 := by simp [u]
  obtain ⟨v,eN,hvN,hvData,hvIndex⟩ := countScalar_correct P u Address.row Address.voters Scalar.voters n
    hu (by decide) (by decide) hn huN huOne (fun j hj => hSmall j (by omega))
  have hvOne : v.data Scalar.one = 1 := (hvData _ (by decide)).trans huOne
  have hvM : v.data Scalar.candidates = 0 := (hvData _ (by decide)).trans huM
  have hm' : v.index Address.candidates = m := (hvIndex _ (by decide)).trans hm
  obtain ⟨t,eM,htM,htData,htIndex⟩ := countScalar_correct P v Address.column Address.candidates Scalar.candidates m
    eN.safe_end (by decide) (by decide) hm' hvM hvOne (fun j hj => hSmall j (by omega))
  have htime : 4+(4*n+2+(4*m+2)) = 4*(n+m)+8 := by omega
  refine ⟨t,?_,(htData _ (by decide)).trans hvN,htM,?_,(htData _ (by decide)).trans hvOne,?_,?_⟩
  · simpa only [dimensionScalars,htime] using ePre.seq (eN.seq eM)
  · rw [htData _ (by decide),hvData _ (by decide)]
    simp [u,c,b,a,Scalar.zero,Scalar.one,Scalar.voters,Scalar.candidates]
  · intro r h0 h1 hn hm
    rw [htData _ hm,hvData _ hn]
    simp [u,c,b,a,h0,h1,hn,hm]
  · intro a h1 h2
    exact (htIndex a h2).trans (hvIndex a h1)

private theorem decrementCount_correct (P : ℚ → Prop) (s : RAM.Memory ℚ)
    (counter size store count : ℕ) (hs : s.AllData P)
    (hCS : counter ≠ size) (hST : store ≠ counter) (hSS : store ≠ size)
    (hCount : s.index size = count) :
    ∃ t, RAM.Block.Eval (RAM.Memory.AllData P)
      (.forRange counter size (.op (.decr store store))) s (4*count+2) t ∧
      t.index store = s.index store-count ∧ t.data = s.data ∧
      (∀ a, a ≠ counter → a ≠ store → t.index a = s.index a) := by
  let Safety := RAM.Memory.AllData P
  let I (j : ℕ) (v : RAM.Memory ℚ) := v.data = s.data ∧ v.index counter = j ∧
    v.index store = s.index store-j ∧
    (∀ a, a ≠ counter → a ≠ store → v.index a = s.index a)
  have hInit : I 0 (s.putIndex counter 0) := by
    refine ⟨rfl,by simp,by simp [hST],?_⟩
    intro a h1 _
    simp [h1]
  obtain ⟨t,e,hd,_,ht,hi⟩ := RAM.Block.Eval.forRange_invariant_exact (safe := Safety)
    (body := .op (.decr store store)) counter size count 1 I s hs hInit
    (fun _ v h => ⟨fun a => by rw [show v.data = s.data from h.1]; exact hs a,h.2.1,(h.2.2.2 _ hCS.symm hSS.symm).trans hCount⟩)
    (by
      intro j _ v ⟨hv,hvCounter,hvStore,hvFrame⟩
      let u := v.putIndex store (v.index store-1)
      have hVS : Safety v := fun a => by rw [hv]; exact hs a
      have hUS : Safety u := hVS
      refine ⟨u,RAM.Block.Eval.op_decr v store store hVS hUS,hv,?_,?_,?_⟩
      · simp [u,hST.symm,hvCounter]
      · simp [u,hvStore,hST,Nat.sub_sub]
      · intro a h1 h2
        simpa [u,h1,h2] using hvFrame a h1 h2)
  have hk : count*(1+3)+2 = 4*count+2 := by omega
  exact ⟨t,by simpa only [hk] using e,ht,hd,hi⟩

/-- Lay out the four arrays and recover the matrix length from the staged input. -/
theorem statePointers_correct {n m : ℕ} (E : RationalElection n m) (P : ℚ → Prop)
    (source s : RAM.Memory ℚ) (hs : s.AllData P) (hStage : StagedThreshold E source s) :
    ∃ t, RAM.Block.Eval (RAM.Memory.AllData P) statePointers s (12*m+11) t ∧
      t.data = s.data ∧ t.index Address.voters = n ∧ t.index Address.candidates = m ∧
      t.index Address.stageBase = stagedInputBase n m ∧
      t.index Address.costBase = stagedInputBase n m+1 ∧
      t.index Address.utilityBase = stagedInputBase n m+1+m ∧
      t.index Address.selectedBase = stagedInputBase n m+(1+m+n*m) ∧
      t.index Address.amountBase = stagedInputBase n m+(1+m+n*m)+m ∧
      t.index Address.utilityCount = n*m := by
  let a := s.putIndex Address.costBase (s.index Address.stageBase+1)
  let b := a.putIndex Address.selectedBase (a.index Address.stageDestination)
  let u := b.putIndex Address.utilityCount (b.index Address.stageLength)
  have ha : a.AllData P := hs
  have hb : b.AllData P := hs
  have hu : u.AllData P := hs
  have eA := RAM.Block.Eval.op_incr s Address.costBase Address.stageBase hs ha
  have eB := RAM.Block.Eval.op_addrCopy a Address.selectedBase Address.stageDestination ha hb
  have eU := RAM.Block.Eval.op_addrCopy b Address.utilityCount Address.stageLength hb hu
  have ePre : RAM.Block.Eval (RAM.Memory.AllData P)
      (.straight [.incr Address.costBase Address.stageBase,
        .addrCopy Address.selectedBase Address.stageDestination,
        .addrCopy Address.utilityCount Address.stageLength]) s 3 u :=
    eA.seq (eB.seq (eU.seq (RAM.Block.Eval.skip hu)))
  have huV : u.index Address.voters = n := by
    simpa [u,b,a,Address.utilityCount,Address.selectedBase,Address.costBase,Address.voters] using hStage.voters
  have huC : u.index Address.candidates = m := by
    simpa [u,b,a,Address.utilityCount,Address.selectedBase,Address.costBase,Address.candidates] using hStage.candidates
  have huB : u.index Address.stageBase = stagedInputBase n m := by
    simpa [u,b,a,Address.utilityCount,Address.selectedBase,Address.costBase,Address.stageBase] using hStage.stageBase
  have huCB : u.index Address.costBase = stagedInputBase n m+1 := by
    simpa [u,b,a,Address.utilityCount,Address.selectedBase,Address.costBase] using hStage.stageBase
  have huSB : u.index Address.selectedBase = stagedInputBase n m+(1+m+n*m) := by
    simpa [u,b,a,Address.utilityCount,Address.selectedBase,Address.costBase,Address.stageDestination] using hStage.stageDestination
  have huCU : u.index Address.utilityCount = 1+m+n*m-1 := by
    simpa [u,b,a,Address.utilityCount,Address.selectedBase,Address.costBase,Address.stageLength] using hStage.stageLength
  obtain ⟨v,eV,hvData,_,hvU,hvIndex⟩ := RAM.seekBlock_correct P u Address.costBase Address.utilityBase
    Address.offsetCounter Address.candidates m (by decide) (by decide) (by decide) huC hu
  obtain ⟨w,eW,hwData,_,hwA,hwIndex⟩ := RAM.seekBlock_correct P v Address.selectedBase Address.amountBase
    Address.offsetCounter Address.candidates m (by decide) (by decide) (by decide)
      ((hvIndex _ (by decide) (by decide)).trans huC) eV.safe_end
  obtain ⟨t,eT,htU,htData,htIndex⟩ := decrementCount_correct P w Address.column Address.candidates
    Address.utilityCount m eW.safe_end (by decide) (by decide) (by decide)
      ((hwIndex _ (by decide) (by decide)).trans ((hvIndex _ (by decide) (by decide)).trans huC))
  have htime : 3+(4*m+3+(4*m+3+(4*m+2))) = 12*m+11 := by omega
  have hLength : w.index Address.utilityCount = 1+m+n*m-1 :=
    (hwIndex _ (by decide) (by decide)).trans ((hvIndex _ (by decide) (by decide)).trans huCU)
  refine ⟨t,?_,htData.trans (hwData.trans hvData),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [statePointers,htime] using ePre.seq (eV.seq (eW.seq eT))
  · rw [htIndex _ (by decide) (by decide),hwIndex _ (by decide) (by decide),hvIndex _ (by decide) (by decide)]
    exact huV
  · rw [htIndex _ (by decide) (by decide),hwIndex _ (by decide) (by decide),hvIndex _ (by decide) (by decide)]
    exact huC
  · rw [htIndex _ (by decide) (by decide),hwIndex _ (by decide) (by decide),hvIndex _ (by decide) (by decide)]
    exact huB
  · rw [htIndex _ (by decide) (by decide),hwIndex _ (by decide) (by decide),hvIndex _ (by decide) (by decide)]
    exact huCB
  · rw [htIndex _ (by decide) (by decide),hwIndex _ (by decide) (by decide),hvU,huCB]
  · rw [htIndex _ (by decide) (by decide),hwIndex _ (by decide) (by decide),hvIndex _ (by decide) (by decide)]
    exact huSB
  · rw [htIndex _ (by decide) (by decide),hwA,hvIndex _ (by decide) (by decide),huSB]
  · rw [htU,hLength]
    omega

/-- Shifts the rate by the reciprocal product and stores the two rounding gaps. -/
theorem quotas_correct (P : ℚ → Prop) (s : RAM.Memory ℚ) (b threshold nv mv : ℚ)
    (hs : s.AllData P) (hb : s.data (s.index Address.stageBase) = b)
    (hThreshold : s.data Scalar.firstInfeasible = threshold)
    (hn : s.data Scalar.voters = nv) (hm : s.data Scalar.candidates = mv)
    (hone : s.data Scalar.one = 1)
    (hb0 : b ≠ 0) (ht0 : threshold ≠ 0) (hm0 : mv ≠ 0)
    (hP₁ : P (b*threshold)) (hP₂ : P (1/(b*threshold))) (hP₃ : P (nv/threshold))
    (hP₄ : P (nv/threshold+1/(b*threshold))) (hP₅ : P (b*mv))
    (hP₆ : P (1/(b*mv))) (hP₇ : P 2) (hP₈ : P ((1/(b*mv))/2)) :
    ∃ out, RAM.Block.Eval (RAM.Memory.AllData P) quotas s 9 out ∧
      out.data Scalar.budget = b ∧ out.data Scalar.q = nv/threshold+1/(b*threshold) ∧
      out.data Scalar.delta = 1/(b*mv) ∧ out.data Scalar.halfDelta = (1/(b*mv))/2 ∧
      out.index = s.index ∧
      (∀ a, a ≠ Scalar.budget → a ≠ Scalar.q → a ≠ Scalar.delta →
        a ≠ Scalar.halfDelta → a ≠ Scalar.denom → a ≠ Scalar.temporary → out.data a = s.data a) := by
  let a₀ := s.putData Scalar.budget b
  let a₁ := a₀.putData Scalar.denom (b*threshold)
  let a₂ := a₁.putData Scalar.temporary (1/(b*threshold))
  let a₃ := a₂.putData Scalar.q (nv/threshold)
  let a₄ := a₃.putData Scalar.q (nv/threshold+1/(b*threshold))
  let a₅ := a₄.putData Scalar.denom (b*mv)
  let a₆ := a₅.putData Scalar.delta (1/(b*mv))
  let a₇ := a₆.putData Scalar.temporary 2
  let a₈ := a₇.putData Scalar.halfDelta ((1/(b*mv))/2)
  have h₀ : a₀.AllData P := hs.putData _ (hb ▸ hs _)
  have h₁ : a₁.AllData P := h₀.putData _ hP₁
  have h₂ : a₂.AllData P := h₁.putData _ hP₂
  have h₃ : a₃.AllData P := h₂.putData _ hP₃
  have h₄ : a₄.AllData P := h₃.putData _ hP₄
  have h₅ : a₅.AllData P := h₄.putData _ hP₅
  have h₆ : a₆.AllData P := h₅.putData _ hP₆
  have h₇ : a₇.AllData P := h₆.putData _ hP₇
  have h₈ : a₈.AllData P := h₇.putData _ hP₈
  have e₀ : RAM.Block.Eval (RAM.Memory.AllData P) (.op (.load Scalar.budget Address.stageBase)) s 1 a₀ := by
    rw [show a₀ = s.putData Scalar.budget (s.data (s.index Address.stageBase)) by rw [hb]]
    exact RAM.Block.Eval.op_load s _ _ hs (hb.symm ▸ h₀)
  have e₁ : RAM.Block.Eval (RAM.Memory.AllData P) (.op (.mul Scalar.denom Scalar.budget Scalar.firstInfeasible)) a₀ 1 a₁ := by
    have hv : a₀.data Scalar.budget * a₀.data Scalar.firstInfeasible = b*threshold := by
      simp [a₀,Scalar.budget,Scalar.firstInfeasible,hThreshold]
    simpa only [hv] using RAM.Block.Eval.op_mul a₀ Scalar.denom Scalar.budget Scalar.firstInfeasible h₀
      (hv.symm ▸ h₁)
  have e₂ : RAM.Block.Eval (RAM.Memory.AllData P) (.op (.div Scalar.temporary Scalar.one Scalar.denom)) a₁ 1 a₂ := by
    have hOne : a₁.data Scalar.one = 1 := by
      simp [a₁,a₀,Scalar.one,Scalar.budget,Scalar.denom,hone]
    have hDen : a₁.data Scalar.denom = b*threshold := by simp [a₁]
    have hv : a₁.data Scalar.one / a₁.data Scalar.denom = 1/(b*threshold) := by rw [hOne,hDen]
    simpa only [hv] using RAM.Block.Eval.op_div a₁ Scalar.temporary Scalar.one Scalar.denom
      (hDen.symm ▸ mul_ne_zero hb0 ht0) h₁ (hv.symm ▸ h₂)
  have e₃ : RAM.Block.Eval (RAM.Memory.AllData P) (.op (.div Scalar.q Scalar.voters Scalar.firstInfeasible)) a₂ 1 a₃ := by
    have hTh : a₂.data Scalar.firstInfeasible = threshold := by
      simp [a₂,a₁,a₀,Scalar.firstInfeasible,Scalar.temporary,Scalar.denom,Scalar.budget,hThreshold]
    have hv : a₂.data Scalar.voters / a₂.data Scalar.firstInfeasible = nv/threshold := by
      rw [hTh]
      simp [a₂,a₁,a₀,Scalar.voters,Scalar.temporary,Scalar.denom,Scalar.budget,hn]
    simpa only [hv] using RAM.Block.Eval.op_div a₂ Scalar.q Scalar.voters Scalar.firstInfeasible
      (hTh.symm ▸ ht0) h₂ (hv.symm ▸ h₃)
  have e₄ : RAM.Block.Eval (RAM.Memory.AllData P) (.op (.add Scalar.q Scalar.q Scalar.temporary)) a₃ 1 a₄ := by
    have hv : a₃.data Scalar.q+a₃.data Scalar.temporary = nv/threshold+1/(b*threshold) := by
      simp [a₃,a₂,Scalar.q,Scalar.temporary]
    simpa only [hv] using RAM.Block.Eval.op_add a₃ Scalar.q Scalar.q Scalar.temporary h₃ (hv.symm ▸ h₄)
  have e₅ : RAM.Block.Eval (RAM.Memory.AllData P) (.op (.mul Scalar.denom Scalar.budget Scalar.candidates)) a₄ 1 a₅ := by
    have hv : a₄.data Scalar.budget*a₄.data Scalar.candidates = b*mv := by
      simp [a₄,a₃,a₂,a₁,a₀,Scalar.budget,Scalar.candidates,Scalar.q,Scalar.temporary,Scalar.denom,hm]
    simpa only [hv] using RAM.Block.Eval.op_mul a₄ Scalar.denom Scalar.budget Scalar.candidates h₄ (hv.symm ▸ h₅)
  have hOne : a₅.data Scalar.one = 1 := by
    simp [a₅,a₄,a₃,a₂,a₁,a₀,Scalar.one,Scalar.denom,Scalar.q,Scalar.temporary,Scalar.budget,hone]
  have e₆ : RAM.Block.Eval (RAM.Memory.AllData P) (.op (.div Scalar.delta Scalar.one Scalar.denom)) a₅ 1 a₆ := by
    have hDen : a₅.data Scalar.denom = b*mv := by simp [a₅]
    have hv : a₅.data Scalar.one/a₅.data Scalar.denom = 1/(b*mv) := by rw [hOne,hDen]
    simpa only [hv] using RAM.Block.Eval.op_div a₅ Scalar.delta Scalar.one Scalar.denom
      (hDen.symm ▸ mul_ne_zero hb0 hm0) h₅ (hv.symm ▸ h₆)
  have e₇ : RAM.Block.Eval (RAM.Memory.AllData P) (.op (.add Scalar.temporary Scalar.one Scalar.one)) a₆ 1 a₇ := by
    have hsOne : a₆.data Scalar.one = 1 := by simpa [a₆,Scalar.one,Scalar.delta] using hOne
    have hv : a₆.data Scalar.one+a₆.data Scalar.one = 2 := by rw [hsOne]; norm_num
    simpa only [hv] using RAM.Block.Eval.op_add a₆ Scalar.temporary Scalar.one Scalar.one h₆ (hv.symm ▸ h₇)
  have e₈ : RAM.Block.Eval (RAM.Memory.AllData P) (.op (.div Scalar.halfDelta Scalar.delta Scalar.temporary)) a₇ 1 a₈ := by
    have hDen : a₇.data Scalar.temporary = 2 := by simp [a₇]
    have hv : a₇.data Scalar.delta/a₇.data Scalar.temporary = (1/(b*mv))/2 := by
      simp [a₇,a₆,Scalar.delta,Scalar.temporary]
    simpa only [hv] using RAM.Block.Eval.op_div a₇ Scalar.halfDelta Scalar.delta Scalar.temporary
      (hDen.symm ▸ (by norm_num : (2 : ℚ) ≠ 0)) h₇ (hv.symm ▸ h₈)
  refine ⟨a₈,e₀.seq (e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq (e₈.seq
    (RAM.Block.Eval.skip h₈))))))))),?_,?_,?_,by simp [a₈],rfl,?_⟩
  · simp [a₈,a₇,a₆,a₅,a₄,a₃,a₂,a₁,a₀,Scalar.budget,Scalar.halfDelta,
      Scalar.temporary,Scalar.delta,Scalar.denom,Scalar.q]
  · simp [a₈,a₇,a₆,a₅,a₄,Scalar.halfDelta,Scalar.temporary,Scalar.delta,Scalar.denom,Scalar.q]
  · simp [a₈,a₇,a₆,Scalar.halfDelta,Scalar.temporary,Scalar.delta]
  · intro a ha₀ ha₁ ha₂ ha₃ ha₄ ha₅
    simp [a₈,a₇,a₆,a₅,a₄,a₃,a₂,a₁,a₀,ha₀,ha₁,ha₂,ha₃,ha₄,ha₅]

private def utilityWords {n m : ℕ} (E : RationalElection n m) : List ℚ :=
  (List.finRange n).flatMap fun i => (List.finRange m).map (E.utility i)

private theorem inputWords {n m : ℕ} (E : RationalElection n m) :
    E.ramInput = ((E.budget : ℚ) :: E.costList.map (fun k : ℕ => (k : ℚ))) ++ utilityWords E := by
  change ((E.budget : ℚ) :: List.map id
    (E.costList.flatMap fun k : ℕ => [(k : ℚ)])) ++ _ = _
  rw [List.map_id, ← List.map_eq_flatMap]
  rfl

private theorem length_utilityWords {n m : ℕ} (E : RationalElection n m) :
    (utilityWords E).length = n*m := by
  rw [utilityWords,List.length_flatMap]
  simp only [List.length_map,List.length_finRange,List.map_const',List.sum_replicate,Nat.nsmul_eq_mul]

private theorem getElem?_flat_rows {α β : Type} (rows : List α) (f : α → List β)
    (size : ℕ) (hSize : ∀ i, (f i).length = size) (col : ℕ) (hcol : col<size) (row : ℕ) :
    (rows.flatMap f)[row*size+col]? = (rows[row]?).bind (fun r => (f r)[col]?) := by
  induction rows generalizing row with
  | nil => simp
  | cons r rows ih =>
    cases row with
    | zero =>
      rw [List.flatMap_cons,Nat.zero_mul,Nat.zero_add,List.getElem?_append_left (hSize r ▸ hcol)]
      rfl
    | succ row =>
      have hle : (f r).length ≤ (row+1)*size+col := by rw [hSize,Nat.succ_mul]; omega
      rw [List.flatMap_cons,List.getElem?_append_right hle,List.getElem?_cons_succ,hSize,Nat.succ_mul]
      have hsub : row*size+size+col-size=row*size+col := by omega
      exact hsub.symm ▸ ih row

private theorem utilityWords_get {n m : ℕ} (E : RationalElection n m)
    (i : Fin n) (c : Fin m) :
    (utilityWords E)[i.val*m+c.val]? = some (E.utility i c) := by
  rw [utilityWords,getElem?_flat_rows _ _ m (fun _ => by simp) c.val c.isLt]
  have hi : i.val < (List.finRange n).length := by simpa using i.isLt
  have hc : c.val < ((List.finRange m).map (E.utility i)).length := by simpa using c.isLt
  simp only [List.getElem?_eq_getElem hi,List.getElem_finRange]
  change ((List.finRange m).map (E.utility i))[c.val]? = _
  rw [List.getElem?_eq_getElem hc,List.getElem_map,List.getElem_finRange]
  exact congrArg (fun c : Fin m => some (E.utility i c)) (Fin.ext rfl)

private theorem ramStart_utilityWord {n m : ℕ} (E : RationalElection n m)
    (k : ℕ) (hk : k < (utilityWords E).length) :
    E.ramStart.data (1+m+k) = (utilityWords E)[k] := by
  let head := (E.budget : ℚ) :: E.costList.map (fun z : ℕ => (z : ℚ))
  have hHead : head.length=1+m := by
    simp [head,RationalElection.costList,Nat.add_comm]
  change (E.ramInput[1+m+k]?).getD 0 = _
  rw [inputWords]
  change ((head ++ utilityWords E)[1+m+k]?).getD 0 = _
  rw [List.getElem?_append_right (by omega),hHead,show 1+m+k-(1+m)=k by omega,
    List.getElem?_eq_getElem hk,Option.getD_some]

/-- The input encoding at an arbitrary coordinate of the utility matrix. -/
theorem ramStart_utility {n m : ℕ} (E : RationalElection n m) (i : Fin n) (c : Fin m) :
    E.ramStart.data (1+m+(i.val*m+c.val)) = E.utility i c := by
  have hrow := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at hrow
  have hk : i.val*m+c.val < (utilityWords E).length := by
    rw [length_utilityWords]
    have := c.isLt
    omega
  rw [ramStart_utilityWord E _ hk]
  exact Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans (utilityWords_get E i c))

private def choosePositiveMinimum : RAM.Block :=
  .branch (.scalarLT Scalar.zero Scalar.utility)
    (.branch (.scalarLT Scalar.utility Scalar.phantom)
      (.op (.copy Scalar.phantom Scalar.utility)) .skip) .skip

private def minimumUpdate (x y : ℚ) : ℚ := if 0<y then min x y else x

private theorem choosePositiveMinimum_correct (P : ℚ → Prop) (s : RAM.Memory ℚ)
    (hs : s.AllData P) (hz : s.data Scalar.zero = 0) :
    ∃ t k, k ≤ 5 ∧ RAM.Block.Eval (RAM.Memory.AllData P) choosePositiveMinimum s k t ∧
      t.data Scalar.phantom = minimumUpdate (s.data Scalar.phantom) (s.data Scalar.utility) ∧
      t.index = s.index ∧ (∀ a, a ≠ Scalar.phantom → t.data a = s.data a) := by
  by_cases hp : 0 < s.data Scalar.utility
  · have hpos : (RAM.Cond.scalarLT Scalar.zero Scalar.utility).test s = true := by
      simp [RAM.Cond.test,hz,hp]
    by_cases hlt : s.data Scalar.utility < s.data Scalar.phantom
    · have hc : (RAM.Cond.scalarLT Scalar.utility Scalar.phantom).test s = true := by
        simp [RAM.Cond.test,hlt]
      let out := s.putData Scalar.phantom (s.data Scalar.utility)
      have hout : out.AllData P := hs.putData _ (hs _)
      have ec := RAM.Block.Eval.op_copy s Scalar.phantom Scalar.utility hs hout
      refine ⟨out,5,le_rfl,RAM.Block.Eval.branchTrue hpos (RAM.Block.Eval.branchTrue hc ec),?_,rfl,?_⟩
      · simp [out,minimumUpdate,hp,min_eq_right hlt.le]
      · intro a ha
        simp [out,ha]
    · have hc : (RAM.Cond.scalarLT Scalar.utility Scalar.phantom).test s = false := by
        simp [RAM.Cond.test,hlt]
      refine ⟨s,3,by decide,RAM.Block.Eval.branchTrue hpos (RAM.Block.Eval.branchFalse hc
        (RAM.Block.Eval.skip hs)),?_,rfl,fun _ _ => rfl⟩
      simp [minimumUpdate,hp,min_eq_left (le_of_not_gt hlt)]
  · have hc : (RAM.Cond.scalarLT Scalar.zero Scalar.utility).test s = false := by
      simp [RAM.Cond.test,hz,hp]
    exact ⟨s,1,by decide,RAM.Block.Eval.branchFalse hc (RAM.Block.Eval.skip hs),
      by simp [minimumUpdate,hp],rfl,fun _ _ => rfl⟩

/-- Scan the already staged utility words and store half their least positive value, capped by one. -/
theorem minimumPositiveUtility_correct (P : ℚ → Prop) (s : RAM.Memory ℚ) (words : List ℚ)
    (hs : s.AllData P) (hz : s.data Scalar.zero = 0) (hOne : s.data Scalar.one = 1)
    (hcount : s.index Address.utilityCount = words.length)
    (hbase : 106 < s.index Address.utilityBase)
    (hWords : ∀ j (hj : j < words.length), s.data (s.index Address.utilityBase+j) = words[j]) 
    (hHalf : ∀ j (hj : j < words.length), P (words[j]/2))
    (hOneHalf : P ((1 : ℚ)/2)) (hTwo : P 2) :
    ∃ out k, k ≤ 10*words.length+6 ∧
      RAM.Block.Eval (RAM.Memory.AllData P) minimumPositiveUtility s k out ∧
      out.data Scalar.phantom = words.foldl minimumUpdate 1 / 2 ∧
      (∀ a, a ≠ Scalar.phantom → a ≠ Scalar.utility → a ≠ Scalar.temporary → out.data a = s.data a) ∧
      (∀ a, a ≠ Address.row → a ≠ Address.utilityPointer → out.index a = s.index a) := by
  let Safety := RAM.Memory.AllData P
  let Body := RAM.Block.seq (.op (.load Scalar.utility Address.utilityPointer))
    (.seq choosePositiveMinimum (.op (.incr Address.utilityPointer Address.utilityPointer)))
  let Fold (j : ℕ) := (words.take j).foldl minimumUpdate 1
  let DataFrame (v : RAM.Memory ℚ) := ∀ a, a ≠ Scalar.phantom → a ≠ Scalar.utility → v.data a = s.data a
  let IndexFrame (v : RAM.Memory ℚ) := ∀ a, a ≠ Address.row → a ≠ Address.utilityPointer → v.index a = s.index a
  let I (j : ℕ) (v : RAM.Memory ℚ) := Safety v ∧ v.index Address.row = j ∧
    v.index Address.utilityPointer = s.index Address.utilityBase+j ∧ v.data Scalar.phantom = Fold j ∧
    P (Fold j/2) ∧ DataFrame v ∧ IndexFrame v
  let a := s.putData Scalar.phantom 1
  let u := a.putIndex Address.utilityPointer (s.index Address.utilityBase)
  have hPone : P 1 := hOne ▸ hs _
  have ha : Safety a := hs.putData _ hPone
  have hu : Safety u := ha
  have hRun : RAM.Block.Eval Safety
      (.straight [.const Scalar.phantom 1,.addrCopy Address.utilityPointer Address.utilityBase]) s 2 u := by
    exact (RAM.Block.Eval.op_const s _ _ hs ha).seq
      ((RAM.Block.Eval.op_addrCopy a _ _ ha hu).seq (RAM.Block.Eval.skip hu))
  have hInit : I 0 (u.putIndex Address.row 0) := by
    refine ⟨hu,by simp,?_,?_,by simpa [Fold] using hOneHalf,?_,?_⟩
    · simp [u,Address.row,Address.utilityPointer]
    · simp [u,a,Fold]
    · intro r hr _
      simp [u,a,hr]
    · intro r hr hr'
      simp [u,a,hr,hr']
  obtain ⟨v,l,hl,eV,hVS,_,_,hVPh,hVHalf,hVD,hVI⟩ := RAM.Block.Eval.forRange_invariant
    (body := Body) Address.row Address.utilityCount words.length 7 I u hu hInit
    (fun _ v h => ⟨h.1,h.2.1,(h.2.2.2.2.2.2 _ (by decide) (by decide)).trans hcount⟩)
    (by
      intro j hj v ⟨hvs,hvc,hvp,hvf,hvh,hvd,hvi⟩
      have hptr : ∀ r ≤ 106, r ≠ v.index Address.utilityPointer := by
        intro r hr
        rw [hvp]
        omega
      have hword : v.data (v.index Address.utilityPointer) = words[j] := by
        rw [hvd _ (Ne.symm (hptr _ (by decide))) (Ne.symm (hptr _ (by decide))),hvp,hWords j hj]
      let w := v.putData Scalar.utility (v.data (v.index Address.utilityPointer))
      have hws : Safety w := hvs.putData _ (hvs _)
      have eW := RAM.Block.Eval.op_load v Scalar.utility Address.utilityPointer hvs hws
      have hwZero : w.data Scalar.zero = 0 := by
        have hvZero := (hvd _ (by decide) (by decide)).trans hz
        simpa [w,Scalar.zero,Scalar.utility] using hvZero
      obtain ⟨y,c,hc,eY,hYPh,hYI,hYD⟩ := choosePositiveMinimum_correct P w hws hwZero
      let z := y.putIndex Address.utilityPointer (y.index Address.utilityPointer+1)
      have eZ := RAM.Block.Eval.op_incr y Address.utilityPointer Address.utilityPointer eY.safe_end eY.safe_end
      have hYFold : y.data Scalar.phantom = Fold (j+1) := by
        rw [hYPh]
        have hwPh : w.data Scalar.phantom = Fold j := by
          simpa [w,Scalar.phantom,Scalar.utility] using hvf
        rw [hwPh,show w.data Scalar.utility = words[j] by simp [w,hword]]
        rw [show Fold (j+1) = minimumUpdate (Fold j) words[j] by
          unfold Fold
          rw [List.take_succ_eq_append_getElem hj,List.foldl_append]
          rfl]
      have hHalfNext : P (Fold (j+1)/2) := by
        rw [show Fold (j+1) = minimumUpdate (Fold j) words[j] by
          unfold Fold
          rw [List.take_succ_eq_append_getElem hj,List.foldl_append]
          rfl]
        unfold minimumUpdate
        split
        · rcases le_total (Fold j) words[j] with h | h
          · simpa only [min_eq_left h] using hvh
          · simpa only [min_eq_right h] using hHalf j hj
        · exact hvh
      refine ⟨z,1+(c+1),by omega,eW.seq (eY.seq eZ),eY.safe_end,?_,?_,hYFold,hHalfNext,?_,?_⟩
      · simp [z]
        simpa [hYI,w,Address.row,Address.utilityPointer] using hvc
      · simp [z,Address.row,Address.utilityPointer]
        rw [hYI]
        change v.index Address.utilityPointer+1 = _
        rw [hvp,Nat.add_assoc]
      · intro r hr hr'
        simpa [z,hYD _ hr,w,hr'] using hvd r hr hr'
      · intro r hr hr'
        simpa [z,hr,hr',hYI,w] using hvi r hr hr')
  have hvOne : v.data Scalar.one = 1 := (hVD _ (by decide) (by decide)).trans hOne
  let b := v.putData Scalar.temporary 2
  let out := b.putData Scalar.phantom (Fold words.length/2)
  have hb : Safety b := hVS.putData _ hTwo
  have hout : Safety out := hb.putData _ hVHalf
  have eB : RAM.Block.Eval Safety (.op (.add Scalar.temporary Scalar.one Scalar.one)) v 1 b := by
    have h : v.data Scalar.one+v.data Scalar.one = 2 := by rw [hvOne]; norm_num
    simpa only [h] using RAM.Block.Eval.op_add v _ Scalar.one Scalar.one hVS (h.symm ▸ hb)
  have eOut : RAM.Block.Eval Safety (.op (.div Scalar.phantom Scalar.phantom Scalar.temporary)) b 1 out := by
    have hDen : b.data Scalar.temporary = 2 := by simp [b]
    have h : b.data Scalar.phantom / b.data Scalar.temporary = Fold words.length/2 := by
      rw [show b.data Scalar.phantom = v.data Scalar.phantom by simp [b,Scalar.phantom,Scalar.temporary],hDen,hVPh]
    simpa only [h] using RAM.Block.Eval.op_div b Scalar.phantom Scalar.phantom Scalar.temporary
      (hDen.symm ▸ (by norm_num : (2 : ℚ) ≠ 0)) hb (h.symm ▸ hout)
  have ePost : RAM.Block.Eval Safety
      (.straight [.add Scalar.temporary Scalar.one Scalar.one,.div Scalar.phantom Scalar.phantom Scalar.temporary])
      v 2 out := eB.seq (eOut.seq (RAM.Block.Eval.skip hout))
  refine ⟨out,2+(l+2),?_,hRun.seq (eV.seq ePost),?_,?_,hVI⟩
  · exact (show 2+(l+2) ≤ 10*words.length+6 by omega)
  · simp [out,Fold]
  · intro r hr hr' hr''
    simpa [out,b,hr,hr''] using hVD r hr hr'

private def writeInitialSelection : RAM.Block :=
  .seq (.straight [.load Scalar.cost Address.costPointer,
    .mul Scalar.columnCap Scalar.q Scalar.cost])
    (.branch (.scalarLT Scalar.voters Scalar.columnCap)
      (.op (.store Address.selectedPointer Scalar.zero))
      (.op (.store Address.selectedPointer Scalar.one)))

private theorem writeInitialSelection_correct (P : ℚ → Prop) (s : RAM.Memory ℚ)
    (hSafe : s.AllData P) (hi : 106 < s.index Address.selectedPointer)
    (hZero : s.data Scalar.zero = 0) (hOne : s.data Scalar.one = 1)
    (hP : P (s.data Scalar.q * s.data (s.index Address.costPointer))) :
    ∃ t k, k ≤ 6 ∧ RAM.Block.Eval (RAM.Memory.AllData P) writeInitialSelection s k t ∧
      t.data (s.index Address.selectedPointer) =
        (if s.data Scalar.q*s.data (s.index Address.costPointer) ≤ s.data Scalar.voters then 1 else 0) ∧
      t.index = s.index ∧
      (∀ a, a ≠ Scalar.cost → a ≠ Scalar.columnCap → a ≠ s.index Address.selectedPointer → t.data a = s.data a) := by
  let a := s.putData Scalar.cost (s.data (s.index Address.costPointer))
  let b := a.putData Scalar.columnCap (s.data Scalar.q * s.data (s.index Address.costPointer))
  have ha : a.AllData P := hSafe.putData _ (hSafe _)
  have hb : b.AllData P := ha.putData _ hP
  have eA := RAM.Block.Eval.op_load s Scalar.cost Address.costPointer hSafe ha
  have hVal : a.data Scalar.q * a.data Scalar.cost = s.data Scalar.q*s.data (s.index Address.costPointer) := by
    simp [a,Scalar.q,Scalar.cost]
  have eB : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.mul Scalar.columnCap Scalar.q Scalar.cost)) a 1 b := by
    rw [show b = a.putData Scalar.columnCap (a.data Scalar.q * a.data Scalar.cost) by rw [hVal]]
    exact RAM.Block.Eval.op_mul a _ _ _ ha (hVal.symm ▸ hb)
  have ePre : RAM.Block.Eval (RAM.Memory.AllData P)
      (.straight [.load Scalar.cost Address.costPointer,.mul Scalar.columnCap Scalar.q Scalar.cost]) s 2 b :=
    eA.seq (eB.seq (RAM.Block.Eval.skip hb))
  have hVoters : b.data Scalar.voters = s.data Scalar.voters := by
    simp [b,a,Scalar.voters,Scalar.cost,Scalar.columnCap]
  have hCap : b.data Scalar.columnCap = s.data Scalar.q*s.data (s.index Address.costPointer) := by simp [b]
  by_cases h : s.data Scalar.q*s.data (s.index Address.costPointer) ≤ s.data Scalar.voters
  · have hTest : (RAM.Cond.scalarLT Scalar.voters Scalar.columnCap).test b = false := by
      simp [RAM.Cond.test,hVoters,hCap,not_lt_of_ge h]
    let out := b.putData (b.index Address.selectedPointer) (b.data Scalar.one)
    have hOut : out.AllData P := hb.putData _ (hb _)
    have eOut := RAM.Block.Eval.op_store b Address.selectedPointer Scalar.one hb hOut
    refine ⟨out,4,by decide,ePre.seq (RAM.Block.Eval.branchFalse hTest eOut),?_,rfl,?_⟩
    · simp [out,b,a,Scalar.cost,Scalar.columnCap,Scalar.one,h,hOne]
    · intro r hr₁ hr₂ hr₃
      simp [out,b,a,hr₁,hr₂,hr₃]
  · have hTest : (RAM.Cond.scalarLT Scalar.voters Scalar.columnCap).test b = true := by
      simp [RAM.Cond.test,hVoters,hCap,lt_of_not_ge h]
    let out := b.putData (b.index Address.selectedPointer) (b.data Scalar.zero)
    have hOut : out.AllData P := hb.putData _ (hb _)
    have eOut := RAM.Block.Eval.op_store b Address.selectedPointer Scalar.zero hb hOut
    refine ⟨out,5,by decide,ePre.seq (RAM.Block.Eval.branchTrue hTest eOut),?_,rfl,?_⟩
    · simp [out,b,a,Scalar.cost,Scalar.columnCap,Scalar.zero,h,hZero]
    · intro r hr₁ hr₂ hr₃
      simp [out,b,a,hr₁,hr₂,hr₃]

/-- Initialize all selection cells using the affordable-singleton predicate. -/
theorem initializeSelected_correct (P : ℚ → Prop) (s : RAM.Memory ℚ) (m : ℕ)
    (hSafe : s.AllData P) (hcount : s.index Address.candidates = m)
    (hCostBase : 106 < s.index Address.costBase)
    (hSeparate : s.index Address.costBase+m ≤ s.index Address.selectedBase)
    (hZero : s.data Scalar.zero = 0) (hOne : s.data Scalar.one = 1)
    (hMul : ∀ j < m, P (s.data Scalar.q * s.data (s.index Address.costBase+j))) :
    ∃ t k, k ≤ 13*m+4 ∧ RAM.Block.Eval (RAM.Memory.AllData P) initializeSelected s k t ∧
      (∀ j < m, t.data (s.index Address.selectedBase+j) =
        if s.data Scalar.q*s.data (s.index Address.costBase+j) ≤ s.data Scalar.voters then 1 else 0) ∧
      (∀ r, r ≠ Scalar.cost → r ≠ Scalar.columnCap →
        r < s.index Address.selectedBase ∨ s.index Address.selectedBase+m ≤ r → t.data r = s.data r) ∧
      (∀ r, r ≠ Address.column → r ≠ Address.costPointer → r ≠ Address.selectedPointer → t.index r = s.index r) := by
  let Safe := RAM.Memory.AllData P
  let I (j : ℕ) (u : RAM.Memory ℚ) := Safe u ∧ u.index Address.column = j ∧
    u.index Address.costPointer = s.index Address.costBase+j ∧
    u.index Address.selectedPointer = s.index Address.selectedBase+j ∧
    (∀ a<j, u.data (s.index Address.selectedBase+a) =
      if s.data Scalar.q*s.data (s.index Address.costBase+a) ≤ s.data Scalar.voters then 1 else 0) ∧
    (∀ r, r ≠ Scalar.cost → r ≠ Scalar.columnCap →
      r < s.index Address.selectedBase ∨ s.index Address.selectedBase+j ≤ r → u.data r = s.data r) ∧
    (∀ r, r ≠ Address.column → r ≠ Address.costPointer → r ≠ Address.selectedPointer → u.index r = s.index r)
  let a := s.putIndex Address.costPointer (s.index Address.costBase)
  let start := a.putIndex Address.selectedPointer (s.index Address.selectedBase)
  let Body := RAM.Block.seq writeInitialSelection
    (.straight [.incr Address.costPointer Address.costPointer, .incr Address.selectedPointer Address.selectedPointer])
  have hInit : I 0 (start.putIndex Address.column 0) := by
    refine ⟨hSafe,by simp,?_,?_,fun j hj => (Nat.not_lt_zero j hj).elim,fun _ _ _ _ => rfl,?_⟩
    · simp [start,a,Address.column,Address.costPointer,Address.selectedPointer]
    · simp [start,a,Address.column,Address.costPointer,Address.selectedPointer]
    · intro r ha hb hc
      simp [start,a,ha,hb,hc]
  obtain ⟨t,k,hk,eT,_,_,_,_,hT,hTD,hTI⟩ := RAM.Block.Eval.forRange_invariant
    (body := Body) Address.column Address.candidates m 8 I start hSafe hInit
    (fun _ _ h => ⟨h.1,h.2.1,(h.2.2.2.2.2.2 _ (by decide) (by decide) (by decide)).trans hcount⟩)
    (by
      intro j hj u ⟨hu,hjCol,hcp,hsp,hDone,hFrame,hIdx⟩
      have hLow : ∀ r ≤ 106, r < s.index Address.selectedBase := fun r hr => by omega
      have hFixed (r : ℕ) (hr : r ≤ 106) (hcost : r ≠ Scalar.cost) (hcap : r ≠ Scalar.columnCap) :
          u.data r = s.data r := hFrame r hcost hcap (Or.inl (hLow r hr))
      have hz : u.data Scalar.zero = 0 := (hFixed _ (by decide) (by decide) (by decide)).trans hZero
      have ho : u.data Scalar.one = 1 := (hFixed _ (by decide) (by decide) (by decide)).trans hOne
      have hq : u.data Scalar.q = s.data Scalar.q := hFixed _ (by decide) (by decide) (by decide)
      have hn : u.data Scalar.voters = s.data Scalar.voters := hFixed _ (by decide) (by decide) (by decide)
      have hVal : u.data (u.index Address.costPointer) = s.data (s.index Address.costBase+j) := by
        rw [hcp,hFrame _ (by unfold Scalar.cost; omega) (by unfold Scalar.columnCap; omega) (Or.inl (by omega))]
      obtain ⟨v,l,hl,eV,hvVal,hvIdx,hvFrame⟩ := writeInitialSelection_correct P u hu
        (by rw [hsp]; omega) hz ho (by rw [hq,hVal]; exact hMul j hj)
      let w := v.putIndex Address.costPointer (v.index Address.costPointer+1)
      let z := w.putIndex Address.selectedPointer (w.index Address.selectedPointer+1)
      have eW := RAM.Block.Eval.op_incr v Address.costPointer Address.costPointer eV.safe_end eV.safe_end
      have hw : Safe w := eV.safe_end
      have hz : Safe z := eV.safe_end
      have eZ := RAM.Block.Eval.op_incr w Address.selectedPointer Address.selectedPointer hw hz
      have eStep : RAM.Block.Eval Safe Body u (l+2) z :=
        eV.seq (eW.seq (eZ.seq (RAM.Block.Eval.skip hz)))
      refine ⟨z,l+2,by omega,eStep,eV.safe_end,?_,?_,?_,?_,?_,?_⟩
      · simp [z,w,Address.column,Address.costPointer,Address.selectedPointer,hvIdx,hjCol]
      · simp [z,w,Address.column,Address.costPointer,Address.selectedPointer,hvIdx,hcp,Nat.add_assoc]
      · simp [z,w,Address.column,Address.costPointer,Address.selectedPointer,hvIdx,hsp,Nat.add_assoc]
      · intro r hr
        change v.data (s.index Address.selectedBase+r) = _
        by_cases hrj : r=j
        · subst r
          simpa only [hsp,hq,hVal,hn] using hvVal
        · rw [hvFrame _ (by unfold Scalar.cost; omega) (by unfold Scalar.columnCap; omega)
            (by rw [hsp]; omega)]
          exact hDone r (by omega)
      · intro r hr₁ hr₂ hr₃
        change v.data r = _
        rw [hvFrame r hr₁ hr₂ (by rw [hsp]; omega)]
        exact hFrame r hr₁ hr₂ (by omega)
      · intro r hr₁ hr₂ hr₃
        simpa [z,w,hr₁,hr₂,hr₃,hvIdx] using hIdx r hr₁ hr₂ hr₃)
  have eA := RAM.Block.Eval.op_addrCopy s Address.costPointer Address.costBase hSafe hSafe
  have ha : Safe a := hSafe
  have hs : Safe start := hSafe
  have eB := RAM.Block.Eval.op_addrCopy a Address.selectedPointer Address.selectedBase ha hs
  have ePre : RAM.Block.Eval Safe
      (.straight [.addrCopy Address.costPointer Address.costBase,
        .addrCopy Address.selectedPointer Address.selectedBase]) s 2 start :=
    eA.seq (eB.seq (RAM.Block.Eval.skip hs))
  exact ⟨t,2+k,by omega,ePre.seq eT,hT,hTD,hTI⟩

open EF1FPO.V5RamSize

private theorem heightNat {j L : ℕ} (hj : j ≤ L) : Height L (j : ℚ) := by
  refine ⟨?_,?_⟩
  · simpa using j.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hj)
  · simpa using (Nat.one_le_pow L 2 (by decide))

private theorem dimensionWidth {n m : ℕ} (E : RationalElection n m) :
    n+m+1 ≤ E.inputBits := by
  have hN : n ≤ n*m := by simpa using Nat.mul_le_mul_left n E.candidates_pos
  have hLength := ThresholdRAM.ramInput_length_le_bits E
  omega

private theorem frontEndScalar_of_inputHeight {n m : ℕ} {E : RationalElection n m} {x : ℚ}
    (hx : Height (E.inputBits+1) x) : FrontEndScalarBound E x :=
  ⟨hx.mono (by omega),fun _ => hx.mono (by omega)⟩

private structure QuotaWidth (L : ℕ) (b threshold nv mv : ℚ) : Prop where
  budgetThreshold : Height (512*L) (b*threshold)
  shift : Height (512*L) (1/(b*threshold))
  basic : Height (512*L) (nv/threshold)
  quota : Height (512*L) (nv/threshold+1/(b*threshold))
  budgetCandidates : Height (512*L) (b*mv)
  gap : Height (512*L) (1/(b*mv))
  two : Height (512*L) 2
  halfGap : Height (512*L) ((1/(b*mv))/2)

private theorem quotaWidth {L : ℕ} {b threshold nv mv : ℚ} (hL : 1 ≤ L)
    (hb : Height L b) (ht : Height (128*L) threshold) (hn : Height L nv) (hm : Height L mv) :
    QuotaWidth L b threshold nv mv := by
  have hOne : Height 1 (1 : ℚ) := heightNat (le_refl 1)
  have hTwo : Height 2 (2 : ℚ) := heightNat (le_refl 2)
  have hbt := hb.mul ht
  have hs := hOne.div hbt
  have hr := hn.div ht
  have hbm := hb.mul hm
  have hd := hOne.div hbm
  exact ⟨hbt.mono (by omega),hs.mono (by omega),hr.mono (by omega),
    (hr.add hs).mono (by omega),hbm.mono (by omega),hd.mono (by omega),hTwo.mono (by omega),
    (hd.div hTwo).mono (by omega)⟩

/-- Widths used to encode the shifted quota and the gap after the threshold test. -/
theorem initialQuota_width {n m : ℕ} (E : RationalElection n m) (bp : ℕ)
    (hBits : RAM.ratBits (bp : ℚ) ≤ RAM.polyBound 128 1 (E.inputBits+E.budget) ∧
      (E.unitCosts → RAM.ratBits (bp : ℚ) ≤ RAM.polyBound 128 1 E.inputBits)) :
    QuotaWidth (E.inputBits+E.budget+1) E.budget bp n m ∧
      (E.unitCosts → QuotaWidth (E.inputBits+1) E.budget bp n m) := by
  have hn := dimensionWidth E
  have hBudget : Height (E.inputBits+1) (E.budget : ℚ) := by
    have hb := ThresholdRAM.ramStart_scalarBits E 0
    change RAM.ratBits (E.ramStart.data ThresholdRAM.Scalar.budget) ≤ E.inputBits at hb
    rw [ThresholdRAM.ramStart_budget] at hb
    exact (height_of_ratBits hb).mono (by omega)
  have hT : Height (128*(E.inputBits+E.budget+1)) (bp : ℚ) := by
    apply height_of_ratBits
    simpa [RAM.polyBound] using hBits.1
  refine ⟨quotaWidth (by omega) (hBudget.mono (by omega)) hT
    (heightNat (by omega)) (heightNat (by omega)),?_⟩
  intro hUnit
  have ht : Height (128*(E.inputBits+1)) (bp : ℚ) := by
    apply height_of_ratBits
    simpa [RAM.polyBound] using hBits.2 hUnit
  exact quotaWidth (by omega) hBudget ht (heightNat (by omega)) (heightNat (by omega))

private theorem frontEnd_utilityHalf {n m : ℕ} (E : RationalElection n m) (j : ℕ) :
    FrontEndScalarBound E (E.ramStart.data j/2) := by
  have hTwo : Height 2 (2 : ℚ) := heightNat (le_refl 2)
  have h := (height_of_ratBits (ThresholdRAM.ramStart_scalarBits E j)).div hTwo
  exact ⟨h.mono (by omega),fun _ => h.mono (by omega)⟩

private theorem stagedInputBase_gt (n m j : ℕ) : 106 < stagedInputBase n m+j := by
  unfold stagedInputBase
  omega

private theorem costIndex_lt_selected {n m c : ℕ} (hc : c < m) :
    stagedInputBase n m+1+c < stagedInputBase n m+(1+m+n*m) := by omega

private theorem inputIndex_lt_selected {n m j : ℕ} (hj : j<1+m+n*m) :
    stagedInputBase n m+j < stagedInputBase n m+(1+m+n*m) :=
  Nat.add_lt_add_left hj _

set_option maxHeartbeats 7500000 in
/-- The stored input, quota parameters, selection row, and zero amounts at main-loop entry. -/
theorem initializeStateBlock_correct {n m : ℕ} (E : RationalElection n m) (bp : ℕ)
    (source s : RAM.Memory ℚ)
    (hbp : (BudgetThreshold.compute E.budget E.costList).ret = some bp)
    (hSource : ∀ j < 1+m+n*m, source.data j = E.ramStart.data j)
    (hThreshold : source.data (ThresholdRAM.resultAddress n m) = (bp : ℚ))
    (hThresholdBits : RAM.ratBits (bp : ℚ) ≤ RAM.polyBound 128 1 (E.inputBits+E.budget) ∧
      (E.unitCosts → RAM.ratBits (bp : ℚ) ≤ RAM.polyBound 128 1 E.inputBits))
    (hStage : StagedThreshold E source s)
    (hSafe : s.AllData (FrontEndScalarBound E)) :
    let q := shiftedRate n E.budget bp
    let δ := (1 : ℚ) / ((E.budget : ℚ) * m)
    ∃ (k : ℕ) (out : RAM.Memory ℚ),
      k ≤ RAM.polyBound 256 2 (n+m) ∧
      RAM.Block.Eval (RAM.Memory.AllData (FrontEndScalarBound E)) initializeStateBlock s k out ∧
      EncodedSearchState E q δ (initialSearchState E q) out ∧
      out.index Address.utilityCount = n*m ∧
      out.data Scalar.firstInfeasible = (bp : ℚ) := by
  let P := FrontEndScalarBound E
  have hDimBound := dimensionWidth E
  have hPositive : E.budget < bp := ((BudgetThreshold.compute_eq_some_iff ..).mp hbp).1
  have hb0 : (E.budget : ℚ) ≠ 0 := by exact_mod_cast E.budget_pos.ne'
  have ht0 : (bp : ℚ) ≠ 0 := by exact_mod_cast (show bp ≠ 0 by omega)
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast E.candidates_pos.ne'
  have hScalarCount (j : ℕ) (hj : j ≤ n+m+1) : P (j : ℚ) :=
    frontEndScalar_of_inputHeight (heightNat (by omega))
  have hPtwo : P 2 := hScalarCount 2 (by have := E.candidates_pos; omega)
  obtain ⟨d,eD,hdN,hdM,hd0,hd1,hdD,hdI⟩ := dimensionScalars_correct P s hSafe
    hStage.voters hStage.candidates hScalarCount
  have hStagedD : StagedThreshold E source d := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,hd0⟩
    · exact (hdI _ (by decide) (by decide)).trans hStage.voters
    · exact (hdI _ (by decide) (by decide)).trans hStage.candidates
    · exact (hdI _ (by decide) (by decide)).trans hStage.stageBase
    · exact (hdI _ (by decide) (by decide)).trans hStage.stageDestination
    · exact (hdI _ (by decide) (by decide)).trans hStage.stageLength
    · intro j hj
      have hm := hStage.data j hj
      refine (hdD _ ?_ ?_ ?_ ?_).trans hm <;> unfold stagedInputBase <;>
        norm_num [Scalar.zero,Scalar.one,Scalar.voters,Scalar.candidates] <;> omega
    · exact (hdD _ (by decide) (by decide) (by decide) (by decide)).trans hStage.threshold
  obtain ⟨p,eP,hpD,hpN,hpM,hpStage,hpCB,hpUB,hpSB,hpAB,hpCount⟩ :=
    statePointers_correct E P source d eD.safe_end hStagedD
  have hpRead (j : ℕ) (hj : j < 1+m+n*m) :
      p.data (stagedInputBase n m+j) = E.ramStart.data j := by
    rw [hpD,hStagedD.data j hj,hSource j hj]
  have hpB : p.data (p.index Address.stageBase) = (E.budget : ℚ) := by
    rw [hpStage,← Nat.add_zero (stagedInputBase n m),hpRead 0 (by omega)]
    exact ThresholdRAM.ramStart_budget E
  have hpThreshold : p.data Scalar.firstInfeasible = (bp : ℚ) := by
    rw [hpD,hStagedD.threshold,hThreshold]
  obtain ⟨hwGeneral,hwUnit⟩ := initialQuota_width E bp hThresholdBits
  obtain ⟨r,eR,hrBudget,hrQ,hrDelta,hrHalf,hrI,hrD⟩ :=
    quotas_correct P p E.budget bp n m eP.safe_end hpB hpThreshold
      (hpD ▸ hdN) (hpD ▸ hdM) (hpD ▸ hd1) hb0 ht0 hm0
      ⟨hwGeneral.budgetThreshold.mono (by omega),fun hu => (hwUnit hu).budgetThreshold.mono (by omega)⟩
      ⟨hwGeneral.shift.mono (by omega),fun hu => (hwUnit hu).shift.mono (by omega)⟩
      ⟨hwGeneral.basic.mono (by omega),fun hu => (hwUnit hu).basic.mono (by omega)⟩
      ⟨hwGeneral.quota.mono (by omega),fun hu => (hwUnit hu).quota.mono (by omega)⟩
      ⟨hwGeneral.budgetCandidates.mono (by omega),fun hu => (hwUnit hu).budgetCandidates.mono (by omega)⟩
      ⟨hwGeneral.gap.mono (by omega),fun hu => (hwUnit hu).gap.mono (by omega)⟩
      hPtwo
      ⟨hwGeneral.halfGap.mono (by omega),fun hu => (hwUnit hu).halfGap.mono (by omega)⟩
  have hrHigh (a : ℕ) (ha : 106<a) : r.data a = p.data a := by
    apply hrD <;> norm_num [Scalar.budget,Scalar.q,Scalar.delta,Scalar.halfDelta,Scalar.denom,Scalar.temporary] <;> omega
  have hrRead (j : ℕ) (hj : j < 1+m+n*m) :
      r.data (stagedInputBase n m+j) = E.ramStart.data j := by
    rw [hrHigh _ (by unfold stagedInputBase; omega),hpRead j hj]
  have hrWord (j : ℕ) (hj : j < (utilityWords E).length) :
      r.data (r.index Address.utilityBase+j) = (utilityWords E)[j] := by
    have hLen := length_utilityWords E
    rw [hrI,hpUB,show stagedInputBase n m+1+m+j = stagedInputBase n m+(1+m+j) by omega,
      hrRead _ (by omega),ramStart_utilityWord E j hj]
  have hrZero : r.data Scalar.zero = 0 :=
    (hrD _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hpD ▸ hd0)
  have hrOne : r.data Scalar.one = 1 :=
    (hrD _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hpD ▸ hd1)
  have hrCount : r.index Address.utilityCount = (utilityWords E).length := by
    rw [hrI,hpCount,length_utilityWords]
  have hrUB : 106 < r.index Address.utilityBase := by rw [hrI,hpUB]; unfold stagedInputBase; omega
  have hOneHalf : P ((1 : ℚ)/2) := by
    have h1 : Height 1 (1 : ℚ) := heightNat (le_refl 1)
    have h2 : Height 2 (2 : ℚ) := heightNat (le_refl 2)
    exact ⟨(h1.div h2).mono (by omega),fun _ => (h1.div h2).mono (by omega)⟩
  obtain ⟨u,l,hl,eU,huMin,huD,huI⟩ :=
    minimumPositiveUtility_correct P r (utilityWords E) eR.safe_end hrZero hrOne hrCount hrUB hrWord
      (fun j hj => by rw [← ramStart_utilityWord E j hj]; exact frontEnd_utilityHalf E _)
      hOneHalf hPtwo
  have huHigh (a : ℕ) (ha : 106<a) : u.data a = r.data a := by
    apply huD <;> norm_num [Scalar.phantom,Scalar.utility,Scalar.temporary] <;> omega
  have huCount : u.index Address.candidates = m := by rw [huI _ (by decide) (by decide),hrI,hpM]
  have huCB : u.index Address.costBase = stagedInputBase n m+1 := by rw [huI _ (by decide) (by decide),hrI,hpCB]
  have huSB : u.index Address.selectedBase = stagedInputBase n m+(1+m+n*m) := by
    rw [huI _ (by decide) (by decide),hrI,hpSB]
  have huAB : u.index Address.amountBase = stagedInputBase n m+(1+m+n*m)+m := by
    rw [huI _ (by decide) (by decide),hrI,hpAB]
  have huC (c : Fin m) : u.data (u.index Address.costBase+c.val) = (E.cost c : ℚ) := by
    have hc := c.isLt
    rw [huCB,huHigh _ (by unfold stagedInputBase; omega),
      show stagedInputBase n m+1+c.val = stagedInputBase n m+(1+c.val) by omega,
      hrRead _ (by omega),ThresholdRAM.ramStart_cost]
  have huQ : u.data Scalar.q = shiftedRate n E.budget bp := by
    rw [huD _ (by decide) (by decide) (by decide),hrQ,shiftedRate]
  have huV : u.data Scalar.voters = (n : ℚ) :=
    (huD _ (by decide) (by decide) (by decide)).trans
      ((hrD _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hpD ▸ hdN))
  have huZ0 := (huD _ (by decide : Scalar.zero ≠ Scalar.phantom) (by decide) (by decide)).trans hrZero
  have huZ1 := (huD _ (by decide : Scalar.one ≠ Scalar.phantom) (by decide) (by decide)).trans hrOne
  have huMul (j : ℕ) (hj : j < m) : P (u.data Scalar.q*u.data (u.index Address.costBase+j)) := by
    let c : Fin m := ⟨j,hj⟩
    have hCost : Height E.inputBits (E.cost c : ℚ) := by
      rw [← ThresholdRAM.ramStart_cost E c]
      exact height_of_ratBits (ThresholdRAM.ramStart_scalarBits E _)
    have hc : u.data (u.index Address.costBase+j) = (E.cost c : ℚ) := huC c
    rw [hc,huQ]
    unfold shiftedRate
    exact ⟨(hwGeneral.quota.mul hCost).mono (by omega),fun h =>
      ((hwUnit h).quota.mul hCost).mono (by omega)⟩
  obtain ⟨z,k,hk,eZ,hMask,hZD,hZI⟩ := initializeSelected_correct P u m eU.safe_end huCount
    (by rw [huCB]; unfold stagedInputBase; omega) (by rw [huCB,huSB]; omega) huZ0 huZ1 huMul
  have hzAB : z.index Address.amountBase = stagedInputBase n m+(1+m+n*m)+m := by
    rw [hZI _ (by decide) (by decide) (by decide),huAB]
  have hzCount : z.index Address.utilityCount = n*m := by
    rw [hZI _ (by decide) (by decide) (by decide),huI _ (by decide) (by decide),hrI,hpCount]
  have hzZero : z.data Scalar.zero = 0 := by
    rw [hZD _ (by decide) (by decide) (Or.inl (by rw [huSB]; unfold stagedInputBase Scalar.zero; omega)),huZ0]
  obtain ⟨out,eOut,hOutCells,hOutData,_,_,hOutIndex⟩ := RAM.fillBlock_correct P z Scalar.zero Address.amountBase
    Address.amountPointer Address.copyCounter Address.utilityCount (n*m)
    (by decide) (by decide) (by decide) hzCount (by rw [hzAB]; unfold stagedInputBase Scalar.zero; omega) eZ.safe_end
  have hKeep (a : ℕ) (hac : a ≠ Scalar.cost) (haCap : a ≠ Scalar.columnCap)
      (ha : a < u.index Address.selectedBase) : out.data a = u.data a := by
    rw [hOutData _ (Or.inl (by rw [hzAB]; rw [huSB] at ha; omega)),hZD _ hac haCap (Or.inl ha)]
  have hLow (a : ℕ) (ha : a ≤ 106) (hac : a ≠ Scalar.cost) (haCap : a ≠ Scalar.columnCap) :
      out.data a = u.data a := hKeep a hac haCap (by rw [huSB]; unfold stagedInputBase; omega)
  have hOU : out.index Address.utilityBase = stagedInputBase n m+1+m := by
    rw [hOutIndex _ (by decide) (by decide),hZI _ (by decide) (by decide) (by decide),
      huI _ (by decide) (by decide),hrI,hpUB]
  have hOC : out.index Address.costBase = stagedInputBase n m+1 := by
    rw [hOutIndex _ (by decide) (by decide),hZI _ (by decide) (by decide) (by decide),huCB]
  have hOS : out.index Address.selectedBase = stagedInputBase n m+(1+m+n*m) := by
    rw [hOutIndex _ (by decide) (by decide),hZI _ (by decide) (by decide) (by decide),huSB]
  have hOA : out.index Address.amountBase = stagedInputBase n m+(1+m+n*m)+m := by
    rw [hOutIndex _ (by decide) (by decide),hzAB]
  have hOutCount : out.index Address.utilityCount = n*m :=
    (hOutIndex _ (by decide) (by decide)).trans hzCount
  have hPhi : u.data Scalar.phantom = E.phantom := by
    rw [huMin]
    unfold utilityWords RationalElection.phantom
    rw [List.foldl_flatMap]
    simp only [List.foldl_map,minimumUpdate]
  refine ⟨4*(n+m)+8+(12*m+11+(9+(l+(k+(5*(n*m)+3))))),out,?_,
    eD.seq (eP.seq (eR.seq (eU.seq (eZ.seq eOut)))),?_,hOutCount,?_⟩
  · rw [length_utilityWords] at hl
    have hSq := Nat.mul_le_mul (show n ≤ n+m by omega) (show m ≤ n+m by omega)
    unfold RAM.polyBound
    change 4*(n+m)+8+(12*m+11+(9+(l+(k+(5*(n*m)+3))))) ≤ 256*(n+m+1)^2
    nlinarith only [hl,hk,hSq]
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hOC,hOU,hOS,hOA,?_,?_,?_,?_⟩
    · rw [hOutIndex _ (by decide) (by decide),hZI _ (by decide) (by decide) (by decide),
        huI _ (by decide) (by decide),hrI,hpN]
    · rw [hOutIndex _ (by decide) (by decide),hZI _ (by decide) (by decide) (by decide),
        huI _ (by decide) (by decide),hrI,hpM]
    · exact (hLow _ (by decide) (by decide) (by decide)).trans huV
    · rw [hLow _ (by decide) (by decide) (by decide),huD _ (by decide) (by decide) (by decide),
        hrD _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),hpD,hdM]
    · rw [hLow _ (by decide) (by decide) (by decide),huD _ (by decide) (by decide) (by decide),hrBudget]
    · exact (hLow _ (by decide) (by decide) (by decide)).trans huQ
    · rw [hLow _ (by decide) (by decide) (by decide),huD _ (by decide) (by decide) (by decide),hrDelta]
    · rw [hLow _ (by decide) (by decide) (by decide),huD _ (by decide) (by decide) (by decide),hrHalf]
    · exact (hLow _ (by decide) (by decide) (by decide)).trans hPhi
    · exact (hLow _ (by decide) (by decide) (by decide)).trans huZ0
    · exact (hLow _ (by decide) (by decide) (by decide)).trans huZ1
    · intro c
      have hc := c.isLt
      rw [hOC,← huCB]
      have hHigh : 106 < u.index Address.costBase+c.val := by
        rw [huCB,Nat.add_assoc]
        exact stagedInputBase_gt n m (1+c.val)
      have hBelow : u.index Address.costBase+c.val < u.index Address.selectedBase := by
        rw [huCB,huSB]
        exact costIndex_lt_selected hc
      have h := hKeep (u.index Address.costBase+c.val)
        (ne_of_gt (Nat.lt_of_le_of_lt (by decide : Scalar.cost ≤ 106) hHigh))
        (ne_of_gt (Nat.lt_of_le_of_lt (by decide : Scalar.columnCap ≤ 106) hHigh)) hBelow
      exact h.trans (huC c)
    · intro i c
      have hc := c.isLt
      have hrow := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at hrow
      let j := 1+m+(i.val*m+c.val)
      have hj : j < 1+m+n*m := by dsimp [j]; omega
      have hHigh : 106 < stagedInputBase n m+j := stagedInputBase_gt n m j
      have hBelow : stagedInputBase n m+j < u.index Address.selectedBase := by
        rw [huSB]
        exact inputIndex_lt_selected hj
      have hUData := hKeep (stagedInputBase n m+j)
        (ne_of_gt (Nat.lt_of_le_of_lt (by decide : Scalar.cost ≤ 106) hHigh))
        (ne_of_gt (Nat.lt_of_le_of_lt (by decide : Scalar.columnCap ≤ 106) hHigh)) hBelow
      have heq : out.index Address.utilityBase+i.val*m+c.val = stagedInputBase n m+j := by
        rw [hOU]
        dsimp [j]
        omega
      rw [heq,hUData,huHigh (stagedInputBase n m+j) hHigh,hrRead j hj]
      exact ramStart_utility E i c
    · intro c
      have hc := c.isLt
      have hOutSel : out.data (u.index Address.selectedBase+c.val) =
          z.data (u.index Address.selectedBase+c.val) :=
        hOutData _ (Or.inl (by rw [hzAB,huSB]; omega))
      rw [hOS,← huSB,hOutSel,hMask c.val hc,huC c,huQ,huV]
      simp [initialSearchState]
    · intro i c
      have hc := c.isLt
      have hrow := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at hrow
      have hOutCell := hOutCells (i.val*m+c.val) (by omega)
      rw [hOA,← hzAB,show z.index Address.amountBase+i.val*m+c.val =
        z.index Address.amountBase+(i.val*m+c.val) by omega,hOutCell,hzZero]
      rfl
  · rw [hLow _ (by decide) (by decide) (by decide),huD _ (by decide) (by decide) (by decide),
      hrD _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),hpThreshold]

/-- The nonzero-threshold branch initializes the stored search state and links
an execution of its exact continuation to a trace of the whole fixed program. -/
theorem program_nonfit_frontend {n m : ℕ} (E : RationalElection n m) (bp : ℕ)
    (hbp : (BudgetThreshold.compute E.budget E.costList).ret = some bp) :
    ∃ (frontSteps : ℕ) (entry : RAM.Memory ℚ),
      frontSteps ≤ RAM.polyBound 512 2 (E.inputBits+E.budget) ∧
      (E.unitCosts → frontSteps ≤ RAM.polyBound 512 2 (n+m)) ∧
      entry.AllData (FrontEndScalarBound E) ∧
      EncodedSearchState E (shiftedRate n E.budget bp) (1/((E.budget : ℚ)*m))
        (initialSearchState E (shiftedRate n E.budget bp)) entry ∧
      entry.index Address.utilityCount = n*m ∧
      entry.data Scalar.firstInfeasible = (bp : ℚ) ∧
      ∀ (P : ℚ → Prop), (∀ x, FrontEndScalarBound E x → P x) →
        ∀ {steps : ℕ} {out : RAM.Memory ℚ},
        RAM.Block.Eval (RAM.Memory.AllData P) (.seq searchLoopBlock writeCommitteeBlock) entry steps out →
        let total := frontSteps+steps+1
        ∃ tr : Fin (total+1) → RAM.State ℚ,
          RAM.Trace program E.ramStart total tr ∧
          (tr (Fin.last total)).output = some 0 ∧
          (tr (Fin.last total)).memory = out ∧
          ∀ j, (tr j).memory.AllData P := by
  let P := FrontEndScalarBound E
  obtain ⟨k,s,eThreshold,hVal,hData,hIndex,hOps,hUnitOps⟩ :=
    ThresholdRAM.thresholdBlock_correct_with_bounds E
  have hStored : s.data (ThresholdRAM.resultAddress n m) = (bp : ℚ) := by
    rw [hVal,hbp]
    rfl
  have hSource (j : ℕ) (hj : j < 1+m+n*m) : s.data j = E.ramStart.data j := by
    apply hData j
    left
    unfold ThresholdRAM.resultAddress
    omega
  have hV : s.index Address.voters = n := (hIndex _ (Or.inl (by decide))).trans rfl
  have hM : s.index Address.candidates = m := (hIndex _ (Or.inl (by decide))).trans rfl
  have eThreshold' : RAM.Block.Eval (RAM.Memory.AllData P) ThresholdRAM.thresholdBlock E.ramStart.memory k s :=
    ThresholdRAM.eval_weaken eThreshold (fun v h a => by
      have hGeneral := height_of_ratBits (h.1 a)
      refine ⟨hGeneral.mono (by simp only [RAM.polyBound,pow_one] at *; omega),?_⟩
      intro hUnit
      have hStrong := height_of_ratBits ((h.2.2 hUnit).1 a)
      exact hStrong.mono (by simp only [RAM.polyBound,pow_one] at *; omega))
  have hZ : P 0 := frontEndScalar_of_inputHeight (heightNat (by omega : 0 ≤ E.inputBits+1))
  obtain ⟨v,eStage,hStage⟩ := stageAndLoad_correct E P s eThreshold'.safe_end hZ hV hM
  have hThresholdBits : RAM.ratBits (bp : ℚ) ≤ RAM.polyBound 128 1 (E.inputBits+E.budget) ∧
      (E.unitCosts → RAM.ratBits (bp : ℚ) ≤ RAM.polyBound 128 1 E.inputBits) := by
    rw [← hStored]
    exact ⟨eThreshold.safe_end.1 _,fun hu => (eThreshold.safe_end.2.2 hu).1 _⟩
  obtain ⟨init,entry,hInit,eInit,hEntry,hCount,hB⟩ :=
    initializeStateBlock_correct E bp s v hbp hSource hStored hThresholdBits hStage eStage.safe_end
  have hPositive : (0 : ℚ) < (bp : ℚ) := by
    have h := ((BudgetThreshold.compute_eq_some_iff ..).mp hbp).1
    exact_mod_cast (show 0 < bp by omega)
  have hGuard : (RAM.Cond.scalarLT Scalar.zero Scalar.firstInfeasible).test v = true := by
    simp [RAM.Cond.test,hStage.zero,hStage.threshold,hStored,hPositive]
  let stage := (n+1)*(4*m+6)+137+7*((1+m+n*m)-1)+35
  let frontSteps := k+stage+init+2
  have hNM : 2 ≤ n+m := by have := E.voters_pos; have := E.candidates_pos; omega
  have hStaging : stage ≤ RAM.polyBound 50 2 (n+m) := by
    let T := n+m
    have h₁ := Nat.mul_le_mul (show n+1 ≤ T+1 by dsimp [T]; omega)
      (show 4*m+6 ≤ 4*T+6 by dsimp [T]; omega)
    have h₂ := Nat.mul_le_mul (show n ≤ T by dsimp [T]; omega) (show m ≤ T by dsimp [T]; omega)
    have hT : 2 ≤ T := hNM
    have hm : m ≤ T := by dsimp [T]; omega
    have hStage : stage ≤ (T+1)*(4*T+6)+7*(T+T*T)+172 := by dsimp [stage]; omega
    change stage ≤ 50*(T+1)^2
    nlinarith only [hStage,hT,show 0 ≤ T*T from Nat.zero_le _]
  have hFront (size : ℕ) (hSize : n+m ≤ size) (hs : k ≤ RAM.polyBound 200 2 size) :
      frontSteps ≤ RAM.polyBound 512 2 size := by
    have h₁ : RAM.polyBound 50 2 (n+m) ≤ RAM.polyBound 50 2 size := by
      unfold RAM.polyBound
      gcongr
    have h₂ : RAM.polyBound 256 2 (n+m) ≤ RAM.polyBound 256 2 size := by
      unfold RAM.polyBound
      gcongr
    have hCoarse := hStaging.trans h₁
    have hFine := hInit.trans h₂
    have hlo : 1 ≤ (size+1)^2 := Nat.one_le_pow _ _ (by omega)
    change k+stage+init+2 ≤ 512*(size+1)^2
    simp only [RAM.polyBound] at hs hCoarse hFine
    omega
  refine ⟨frontSteps,entry,hFront _ (by have := dimensionWidth E; omega) hOps,
    fun hu => hFront _ le_rfl (hUnitOps hu),eInit.safe_end,hEntry,hCount,hB,?_⟩
  intro S hPS steps out eTail
  let Safe := RAM.Memory.AllData S
  have widen : ∀ w, w.AllData P → Safe w := fun w hw a => hPS (w.data a) (hw a)
  have a := ThresholdRAM.eval_weaken eThreshold' widen
  have b := ThresholdRAM.eval_weaken eStage widen
  have c := ThresholdRAM.eval_weaken eInit widen
  have hTail : RAM.Block.Eval Safe afterThresholdBlock s (stage+(1+(init+steps)+1)) out := by
    unfold afterThresholdBlock
    exact seq_eval_associate b (RAM.Block.Eval.branchTrue hGuard (c.seq eTail))
  obtain ⟨tr,hTr,hHalt,hOut,hSafe⟩ := RAM.Block.Eval.halted_trace (tag := 0) (a.seq hTail)
  have hTotal : k+(stage+(1+(init+steps)+1))+1 = frontSteps+steps+1 := by dsimp [frontSteps]; omega
  dsimp only
  rw [← hTotal]
  exact ⟨tr,hTr,hHalt,hOut,hSafe⟩

end AdditamentPB.SearchRAM
