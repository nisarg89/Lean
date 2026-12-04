import AdditamentCore.Proofs.Computation.FrontEndRAM

/-! Compose the certified search-loop execution with the budget branch and output code. -/

set_option autoImplicit false

namespace AdditamentPB.SearchRAM

open OAI.Optimization.LinearProgramming

/-- Scalar width shared by the search loop and its verified front end. -/
def searchScalarBound {n m : ℕ} (E : RationalElection n m) (C D : ℕ) (x : ℚ) : Prop :=
  RAM.ratBits x ≤ RAM.polyBound (2051+C) (max 1 D) (E.inputBits+E.budget) ∧
    (E.unitCosts → RAM.ratBits x ≤ RAM.polyBound (2051+C) (max 1 D) E.inputBits)

/-- The only remaining machine obligation after the threshold, staging and
output blocks. The output memory encodes the state returned by the rational search. -/
def SearchLoopVerified : Prop :=
  ∃ (operationC operationD sizeC sizeD : ℕ),
    ∀ {n m : ℕ} (E : RationalElection n m) (bp : ℕ),
      (BudgetThreshold.compute E.budget E.costList).ret = some bp →
      ∀ entry : RAM.Memory ℚ,
        let q := shiftedRate n E.budget bp
        let δ := (1 : ℚ) / ((E.budget : ℚ)*m)
        entry.AllData (FrontEndScalarBound E) →
        EncodedSearchState E q δ (initialSearchState E q) entry →
        entry.index Address.utilityCount = n*m →
        entry.data Scalar.firstInfeasible = (bp : ℚ) →
        ∃ (steps : ℕ) (out : RAM.Memory ℚ) (S : RationalSearchState n m),
          RAM.Block.Eval (RAM.Memory.AllData (searchScalarBound E sizeC sizeD)) searchLoopBlock entry steps out ∧
          EncodedSearchState E q δ S out ∧
          rationalSearch E = some S.selected ∧
          steps ≤ RAM.polyBound operationC operationD (E.inputBits+E.budget) ∧
          (E.unitCosts → steps ≤ RAM.polyBound operationC operationD (n+m))

private theorem polyBound_mono_coeff_degree {C₁ C₂ D₁ D₂ : ℕ} (hC : C₁ ≤ C₂) (hD : D₁ ≤ D₂)
    (size : ℕ) : RAM.polyBound C₁ D₁ size ≤ RAM.polyBound C₂ D₂ size :=
  Nat.mul_le_mul hC (Nat.pow_le_pow_right (by omega) hD)

theorem frontEndScalarBound_searchScalarBound {n m : ℕ} (E : RationalElection n m)
    (C D : ℕ) (x : ℚ) (h : FrontEndScalarBound E x) : searchScalarBound E C D x := by
  have hWidth (size : ℕ) (hH : EF1FPO.V5RamSize.Height (1024*(size+1)) x) :
      RAM.ratBits x ≤ RAM.polyBound (2051+C) (max 1 D) size := by
    refine hH.ratBits.trans ?_
    have hLinear : 3+2*(1024*(size+1)) ≤ RAM.polyBound 2051 1 size := by
      simp [RAM.polyBound]
      omega
    exact hLinear.trans (polyBound_mono_coeff_degree (Nat.le_add_right 2051 C) (le_max_left 1 D) size)
  exact ⟨hWidth _ h.1,fun hUnit => hWidth _ (h.2 hUnit)⟩

private theorem traceStep_bound {C D m size front run suffix : ℕ} (hm : m ≤ size)
    (hFront : front ≤ RAM.polyBound 512 2 size) (hRun : run ≤ RAM.polyBound C D size)
    (hSuffix : suffix ≤ 7*m) :
    front+(run+suffix)+1 ≤ RAM.polyBound (512+C+8) (max 2 D) size := by
  have hLinear : suffix+1 ≤ RAM.polyBound 8 1 size := by
    simp [RAM.polyBound]
    omega
  have hHi : 1 ≤ max 2 D := le_trans (by decide : 1 ≤ 2) (le_max_left 2 D)
  have h₁ := hFront.trans (polyBound_mono_coeff_degree (le_refl 512) (le_max_left 2 D) size)
  have h₂ := hRun.trans (polyBound_mono_coeff_degree (le_refl C) (le_max_right 2 D) size)
  have h₃ := hLinear.trans (polyBound_mono_coeff_degree (le_refl 8) hHi size)
  unfold RAM.polyBound at *
  rw [Nat.add_mul,Nat.add_mul]
  omega

/-- The confirmed loop contract suffices for the exact Appendix D result. -/
theorem computes_of_nonfit_loop (hSearch : SearchLoopVerified) : ComputesSimultaneousQuotas := by
  obtain ⟨oC,oD,sC,sD,hLoop⟩ := hSearch
  obtain ⟨fitC,hFitCorrect⟩ := program_correct_of_fullFit
  let totalC := 512+oC+8
  let totalD := max 2 oD
  let addressC := (program.map addressConstant).sum+totalC+1
  let boundC := (2051+sC)+fitC+addressC
  let boundD := max 2 (max oD sD)
  have hD2 : 2 ≤ boundD := le_max_left _ _
  have hD1 : 1 ≤ boundD := (by decide : 1 ≤ 2).trans hD2
  have hDO : totalD ≤ boundD :=
    max_le hD2 ((le_max_left oD sD).trans (le_max_right _ _))
  have hDA : max totalD 1 ≤ boundD := max_le hDO hD1
  have hDS : max 1 sD ≤ boundD := max_le hD1 ((le_max_right oD sD).trans (le_max_right _ _))
  have hCFit : fitC ≤ boundC := by dsimp only [boundC]; omega
  have hCSearch : 2051+sC ≤ boundC := by dsimp only [boundC]; omega
  have hCAddress : addressC ≤ boundC := by dsimp only [boundC]; omega
  have hOpFit : 400 ≤ totalC := by dsimp [totalC]; omega
  refine ⟨program,totalC,totalD,boundC,boundD,?_⟩
  intro n m E
  have hLength : n+m ≤ E.inputBits := by
    have hs := ThresholdRAM.ramInput_length_le_bits E
    have hn : n ≤ n*m := by simpa using Nat.mul_le_mul_left n E.candidates_pos
    omega
  have hi : n+m ≤ E.inputBits+E.budget := by omega
  by_cases hFit : E.costList.sum ≤ E.budget
  · obtain ⟨steps,tr,hReturn,hHare,hDroop,hSteps,hBounds,hUnit⟩ := hFitCorrect E hFit
    refine ⟨Finset.univ,steps,tr,hReturn,hHare,hDroop,
      hSteps.trans (polyBound_mono_coeff_degree hOpFit (le_max_left 2 oD) _),?_,?_⟩
    · intro j
      have hB := polyBound_mono_coeff_degree hCFit hD2 (E.inputBits+E.budget)
      exact ⟨fun a => ((hBounds j).1 a).trans hB,fun a => ((hBounds j).2 a).trans hB⟩
    · intro hu
      obtain ⟨hO,hWidth⟩ := hUnit hu
      refine ⟨hO.trans (polyBound_mono_coeff_degree hOpFit (le_max_left 2 oD) _),?_⟩
      intro j
      have hB := polyBound_mono_coeff_degree hCFit hD2 E.inputBits
      exact ⟨fun a => ((hWidth j).1 a).trans hB,fun a => ((hWidth j).2 a).trans hB⟩
  · cases hbp : (BudgetThreshold.compute E.budget E.costList).ret with
    | none =>
      exact (hFit ((BudgetThreshold.compute_eq_none_iff ..).mp hbp)).elim
    | some bp =>
      obtain ⟨front,entry,hFront,hFrontUnit,hEntrySafe,hEntry,hCount,hThreshold,hContinue⟩ :=
        program_nonfit_frontend E bp hbp
      obtain ⟨run,s,S,eRun,hS,hReturned,hRun,hRunUnit⟩ :=
        hLoop E bp hbp entry hEntrySafe hEntry hCount hThreshold
      let P := searchScalarBound E sC sD
      have hSelectedBase : m ≤ s.index Address.selectedBase := by rw [hS.selectedBase]; omega
      obtain ⟨out,writer,hWriter,eWriter,hWriterData⟩ :=
        writeCommitteeBlock_correct P s m eRun.safe_end hS.candidates E.candidates_pos hSelectedBase
      obtain ⟨tr,hTrace,hHalt,hMem,hSafety⟩ :=
        hContinue P (frontEndScalarBound_searchScalarBound E sC sD) (eRun.seq eWriter)
      let steps := front+(run+writer)+1
      have hSteps : steps ≤ RAM.polyBound totalC totalD (E.inputBits+E.budget) :=
        traceStep_bound (by omega : m ≤ E.inputBits+E.budget) hFront hRun hWriter
      have hStepUnit (hU : E.unitCosts) : steps ≤ RAM.polyBound totalC totalD (n+m) :=
        traceStep_bound (by omega : m ≤ n+m) (hFrontUnit hU) (hRunUnit hU) hWriter
      have hReturn : RAMReturns program E steps tr S.selected := by
        refine ⟨hTrace,hHalt,?_⟩
        intro c
        change (tr (Fin.last steps)).memory.data c.val = _
        rw [hMem,hWriterData c.val c.isLt,hS.selected c]
      obtain ⟨W,hW,hHare,hDroop⟩ := rationalSearch_correct E
      have hSame : W = S.selected := Option.some.inj (hW.symm.trans hReturned)
      subst W
      have hAddr := program_trace_address_bits E steps (E.inputBits+E.budget) totalC totalD tr hTrace hi hSteps
      refine ⟨S.selected,steps,tr,hReturn,hHare,hDroop,hSteps,?_,?_⟩
      · intro j
        exact ⟨fun a => (hSafety j a).1.trans (polyBound_mono_coeff_degree hCSearch hDS _),
          fun a => (hAddr j a).trans (polyBound_mono_coeff_degree hCAddress hDA _)⟩
      · intro hu
        have hOps := hStepUnit hu
        have hSize := EF1FPO.V5RamSize.polyBound_mono_input (C := totalC) (E := totalD) hLength
        have hAddrUnit := program_trace_address_bits E steps E.inputBits totalC totalD tr hTrace hLength
          (hOps.trans hSize)
        refine ⟨hOps,?_⟩
        intro j
        exact ⟨fun a => ((hSafety j a).2 hu).trans (polyBound_mono_coeff_degree hCSearch hDS _),
          fun a => (hAddrUnit j a).trans (polyBound_mono_coeff_degree hCAddress hDA _)⟩

end AdditamentPB.SearchRAM
