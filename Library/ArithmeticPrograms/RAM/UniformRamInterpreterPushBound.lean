import ArithmeticPrograms.RAM.UniformRamInterpreterOverhead
import Lax759944Proofs.RamToTM.StackGrowthBounds
import Mathlib.Tactic.FailIfNoProgress

/-!
# An absolute per-statement stack-growth bound for the actual interpreter

Numeric operand values and the RAM program affect finite control and labels,
not the number of pushes in a single TM2 statement. Renaming labels, stacks,
alphabets and finite stores preserves this syntactic count. The finite local
instruction skeletons below are expanded only to their literal statements;
branches take the maximum of their two counts. The deliberately loose bound
100 is independent of the RAM program, its address bound and its input.

This controls the actual interpreter's cleanup term uniformly when the RAM
program is constructed from an ordinary source file. Source writing only.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace FairDivision.Optimization.UniformRamInterpreterPushBound

open Lax759944Proofs.RamToTM Lax759944Proofs.Microcode Turing TM2
open UniformRamInterpreterOverhead

@[simp] theorem mapLabel_pushCount {K Λ Λ' σ : Type} {Γ : K → Type}
    [DecidableEq K] (f : Λ → Λ') (q : TM2.Stmt Γ Λ σ) :
    stmtPushCount (mapLabelStmt f q) = stmtPushCount q := by
  induction q <;> simp_all [mapLabelStmt,stmtPushCount]

@[simp] theorem mapAlphabet_pushCount {α β K Λ σ : Type} [DecidableEq K]
    (encode : α → β) (decode : β → α)
    (q : TM2.Stmt (fun _ : K => α) Λ σ) :
    stmtPushCount (mapAlphabetStmt encode decode q) = stmtPushCount q := by
  induction q <;> simp_all [mapAlphabetStmt,stmtPushCount]

@[simp] theorem lensRename_pushCount {α K K' Λ Λx σ Ω : Type}
    [DecidableEq K] [DecidableEq K'] («stacks» : StackRenaming K K')
    (lens : StateLens σ Ω) (q : TM2.Stmt (fun _ : K => α) Λ σ) :
    stmtPushCount (lensRenameStmt (Λx:=Λx) «stacks» lens q) = stmtPushCount q := by
  induction q <;> simp_all [lensRenameStmt,stmtPushCount]

@[simp] theorem liftCore_pushCount {N : ℕ} {L X : Type}
    (q : TM2.Stmt (fun _ : CoreStack => SparseSymbol) L (FullInterpreterState N)) :
    stmtPushCount (liftCoreStmt (X:=X) q) = stmtPushCount q := by
  induction q <;> simp_all [liftCoreStmt,stmtPushCount]

/-- A terminating local macro is redirected to the next fetch label.
The redirection adds no push, and all other labels retain their exact count. -/
theorem wrapFiniteLocal_pushCount_le {p : Program} {N : ℕ} {L : Type} [Fintype L]
    (encode : L → FiniteInterpreterLabel p N) (next : BoundedPC p)
    (program : L → TM2.Stmt (fun _ : CoreStack => SparseSymbol) L (FullInterpreterState N))
    (B : ℕ) (h : ∀ l,stmtPushCount (program l) ≤ B) (code : LocalCode L) :
    stmtPushCount (wrapFiniteLocal encode next program code) ≤ B := by
  dsimp only [wrapFiniteLocal]
  split_ifs
  · simp [stmtPushCount]
  · simpa only [mapLabel_pushCount] using h ((localCodeEquiv L).symm code)

/-- Only closed finite macro syntax is unfolded here. In particular no
numeric state operation, evaluation run, or data-dependent loop is unfolded.
The split steps inspect literal label/opcode matches and compile-time exits. -/
local macro "closed_push_syntax" : tactic =>
  `(tactic| (repeat' first
    | fail_if_no_progress simp only [stmtPushCount,mapLabel_pushCount,mapAlphabet_pushCount,
        lensRename_pushCount,lensRenameStmt,max_le_iff,
        accInstallProgram, accInstallTailProgram, addInstructionProgram, addInstructionTailProgram, addIteration,
        addPipelineProgram, addResetProgram, addResultMoveProgram, addTailProgram, bitwiseInstructionProgram,
        boundedLiteralWordProgram, cappedShiftCleanupStmt, cappedShiftProgram, closedAccInstallProgram, closedAddPipelineProgram,
        closedMulProgram, closedZipProgram, conditionalInstallProgram, conditionalZeroPhaseProgram, conditionalZeroProgram,
        conditionalZeroTailProgram, copyProgram, countdownMachine, countdownMultiLeft, directOperandProgram,
        directOperandTailProgram, discardProgram, divBaseProgram, divDiscardIteration, divMachine,
        divMoveIteration, divideCleanupFinalProgram, divideCleanupTailProgram, divideDividendTailProgram, divideDivisorTailProgram,
        divideInstructionTotalProgram, dividePrepareProgram, divideZeroTailProgram, fullAddPhaseProgram, fullCopyProgram,
        fullDivideCleanProgram, fullDividePostProgram, fullDivideProgram, fullLoadFinishProgram, fullLoadProgram,
        fullMulFinishProgram, fullMulProgram, fullPrependProgram, fullShiftLeft, fullShiftProgram,
        fullStoreProgram, fullSubtractProgram, fullSubtractTailProgram, fullZipPhaseProgram, indirectOperandProgram,
        indirectTransferProgram, lensMultiPhaseLeft, lensPhaseLeft, liftRightProgram, literalOperandProgram,
        loadInstructionProgram, loadInstructionTailProgram, loadResetProgram, lookupCellCompareIteration, lookupCellWordIteration,
        lookupDecisionProgram, lookupInitProgram, lookupScanDiscardIteration, lookupScanMachine, lookupScanMoveIteration,
        lookupScanProgram, mapAlphabetProgram, moveIteration, mulArithmeticProgram, mulBaseProgram,
        mulClearProgram, mulInstallProgram, mulInstructionProgram, mulInstructionTailProgram, mulMoveIteration,
        mulPipelineProgram, mulResetProgram, mulReverseProgram, mulZeroProgram, operandEvalProgram,
        prependCellMachine, prependCellMoveIteration, prependCoreProgram, queryTransferProgram, queryTransferTailProgram,
        readInstructionProgram, readTransferLeftProgram, readTransferProgram, shiftInstructionProgram, shiftLeftRoundProgram,
        shiftLeftRoundTailProgram, shiftMachine, shiftRightMachine, shiftRightRoundProgram, shiftRoundFinalProgram,
        shiftSetupProgram, sparseAddCoreProgram, sparseCountdownProgram, sparseDivCoreProgram, sparseMulCoreProgram,
        sparseShiftLeftCoreProgram, sparseShiftRightCoreProgram, sparseSubCoreProgram, sparseZipCoreProgram, storeIndInstructionProgram,
        storeInstructionProgram, storeInstructionTailProgram, storePrependResetProgram, storePrependTailProgram, storeResetProgram,
        subIteration, subtractInstallPhaseProgram, subtractInstructionProgram, subtractInstructionTailProgram, subtractResetProgram,
        symbolMoveCoreProgram, symbolMoveIteration, symbolMoveMachine, unifiedCleanAfterProgram, unifiedCleanFinishProgram,
        unifiedCleanLookupProgram, unifiedCleanTailProgram, unifiedLookupProgram, writeAfterProgram, writeFinishProgram,
        writeInstructionProgram, writeMove1Program, writeMove2Program, writeResetProgram, writeTailProgram,
        zeroWordMachine, zeroWordProgram, zipInstructionProgram, zipInstructionTailProgram, zipIteration,
        zipPipelineProgram, zipResetProgram, zipResultMoveProgram, zipTailProgram
        ]
    | contradiction
    | split
    | omega))

theorem read_pushCount_le {N : ℕ} {R : Type} (address : ℕ) (exhausted next : R)
    (label : ReadInstructionLabel address R) :
    stmtPushCount ((readInstructionProgram address exhausted next (fun _ => .halt)) label :
      TM2.Stmt (fun _ : CoreStack => SparseSymbol) _ (FullInterpreterState N)) ≤ 100 := by
  closed_push_syntax

theorem write_pushCount_le {N : ℕ} {R : Type} (o : Op) (next : R)
    (label : WriteInstructionLabel o R) :
    stmtPushCount ((writeInstructionProgram o next (fun _ => .halt)) label :
      TM2.Stmt (fun _ : CoreStack => SparseSymbol) _ (FullInterpreterState N)) ≤ 100 := by
  closed_push_syntax

theorem load_pushCount_le {N : ℕ} {R : Type} (o : Op) (next : R)
    (label : LoadInstructionLabel o R) :
    stmtPushCount ((loadInstructionProgram o next (fun _ => .halt)) label :
      TM2.Stmt (fun _ : CoreStack => SparseSymbol) _ (FullInterpreterState N)) ≤ 100 := by
  closed_push_syntax

theorem store_pushCount_le {N : ℕ} {R : Type} (address : ℕ) (next : R)
    (label : StoreInstructionLabel address R) :
    stmtPushCount ((storeInstructionProgram address next (fun _ => .halt)) label :
      TM2.Stmt (fun _ : CoreStack => SparseSymbol) _ (FullInterpreterState N)) ≤ 100 := by
  closed_push_syntax

theorem storeInd_pushCount_le {N : ℕ} {R : Type} (address : ℕ) (next : R)
    (label : StoreIndInstructionLabel address R) :
    stmtPushCount ((storeIndInstructionProgram address next (fun _ => .halt)) label :
      TM2.Stmt (fun _ : CoreStack => SparseSymbol) _ (FullInterpreterState N)) ≤ 100 := by
  closed_push_syntax

theorem add_pushCount_le {N : ℕ} {R : Type} (o : Op) (next : R)
    (label : AddInstructionLabel o R) :
    stmtPushCount ((addInstructionProgram o next (fun _ => .halt)) label :
      TM2.Stmt (fun _ : CoreStack => SparseSymbol) _ (FullInterpreterState N)) ≤ 100 := by
  closed_push_syntax

theorem subtract_pushCount_le {N : ℕ} {R : Type} (o : Op) (next : R)
    (label : SubtractInstructionLabel o R) :
    stmtPushCount ((subtractInstructionProgram o next (fun _ => .halt)) label :
      TM2.Stmt (fun _ : CoreStack => SparseSymbol) _ (FullInterpreterState N)) ≤ 100 := by
  closed_push_syntax

theorem mul_pushCount_le {N : ℕ} {R : Type} (o : Op) (next : R)
    (label : MulInstructionLabel o R) :
    stmtPushCount ((mulInstructionProgram o next (fun _ => .halt)) label :
      TM2.Stmt (fun _ : CoreStack => SparseSymbol) _ (FullInterpreterState N)) ≤ 100 := by
  closed_push_syntax

theorem divide_pushCount_le {N : ℕ} {R : Type} (o : Op) (next : R)
    (label : DivideInstructionTotalLabel o R) :
    stmtPushCount ((divideInstructionTotalProgram o next (fun _ => .halt)) label :
      TM2.Stmt (fun _ : CoreStack => SparseSymbol) _ (FullInterpreterState N)) ≤ 100 := by
  closed_push_syntax

theorem bitwise_pushCount_le {N : ℕ} {R : Type} (kind : BitwiseKind) (o : Op) (next : R)
    (label : ZipInstructionLabel o R) :
    stmtPushCount ((bitwiseInstructionProgram kind o next (fun _ => .halt)) label :
      TM2.Stmt (fun _ : CoreStack => SparseSymbol) _ (FullInterpreterState N)) ≤ 100 := by
  closed_push_syntax

theorem shift_pushCount_le {N : ℕ} {R : Type} (o : Op) (rightShift : Bool) (next : R)
    (label : ShiftInstructionLabel o R) :
    stmtPushCount ((shiftInstructionProgram o rightShift next (fun _ => .halt)) label :
      TM2.Stmt (fun _ : CoreStack => SparseSymbol) _ (FullInterpreterState N)) ≤ 100 := by
  closed_push_syntax

theorem control_pushCount_le (p : Program) (label : ControlDispatchLabel p) :
    stmtPushCount ((controlDispatchMachine p).m label) ≤ 100 := by
  cases label <;>
    repeat' first
      | fail_if_no_progress simp only [controlDispatchMachine,stmtPushCount,max_le_iff]
      | split
      | omega

theorem finiteControl_pushCount_le {p : Program} {N : ℕ}
    (label : ControlDispatchLabel p) :
    stmtPushCount (finiteControlStmt (N:=N) label) ≤ 100 := by
  calc
    stmtPushCount (finiteControlStmt (N:=N) label) =
        stmtPushCount ((controlDispatchMachine p).m label) := by
      unfold finiteControlStmt
      rw [mapLabel_pushCount]
      exact lensRename_pushCount (Λx:=Empty) coreIdentityRenaming
        FullInterpreterState.dispatchLens ((controlDispatchMachine p).m label)
    _ ≤ 100 := control_pushCount_le p label

theorem prepareInstr_pushCount {p : Program} {N : ℕ}
    (hbound : programArgumentBound p ≤ N) (pc : BoundedPC p)
    (i : Instr) (hfetch : pc.fetch=some i) :
    stmtPushCount (finitePrepareInstr p N hbound pc i hfetch)=0 := by
  cases i <;> simp [finitePrepareInstr,finiteInitializeEntry,stmtPushCount]

theorem prepareEntry_pushCount {p : Program} {N : ℕ}
    (hbound : programArgumentBound p ≤ N) (pc : BoundedPC p) :
    stmtPushCount (finitePrepareEntry p N hbound pc)=0 := by
  unfold finitePrepareEntry
  split
  · rfl
  · exact prepareInstr_pushCount hbound pc _ _

/-- Absolute bound at every global finite interpreter label. -/
theorem finiteInterpreter_stmtPushCount_le (p : Program) (N : ℕ)
    (hbound : programArgumentBound p ≤ N) (label : FiniteInterpreterLabel p N) :
    stmtPushCount (finiteInterpreterProgram p N hbound label) ≤ 100 := by
  cases label with
  | fetch pc => exact finiteControl_pushCount_le (.fetch pc)
  | control label =>
      cases label with
      | data pc kind => simp only [finiteInterpreterProgram,prepareEntry_pushCount]; omega
      | fetch pc => exact finiteControl_pushCount_le (.fetch pc)
      | scanAccumulator pc target z => exact finiteControl_pushCount_le (.scanAccumulator pc target z)
      | restoreAccumulator pc target z => exact finiteControl_pushCount_le (.restoreAccumulator pc target z)
      | stopped => exact finiteControl_pushCount_le .stopped
  | read pc address code =>
      apply wrapFiniteLocal_pushCount_le
      intro l
      exact read_pushCount_le address.val (.inr ()) (.inl (nextPC p pc)) l
  | write pc o code =>
      apply wrapFiniteLocal_pushCount_le
      exact write_pushCount_le o.toOp (nextPC p pc)
  | load pc o code =>
      apply wrapFiniteLocal_pushCount_le
      exact load_pushCount_le o.toOp (nextPC p pc)
  | store pc address code =>
      apply wrapFiniteLocal_pushCount_le
      exact store_pushCount_le address.val (nextPC p pc)
  | storeInd pc address code =>
      apply wrapFiniteLocal_pushCount_le
      exact storeInd_pushCount_le address.val (nextPC p pc)
  | add pc o code =>
      apply wrapFiniteLocal_pushCount_le
      exact add_pushCount_le o.toOp (nextPC p pc)
  | sub pc o code =>
      apply wrapFiniteLocal_pushCount_le
      exact subtract_pushCount_le o.toOp (nextPC p pc)
  | mul pc o code =>
      apply wrapFiniteLocal_pushCount_le
      exact mul_pushCount_le o.toOp (nextPC p pc)
  | div pc o code =>
      apply wrapFiniteLocal_pushCount_le
      exact divide_pushCount_le o.toOp (nextPC p pc)
  | bitwise pc kind o code =>
      apply wrapFiniteLocal_pushCount_le
      exact bitwise_pushCount_le kind o.toOp (nextPC p pc)
  | shift pc rightShift o code =>
      apply wrapFiniteLocal_pushCount_le
      exact shift_pushCount_le o.toOp rightShift (nextPC p pc)

theorem output_pushCount_le {N : ℕ} {L : Type} (label : OutputAdapterLabel) :
    stmtPushCount (outputAdapterProgram (N:=N) (L:=L) label) ≤ 100 := by
  cases label <;>
    repeat' first
      | fail_if_no_progress simp only [outputAdapterProgram,stmtPushCount,max_le_iff]
      | split
      | omega

/-- Requested absolute bound for the actual RAM/output middle program. -/
theorem middle_stmtPushCount_le (p : Program) (N : ℕ)
    (hbound : programArgumentBound p ≤ N) (label : MiddleLabel p N) :
    stmtPushCount (middleProgram p N hbound label) ≤ 100 := by
  rcases label with label | label
  · cases label with
    | control control =>
        cases control with
        | stopped => simp [middleProgram,stmtPushCount]
        | fetch pc =>
            simpa only [middleProgram,liftCore_pushCount] using
              finiteInterpreter_stmtPushCount_le p N hbound (.control (.fetch pc))
        | scanAccumulator pc target z =>
            simpa only [middleProgram,liftCore_pushCount] using
              finiteInterpreter_stmtPushCount_le p N hbound
                (.control (.scanAccumulator pc target z))
        | restoreAccumulator pc target z =>
            simpa only [middleProgram,liftCore_pushCount] using
              finiteInterpreter_stmtPushCount_le p N hbound
                (.control (.restoreAccumulator pc target z))
        | data pc kind =>
            simpa only [middleProgram,liftCore_pushCount] using
              finiteInterpreter_stmtPushCount_le p N hbound (.control (.data pc kind))
    | fetch pc => simpa only [middleProgram,liftCore_pushCount] using
        finiteInterpreter_stmtPushCount_le p N hbound (.fetch pc)
    | read pc address code => simpa only [middleProgram,liftCore_pushCount] using
        finiteInterpreter_stmtPushCount_le p N hbound (.read pc address code)
    | write pc o code => simpa only [middleProgram,liftCore_pushCount] using
        finiteInterpreter_stmtPushCount_le p N hbound (.write pc o code)
    | load pc o code => simpa only [middleProgram,liftCore_pushCount] using
        finiteInterpreter_stmtPushCount_le p N hbound (.load pc o code)
    | store pc address code => simpa only [middleProgram,liftCore_pushCount] using
        finiteInterpreter_stmtPushCount_le p N hbound (.store pc address code)
    | storeInd pc address code => simpa only [middleProgram,liftCore_pushCount] using
        finiteInterpreter_stmtPushCount_le p N hbound (.storeInd pc address code)
    | add pc o code => simpa only [middleProgram,liftCore_pushCount] using
        finiteInterpreter_stmtPushCount_le p N hbound (.add pc o code)
    | sub pc o code => simpa only [middleProgram,liftCore_pushCount] using
        finiteInterpreter_stmtPushCount_le p N hbound (.sub pc o code)
    | mul pc o code => simpa only [middleProgram,liftCore_pushCount] using
        finiteInterpreter_stmtPushCount_le p N hbound (.mul pc o code)
    | div pc o code => simpa only [middleProgram,liftCore_pushCount] using
        finiteInterpreter_stmtPushCount_le p N hbound (.div pc o code)
    | bitwise pc kind o code => simpa only [middleProgram,liftCore_pushCount] using
        finiteInterpreter_stmtPushCount_le p N hbound (.bitwise pc kind o code)
    | shift pc rightShift o code => simpa only [middleProgram,liftCore_pushCount] using
        finiteInterpreter_stmtPushCount_le p N hbound (.shift pc rightShift o code)
  · exact output_pushCount_le label

/-- The global push-sum is at most the same absolute constant per label. -/
theorem middle_programPushBound_le_card (p : Program) (N : ℕ)
    (hbound : programArgumentBound p ≤ N) :
    programPushBound (middleProgram p N hbound) ≤
      100*(Fintype.card (FiniteInterpreterLabel p N)+Fintype.card OutputAdapterLabel) := by
  calc
    programPushBound (middleProgram p N hbound) ≤ ∑ _ : MiddleLabel p N,100 := by
      exact Finset.sum_le_sum (fun label _=>middle_stmtPushCount_le p N hbound label)
    _=100*(Fintype.card (FiniteInterpreterLabel p N)+Fintype.card OutputAdapterLabel) := by
      simp [MiddleLabel,Fintype.card_sum,Nat.mul_comm]

/-- Absolute coefficient independent of p,N and every input word. -/
noncomputable def pushConstant : ℕ :=
  100*(labelConstant+Fintype.card OutputAdapterLabel)

/-- Uniform polynomial bound on the exact syntactic quantity used by the
existing stack-growth/cleanup proof; no local syntax parameter remains. -/
theorem middle_programPushBound_le (p : Program) (N : ℕ)
    (hbound : programArgumentBound p ≤ N) :
    programPushBound (middleProgram p N hbound) ≤ pushConstant*(p.length+N+2)^4 := by
  apply (middle_programPushBound_le_card p N hbound).trans
  have hCard:=interpreter_card_le p N
  have hPower:1≤(p.length+N+2)^4:=by
    have hPositive:0<(p.length+N+2)^4:=pow_pos (by omega) _
    omega
  unfold pushConstant
  nlinarith [Nat.mul_le_mul_left (Fintype.card OutputAdapterLabel) hPower]

end FairDivision.Optimization.UniformRamInterpreterPushBound
