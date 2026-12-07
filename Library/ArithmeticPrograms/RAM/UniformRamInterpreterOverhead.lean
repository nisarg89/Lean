import Lax759944Proofs.RamToTM.Polytime
import Mathlib.Tactic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Uniform sizes of the actual reverse-RAM interpreter

The interpreter's labels contain a program counter, one bounded operand,
and a local macro label. The return-label parameter occurs once in each
local macro's sum type. We expose that affine dependence before estimating
the finite global sum used for cleanup. Numeric literal values live in
finite state; they do not duplicate the local macro syntax.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace FairDivision.Optimization.UniformRamInterpreterOverhead

open Lax759944Proofs.RamToTM Lax759944Proofs.Microcode Turing TM2

/-- The eleven local instruction families in the pinned dispatcher. -/
def LocalFamily (k : Fin 11) (o : Op) (R : Type) : Type :=
  match k.val with
  | 0 => ReadInstructionLabel (operandArgument o) R
  | 1 => WriteInstructionLabel o R
  | 2 => LoadInstructionLabel o R
  | 3 => StoreInstructionLabel (operandArgument o) R
  | 4 => StoreIndInstructionLabel (operandArgument o) R
  | 5 => AddInstructionLabel o R
  | 6 => SubtractInstructionLabel o R
  | 7 => MulInstructionLabel o R
  | 8 => DivideInstructionTotalLabel o R
  | 9 => ZipInstructionLabel o R
  | _ => ShiftInstructionLabel o R

noncomputable instance (k : Fin 11) (o : Op) (R : Type) [Fintype R] :
    Fintype (LocalFamily k o R) := by
  haveI : Finite (LocalFamily k o R) := by
    fin_cases k <;> simp [LocalFamily] <;> infer_instance
  exact Fintype.ofFinite _

def flavor (k : Fin 3) : Op :=
  if k=0 then .lit 0 else if k=1 then .mem 0 else .ind 0

def operandFlavor : Op → Fin 3
  | .lit _ => 0
  | .mem _ => 1
  | .ind _ => 2

/-- Closed, absolute constant: all local code skeletons with one return.
Its value is independent of the RAM program, dimensions and input length. -/
noncomputable def localConstant : ℕ :=
  1 + ∑ k : Fin 11, ∑ j : Fin 3, Fintype.card (LocalFamily k (flavor j) Unit)

/-- Exact affine return-cardinality law. All base enum cardinalities cancel;
there is no enumeration of numeric data values in this argument. -/
theorem local_card_affine (k : Fin 11) (o : Op) (R : Type) [Fintype R] :
    Fintype.card (LocalFamily k o R) + 1 =
      Fintype.card (LocalFamily k (flavor (operandFlavor o)) Unit) + Fintype.card R := by
  -- Nat.card removes the noncanonical Fintype.ofFinite enumeration before
  -- reducing the closed family match. Only the type cardinality matters.
  have hFlavor : flavor (operandFlavor o) =
      (match o with | .lit _ => .lit 0 | .mem _ => .mem 0 | .ind _ => .ind 0) := by
    cases o <;> rfl
  simp only [Fintype.card_eq_nat_card]
  rw [hFlavor]
  fin_cases k <;> cases o <;>
    dsimp only [LocalFamily, operandArgument] <;>
    simp only [OperandEvalLabel,
    AccInstallTailLabel,
    AccInstallLabel,
    AddInstructionTailLabel,
    AddInstructionLabel,
    AddFinishLabel,
    AddTailLabel,
    AddPipelineLabel,
    LookupFoundTail,
    LookupFoundPipelineLabel,
    LookupMissingFinish,
    LookupMissingTail,
    LookupMissingPipelineLabel,
    MiddleLabel,
    CombinedLabel,
    FullCompareLabel,
    ConditionalZeroTailLabel,
    ConditionalZeroPhaseLabel,
    DirectOperandTail,
    DirectOperandLabel,
    DivideInstructionTotalLabel,
    FiniteRamLabel,
    FullAddLabel,
    FullAddPhaseLabel,
    FullCopyLabel,
    DivideCleanupFinalLabel,
    DivideCleanupTailLabel,
    FullDivideCleanLabel,
    FullDivideCoreLabel,
    DivideZeroTailLabel,
    DivideDividendTailLabel,
    DivideDivisorTailLabel,
    FullDivideLabel,
    FullDividePostLabel,
    FullInputLabel,
    ClosedAccInstallLabel,
    FullLoadFinishLabel,
    FullLoadLabel,
    ClosedMulLabel,
    FullMulFinishLabel,
    FullMulLabel,
    FullPrependLabel,
    StorePrependTailLabel,
    FullStoreLabel,
    FullSubtractCoreLabel,
    SubtractInstallPhaseLabel,
    FullSubtractTailLabel,
    FullSubtractLabel,
    ClosedZipLabel,
    FullZipPhaseLabel,
    IndirectTransferLabel,
    IndirectOperandLabel,
    InputWidthLabel,
    RamInterpreterLabel,
    LengthPrefixLabel,
    LoadInstructionTailLabel,
    LoadInstructionLabel,
    MulInstructionTailLabel,
    MulInstructionLabel,
    MulInstallLabel,
    MulClearLabel,
    MulReverseLabel,
    MulArithmeticLabel,
    MulZeroLabel,
    MulPipelineLabel,
    QueryTransferTail,
    QueryTransferLabel,
    ReadTailLabel,
    ReadInstructionLabel,
    RestoreComparedTailLabel,
    RestoreComparedLabel,
    FullShiftLabel,
    ShiftInstructionLabel,
    ShiftRoundFinalLabel,
    ShiftLeftRoundTailLabel,
    ShiftLeftRoundLabel,
    ShiftRightRoundLabel,
    StoreIndInstructionLabel,
    StoreInstructionTailLabel,
    StoreInstructionLabel,
    SubtractInstructionTailLabel,
    SubtractInstructionLabel,
    CountIncrementLabel,
    UnifiedCleanFinish,
    UnifiedCleanAfter,
    UnifiedCleanTail,
    UnifiedCleanLookupLabel,
    UnifiedLookupTail,
    UnifiedLookupLabel,
    WriteAfterLabel,
    WriteMove2Label,
    WriteMove1Label,
    WriteTailLabel,
    WriteInstructionLabel,
    ZipInstructionTailLabel,
    ZipInstructionLabel,
    ZipFinishLabel,
    ZipTailLabel,
    ZipPipelineLabel,
    Nat.card_sum, Nat.card_unique, Nat.reduceEqDiff, ↓reduceIte] <;> omega

theorem local_card_le (k : Fin 11) (o : Op) (R : Type) [Fintype R] :
    Fintype.card (LocalFamily k o R) ≤ localConstant + Fintype.card R := by
  have hOuter := Finset.single_le_sum
    (f := fun k : Fin 11 => ∑ j : Fin 3, Fintype.card (LocalFamily k (flavor j) Unit))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hInner := Finset.single_le_sum
    (f := fun j : Fin 3 => Fintype.card (LocalFamily k (flavor j) Unit))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (operandFlavor o))
  have hAffine := local_card_affine k o R
  dsimp [localConstant]
  omega

/-- Derived finite types are replaced by this explicit disjoint constructor
shape solely for the cardinality calculation. -/
abbrev LabelShape (p : Program) (N : ℕ) :=
  BoundedPC p ⊕
  (Σ pc : BoundedPC p, Σ a : Fin (N+1),
    LocalCode (ReadInstructionLabel a.val (BoundedPC p ⊕ Unit))) ⊕
  (Σ pc : BoundedPC p, Σ o : BoundedOp N, LocalCode (WriteInstructionLabel o.toOp (BoundedPC p))) ⊕
  (Σ pc : BoundedPC p, Σ o : BoundedOp N, LocalCode (LoadInstructionLabel o.toOp (BoundedPC p))) ⊕
  (Σ pc : BoundedPC p, Σ a : Fin (N+1), LocalCode (StoreInstructionLabel a.val (BoundedPC p))) ⊕
  (Σ pc : BoundedPC p, Σ a : Fin (N+1), LocalCode (StoreIndInstructionLabel a.val (BoundedPC p))) ⊕
  (Σ pc : BoundedPC p, Σ o : BoundedOp N, LocalCode (AddInstructionLabel o.toOp (BoundedPC p))) ⊕
  (Σ pc : BoundedPC p, Σ o : BoundedOp N, LocalCode (SubtractInstructionLabel o.toOp (BoundedPC p))) ⊕
  (Σ pc : BoundedPC p, Σ o : BoundedOp N, LocalCode (MulInstructionLabel o.toOp (BoundedPC p))) ⊕
  (Σ pc : BoundedPC p, Σ o : BoundedOp N, LocalCode (DivideInstructionTotalLabel o.toOp (BoundedPC p))) ⊕
  (Σ pc : BoundedPC p, Σ kind : BitwiseKind, Σ o : BoundedOp N,
    LocalCode (ZipInstructionLabel o.toOp (BoundedPC p))) ⊕
  (Σ pc : BoundedPC p, Σ b : Bool, Σ o : BoundedOp N,
    LocalCode (ShiftInstructionLabel o.toOp (BoundedPC p))) ⊕
  ControlDispatchLabel p

noncomputable def labelEquiv (p : Program) (N : ℕ) :
    FiniteInterpreterLabel p N ≃ LabelShape p N where
  toFun
    | .fetch pc => .inl pc
    | .read pc a code => .inr (.inl ⟨pc,a,code⟩)
    | .write pc o code => .inr (.inr (.inl ⟨pc,o,code⟩))
    | .load pc o code => .inr (.inr (.inr (.inl ⟨pc,o,code⟩)))
    | .store pc a code => .inr (.inr (.inr (.inr (.inl ⟨pc,a,code⟩))))
    | .storeInd pc a code => .inr (.inr (.inr (.inr (.inr (.inl ⟨pc,a,code⟩)))))
    | .add pc o code => .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨pc,o,code⟩))))))
    | .sub pc o code => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨pc,o,code⟩)))))))
    | .mul pc o code => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨pc,o,code⟩))))))))
    | .div pc o code => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨pc,o,code⟩)))))))))
    | .bitwise pc k o code => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨pc,k,o,code⟩))))))))))
    | .shift pc b o code => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨pc,b,o,code⟩)))))))))))
    | .control label => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (label))))))))))))
  invFun
    | .inl pc => .fetch pc
    | .inr (.inl ⟨pc,a,code⟩) => .read pc a code
    | .inr (.inr (.inl ⟨pc,o,code⟩)) => .write pc o code
    | .inr (.inr (.inr (.inl ⟨pc,o,code⟩))) => .load pc o code
    | .inr (.inr (.inr (.inr (.inl ⟨pc,a,code⟩)))) => .store pc a code
    | .inr (.inr (.inr (.inr (.inr (.inl ⟨pc,a,code⟩))))) => .storeInd pc a code
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨pc,o,code⟩)))))) => .add pc o code
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨pc,o,code⟩))))))) => .sub pc o code
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨pc,o,code⟩)))))))) => .mul pc o code
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨pc,o,code⟩))))))))) => .div pc o code
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨pc,k,o,code⟩)))))))))) => .bitwise pc k o code
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨pc,b,o,code⟩))))))))))) => .shift pc b o code
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (label)))))))))))) => .control label
  left_inv := by intro label; cases label <;> rfl
  right_inv := by
    rintro (pc | ⟨pc,a,code⟩ | ⟨pc,o,code⟩ | ⟨pc,o,code⟩ | ⟨pc,a,code⟩ | ⟨pc,a,code⟩ | ⟨pc,o,code⟩ | ⟨pc,o,code⟩ | ⟨pc,o,code⟩ | ⟨pc,o,code⟩ | ⟨pc,k,o,code⟩ | ⟨pc,b,o,code⟩ | label) <;> rfl

private def boundedOpEquiv (N : ℕ) : BoundedOp N ≃ Fin (N+1) ⊕ Fin (N+1) ⊕ Fin (N+1) where
  toFun | .lit a => .inl a | .mem a => .inr (.inl a) | .ind a => .inr (.inr a)
  invFun | .inl a => .lit a | .inr (.inl a) => .mem a | .inr (.inr a) => .ind a
  left_inv := by intro o; cases o <;> rfl
  right_inv := by rintro (a | a | a) <;> rfl

@[simp] theorem boundedOp_card (N : ℕ) : Fintype.card (BoundedOp N) = 3*(N+1) := by
  rw [Fintype.card_congr (boundedOpEquiv N)]
  simp only [Fintype.card_sum,Fintype.card_fin]
  omega

private def controlEquiv (p : Program) : ControlDispatchLabel p ≃
    BoundedPC p ⊕ (BoundedPC p × BoundedPC p × Bool) ⊕
    (BoundedPC p × BoundedPC p × Bool) ⊕ (BoundedPC p × InstrClass) ⊕ Unit where
  toFun
    | .fetch pc => .inl pc
    | .scanAccumulator pc q b => .inr (.inl (pc,q,b))
    | .restoreAccumulator pc q b => .inr (.inr (.inl (pc,q,b)))
    | .data pc k => .inr (.inr (.inr (.inl (pc,k))))
    | .stopped => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl pc => .fetch pc
    | .inr (.inl (pc,q,b)) => .scanAccumulator pc q b
    | .inr (.inr (.inl (pc,q,b))) => .restoreAccumulator pc q b
    | .inr (.inr (.inr (.inl (pc,k)))) => .data pc k
    | .inr (.inr (.inr (.inr ()))) => .stopped
  left_inv := by intro label; cases label <;> rfl
  right_inv := by rintro (pc | ⟨pc,q,b⟩ | ⟨pc,q,b⟩ | ⟨pc,k⟩ | ⟨⟩) <;> rfl

@[simp] theorem control_card (p : Program) :
    Fintype.card (ControlDispatchLabel p) =
      (p.length+1) + 4*(p.length+1)^2 +
        (p.length+1)*Fintype.card InstrClass + 1 := by
  rw [Fintype.card_congr (controlEquiv p)]
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_unit,
    BoundedPC,Fintype.card_fin]
  ring

/-- Absolute family constant for the actual finite global interpreter. -/
noncomputable def labelConstant : ℕ :=
  1000*(localConstant + Fintype.card BitwiseKind + Fintype.card InstrClass +
    Fintype.card OutputAdapterLabel + 1)^2

theorem interpreter_card_le (p : Program) (N : ℕ) :
    Fintype.card (FiniteInterpreterLabel p N) ≤
      labelConstant*(p.length+N+2)^4 := by
  classical
  let S := p.length+N+2
  have hS : 1≤S := by dsimp [S]; omega
  have hP : p.length+1≤S := by dsimp [S]; omega
  have hN : N+1≤S := by dsimp [S]; omega
  have hLocal (k : Fin 11) (o : Op) :
      Fintype.card (LocalFamily k o (BoundedPC p)) ≤ (localConstant+1)*S := by
    apply (local_card_le k o _).trans
    simp only [BoundedPC,Fintype.card_fin]
    nlinarith
  have hRead (a : Fin (N+1)) :
      Fintype.card (ReadInstructionLabel a.val (BoundedPC p ⊕ Unit)) ≤
        (localConstant+2)*S := by
    have hCard : Fintype.card (LocalFamily (0 : Fin 11) (.lit a.val)
        (BoundedPC p ⊕ Unit)) =
        Fintype.card (ReadInstructionLabel a.val (BoundedPC p ⊕ Unit)) :=
      Fintype.card_congr (show LocalFamily (0 : Fin 11) (.lit a.val)
        (BoundedPC p ⊕ Unit) ≃ ReadInstructionLabel a.val (BoundedPC p ⊕ Unit)
        from Equiv.refl _)
    have h := local_card_le (0 : Fin 11) (.lit a.val) (BoundedPC p ⊕ Unit)
    rw [hCard] at h
    simp only [BoundedPC, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_unit] at h
    nlinarith
  have hAddress (k : Fin 11) :
      (∑ _ : BoundedPC p, ∑ a : Fin (N+1),
        Fintype.card (LocalFamily k (.lit a.val) (BoundedPC p))) ≤
      (localConstant+2)*S^3 := by
    calc
      _ ≤ ∑ _ : BoundedPC p, ∑ _ : Fin (N+1), (localConstant+2)*S := by
        gcongr
        exact (hLocal _ _).trans (by nlinarith)
      _ = (p.length+1)*(N+1)*((localConstant+2)*S) := by
        simp [BoundedPC] <;> ring
      _ ≤ S*S*((localConstant+2)*S) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hP hN)
      _ = (localConstant+2)*S^3 := by ring
  have hOperand (k : Fin 11) :
      (∑ _ : BoundedPC p, ∑ o : BoundedOp N,
        Fintype.card (LocalFamily k o.toOp (BoundedPC p))) ≤
      3*(localConstant+2)*S^3 := by
    calc
      _ ≤ ∑ _ : BoundedPC p, ∑ _ : BoundedOp N, (localConstant+2)*S := by
        gcongr
        exact (hLocal _ _).trans (by nlinarith)
      _ = (p.length+1)*(3*(N+1))*((localConstant+2)*S) := by
        simp [BoundedPC] <;> ring
      _ ≤ S*(3*S)*((localConstant+2)*S) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hP (Nat.mul_le_mul_left 3 hN))
      _ = 3*(localConstant+2)*S^3 := by ring
  rw [Fintype.card_congr (labelEquiv p N)]
  simp only [LabelShape,Fintype.card_sum,Fintype.card_sigma,LocalCode,Fintype.card_fin]
  have hR : (∑ _ : BoundedPC p, ∑ a : Fin (N+1),
      Fintype.card (ReadInstructionLabel a.val (BoundedPC p ⊕ Unit))) ≤
      (localConstant+2)*S^3 := by
    calc
      _ ≤ ∑ _ : BoundedPC p, ∑ _ : Fin (N+1), (localConstant+2)*S := by gcongr; exact hRead _
      _ = (p.length+1)*(N+1)*((localConstant+2)*S) := by
        simp only [Finset.sum_const,Fintype.card_fin,BoundedPC,Finset.card_univ,
          smul_eq_mul]
        ring
      _ ≤ S*S*((localConstant+2)*S) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hP hN)
      _ = (localConstant+2)*S^3 := by ring
  -- Keep the constructor-family sums intact: a general simp would turn
  -- the outer program-counter sum into a product before the next bound.
  have h1 : (∑ _ : BoundedPC p, ∑ o : BoundedOp N,
      Fintype.card (WriteInstructionLabel o.toOp (BoundedPC p))) ≤
      3*(localConstant+2)*S^3 := by
    have hCard (o : BoundedOp N) :
        Fintype.card (LocalFamily (1 : Fin 11) o.toOp (BoundedPC p)) =
          Fintype.card (WriteInstructionLabel o.toOp (BoundedPC p)) :=
      Fintype.card_congr (show LocalFamily (1 : Fin 11) o.toOp
        (BoundedPC p) ≃ WriteInstructionLabel o.toOp (BoundedPC p) from Equiv.refl _)
    simpa only [hCard] using hOperand 1
  have h2 : (∑ _ : BoundedPC p, ∑ o : BoundedOp N,
      Fintype.card (LoadInstructionLabel o.toOp (BoundedPC p))) ≤
      3*(localConstant+2)*S^3 := by
    have hCard (o : BoundedOp N) :
        Fintype.card (LocalFamily (2 : Fin 11) o.toOp (BoundedPC p)) =
          Fintype.card (LoadInstructionLabel o.toOp (BoundedPC p)) :=
      Fintype.card_congr (show LocalFamily (2 : Fin 11) o.toOp
        (BoundedPC p) ≃ LoadInstructionLabel o.toOp (BoundedPC p) from Equiv.refl _)
    simpa only [hCard] using hOperand 2
  have h3 : (∑ _ : BoundedPC p, ∑ a : Fin (N+1),
      Fintype.card (StoreInstructionLabel a.val (BoundedPC p))) ≤
      (localConstant+2)*S^3 := by
    have hCard (a : Fin (N+1)) :
        Fintype.card (LocalFamily (3 : Fin 11) (.lit a.val) (BoundedPC p)) =
          Fintype.card (StoreInstructionLabel a.val (BoundedPC p)) :=
      Fintype.card_congr (show LocalFamily (3 : Fin 11) (.lit a.val)
        (BoundedPC p) ≃ StoreInstructionLabel a.val (BoundedPC p) from Equiv.refl _)
    simpa only [hCard] using hAddress 3
  have h4 : (∑ _ : BoundedPC p, ∑ a : Fin (N+1),
      Fintype.card (StoreIndInstructionLabel a.val (BoundedPC p))) ≤
      (localConstant+2)*S^3 := by
    have hCard (a : Fin (N+1)) :
        Fintype.card (LocalFamily (4 : Fin 11) (.lit a.val) (BoundedPC p)) =
          Fintype.card (StoreIndInstructionLabel a.val (BoundedPC p)) :=
      Fintype.card_congr (show LocalFamily (4 : Fin 11) (.lit a.val)
        (BoundedPC p) ≃ StoreIndInstructionLabel a.val (BoundedPC p) from Equiv.refl _)
    simpa only [hCard] using hAddress 4
  have h5 : (∑ _ : BoundedPC p, ∑ o : BoundedOp N,
      Fintype.card (AddInstructionLabel o.toOp (BoundedPC p))) ≤
      3*(localConstant+2)*S^3 := by
    have hCard (o : BoundedOp N) :
        Fintype.card (LocalFamily (5 : Fin 11) o.toOp (BoundedPC p)) =
          Fintype.card (AddInstructionLabel o.toOp (BoundedPC p)) :=
      Fintype.card_congr (show LocalFamily (5 : Fin 11) o.toOp
        (BoundedPC p) ≃ AddInstructionLabel o.toOp (BoundedPC p) from Equiv.refl _)
    simpa only [hCard] using hOperand 5
  have h6 : (∑ _ : BoundedPC p, ∑ o : BoundedOp N,
      Fintype.card (SubtractInstructionLabel o.toOp (BoundedPC p))) ≤
      3*(localConstant+2)*S^3 := by
    have hCard (o : BoundedOp N) :
        Fintype.card (LocalFamily (6 : Fin 11) o.toOp (BoundedPC p)) =
          Fintype.card (SubtractInstructionLabel o.toOp (BoundedPC p)) :=
      Fintype.card_congr (show LocalFamily (6 : Fin 11) o.toOp
        (BoundedPC p) ≃ SubtractInstructionLabel o.toOp (BoundedPC p) from Equiv.refl _)
    simpa only [hCard] using hOperand 6
  have h7 : (∑ _ : BoundedPC p, ∑ o : BoundedOp N,
      Fintype.card (MulInstructionLabel o.toOp (BoundedPC p))) ≤
      3*(localConstant+2)*S^3 := by
    have hCard (o : BoundedOp N) :
        Fintype.card (LocalFamily (7 : Fin 11) o.toOp (BoundedPC p)) =
          Fintype.card (MulInstructionLabel o.toOp (BoundedPC p)) :=
      Fintype.card_congr (show LocalFamily (7 : Fin 11) o.toOp
        (BoundedPC p) ≃ MulInstructionLabel o.toOp (BoundedPC p) from Equiv.refl _)
    simpa only [hCard] using hOperand 7
  have h8 : (∑ _ : BoundedPC p, ∑ o : BoundedOp N,
      Fintype.card (DivideInstructionTotalLabel o.toOp (BoundedPC p))) ≤
      3*(localConstant+2)*S^3 := by
    have hCard (o : BoundedOp N) :
        Fintype.card (LocalFamily (8 : Fin 11) o.toOp (BoundedPC p)) =
          Fintype.card (DivideInstructionTotalLabel o.toOp (BoundedPC p)) :=
      Fintype.card_congr (show LocalFamily (8 : Fin 11) o.toOp
        (BoundedPC p) ≃ DivideInstructionTotalLabel o.toOp (BoundedPC p) from Equiv.refl _)
    simpa only [hCard] using hOperand 8
  have h9 : (∑ _ : BoundedPC p, ∑ o : BoundedOp N,
      Fintype.card (ZipInstructionLabel o.toOp (BoundedPC p))) ≤
      3*(localConstant+2)*S^3 := by
    have hCard (o : BoundedOp N) :
        Fintype.card (LocalFamily (9 : Fin 11) o.toOp (BoundedPC p)) =
          Fintype.card (ZipInstructionLabel o.toOp (BoundedPC p)) :=
      Fintype.card_congr (show LocalFamily (9 : Fin 11) o.toOp
        (BoundedPC p) ≃ ZipInstructionLabel o.toOp (BoundedPC p) from Equiv.refl _)
    simpa only [hCard] using hOperand 9
  have h10 : (∑ _ : BoundedPC p, ∑ o : BoundedOp N,
      Fintype.card (ShiftInstructionLabel o.toOp (BoundedPC p))) ≤
      3*(localConstant+2)*S^3 := by
    have hCard (o : BoundedOp N) :
        Fintype.card (LocalFamily (10 : Fin 11) o.toOp (BoundedPC p)) =
          Fintype.card (ShiftInstructionLabel o.toOp (BoundedPC p)) :=
      Fintype.card_congr (show LocalFamily (10 : Fin 11) o.toOp
        (BoundedPC p) ≃ ShiftInstructionLabel o.toOp (BoundedPC p) from Equiv.refl _)
    simpa only [hCard] using hOperand 10
  have hBit : (∑ _ : BoundedPC p, ∑ _ : BitwiseKind, ∑ o : BoundedOp N,
      Fintype.card (ZipInstructionLabel o.toOp (BoundedPC p))) ≤
      Fintype.card BitwiseKind*(3*(localConstant+2)*S^3) := by
    rw [Finset.sum_comm]
    calc
      (∑ _ : BitwiseKind, ∑ _ : BoundedPC p, ∑ o : BoundedOp N,
          Fintype.card (ZipInstructionLabel o.toOp (BoundedPC p))) ≤
          ∑ _ : BitwiseKind, 3*(localConstant+2)*S^3 :=
        Finset.sum_le_sum (fun _ _ => h9)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hShift : (∑ _ : BoundedPC p, ∑ _ : Bool, ∑ o : BoundedOp N,
      Fintype.card (ShiftInstructionLabel o.toOp (BoundedPC p))) ≤
      2*(3*(localConstant+2)*S^3) := by
    rw [Finset.sum_comm]
    calc
      (∑ _ : Bool, ∑ _ : BoundedPC p, ∑ o : BoundedOp N,
          Fintype.card (ShiftInstructionLabel o.toOp (BoundedPC p))) ≤
          ∑ _ : Bool, 3*(localConstant+2)*S^3 :=
        Finset.sum_le_sum (fun _ _ => h10)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Fintype.card_bool]
  have hPower : S^3 ≤ S^4 := Nat.pow_le_pow_right hS (by decide)
  have hLinearPower : S ≤ S^4 := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right hS (show 1 ≤ 4 by decide))
  have hSquarePower : S^2 ≤ S^4 := Nat.pow_le_pow_right hS (by decide)
  have hP4 : p.length+1 ≤ S^4 := hP.trans hLinearPower
  have hPP4 : (p.length+1)^2 ≤ S^4 :=
    (Nat.pow_le_pow_left hP 2).trans hSquarePower
  have hOne4 : 1 ≤ S^4 := hS.trans hLinearPower
  have hControl :
      2*(p.length+1) + 4*(p.length+1)^2 +
        (p.length+1)*Fintype.card InstrClass + 1 ≤
      (Fintype.card InstrClass+7)*S^4 := by
    calc
      _ ≤ 2*S^4 + 4*S^4 + S^4*Fintype.card InstrClass + S^4 :=
        add_le_add (add_le_add
          (add_le_add (Nat.mul_le_mul_left 2 hP4)
            (Nat.mul_le_mul_left 4 hPP4))
          (Nat.mul_le_mul_right (Fintype.card InstrClass) hP4)) hOne4
      _ = _ := by ring
  have hCoeff : (27+3*Fintype.card BitwiseKind)*(localConstant+2) +
      Fintype.card InstrClass+7 ≤ labelConstant := by
    let C := localConstant + Fintype.card BitwiseKind + Fintype.card InstrClass +
      Fintype.card OutputAdapterLabel + 1
    have hC : 1 ≤ C := by dsimp [C]; omega
    have hCSquare : C ≤ C^2 := by nlinarith
    have hLocalC : localConstant+2 ≤ 2*C := by dsimp [C]; omega
    have hBitC : 27+3*Fintype.card BitwiseKind ≤ 27*C := by dsimp [C]; omega
    have hInstrC : Fintype.card InstrClass+7 ≤ 7*C := by dsimp [C]; omega
    change (27+3*Fintype.card BitwiseKind)*(localConstant+2) +
      Fintype.card InstrClass+7 ≤ 1000*C^2
    calc
      _ ≤ (27*C)*(2*C)+7*C := by
        simpa only [Nat.add_assoc] using
          add_le_add (Nat.mul_le_mul hBitC hLocalC) hInstrC
      _ = 54*C^2+7*C := by ring
      _ ≤ 61*C^2 := by nlinarith
      _ ≤ 1000*C^2 := Nat.mul_le_mul_right _ (by decide)
  calc
    _ ≤ (p.length+1) + 3*((localConstant+2)*S^3) +
        6*(3*(localConstant+2)*S^3) +
        Fintype.card BitwiseKind*(3*(localConstant+2)*S^3) +
        2*(3*(localConstant+2)*S^3) + Fintype.card (ControlDispatchLabel p) := by
      omega
    _ = (2*(p.length+1) + 4*(p.length+1)^2 +
        (p.length+1)*Fintype.card InstrClass + 1) +
        (27+3*Fintype.card BitwiseKind)*(localConstant+2)*S^3 := by
      rw [control_card]
      ring
    _ ≤ (Fintype.card InstrClass+7)*S^4 +
        (27+3*Fintype.card BitwiseKind)*(localConstant+2)*S^4 :=
      add_le_add hControl (Nat.mul_le_mul_left _ hPower)
    _ = ((27+3*Fintype.card BitwiseKind)*(localConstant+2)+
        Fintype.card InstrClass+7)*S^4 := by ring
    _ ≤ labelConstant*S^4 := Nat.mul_le_mul_right _ hCoeff

end FairDivision.Optimization.UniformRamInterpreterOverhead
