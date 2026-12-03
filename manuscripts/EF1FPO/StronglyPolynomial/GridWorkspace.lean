import EF1FPO.StronglyPolynomial.RuntimeWorkspace

/-! The verified grid row consumes these represented operands.  The actual
address, packet and frame conditions come from the common solver workspace. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.GridWorkspace
open OAI.Optimization.LinearProgramming RAM RAM.Callable EF1FPO.V5RamSize
open RuntimeWorkspace
open V5NativeSearchSetup (Mem)

structure Operands (J : Instance) (b : J.Agent → ℚ) (phi : ℚ)
    (c : V5Grid.Solver.Primitive J → ℚ) (ref : Mem) (C U H V W : ℕ) : Prop where
  cap : ref.data 64=C
  values : ∀ i : J.Agent, ∀ g : J.Good, ref.data (ref.index 556+i.val*J.m+g.val)=J.v i g
  raw : ∀ i : J.Agent, ∀ a : V5Grid.Index J.n,
    ref.data (ref.index 572+i.val*ref.index 576+a.val)=V5Grid.level J.n (b i) phi a
  terms : ∀ i : J.Agent, ∀ a : V5Grid.Index J.n,
    ref.data (ref.index 574+i.val*ref.index 576+a.val)=c (V5Grid.Solver.Primitive.level J i a)
  gains : ∀ (i j : J.Agent) (g : J.Good),
    ref.data (ref.index 570+(i.val*J.n+j.val)*J.m+g.val)=c (V5Grid.Solver.Primitive.gain J i j g)
  raw_width : ∀ i : J.Agent, ∀ a : V5Grid.Index J.n,
    0 ≤ V5Grid.level J.n (b i) phi a ∧ ratBits (V5Grid.level J.n (b i) phi a) ≤ V
  weight_width : ∀ i : J.Agent, ∀ g : J.Good, 0 ≤ J.v i g ∧ ratBits (J.v i g) ≤ V
  gate_width : V5CutoffRAM.width V J.m (J.n+1) ≤ W
  short_height : ∀ p, -(C : ℚ) ≤ c p ∧ c p ≤ C ∧ Height H (c p)
  leaf_height : ∀ (z : ℚ), -(C : ℚ) ≤ z → z ≤ C → Height U z → ∀ p, Height H (z+c p)
  height_to_width : 3+2*H ≤ W
  prefix_width : ∀ z ∈ ([0,1,C,2*(C : ℚ),3*(C : ℚ),3*(C : ℚ)+1,-(3*(C : ℚ)+1)] : List ℚ), ratBits z ≤ W

def rowAliases : List ℕ := [554,556,570,572,574,576,588,590,592,594]

set_option maxHeartbeats 2000000 in
theorem row_setup (J : Instance) (b : J.Agent → ℚ) (phi : ℚ)
    (c : V5Grid.Solver.Primitive J → ℚ) (C U H V W root val rho weight X B : ℕ) (s a ref : Mem)
    (physical : Placement true J.n J.m root val rho weight X s a)
    (above : 1024 ≤ factorBase root J.n) (valHigh : 64 ≤ val)
    (before : val+J.n*J.m ≤ factorBase root J.n) (budget : B ≤ X)
    (aliases : ∀ i ∈ rowAliases, ref.index i=a.index i)
    (agents : ref.index 76=J.n) (input : ref.index 104=a.index 678)
    (reply : ref.index 74=send (factorBase root J.n) (dimension true J.n J.m) J.n J.m+2*B+1+J.n)
    (words : Operands J b phi c ref C U H V W) :
      GridCell.Setup J b phi c (callback (factorBase root J.n) (dimension true J.n J.m) J.n J.m X)
        ref C U H V W := by
  let n := J.n
  let m := J.m
  let F := factorBase root n
  let D := dimension true n m
  let K := levelCount true n
  let L := callback F D n m X
  have valReg : ref.index 556=val := (aliases 556 (by decide)).trans physical.valuations
  have rawReg : ref.index 572=F+2 := (aliases 572 (by decide)).trans physical.levTrue
  have levelReg : ref.index 574=costs F D n+2 := (aliases 574 (by decide)).trans physical.levShort
  have gainReg : ref.index 570=costs F D n+2+n*K := (aliases 570 (by decide)).trans physical.gainShort
  have levels : ref.index 576=K := (aliases 576 (by decide)).trans physical.count
  have weightReg : ref.index 588=rowWeights F D n m X := (aliases 588 (by decide)).trans physical.rowWeights
  have levelsReg : ref.index 592=rowLevels F D n m X := (aliases 592 (by decide)).trans physical.rowLevels
  have marksReg : ref.index 594=rowMarks F D n m X := (aliases 594 (by decide)).trans physical.rowMarks
  have recordsReg : ref.index 590=rowRecords F D n m X := (aliases 590 (by decide)).trans physical.rowRecords
  have inputReg : ref.index 104=rowInput F D n m X := input.trans physical.rowInput
  have wideD : D=2+n*K+n*n*m := rfl
  have span : K=Fintype.card (V5Grid.Index n) := by rw [V5Grid.card_index]; unfold K levelCount; simp; ring
  have capStart : 1024 ≤ F := above
  have valEnd : val+n*m ≤ F := before
  have capEnd : F ≤ send F D n m := by unfold send edgeBase forestBase V5NativeSearchSetup.endAddr; omega
  have scaledEnd : costs F D n+D ≤ send F D n m := by
    unfold send edgeBase forestBase V5NativeSearchSetup.endAddr costs
    omega
  have recordsHigh : rowWeights F D n m X ≤ rowRecords F D n m X := by
    unfold rowRecords rowMarks rowLevels
    omega
  have weightHigh : 1024 ≤ rowWeights F D n m X := by unfold rowWeights rowInput; omega
  have lvlHigh : rowWeights F D n m X ≤ rowLevels F D n m X := by unfold rowLevels; omega
  have markHigh : rowWeights F D n m X ≤ rowMarks F D n m X := by unfold rowMarks rowLevels; omega
  have ctrl : ∀ i, L.saved i → i ≤ 728 ∧ ¬ GridCell.headerWrites i := by
    let Writes := fun i : ℕ => (360 ≤ i ∧ i ≤ 380) ∨
      i ∈ ([384,382,122,136,394,386,388,390,396,398,400,138,410,412,414,416,418,420,422,
        50,52,54,56,58,60,62,120,134,126] : List ℕ) ∨ (i < 26 ∧ i%2=0)
    letI (i : ℕ) : Decidable (Writes i) := by unfold Writes; infer_instance
    have check : savedSlots.all (fun j => decide (j ≤ 728 ∧ ¬ Writes j))=true := by decide
    intro i hi
    have hFixed : i ≤ 728 ∧ ¬ Writes i := of_decide_eq_true (List.all_eq_true.mp check i hi)
    refine ⟨hFixed.1,fun h => hFixed.2 ?_⟩
    rcases h with ⟨j,hj,rfl⟩ | h
    · left
      simp [GridCell.recordsPorts]
      omega
    · exact .inr h
  have gCards : ref.index 576=Fintype.card (V5Grid.Index n) := levels.trans span
  change GridCell.Setup J b phi c L ref C U H V W
  refine {
    dataLo := rfl
    cap := ⟨?_,words.cap⟩
    saved := ?_
    apart := ?_
    goods := (aliases 554 (by decide)).trans physical.goods
    agents := agents
    levels := gCards
    valuations := ?_
    levelFactors := ?_
    levelCosts := ?_
    gainCosts := ?_
    values := words.values
    raw := words.raw
    terms := words.terms
    gains := words.gains
    raw_width := words.raw_width
    weight_width := words.weight_width
    gate_width := words.gate_width
    short_height := words.short_height
    leaf_height := words.leaf_height
    height_to_width := words.height_to_width
    prefix_width := words.prefix_width
    requestRoom := ?_
    slabs := ?_
    recordEven := ?_ }
  · change 64 < send F D n m
    omega
  · intro i hi
    change i ∈ savedSlots
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst i <;> decide
  · intro i h
    obtain ⟨lim,apart⟩ := ctrl i h
    refine ⟨apart,?_⟩
    unfold GridCell.workspace
    rw [weightReg,levelsReg,marksReg,recordsReg]
    omega
  · unfold GridCell.ReadOnly
    rw [valReg]
    exact ⟨valHigh,valEnd.trans capEnd⟩
  · unfold GridCell.ReadOnly
    rw [rawReg,levels]
    change 64 ≤ F+2 ∧ F+2+n*K ≤ send F D n m
    unfold costs at scaledEnd
    omega
  · unfold GridCell.ReadOnly
    rw [levelReg,levels]
    change 64 ≤ costs F D n+2 ∧ costs F D n+2+n*K ≤ send F D n m
    unfold costs at *
    omega
  · unfold GridCell.ReadOnly
    rw [gainReg]
    change 64 ≤ costs F D n+2+n*K ∧ costs F D n+2+n*K+n*n*m ≤ send F D n m
    unfold costs at *
    omega
  · rw [reply,inputReg]
    change send F D n m ≤ send F D n m+2*B+1+n ∧
      send F D n m+2*B+1+n+n ≤ rowInput F D n m X
    unfold rowInput
    omega
  · rw [inputReg,weightReg,levelsReg,marksReg,recordsReg]
    change rowInput F D n m X+n ≤ rowWeights F D n m X ∧ 600 ≤ rowWeights F D n m X ∧
      rowWeights F D n m X+2*m ≤ rowLevels F D n m X ∧ rowLevels F D n m X+2*m ≤ rowMarks F D n m X ∧
      rowMarks F D n m X+2*m ≤ rowRecords F D n m X ∧ rowRecords F D n m X+6*(n*m) ≤ receive F D n m X
    refine ⟨?_, (by decide : 600 ≤ 1024).trans weightHigh, ?_, ?_, ?_, ?_⟩
    · unfold rowWeights; omega
    · unfold rowLevels; omega
    · unfold rowMarks; omega
    · unfold rowRecords; omega
    · unfold receive
      rw [Nat.mul_assoc]
      omega
  · rw [recordsReg]
    simp [rowRecords]

end EF1FPO.StronglyPolynomial.GridWorkspace
