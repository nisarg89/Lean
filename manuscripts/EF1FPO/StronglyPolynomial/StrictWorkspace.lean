import EF1FPO.StronglyPolynomial.RuntimeWorkspace
import EF1FPO.StronglyPolynomial.StrictTrialRows

/-! Supply the checked per-coordinate strict row from the common runtime arena. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace EF1FPO.StronglyPolynomial.StrictWorkspace

open OAI.Optimization.LinearProgramming RAM RAM.Callable EF1FPO.V5RamSize
open RuntimeWorkspace
open V5DecisionSystem (Primitive)
open V5NativeSearchSetup (Mem)

structure Operands (J : Instance) (d : V5DecisionAlgorithm.Input J) (q : ℚ)
    (c : Primitive J → ℚ) (ref : Mem) (C Hg W : ℕ) : Prop where
  query : ref.data (ref.index 706)=q
  cap : ref.data 64=C
  valuations : ∀ (i : J.Agent) (g : J.Good), ref.data (ref.index 556+i.val*J.m+g.val)=J.v i g
  ratios : ∀ i : J.Agent, ref.data (ref.index 558+i.val)=d.rho i
  lower : ref.data (ref.index 82)=c .floor
  upper : ref.data (ref.index 82+1)=c .ceiling
  gains : ∀ (i j : J.Agent) (g : J.Good),
    ref.data (ref.index 570+(i.val*J.n+j.val)*J.m+g.val)=c (.gain i j g)
  clipWidth : ∀ z ∈ ([0,1,C,2*(C : ℚ),3*(C : ℚ),3*(C : ℚ)+1,-(3*(C : ℚ)+1)] : List ℚ),
    ratBits z ≤ W
  gate : V5CutoffRAM.width (3+2*(Hg+Hg)) J.m 1 ≤ W
  valueHeight : ∀ i g, Height Hg (J.v i g)
  rhoHeight : ∀ i, Height Hg (d.rho i)
  queryHeight : Height Hg q
  rootWidth : 3+2*(Hg+(Hg*(J.m+1)+J.m)) ≤ W
  costBound : ∀ p, -(C:ℚ) ≤ c p ∧ c p ≤ C

def aliases : List ℕ := [554,556,558,570,576,588,590,592,594,690,706]

theorem setup (J : Instance) (d : V5DecisionAlgorithm.Input J) (q : ℚ) (c : Primitive J → ℚ)
    (C Hg W root val rho weight X B : ℕ) (s a ref : Mem)
    (placed : Placement false J.n J.m root val rho weight X s a)
    (high : 1024 ≤ factorBase root J.n) (valHigh : 64 ≤ val) (rhoHigh : 64 ≤ rho)
    (before : val+J.n*J.m ≤ factorBase root J.n) (rhoBefore : rho+J.n ≤ factorBase root J.n)
    (budget : B ≤ X) (fixed : ∀ i ∈ aliases, ref.index i=a.index i)
    (agents : ref.index 76=J.n) (input : ref.index 104=a.index 678)
    (clip : ref.index 82=costs (factorBase root J.n) (dimension false J.n J.m) J.n)
    (reply : ref.index 74=send (factorBase root J.n) (dimension false J.n J.m) J.n J.m+2*B+1+J.n)
    (word : Operands J d q c ref C Hg W) :
    let L := callback (factorBase root J.n) (dimension false J.n J.m) J.n J.m X
    StrictCell.Setup J d q c L ref C Hg W ∧ StrictTrialRows.Placement J L ref := by
  let n := J.n
  let m := J.m
  let F := factorBase root n
  let D := dimension false n m
  let L := callback F D n m X
  have fHigh : 1024 ≤ F := high
  change ref.index 74=send F D n m+2*B+1+n at reply
  have values : ref.index 556=val := (fixed _ (by decide)).trans placed.valuations
  have ratios : ref.index 558=rho := (fixed _ (by decide)).trans placed.ratios
  have nClip : ref.index 576=0 := (fixed _ (by decide)).trans placed.count
  have capP : ref.index 690=captured F D n m := (fixed _ (by decide)).trans placed.capture
  have qP : ref.index 706=captured F D n m+6 := (fixed _ (by decide)).trans placed.query
  have gP : ref.index 570=costs F D n+2 := by
    simpa [levelCount,F,D,n,m] using (fixed 570 (by decide)).trans placed.gainShort
  have wP : ref.index 588=rowWeights F D n m X := (fixed _ (by decide)).trans placed.rowWeights
  have vP : ref.index 592=rowLevels F D n m X := (fixed _ (by decide)).trans placed.rowLevels
  have mP : ref.index 594=rowMarks F D n m X := (fixed _ (by decide)).trans placed.rowMarks
  have rP : ref.index 590=rowRecords F D n m X := (fixed _ (by decide)).trans placed.rowRecords
  have inP : ref.index 104=rowInput F D n m X := input.trans placed.rowInput
  have dEq : D = 2+n*n*m := by simp [D,dimension,levelCount]
  have Fsend : F ≤ send F D n m := by unfold send edgeBase forestBase V5NativeSearchSetup.endAddr; omega
  have csend : costs F D n+D ≤ send F D n m := by
    unfold send edgeBase forestBase V5NativeSearchSetup.endAddr costs
    omega
  have capLower : F ≤ captured F D n m := by unfold captured scaled costs; omega
  have capUpper : captured F D n m+7 ≤ send F D n m := by
    unfold captured scaled costs send edgeBase forestBase V5NativeSearchSetup.endAddr
    omega
  have rowHigh : 1024 ≤ ref.index 588 := by
    rw [wP]
    unfold rowWeights rowInput
    omega
  have half : ref.index 588 ≤ ref.index 590 := by
    rw [wP,rP]
    unfold rowRecords rowMarks rowLevels
    omega
  have wall : L.send ≤ ref.index 104 ∧ ref.index 104+J.n ≤ ref.index 588 ∧ 600 ≤ ref.index 588 ∧
      ref.index 588+2*J.m ≤ ref.index 592 ∧ ref.index 592+2*J.m ≤ ref.index 594 ∧
      ref.index 594+2*J.m ≤ ref.index 590 ∧ ref.index 590+6*(J.n*J.m) ≤ L.recv := by
    rw [inP,wP,vP,mP,rP]
    change send F D n m ≤ rowInput F D n m X ∧
      rowInput F D n m X+n ≤ rowWeights F D n m X ∧ 600 ≤ rowWeights F D n m X ∧
      rowWeights F D n m X+2*m ≤ rowLevels F D n m X ∧
      rowLevels F D n m X+2*m ≤ rowMarks F D n m X ∧
      rowMarks F D n m X+2*m ≤ rowRecords F D n m X ∧
      rowRecords F D n m X+6*(n*m) ≤ receive F D n m X
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · unfold rowInput; omega
    · unfold rowWeights; omega
    · rw [wP] at rowHigh; omega
    · unfold rowLevels; omega
    · unfold rowMarks; omega
    · unfold rowRecords; omega
    · unfold receive; rw [Nat.mul_assoc]; omega
  have holds : ∀ i ∈ ([74,76,104,554,556,570,572,574,576,588,590,592,594] : List ℕ), L.saved i := by
    intro i h
    change i ∈ savedSlots
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have extra : ∀ i ∈ StrictCell.extraReads, L.saved i := by
    intro i h
    change i ∈ savedSlots
    simp only [StrictCell.extraReads,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have scaleLo : 64 ≤ costs F D n := by unfold costs; omega
  have capLo : 65 ≤ ref.index 690 := by rw [capP]; omega
  have capHi : ref.index 690 < L.send := by change ref.index 690 < send F D n m; rw [capP]; omega
  have scalePos : 64 < L.send := by change 64 < send F D n m; omega
  have dense : DenseRowSetup.Setup J (fun i j g => c (.gain i j g)) L ref W := by
    refine ⟨rfl,holds,(fixed _ (by decide)).trans placed.goods,agents,?_,?_,
      word.valuations,word.gains,word.clipWidth _ (by simp),word.clipWidth _ (by simp),wall,?_⟩
    · unfold GridCell.ReadOnly
      rw [values]
      exact ⟨valHigh,before.trans Fsend⟩
    · unfold GridCell.ReadOnly
      rw [gP]
      change 64 ≤ costs F D n+2 ∧ costs F D n+2+n*n*m ≤ send F D n m
      have gainBound : costs F D n+2+n*n*m ≤ send F D n m := by
        calc
          costs F D n+2+n*n*m = costs F D n+D := by omega
          _ ≤ send F D n m := csend
      exact ⟨scaleLo.trans (by omega),gainBound⟩
    · rw [rP]
      simp [rowRecords]
  refine ⟨⟨rowHigh,dense,extra,nClip,?_,word.query,?_,word.ratios,?_,word.lower,word.upper,
    ⟨scalePos,word.cap⟩,?_,word.clipWidth,word.gate,word.valueHeight,word.rhoHeight,
    word.queryHeight,word.rootWidth,word.costBound⟩,?_⟩
  · unfold GridCell.ReadOnly
    rw [qP]
    exact ⟨by omega,capUpper⟩
  · unfold GridCell.ReadOnly
    rw [ratios]
    exact ⟨rhoHigh,rhoBefore.trans Fsend⟩
  · unfold GridCell.ReadOnly
    rw [clip]
    exact ⟨scaleLo,(Nat.add_le_add_left (by rw [dEq]; omega : 2 ≤ D) _).trans csend⟩
  · unfold GridCell.ReadOnly
    change 64 ≤ ref.index 690 ∧ ref.index 690+1 ≤ send F D n m
    rw [capP]
    omega
  · refine ⟨rfl,capHi,capLo,?_,?_,wall.1,wall.2.1,rowHigh,half,?_⟩
    · rw [reply]; change send F D n m ≤ _; omega
    · rw [reply,inP]; unfold rowInput; omega
    · intro j hj h₆ h₈
      let Bad (i : ℕ) := (360 ≤ i ∧ i ≤ 380) ∨ GridCell.StageWrites i ∨
        i ∈ ([396,398,400] : List ℕ) ∨ i ∈ StrictStage.indexWrites
      letI (i : ℕ) : Decidable (Bad i) := by unfold Bad; infer_instance
      have pass : savedSlots.all (fun j => decide (j≤728 ∧ ¬Bad j))=true := by decide
      obtain ⟨lim,avoid⟩ := of_decide_eq_true (List.all_eq_true.mp pass j hj)
      refine ⟨?_,by omega,.inr (.inl (by omega))⟩
      rintro (stage|simple|record|strict)
      · exact avoid (.inr (.inl stage))
      · apply avoid
        refine .inr (.inr (.inl ?_))
        simp at simple ⊢
        tauto
      · apply avoid
        left
        obtain ⟨k,hk,eq⟩ := record
        change j=360+2*k at eq
        omega
      · exact avoid (.inr (.inr (.inr strict)))

end EF1FPO.StronglyPolynomial.StrictWorkspace
