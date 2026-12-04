import AdditamentCore.Proofs.Computation.MemoryUpdate

/-! Exact preparation passes in the voting RAM. -/

set_option autoImplicit false

namespace AdditamentPB.SearchRAM

open OAI.Optimization.LinearProgramming

variable {n m : ℕ} {E : RationalElection n m} {q δ : ℚ}
variable {S : RationalSearchState n m} {s : RAM.Memory ℚ}

structure TargetRowAddress (mem : RAM.Memory ℚ) (i : Fin n) (d : Fin m) : Prop where
  utility : mem.index Address.utilityRow = mem.index Address.utilityBase+i.val*m
  amount : mem.index Address.amountRow = mem.index Address.amountBase+i.val*m
  offset : mem.index Address.targetOffset = d.val
  selected : mem.index Address.targetSelected = mem.index Address.selectedBase+d.val

def TargetClipArithmetic (P : ℚ → Prop) (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (i : Fin n) (d : Fin m) : Prop :=
  (∀ v : RAM.Memory ℚ, EncodedSearchState E q δ { S with selected := S.selected.erase d } v →
    TargetRowAddress v i d → v.data ClipRAM.Scalar.reserve = E.utility i d →
    ClipRAM.ClipArithmetic P (rowClipMemory v) m) ∧
  P (E.utility i d * rationalTargetRate E S d i)

abbrev targetScaleIndex (a : ℕ) : Prop :=
  (40 ≤ a ∧ a ≤ 50) ∨
    a = Address.utilityTarget ∨ a = Address.amountTarget ∨ a = Address.offsetCounter

private theorem EncodedSearchState.preserveScratch {t : RAM.Memory ℚ}
    (h : EncodedSearchState E q δ S s)
    (hIndex : ∀ a, a ≤ 1 ∨ 80 ≤ a ∧ a ≤ 83 → t.index a = s.index a)
    (hData : ∀ a, (56 ≤ a ∧ a ≤ 64) ∨ a = Scalar.halfDelta ∨ 106 < a → t.data a = s.data a) :
    EncodedSearchState E q δ S t := by
  apply h.frame
  · intro a ha
    apply hData
    simp only [encodedScalars,List.mem_cons,List.not_mem_nil,or_false,Scalar.zero,Scalar.one,
      Scalar.voters,Scalar.candidates,Scalar.budget,Scalar.q,Scalar.delta,Scalar.halfDelta,Scalar.phantom] at ha
    unfold Scalar.halfDelta
    omega
  · intro a ha
    apply hIndex
    simp only [encodedPointers,List.mem_cons,List.not_mem_nil,or_false,Address.voters,Address.candidates,
      Address.costBase,Address.utilityBase,Address.selectedBase,Address.amountBase] at ha
    omega

private theorem TargetRowAddress.frame {t : RAM.Memory ℚ} {i : Fin n} {d : Fin m}
    (h : TargetRowAddress s i d) (he : ∀ a, ¬ targetScaleIndex a → t.index a = s.index a) :
    TargetRowAddress t i d := by
  constructor
  · rw [he _ (by decide),he _ (by decide),h.utility]
  · rw [he _ (by decide),he _ (by decide),h.amount]
  · rw [he _ (by decide),h.offset]
  · rw [he _ (by decide),he _ (by decide),h.selected]

private theorem frame_of_putTargetScalars (a : ℕ)
    (ha : (56 ≤ a ∧ a ≤ 64) ∨ a = Scalar.halfDelta ∨ 106<a) :
    a ≠ Scalar.targetUtility ∧ a ≠ Scalar.targetAmount ∧ a ≠ ClipRAM.Scalar.reserve := by
  unfold Scalar.targetUtility Scalar.targetAmount ClipRAM.Scalar.reserve Scalar.halfDelta at *
  omega

/-- Compute the target payment by temporarily removing the target from the mask. -/
theorem rowTargetScale_correct (P : ℚ → Prop) (i : Fin n) (d : Fin m)
    (hS : EncodedSearchState E q δ S s) (hs : s.AllData P) (hd : d ∈ S.selected)
    (hAddr : TargetRowAddress s i d) (hArith : TargetClipArithmetic P E q δ S i d) :
    ∃ t k, k ≤ m*(16*m+31)+31 ∧ RAM.Block.Eval (RAM.Memory.AllData P) rowTargetScale s k t ∧
      EncodedSearchState E q δ S t ∧ t.data Scalar.targetUtility = E.utility i d ∧
      t.data Scalar.targetAmount = E.utility i d * rationalTargetRate E S d i ∧
      (0 < E.utility i d → t.data ClipRAM.Scalar.result = rationalTargetRate E S d i) ∧
      TargetRowAddress t i d ∧
      t.index Address.amountTarget = t.index Address.amountRow+d.val ∧
      (∀ a, ¬ targetScaleIndex a → t.index a = s.index a) ∧
      (∀ a, 55 < a → a ≠ Scalar.targetUtility → a ≠ Scalar.targetAmount → t.data a = s.data a) := by
  let x := E.utility i d
  let Mask := s.index Address.selectedBase+d.val
  let Safe := RAM.Memory.AllData P
  have hZeroP : P 0 := hS.zero ▸ hs _
  have hOneP : P 1 := hS.one ▸ hs _
  have hXP : P x := by
    dsimp [x]
    rw [← hS.utilities i d]
    exact hs _
  have hMaskHigh : 106 < Mask := by dsimp [Mask]; rw [hS.selectedBase]; unfold stagedInputBase; omega
  obtain ⟨a,eA,haU,haPay,haD,haI⟩ := rowTargetPointers_correct P s d.val hs hAddr.offset
  have haFrame (r : ℕ) (hr : ¬ targetScaleIndex r) : a.index r = s.index r := by
    apply haI <;> intro he <;> subst r <;> exact hr (by decide)
  have haAddr := hAddr.frame haFrame
  have haAmount : a.index Address.amountTarget = a.index Address.amountRow+d.val := by
    rw [haPay,haFrame _ (by decide)]
  have haX : a.data (a.index Address.utilityTarget) = x := by
    rw [haU,haD,hAddr.utility]
    exact hS.utilities i d
  let b := a.putData Scalar.targetUtility x
  have hbS : Safe b := eA.safe_end.putData _ hXP
  have eB : RAM.Block.Eval Safe (.op (.load Scalar.targetUtility Address.utilityTarget)) a 1 b := by
    simpa only [haX] using RAM.Block.Eval.op_load a Scalar.targetUtility Address.utilityTarget
      eA.safe_end (haX.symm ▸ hbS)
  have hbPreserve : EncodedSearchState E q δ S b := hS.preserveScratch
    (fun r hr => haFrame r (by
      unfold targetScaleIndex Address.utilityTarget Address.amountTarget Address.offsetCounter
      omega))
    (fun r hr => by
      rw [show b.data r = a.data r from RAM.Memory.putData_ne _ (frame_of_putTargetScalars _ hr).1 _,haD])
  have hbAddr : TargetRowAddress b i d := haAddr.frame (fun _ _ => rfl)
  have hbAmtPtr : b.index Address.amountTarget = b.index Address.amountRow+d.val := haAmount
  have hbVal : b.data Scalar.targetUtility = x := by simp [b]
  by_cases hx : 0 < x
  · have hbTrue : (RAM.Cond.scalarLT Scalar.zero Scalar.targetUtility).test b = true := by
      simp [RAM.Cond.test,hbPreserve.zero,hbVal,hx]
    let c := b.putData ClipRAM.Scalar.reserve x
    have hcS : Safe c := hbS.putData _ hXP
    have eC : RAM.Block.Eval Safe (.op (.copy ClipRAM.Scalar.reserve Scalar.targetUtility)) b 1 c := by
      simpa only [hbVal] using RAM.Block.Eval.op_copy b ClipRAM.Scalar.reserve Scalar.targetUtility hbS
        (hbVal.symm ▸ hcS)
    have hcEnc : EncodedSearchState E q δ S c := hbPreserve.preserveScratch
      (fun _ _ => rfl) (fun r hr => RAM.Memory.putData_ne _ (frame_of_putTargetScalars _ hr).2.2 _)
    let u := c.putData Mask 0
    have huS : Safe u := hcS.putData _ hZeroP
    have hcMask : c.index Address.targetSelected = Mask := by
      change a.index Address.targetSelected = Mask
      rw [haFrame _ (by decide),hAddr.selected]
    have hcSelected : c.index Address.selectedBase+d.val = Mask := by
      change a.index Address.selectedBase+d.val = Mask
      rw [haFrame _ (by decide)]
    have eU : RAM.Block.Eval Safe (.op (.store Address.targetSelected Scalar.zero)) c 1 u := by
      rw [show u = c.putData (c.index Address.targetSelected) (c.data Scalar.zero) by rw [hcMask,hcEnc.zero]]
      exact RAM.Block.Eval.op_store c Address.targetSelected Scalar.zero hcS
        (by rw [hcMask,hcEnc.zero]; exact huS)
    have eBefore : RAM.Block.Eval Safe
        (.straight [.copy ClipRAM.Scalar.reserve Scalar.targetUtility,.store Address.targetSelected Scalar.zero])
        b 2 u := eC.seq (eU.seq (RAM.Block.Eval.skip huS))
    have huEnc : EncodedSearchState E q δ { S with selected := S.selected.erase d } u := by
      simpa only [hcSelected,Bool.false_eq_true,if_false] using hcEnc.writeSelection d false
    have huAddr : TargetRowAddress u i d := hbAddr.frame (fun _ _ => rfl)
    have huReserve : u.data ClipRAM.Scalar.reserve = x := by
      simp [u,c,show ClipRAM.Scalar.reserve ≠ Mask by unfold ClipRAM.Scalar.reserve; omega]
    obtain ⟨w,l,hl,eW,hwRate,hwEnc,hwD,hwI⟩ :=
      rowClip_correct P u i huEnc huS huAddr.utility huAddr.amount
        (huReserve.symm ▸ hx) (hArith.1 u huEnc huAddr huReserve)
    have hw : Safe w := eW.safe_end
    have hwFrame (r : ℕ) (hr : ¬ targetScaleIndex r) : w.index r = s.index r := by
      have hg : r < 40 ∨ 50 < r := by unfold targetScaleIndex at hr; omega
      exact (hwI _ hg).trans (haFrame _ hr)
    have hwAmount : w.index Address.amountTarget = w.index Address.amountRow+d.val := by
      rw [hwI _ (Or.inr (by decide)),hwFrame _ (by decide)]
      change a.index Address.amountTarget = s.index Address.amountRow+d.val
      exact haPay
    have hwAddr := hAddr.frame hwFrame
    have hwTarget : w.data Scalar.targetUtility = x := by
      rw [hwD _ (by decide)]
      have hne : Scalar.targetUtility ≠ Mask := by unfold Scalar.targetUtility; omega
      simp [u,c,b,hne,Scalar.targetUtility,ClipRAM.Scalar.reserve]
    have hwValue : w.data ClipRAM.Scalar.result = rationalTargetRate E S d i := by
      rw [hwRate,huReserve,rationalTargetRate,if_pos hx]
    let y := w.putData Scalar.targetAmount (x*rationalTargetRate E S d i)
    have hyS : Safe y := hw.putData _ hArith.2
    have hProduct : w.data Scalar.targetUtility*w.data ClipRAM.Scalar.result =
        x*rationalTargetRate E S d i := by rw [hwTarget,hwValue]
    have eY : RAM.Block.Eval Safe (.op (.mul Scalar.targetAmount Scalar.targetUtility ClipRAM.Scalar.result)) w 1 y := by
      simpa only [hProduct] using RAM.Block.Eval.op_mul w Scalar.targetAmount Scalar.targetUtility
        ClipRAM.Scalar.result hw (hProduct.symm ▸ hyS)
    have hyEnc : EncodedSearchState E q δ { S with selected := S.selected.erase d } y :=
      hwEnc.preserveScratch (fun _ _ => rfl)
        (fun r hr => RAM.Memory.putData_ne _ (frame_of_putTargetScalars _ hr).2.1 _)
    let t := y.putData Mask 1
    have htS : Safe t := hyS.putData _ hOneP
    have hyMask : y.index Address.targetSelected = Mask := by
      change w.index Address.targetSelected = Mask
      rw [hwFrame _ (by decide),hAddr.selected]
    have hySelected : y.index Address.selectedBase+d.val = Mask := by
      change w.index Address.selectedBase+d.val = Mask
      rw [hwFrame _ (by decide)]
    have eT : RAM.Block.Eval Safe (.op (.store Address.targetSelected Scalar.one)) y 1 t := by
      rw [show t = y.putData (y.index Address.targetSelected) (y.data Scalar.one) by rw [hyMask,hyEnc.one]]
      exact RAM.Block.Eval.op_store y Address.targetSelected Scalar.one hyS
        (by rw [hyMask,hyEnc.one]; exact htS)
    have htEnc : EncodedSearchState E q δ S t := by
      have hSet : insert d (S.selected.erase d) = S.selected := Finset.insert_erase hd
      simpa only [hySelected,Bool.coe_true,if_true,hSet] using hyEnc.writeSelection d true
    have eAfter : RAM.Block.Eval Safe
        (.straight [.mul Scalar.targetAmount Scalar.targetUtility ClipRAM.Scalar.result,
          .store Address.targetSelected Scalar.one]) w 2 t := eY.seq (eT.seq (RAM.Block.Eval.skip htS))
    have eAll := eA.seq (eB.seq (RAM.Block.Eval.branchTrue (b := .op (.const Scalar.targetAmount 0)) hbTrue
      (eBefore.seq (eW.seq eAfter))))
    have hFinal : ∀ r ≤ 106, r ≠ Scalar.targetAmount → t.data r = w.data r := by
      intro r hr hne
      have hNM : r ≠ Mask := by omega
      simp [t,y,hNM,hne]
    have hFinalAmount : t.data Scalar.targetAmount = x*rationalTargetRate E S d i := by
      have hNM : Scalar.targetAmount ≠ Mask := by unfold Scalar.targetAmount; omega
      simp [t,y,hNM]
    have hBound : (8*d.val+6)+(1+(1+(2+(l+2))+1)) ≤ m*(16*m+31)+31 := by
      have hd := d.isLt
      rw [show m*(16*m+31) = m*(16*m+23)+8*m by ring]
      omega
    refine ⟨t,_,hBound,eAll,htEnc,?_,hFinalAmount,?_,(hwAddr.frame (fun _ _ => rfl)),hwAmount,hwFrame,?_⟩
    · exact (hFinal _ (by decide) (by decide)).trans hwTarget
    · intro _
      exact (hFinal _ (by decide) (by decide)).trans hwValue
    · intro r hr hru hra
      by_cases he : r=Mask
      · subst r
        have hSVal : s.data Mask = 1 := by simpa [Mask,hd] using hS.selected d
        simp [t,hSVal]
      · rw [show t.data r = w.data r by simp [t,y,he,hra],hwD _ hr]
        simp [u,c,b,he,hru,show r ≠ ClipRAM.Scalar.reserve by unfold ClipRAM.Scalar.reserve; omega,haD]
  · have hbFalse : (RAM.Cond.scalarLT Scalar.zero Scalar.targetUtility).test b = false := by
      simp [RAM.Cond.test,hbPreserve.zero,hbVal,hx]
    let t := b.putData Scalar.targetAmount 0
    have htS : Safe t := hbS.putData _ hZeroP
    have eT := RAM.Block.Eval.op_const b Scalar.targetAmount 0 hbS htS
    have eAll := eA.seq (eB.seq (RAM.Block.Eval.branchFalse
      (a := .seq (.straight [.copy ClipRAM.Scalar.reserve Scalar.targetUtility,.store Address.targetSelected Scalar.zero])
        (.seq rowClip (.straight [.mul Scalar.targetAmount Scalar.targetUtility ClipRAM.Scalar.result,
          .store Address.targetSelected Scalar.one]))) hbFalse eT))
    have htEnc := hbPreserve.preserveScratch (t := t) (fun _ _ => rfl)
      (fun r hr => RAM.Memory.putData_ne _ (frame_of_putTargetScalars _ hr).2.1 _)
    have hBound : (8*d.val+6)+(1+(1+1)) ≤ m*(16*m+31)+31 := by
      have hd := d.isLt
      rw [Nat.mul_add]
      omega
    refine ⟨t,_,hBound,eAll,htEnc,?_,?_,fun h => (hx h).elim,(hbAddr.frame (fun _ _ => rfl)),hbAmtPtr,haFrame,?_⟩
    · simpa [t,Scalar.targetAmount,Scalar.targetUtility] using hbVal
    · simp [t,rationalTargetRate,hx,x]
    · intro r _ hr ht
      simp [t,b,hr,ht,haD]

def availableSource (E : RationalElection n m) (S : RationalSearchState n m)
    (i : Fin n) (rate : ℚ) (c : Fin m) : ℚ :=
  if c ∈ S.selected then max 0 (S.amount i c - E.utility i c * rate) else 0

def previousSources (E : RationalElection n m) (S : RationalSearchState n m)
    (i : Fin n) (rate : ℚ) (column : ℕ) : ℚ :=
  ∑ c ∈ Finset.univ.filter (fun c : Fin m => c.val < column), availableSource E S i rate c

def withdrawRow (E : RationalElection n m) (S : RationalSearchState n m)
    (i : Fin n) (rate need : ℚ) : RationalSearchState n m :=
  { S with amount := Function.update S.amount i (fun c =>
    S.amount i c - min (availableSource E S i rate c)
      (max 0 (need - previousSources E S i rate c.val))) }

def WithdrawalArithmetic (P : ℚ → Prop) (E : RationalElection n m)
    (S : RationalSearchState n m) (i : Fin n) (rate need : ℚ) : Prop :=
  ∀ c : Fin m, c ∈ S.selected →
    let unit := E.utility i c*rate
    let deficit := S.amount i c-unit
    let remaining := max 0 (need-previousSources E S i rate c.val)
    let take := min (max 0 deficit) remaining
    ∀ x ∈ [unit,deficit,max 0 deficit,take,remaining-take,S.amount i c-take], P x

private theorem putData_current (s : RAM.Memory ℚ) (a : ℕ) :
    s.putData a (s.data a) = s := by
  cases s
  simp [RAM.Memory.putData]

/-- Evaluate the exact clamp-to-zero branch. -/
theorem clampZero_eval (P : ℚ → Prop) (s : RAM.Memory ℚ) (x : ℕ)
    (hs : s.AllData P) (hz : s.data Scalar.zero = 0) :
    ∃ k ≤ 3, RAM.Block.Eval (RAM.Memory.AllData P)
      (.branch (.scalarLT x Scalar.zero) (.op (.const x 0)) .skip)
      s k (s.putData x (max 0 (s.data x))) := by
  by_cases hx : s.data x < 0
  · have htest : (RAM.Cond.scalarLT x Scalar.zero).test s = true := by simp [RAM.Cond.test,hz,hx]
    have h0 : P 0 := hz ▸ hs _
    rw [max_eq_left hx.le]
    exact ⟨3,le_rfl,RAM.Block.Eval.branchTrue htest (RAM.Block.Eval.op_const s x 0 hs (hs.putData _ h0))⟩
  · have htest : (RAM.Cond.scalarLT x Scalar.zero).test s = false := by simp [RAM.Cond.test,hz,hx]
    rw [max_eq_right (le_of_not_gt hx),putData_current]
    exact ⟨1,by decide,RAM.Block.Eval.branchFalse htest (RAM.Block.Eval.skip hs)⟩

/-- Evaluate the exact clamp-to-upper-bound branch. -/
theorem upperClamp_eval (P : ℚ → Prop) (s : RAM.Memory ℚ) (x y : ℕ)
    (hs : s.AllData P) :
    ∃ k ≤ 3, RAM.Block.Eval (RAM.Memory.AllData P)
      (.branch (.scalarLT y x) (.op (.copy x y)) .skip)
      s k (s.putData x (min (s.data x) (s.data y))) := by
  by_cases hx : s.data y < s.data x
  · have htest : (RAM.Cond.scalarLT y x).test s = true := by simp [RAM.Cond.test,hx]
    rw [min_eq_right hx.le]
    exact ⟨3,le_rfl,RAM.Block.Eval.branchTrue htest (RAM.Block.Eval.op_copy s x y hs (hs.putData _ (hs _)))⟩
  · have htest : (RAM.Cond.scalarLT y x).test s = false := by simp [RAM.Cond.test,hx]
    rw [min_eq_left (le_of_not_gt hx),putData_current]
    exact ⟨1,by decide,RAM.Block.Eval.branchFalse htest (RAM.Block.Eval.skip hs)⟩

private def sourceWithdrawal : RAM.Block :=
  .seq (.straight [.load Scalar.amount Address.amountPointer,
    .load Scalar.utility Address.utilityPointer,
    .mul Scalar.temporary Scalar.utility ClipRAM.Scalar.result,
    .sub Scalar.temporary Scalar.amount Scalar.temporary])
    (.seq (.branch (.scalarLT Scalar.temporary Scalar.zero) (.op (.const Scalar.temporary 0)) .skip)
      (.seq (.branch (.scalarLT Scalar.needed Scalar.temporary) (.op (.copy Scalar.temporary Scalar.needed)) .skip)
        (.straight [.sub Scalar.needed Scalar.needed Scalar.temporary,
          .sub Scalar.amount Scalar.amount Scalar.temporary,.store Address.amountPointer Scalar.amount])))

private def withdrawalEntry : RAM.Block :=
  .seq (.op (.load Scalar.mask Address.scanSelected))
    (.branch (.scalarLT Scalar.zero Scalar.mask) sourceWithdrawal .skip)

def withdrawalScalar (a : ℕ) : Prop :=
  a = Scalar.mask ∨ a = Scalar.amount ∨ a = Scalar.utility ∨ a = Scalar.temporary ∨ a = Scalar.needed

private theorem withdrawalScalar_ne (a : ℕ) (h : encodedScalars a) : ¬ withdrawalScalar a := by
  simp only [encodedScalars,List.mem_cons,List.not_mem_nil,or_false,Scalar.zero,Scalar.one,
    Scalar.voters,Scalar.candidates,Scalar.budget,Scalar.q,Scalar.delta,Scalar.halfDelta,Scalar.phantom] at h
  unfold withdrawalScalar Scalar.mask Scalar.amount Scalar.utility Scalar.temporary Scalar.needed
  omega

private theorem sourceWithdrawal_correct (P : ℚ → Prop) (s : RAM.Memory ℚ)
    (hs : s.AllData P) (hz : s.data Scalar.zero = 0) (hHi : 106 < s.index Address.amountPointer)
    (hUtility : 106 < s.index Address.utilityPointer)
    (hArith :
      let x := s.data (s.index Address.amountPointer)
      let y := s.data (s.index Address.utilityPointer)
      let r := s.data ClipRAM.Scalar.result
      let need := s.data Scalar.needed
      let product := y*r
      let deficit := x-product
      let take := min (max 0 deficit) need
      ∀ v ∈ [product,deficit,max 0 deficit,take,need-take,x-take], P v) :
    let x := s.data (s.index Address.amountPointer)
    let y := s.data (s.index Address.utilityPointer)
    let r := s.data ClipRAM.Scalar.result
    let need := s.data Scalar.needed
    let take := min (max 0 (x-y*r)) need
    ∃ t k, k ≤ 13 ∧ RAM.Block.Eval (RAM.Memory.AllData P) sourceWithdrawal s k t ∧
      t.data Scalar.needed = need-take ∧ t.data (s.index Address.amountPointer) = x-take ∧ t.index = s.index ∧
      ∀ a, ¬ withdrawalScalar a → a ≠ s.index Address.amountPointer → t.data a = s.data a := by
  dsimp only
  let Safe := RAM.Memory.AllData P
  let x := s.data (s.index Address.amountPointer)
  let y := s.data (s.index Address.utilityPointer)
  let r := s.data ClipRAM.Scalar.result
  let need := s.data Scalar.needed
  let product := y*r
  let deficit := x-product
  let take := min (max 0 deficit) need
  have hWidth : ∀ v ∈ [product,deficit,max 0 deficit,take,need-take,x-take], P v := hArith
  let a := s.putData Scalar.amount x
  let b := a.putData Scalar.utility y
  let c := b.putData Scalar.temporary product
  let d := c.putData Scalar.temporary deficit
  have ha : Safe a := hs.putData _ (hs _)
  have hb : Safe b := ha.putData _ (hs _)
  have hc : Safe c := hb.putData _ (hWidth product (by simp))
  have hd : Safe d := hc.putData _ (hWidth deficit (by simp))
  have ea := RAM.Block.Eval.op_load s Scalar.amount Address.amountPointer hs ha
  have eb : RAM.Block.Eval Safe (.op (.load Scalar.utility Address.utilityPointer)) a 1 b := by
    have hRead : a.data (a.index Address.utilityPointer) = y := by
      have hne : s.index Address.utilityPointer ≠ Scalar.amount := by unfold Scalar.amount; omega
      simp [a,y,hne]
    simpa only [hRead] using RAM.Block.Eval.op_load a Scalar.utility Address.utilityPointer ha (hRead.symm ▸ hb)
  have ec : RAM.Block.Eval Safe (.op (.mul Scalar.temporary Scalar.utility ClipRAM.Scalar.result)) b 1 c := by
    have hv : b.data Scalar.utility*b.data ClipRAM.Scalar.result = product := by
      simp [b,a,Scalar.utility,Scalar.amount,ClipRAM.Scalar.result,product,r]
    simpa only [hv] using RAM.Block.Eval.op_mul b Scalar.temporary Scalar.utility ClipRAM.Scalar.result hb
      (hv.symm ▸ hc)
  have ed : RAM.Block.Eval Safe (.op (.sub Scalar.temporary Scalar.amount Scalar.temporary)) c 1 d := by
    have hv : c.data Scalar.amount-c.data Scalar.temporary = deficit := by
      simp [c,b,a,Scalar.utility,Scalar.amount,Scalar.temporary,deficit]
    simpa only [hv] using RAM.Block.Eval.op_sub c Scalar.temporary Scalar.amount Scalar.temporary hc (hv.symm ▸ hd)
  have eFirst : RAM.Block.Eval Safe
      (.straight [.load Scalar.amount Address.amountPointer,.load Scalar.utility Address.utilityPointer,
       .mul Scalar.temporary Scalar.utility ClipRAM.Scalar.result,
       .sub Scalar.temporary Scalar.amount Scalar.temporary]) s 4 d :=
    ea.seq (eb.seq (ec.seq (ed.seq (RAM.Block.Eval.skip hd))))
  have hdZero : d.data Scalar.zero = 0 := by
    simp [d,c,b,a,Scalar.zero,Scalar.amount,Scalar.utility,Scalar.temporary,hz]
  let e := d.putData Scalar.temporary (max 0 deficit)
  obtain ⟨k₁,h₁,e₁⟩ := clampZero_eval P d Scalar.temporary hd hdZero
  have eClamp : RAM.Block.Eval Safe (.branch (.scalarLT Scalar.temporary Scalar.zero)
      (.op (.const Scalar.temporary 0)) .skip) d k₁ e := by
    simpa only [show d.data Scalar.temporary=deficit by simp [d]] using e₁
  have he : Safe e := eClamp.safe_end
  let f := e.putData Scalar.temporary take
  obtain ⟨k₂,h₂,e₂⟩ := upperClamp_eval P e Scalar.temporary Scalar.needed he
  have heNeed : e.data Scalar.needed = need := by
    simp [e,d,c,b,a,Scalar.needed,Scalar.amount,Scalar.utility,Scalar.temporary,need]
  have eUpper : RAM.Block.Eval Safe (.branch (.scalarLT Scalar.needed Scalar.temporary)
      (.op (.copy Scalar.temporary Scalar.needed)) .skip) e k₂ f := by
    simpa only [heNeed,show e.data Scalar.temporary=max 0 deficit by simp [e]] using e₂
  have hf : Safe f := eUpper.safe_end
  let g := f.putData Scalar.needed (need-take)
  let h := g.putData Scalar.amount (x-take)
  let t := h.putData (s.index Address.amountPointer) (x-take)
  have hg : Safe g := hf.putData _ (hWidth (need-take) (by simp))
  have hh : Safe h := hg.putData _ (hWidth (x-take) (by simp))
  have ht : Safe t := hh.putData _ (hWidth (x-take) (by simp))
  have eg : RAM.Block.Eval Safe (.op (.sub Scalar.needed Scalar.needed Scalar.temporary)) f 1 g := by
    have hv : f.data Scalar.needed-f.data Scalar.temporary = need-take := by
      simp [f,Scalar.needed,Scalar.temporary,heNeed]
    simpa only [hv] using RAM.Block.Eval.op_sub f Scalar.needed Scalar.needed Scalar.temporary hf (hv.symm ▸ hg)
  have eh : RAM.Block.Eval Safe (.op (.sub Scalar.amount Scalar.amount Scalar.temporary)) g 1 h := by
    have hv : g.data Scalar.amount-g.data Scalar.temporary = x-take := by
      simp [g,f,e,d,c,b,a,Scalar.needed,Scalar.amount,Scalar.utility,Scalar.temporary]
    simpa only [hv] using RAM.Block.Eval.op_sub g Scalar.amount Scalar.amount Scalar.temporary hg (hv.symm ▸ hh)
  have et : RAM.Block.Eval Safe (.op (.store Address.amountPointer Scalar.amount)) h 1 t := by
    have hVal : h.data Scalar.amount = x-take := by simp [h]
    have hOut : Safe (h.putData (h.index Address.amountPointer) (h.data Scalar.amount)) := by
      rw [hVal]
      exact ht
    have eStore := RAM.Block.Eval.op_store h Address.amountPointer Scalar.amount hh hOut
    rw [hVal] at eStore
    exact eStore
  have eEnd : RAM.Block.Eval Safe (.straight [.sub Scalar.needed Scalar.needed Scalar.temporary,
      .sub Scalar.amount Scalar.amount Scalar.temporary,.store Address.amountPointer Scalar.amount]) f 3 t :=
    eg.seq (eh.seq (et.seq (RAM.Block.Eval.skip ht)))
  refine ⟨t,4+(k₁+(k₂+3)),by omega,eFirst.seq (eClamp.seq (eUpper.seq eEnd)),?_,?_,rfl,?_⟩
  · have hne : Scalar.needed ≠ s.index Address.amountPointer := by unfold Scalar.needed; omega
    change t.data Scalar.needed = need-take
    simp [t,h,g,Scalar.needed,Scalar.amount,hne]
  · change t.data (s.index Address.amountPointer) = x-take
    exact RAM.Memory.putData_same ..
  · intro j hj hptr
    rcases (show j ≠ Scalar.mask ∧ j ≠ Scalar.amount ∧ j ≠ Scalar.utility ∧ j ≠ Scalar.temporary ∧
        j ≠ Scalar.needed by simpa only [withdrawalScalar,not_or] using hj) with ⟨_,hm,hu,ht,hn⟩
    simp [t,h,g,f,e,d,c,b,a,hptr,hm,hu,ht,hn]

private theorem stateExt {R T : RationalSearchState n m}
    (hs : R.selected = T.selected) (ha : ∀ i c, R.amount i c = T.amount i c) : R = T := by
  cases R
  cases T
  dsimp at *
  congr
  exact funext (fun i => funext (ha i))

private theorem previousSources_succ (E : RationalElection n m) (S : RationalSearchState n m)
    (i : Fin n) (rate : ℚ) (c : Fin m) :
    previousSources E S i rate (c.val+1) = previousSources E S i rate c.val+availableSource E S i rate c := by
  unfold previousSources
  have hFilter : Finset.univ.filter (fun d : Fin m => d.val < c.val+1) =
      insert c (Finset.univ.filter (fun d : Fin m => d.val < c.val)) := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  rw [hFilter,Finset.sum_insert (by simp),add_comm]

private theorem withdrawalRemaining (need prior source : ℚ) (hSource : 0 ≤ source) :
    max 0 (need-prior)-min source (max 0 (need-prior)) = max 0 (need-(prior+source)) := by
  rcases le_total (need-prior) 0 with hl | hl
  · rw [max_eq_left hl,min_eq_right hSource,max_eq_left (by linarith),sub_zero]
  · rw [max_eq_right hl]
    rcases le_total source (need-prior) with hu | hu
    · rw [min_eq_left hu,max_eq_right (by linarith)]
      ring
    · rw [min_eq_right hu,sub_self,max_eq_left (by linarith)]

private def rowAfterWithdrawalPrefix (E : RationalElection n m) (S : RationalSearchState n m)
    (i : Fin n) (rate need : ℚ) (j : ℕ) : RationalSearchState n m :=
  { S with amount := Function.update S.amount i (fun c =>
    if c.val < j then S.amount i c - min (availableSource E S i rate c)
      (max 0 (need - previousSources E S i rate c.val)) else S.amount i c) }

private theorem rowAfterWithdrawalPrefix_zero (E : RationalElection n m) (S : RationalSearchState n m)
    (i : Fin n) (rate need : ℚ) : rowAfterWithdrawalPrefix E S i rate need 0 = S := by
  apply stateExt
  · rfl
  intro j c
  simp [rowAfterWithdrawalPrefix,Function.update_eq_self]

private theorem rowAfterWithdrawalPrefix_done (E : RationalElection n m) (S : RationalSearchState n m)
    (i : Fin n) (rate need : ℚ) : rowAfterWithdrawalPrefix E S i rate need m = withdrawRow E S i rate need := by
  apply stateExt
  · rfl
  intro j c
  by_cases h : j=i
  · subst j
    simp [rowAfterWithdrawalPrefix,withdrawRow,c.isLt]
  · simp [rowAfterWithdrawalPrefix,withdrawRow,Function.update_of_ne h]

private theorem rowAfterWithdrawalPrefix_unvisited (E : RationalElection n m) (S : RationalSearchState n m)
    (i : Fin n) (rate need : ℚ) (c : Fin m) :
    (rowAfterWithdrawalPrefix E S i rate need c.val).amount i c = S.amount i c := by
  simp [rowAfterWithdrawalPrefix]

private theorem rowAfterWithdrawalPrefix_succ (E : RationalElection n m) (S : RationalSearchState n m)
    (i : Fin n) (rate need : ℚ) (c : Fin m) :
    let R := rowAfterWithdrawalPrefix E S i rate need c.val
    let result := S.amount i c-min (availableSource E S i rate c) (max 0 (need-previousSources E S i rate c.val))
    rowAfterWithdrawalPrefix E S i rate need (c.val+1) =
      { R with amount := Function.update R.amount i (Function.update (R.amount i) c result) } := by
  dsimp only
  apply stateExt
  · rfl
  intro j d
  by_cases hj : j=i
  · subst j
    by_cases hd : d=c
    · subst d
      simp [rowAfterWithdrawalPrefix]
    · have h : d.val<c.val+1 ↔ d.val<c.val := by
        have hne : d.val ≠ c.val := fun h => hd (Fin.ext h)
        omega
      simp only [rowAfterWithdrawalPrefix,Function.update_self,Function.update_of_ne hd,h]
  · simp [rowAfterWithdrawalPrefix,Function.update_of_ne hj]

private theorem rowAfterWithdrawalPrefix_succ_of_unselected
    (E : RationalElection n m) (S : RationalSearchState n m) (i : Fin n) (rate need : ℚ)
    (c : Fin m) (hc : c ∉ S.selected) :
    rowAfterWithdrawalPrefix E S i rate need (c.val+1) = rowAfterWithdrawalPrefix E S i rate need c.val := by
  rw [rowAfterWithdrawalPrefix_succ]
  have hmin : min (availableSource E S i rate c) (max 0 (need-previousSources E S i rate c.val)) = 0 := by
    rw [availableSource,if_neg hc,min_eq_left (le_max_left _ _)]
  rw [hmin,sub_zero,← rowAfterWithdrawalPrefix_unvisited E S i rate need c]
  simp only [Function.update_eq_self]

/-- Consume sources in column order. The source capacities use the original row. -/
theorem withdrawSources_correct (P : ℚ → Prop) (i : Fin n) (rate need : ℚ)
    (hS : EncodedSearchState E q δ S s) (hs : s.AllData P) (hNeed : 0 ≤ need)
    (hu : s.index Address.utilityRow = s.index Address.utilityBase+i.val*m)
    (hp : s.index Address.amountRow = s.index Address.amountBase+i.val*m)
    (hrate : s.data ClipRAM.Scalar.result = rate) (hneed : s.data Scalar.needed = need)
    (hArith : WithdrawalArithmetic P E S i rate need) :
    ∃ t k, k ≤ 24*m+6 ∧ RAM.Block.Eval (RAM.Memory.AllData P) withdrawSources s k t ∧
      EncodedSearchState E q δ (withdrawRow E S i rate need) t ∧
      t.data Scalar.needed = max 0 (need-previousSources E S i rate m) ∧
      (∀ a, ¬ ordinaryScanIndex a → t.index a = s.index a) ∧
      t.data Scalar.targetColumnCap = s.data Scalar.targetColumnCap ∧
      t.data Scalar.targetColumnAmount = s.data Scalar.targetColumnAmount ∧
      t.data Scalar.passFinished = s.data Scalar.passFinished ∧
      ∀ a, a ≤ 106 → ¬ withdrawalScalar a → t.data a = s.data a := by
  let Need := fun j => max 0 (need-previousSources E S i rate j)
  let Model := rowAfterWithdrawalPrefix E S i rate need
  let Frame := fun (v : RAM.Memory ℚ) => ∀ a, ¬ ordinaryScanIndex a → v.index a = s.index a
  let DataFrame := fun (v : RAM.Memory ℚ) => ∀ a, a ≤ 106 → ¬ withdrawalScalar a → v.data a = s.data a
  let I (j : ℕ) (v : RAM.Memory ℚ) := EncodedSearchState E q δ (Model j) v ∧
    v.data Scalar.needed = Need j ∧ v.data ClipRAM.Scalar.result = rate ∧
    v.data Scalar.targetColumnCap = s.data Scalar.targetColumnCap ∧
    v.data Scalar.targetColumnAmount = s.data Scalar.targetColumnAmount ∧
    v.data Scalar.passFinished = s.data Scalar.passFinished ∧ Frame v ∧ DataFrame v
  have hIndexStart (a : ℕ) (ha : ¬ ordinaryScanIndex a) :
      (rowScanStart s).index a = s.index a := by
    rcases (show a ≠ Address.utilityPointer ∧ a ≠ Address.amountPointer ∧
      a ≠ Address.scanSelected ∧ a ≠ Address.rowCounter by simpa only [ordinaryScanIndex,not_or] using ha)
      with ⟨h1,h2,h3,h4⟩
    simp [rowScanStart,h1,h2,h3,h4]
  have hIndexStep (v : RAM.Memory ℚ) (a : ℕ) (ha : ¬ ordinaryScanIndex a) :
      (rowScanAdvance v).index a = v.index a := by
    rcases (show a ≠ Address.utilityPointer ∧ a ≠ Address.amountPointer ∧
      a ≠ Address.scanSelected ∧ a ≠ Address.rowCounter by simpa only [ordinaryScanIndex,not_or] using ha)
      with ⟨h1,h2,h3,h4⟩
    simp [rowScanAdvance,h1,h2,h3,h4]
  have hEncodedPtrs (a : ℕ) (ha : encodedPointers a) : ¬ ordinaryScanIndex a := by
    simp only [encodedPointers,List.mem_cons,List.not_mem_nil,or_false,Address.voters,Address.candidates,
      Address.costBase,Address.utilityBase,Address.selectedBase,Address.amountBase] at ha
    unfold ordinaryScanIndex Address.utilityPointer Address.amountPointer Address.scanSelected Address.rowCounter
    omega
  have hInit : I 0 (rowScanStart s) := by
    have hEnc := hS.frame (t := rowScanStart s) (fun _ _ => rfl)
      (fun a ha => hIndexStart a (hEncodedPtrs a ha))
    refine ⟨?_,?_,hrate,rfl,rfl,rfl,hIndexStart,fun _ _ _ => rfl⟩
    · simpa only [Model,rowAfterWithdrawalPrefix_zero] using hEnc
    · simpa [rowScanStart,Need,previousSources,max_eq_right hNeed] using hneed
  have hReport (j : ℕ) (w : RAM.Memory ℚ)
      (hW : EncodedSearchState E q δ (Model j) w)
      (hn : w.data Scalar.needed = Need j) (hr : w.data ClipRAM.Scalar.result = rate)
      (hC : w.data Scalar.targetColumnCap = s.data Scalar.targetColumnCap)
      (hD : w.data Scalar.targetColumnAmount = s.data Scalar.targetColumnAmount)
      (hF : w.data Scalar.passFinished = s.data Scalar.passFinished)
      (hI : Frame w) (hDF : DataFrame w) : I j (rowScanAdvance w) :=
    ⟨hW.frame (fun _ _ => rfl) (fun a ha => hIndexStep _ _ (hEncodedPtrs a ha)),
      hn,hr,hC,hD,hF,(fun a ha => (hIndexStep _ _ ha).trans (hI a ha)),hDF⟩
  obtain ⟨t,k,hk,eWhole,_,hT,hNeedT,_,hTC,hTA,hTF,hTI,hTDF⟩ :=
    forRowValues_correct P s m 16 withdrawalEntry I hs hS.candidates hInit (by
      intro j hj v hv hCursor ⟨hV,hVN,hVR,hVC,hVD,hVF,hVI,hVDF⟩
      let c : Fin m := ⟨j,hj⟩
      let a := v.putData Scalar.mask (v.data (v.index Address.scanSelected))
      have ha : a.AllData P := hv.putData _ (hv _)
      have eA := RAM.Block.Eval.op_load v Scalar.mask Address.scanSelected hv ha
      have hAData (r : ℕ) (hr : r ≠ Scalar.mask) : a.data r = v.data r :=
        RAM.Memory.putData_ne _ hr _
      have hA : EncodedSearchState E q δ (Model j) a :=
        hV.frame (fun r hr => hAData _ (by
          intro he
          subst r
          exact withdrawalScalar_ne _ hr (Or.inl rfl))) (fun _ _ => rfl)
      have hACursor : RowCursor s m j a := by
        exact ⟨hCursor.width,hCursor.column,hCursor.utility,hCursor.amount,hCursor.selected⟩
      have haMask : a.data Scalar.mask = if c ∈ S.selected then 1 else 0 := by
        rw [RAM.Memory.putData_same,hCursor.selected,← hVI Address.selectedBase (by unfold ordinaryScanIndex; decide)]
        exact hV.selected c
      have hAN : a.data Scalar.needed = Need j := (hAData _ (by decide)).trans hVN
      have hAR : a.data ClipRAM.Scalar.result = rate := (hAData _ (by decide)).trans hVR
      have hAC : a.data Scalar.targetColumnCap = s.data Scalar.targetColumnCap := (hAData _ (by decide)).trans hVC
      have hAD : a.data Scalar.targetColumnAmount = s.data Scalar.targetColumnAmount := (hAData _ (by decide)).trans hVD
      have hAF : a.data Scalar.passFinished = s.data Scalar.passFinished := (hAData _ (by decide)).trans hVF
      have hADF : DataFrame a := by
        intro r hr hne
        exact (hAData _ (fun he => hne (Or.inl he))).trans (hVDF _ hr hne)
      by_cases hSel : c ∈ S.selected
      · have hTest : (RAM.Cond.scalarLT Scalar.zero Scalar.mask).test a = true := by
          simp [RAM.Cond.test,hA.zero,haMask,hSel]
        have hAmPtr : a.index Address.amountPointer = a.index Address.amountBase+i.val*m+c.val := by
          rw [hACursor.amount,hp,← hVI Address.amountBase (by unfold ordinaryScanIndex; decide)]
          rfl
        have hUtPtr : a.index Address.utilityPointer = a.index Address.utilityBase+i.val*m+c.val := by
          rw [hACursor.utility,hu,← hVI Address.utilityBase (by unfold ordinaryScanIndex; decide)]
          rfl
        have hAmHigh : 106 < a.index Address.amountPointer := by
          rw [hAmPtr,hA.amountBase]
          unfold stagedInputBase
          omega
        have hUtHigh : 106 < a.index Address.utilityPointer := by
          rw [hUtPtr,hA.utilityBase]
          unfold stagedInputBase
          omega
        have hAmount : a.data (a.index Address.amountPointer) = S.amount i c := by
          rw [hAmPtr,hA.amounts]
          exact rowAfterWithdrawalPrefix_unvisited E S i rate need c
        have hUtility : a.data (a.index Address.utilityPointer) = E.utility i c := by rw [hUtPtr,hA.utilities]
        obtain ⟨w,r,hr,eW,hwN,hwPay,hwI,hwD⟩ :=
          sourceWithdrawal_correct P a ha hA.zero hAmHigh hUtHigh (by
            dsimp only
            rw [hAmount,hUtility,hAR,hAN]
            exact hArith c hSel)
        have hSource : availableSource E S i rate c = max 0 (S.amount i c-E.utility i c*rate) := by
          simp [availableSource,hSel]
        have hOwed : w.data Scalar.needed = Need (j+1) := by
          rw [hwN,hAN,hAmount,hUtility,hAR,← hSource]
          unfold Need
          change max 0 (need-previousSources E S i rate c.val) -
            min (availableSource E S i rate c) (max 0 (need-previousSources E S i rate c.val)) =
            max 0 (need-previousSources E S i rate (c.val+1))
          rw [previousSources_succ]
          apply withdrawalRemaining
          rw [hSource]
          exact le_max_left _ _
        have hWritten : w.data (a.index Address.amountPointer) =
            S.amount i c - min (availableSource E S i rate c) (Need j) := by
          rw [hwPay,hAmount,hUtility,hAR,hAN,hSource]
        let Value := S.amount i c-min (availableSource E S i rate c) (Need j)
        let z := a.putData (a.index Address.amountPointer) Value
        have hzEnc : EncodedSearchState E q δ (Model (j+1)) z := by
          have hStep := hA.writeAmount i c Value
          rw [← hAmPtr] at hStep
          change EncodedSearchState E q δ (rowAfterWithdrawalPrefix E S i rate need (c.val+1)) z
          rw [rowAfterWithdrawalPrefix_succ E S i rate need c]
          exact hStep
        have hwEnc : EncodedSearchState E q δ (Model (j+1)) w := hzEnc.frame
          (fun b hb => by
            by_cases he : b=a.index Address.amountPointer
            · subst b
              simpa only [z,RAM.Memory.putData_same] using hWritten
            · exact (hwD b (withdrawalScalar_ne b hb) he).trans (RAM.Memory.putData_ne _ he _).symm)
          (fun b _ => congrFun hwI b)
        have hWV (b : ℕ) (hb : b ≤ 106) (hne : ¬ withdrawalScalar b) : w.data b = a.data b :=
          hwD b hne (by omega)
        have hwF : Frame w := fun b hb => (congrFun hwI b).trans (hVI b hb)
        have hwC : RowCursor s m j w := by
          constructor <;> simp only [hwI,hACursor.width,hACursor.column,hACursor.utility,hACursor.amount,hACursor.selected]
        refine ⟨w,1+(1+r+1),by omega,eA.seq (RAM.Block.Eval.branchTrue hTest eW),hwC,
          hReport _ w hwEnc hOwed ?_ ?_ ?_ ?_ hwF ?_⟩
        · exact (hWV _ (by decide) (by unfold withdrawalScalar; decide)).trans hAR
        · exact (hWV _ (by decide) (by unfold withdrawalScalar; decide)).trans hAC
        · exact (hWV _ (by decide) (by unfold withdrawalScalar; decide)).trans hAD
        · exact (hWV _ (by decide) (by unfold withdrawalScalar; decide)).trans hAF
        · intro b hb hn
          exact (hWV b hb hn).trans (hADF b hb hn)
      · have hTest : (RAM.Cond.scalarLT Scalar.zero Scalar.mask).test a = false := by
          simp [RAM.Cond.test,hA.zero,haMask,hSel]
        have hEncNext : EncodedSearchState E q δ (Model (j+1)) a := by
          change EncodedSearchState E q δ (rowAfterWithdrawalPrefix E S i rate need (c.val+1)) a
          rw [rowAfterWithdrawalPrefix_succ_of_unselected E S i rate need c hSel]
          exact hA
        have hNeedNext : a.data Scalar.needed = Need (j+1) := by
          rw [hAN]
          change max 0 (need-previousSources E S i rate c.val) =
            max 0 (need-previousSources E S i rate (c.val+1))
          simp [previousSources_succ,availableSource,hSel]
        exact ⟨a,2,by decide,eA.seq (RAM.Block.Eval.branchFalse hTest (RAM.Block.Eval.skip ha)),
          hACursor,hReport _ a hEncNext hNeedNext hAR hAC hAD hAF hVI hADF⟩)
  rw [show Model m = withdrawRow E S i rate need from rowAfterWithdrawalPrefix_done E S i rate need] at hT
  refine ⟨t,k,by omega,?_ ,hT,hNeedT,hTI,hTC,hTA,hTF,hTDF⟩
  exact eWhole

private def targetRaiseBlocks : List RAM.Block :=
  [.straight [.sub Scalar.available Scalar.one Scalar.paid,
      .load Scalar.amount Address.amountTarget,.sub Scalar.increase Scalar.targetAmount Scalar.amount],
    clampZero Scalar.increase,
    .op (.sub Scalar.temporary Scalar.targetColumnCap Scalar.targetColumnAmount),
    clampZero Scalar.temporary,
    upperClamp Scalar.increase Scalar.temporary,
    .straight [.add Scalar.amount Scalar.amount Scalar.increase,.store Address.amountTarget Scalar.amount,
      .add Scalar.targetColumnAmount Scalar.targetColumnAmount Scalar.increase,
      .sub Scalar.needed Scalar.increase Scalar.available],
    clampZero Scalar.needed]

private def raiseScratch (a : ℕ) : Prop :=
  a = Scalar.available ∨ a = Scalar.amount ∨ a = Scalar.increase ∨ a = Scalar.temporary ∨
  a = Scalar.targetColumnAmount ∨ a = Scalar.needed

set_option linter.unusedSimpArgs false in
private theorem targetRaise_correct (P : ℚ → Prop) (s : RAM.Memory ℚ)
    (hSafe : s.AllData P) (hZero : s.data Scalar.zero = 0) (hOne : s.data Scalar.one = 1)
    (hPayPtr : 106 < s.index Address.amountTarget)
    (hArith :
      let old := s.data (s.index Address.amountTarget)
      let paid := s.data Scalar.targetColumnAmount
      let available := 1-s.data Scalar.paid
      let difference := s.data Scalar.targetAmount-old
      let deficit := s.data Scalar.targetColumnCap-paid
      let increase := min (max 0 deficit) (max 0 difference)
      ∀ x ∈ [available,difference,max 0 difference,deficit,max 0 deficit,increase,old+increase,
        paid+increase,increase-available,max 0 (increase-available)], P x) :
    let old := s.data (s.index Address.amountTarget)
    let paid := s.data Scalar.targetColumnAmount
    let available := 1-s.data Scalar.paid
    let difference := s.data Scalar.targetAmount-old
    let deficit := s.data Scalar.targetColumnCap-paid
    let increase := min (max 0 deficit) (max 0 difference)
    ∃ t k, k ≤ 20 ∧ RAM.Block.Eval (RAM.Memory.AllData P) (chain targetRaiseBlocks) s k t ∧
      t.data (s.index Address.amountTarget) = old+increase ∧
      t.data Scalar.targetColumnAmount = paid+increase ∧
      t.data Scalar.needed = max 0 (increase-available) ∧ t.index = s.index ∧
      ∀ a, ¬ raiseScratch a → a ≠ s.index Address.amountTarget → t.data a = s.data a := by
  dsimp only
  let Safe := RAM.Memory.AllData P
  let old := s.data (s.index Address.amountTarget)
  let paid := s.data Scalar.targetColumnAmount
  let available := 1-s.data Scalar.paid
  let difference := s.data Scalar.targetAmount-old
  let deficit := s.data Scalar.targetColumnCap-paid
  let increase := min (max 0 deficit) (max 0 difference)
  have hWidth : ∀ x ∈ [available,difference,max 0 difference,deficit,max 0 deficit,increase,
      old+increase,paid+increase,increase-available,max 0 (increase-available)], P x := hArith
  have hHigh (a : ℕ) (ha : a ≤ 106) : a ≠ s.index Address.amountTarget := by omega
  let readAvailable := s.putData Scalar.available (available)
  have h_readAvailable : Safe readAvailable := hSafe.putData _ (hWidth (available) (by simp))
  have e_readAvailable : RAM.Block.Eval Safe (.op (.sub Scalar.available Scalar.one Scalar.paid)) s 1 readAvailable := by
    have hVal : s.data Scalar.one-s.data Scalar.paid = available := by
      simp [Scalar.available,Scalar.one,Scalar.paid,Scalar.amount,Scalar.increase,Scalar.targetAmount,
        Scalar.temporary,Scalar.targetColumnCap,Scalar.targetColumnAmount,Scalar.needed,Scalar.zero,hOne,
        hZero,old,paid,available,difference,deficit,increase,hHigh Scalar.available (by decide),
        hHigh Scalar.one (by decide),hHigh Scalar.paid (by decide),hHigh Scalar.amount (by decide),
        hHigh Scalar.increase (by decide),hHigh Scalar.targetAmount (by decide),
        hHigh Scalar.temporary (by decide),hHigh Scalar.targetColumnCap (by decide),
        hHigh Scalar.targetColumnAmount (by decide),hHigh Scalar.needed (by decide),
        hHigh Scalar.zero (by decide)]
    simpa only [hVal] using RAM.Block.Eval.op_sub s Scalar.available Scalar.one Scalar.paid hSafe
      (hVal.symm ▸ h_readAvailable)
  let readAmount := readAvailable.putData Scalar.amount (old)
  have h_readAmount : Safe readAmount := h_readAvailable.putData _ (hSafe _)
  have e_readAmount : RAM.Block.Eval Safe (.op (.load Scalar.amount Address.amountTarget)) readAvailable 1 readAmount := by
    have hRead : readAvailable.data (readAvailable.index Address.amountTarget) = old := by
      simp [readAvailable,old,Ne.symm (hHigh Scalar.available (by decide))]
    simpa only [hRead] using RAM.Block.Eval.op_load readAvailable Scalar.amount Address.amountTarget h_readAvailable
      (hRead.symm ▸ h_readAmount)
  let readDifference := readAmount.putData Scalar.increase (difference)
  have h_readDifference : Safe readDifference := h_readAmount.putData _ (hWidth (difference) (by simp))
  have e_readDifference : RAM.Block.Eval Safe (.op (.sub Scalar.increase Scalar.targetAmount Scalar.amount)) readAmount 1 readDifference := by
    have hVal : readAmount.data Scalar.targetAmount-readAmount.data Scalar.amount = difference := by
      simp [readAmount,readAvailable,Scalar.available,Scalar.one,Scalar.paid,Scalar.amount,Scalar.increase,
        Scalar.targetAmount,Scalar.temporary,Scalar.targetColumnCap,Scalar.targetColumnAmount,
        Scalar.needed,Scalar.zero,hOne,hZero,old,paid,available,difference,deficit,increase,
        hHigh Scalar.available (by decide),hHigh Scalar.one (by decide),hHigh Scalar.paid (by decide),
        hHigh Scalar.amount (by decide),hHigh Scalar.increase (by decide),
        hHigh Scalar.targetAmount (by decide),hHigh Scalar.temporary (by decide),
        hHigh Scalar.targetColumnCap (by decide),hHigh Scalar.targetColumnAmount (by decide),
        hHigh Scalar.needed (by decide),hHigh Scalar.zero (by decide)]
    simpa only [hVal] using RAM.Block.Eval.op_sub readAmount Scalar.increase Scalar.targetAmount Scalar.amount h_readAmount
      (hVal.symm ▸ h_readDifference)
  let clampDifference := readDifference.putData Scalar.increase (max 0 (difference))
  have hBefore_clampDifference : readDifference.data Scalar.increase = difference := by
    simp [readDifference,readAmount,readAvailable,Scalar.available,Scalar.one,Scalar.paid,Scalar.amount,
      Scalar.increase,Scalar.targetAmount,Scalar.temporary,Scalar.targetColumnCap,
      Scalar.targetColumnAmount,Scalar.needed,Scalar.zero,hOne,hZero,old,paid,available,difference,
      deficit,increase,hHigh Scalar.available (by decide),hHigh Scalar.one (by decide),
      hHigh Scalar.paid (by decide),hHigh Scalar.amount (by decide),hHigh Scalar.increase (by decide),
      hHigh Scalar.targetAmount (by decide),hHigh Scalar.temporary (by decide),
      hHigh Scalar.targetColumnCap (by decide),hHigh Scalar.targetColumnAmount (by decide),
      hHigh Scalar.needed (by decide),hHigh Scalar.zero (by decide)]
  have hz_clampDifference : readDifference.data Scalar.zero = 0 := by
    simp [readDifference,readAmount,readAvailable,Scalar.available,Scalar.one,Scalar.paid,Scalar.amount,
      Scalar.increase,Scalar.targetAmount,Scalar.temporary,Scalar.targetColumnCap,
      Scalar.targetColumnAmount,Scalar.needed,Scalar.zero,hOne,hZero,old,paid,available,difference,
      deficit,increase,hHigh Scalar.available (by decide),hHigh Scalar.one (by decide),
      hHigh Scalar.paid (by decide),hHigh Scalar.amount (by decide),hHigh Scalar.increase (by decide),
      hHigh Scalar.targetAmount (by decide),hHigh Scalar.temporary (by decide),
      hHigh Scalar.targetColumnCap (by decide),hHigh Scalar.targetColumnAmount (by decide),
      hHigh Scalar.needed (by decide),hHigh Scalar.zero (by decide)]
  obtain ⟨k₁,h_k₁,e_clampDifference₀⟩ := clampZero_eval P readDifference Scalar.increase h_readDifference hz_clampDifference
  have e_clampDifference : RAM.Block.Eval Safe (clampZero Scalar.increase) readDifference k₁ clampDifference := by
    simpa only [clampZero,hBefore_clampDifference] using e_clampDifference₀
  have h_clampDifference := e_clampDifference.safe_end
  let readDeficit := clampDifference.putData Scalar.temporary (deficit)
  have h_readDeficit : Safe readDeficit := h_clampDifference.putData _ (hWidth (deficit) (by simp))
  have e_readDeficit : RAM.Block.Eval Safe (.op (.sub Scalar.temporary Scalar.targetColumnCap Scalar.targetColumnAmount)) clampDifference 1 readDeficit := by
    have hVal : clampDifference.data Scalar.targetColumnCap-clampDifference.data Scalar.targetColumnAmount = deficit := by
      simp [clampDifference,readDifference,readAmount,readAvailable,Scalar.available,Scalar.one,Scalar.paid,
        Scalar.amount,Scalar.increase,Scalar.targetAmount,Scalar.temporary,Scalar.targetColumnCap,
        Scalar.targetColumnAmount,Scalar.needed,Scalar.zero,hOne,hZero,old,paid,available,difference,
        deficit,increase,hHigh Scalar.available (by decide),hHigh Scalar.one (by decide),
        hHigh Scalar.paid (by decide),hHigh Scalar.amount (by decide),hHigh Scalar.increase (by decide),
        hHigh Scalar.targetAmount (by decide),hHigh Scalar.temporary (by decide),
        hHigh Scalar.targetColumnCap (by decide),hHigh Scalar.targetColumnAmount (by decide),
        hHigh Scalar.needed (by decide),hHigh Scalar.zero (by decide)]
    simpa only [hVal] using RAM.Block.Eval.op_sub clampDifference Scalar.temporary Scalar.targetColumnCap Scalar.targetColumnAmount h_clampDifference
      (hVal.symm ▸ h_readDeficit)
  let clampDeficit := readDeficit.putData Scalar.temporary (max 0 (deficit))
  have hBefore_clampDeficit : readDeficit.data Scalar.temporary = deficit := by
    simp [readDeficit,clampDifference,readDifference,readAmount,readAvailable,Scalar.available,Scalar.one,
      Scalar.paid,Scalar.amount,Scalar.increase,Scalar.targetAmount,Scalar.temporary,
      Scalar.targetColumnCap,Scalar.targetColumnAmount,Scalar.needed,Scalar.zero,hOne,hZero,old,paid,
      available,difference,deficit,increase,hHigh Scalar.available (by decide),
      hHigh Scalar.one (by decide),hHigh Scalar.paid (by decide),hHigh Scalar.amount (by decide),
      hHigh Scalar.increase (by decide),hHigh Scalar.targetAmount (by decide),
      hHigh Scalar.temporary (by decide),hHigh Scalar.targetColumnCap (by decide),
      hHigh Scalar.targetColumnAmount (by decide),hHigh Scalar.needed (by decide),
      hHigh Scalar.zero (by decide)]
  have hz_clampDeficit : readDeficit.data Scalar.zero = 0 := by
    simp [readDeficit,clampDifference,readDifference,readAmount,readAvailable,Scalar.available,Scalar.one,
      Scalar.paid,Scalar.amount,Scalar.increase,Scalar.targetAmount,Scalar.temporary,
      Scalar.targetColumnCap,Scalar.targetColumnAmount,Scalar.needed,Scalar.zero,hOne,hZero,old,paid,
      available,difference,deficit,increase,hHigh Scalar.available (by decide),
      hHigh Scalar.one (by decide),hHigh Scalar.paid (by decide),hHigh Scalar.amount (by decide),
      hHigh Scalar.increase (by decide),hHigh Scalar.targetAmount (by decide),
      hHigh Scalar.temporary (by decide),hHigh Scalar.targetColumnCap (by decide),
      hHigh Scalar.targetColumnAmount (by decide),hHigh Scalar.needed (by decide),
      hHigh Scalar.zero (by decide)]
  obtain ⟨k₂,h_k₂,e_clampDeficit₀⟩ := clampZero_eval P readDeficit Scalar.temporary h_readDeficit hz_clampDeficit
  have e_clampDeficit : RAM.Block.Eval Safe (clampZero Scalar.temporary) readDeficit k₂ clampDeficit := by
    simpa only [clampZero,hBefore_clampDeficit] using e_clampDeficit₀
  have h_clampDeficit := e_clampDeficit.safe_end
  let chooseIncrease := clampDeficit.putData Scalar.increase (increase)
  obtain ⟨k₃,h_k₃,eChoose⟩ := upperClamp_eval P clampDeficit Scalar.increase Scalar.temporary h_clampDeficit
  have e_chooseIncrease : RAM.Block.Eval Safe (upperClamp Scalar.increase Scalar.temporary)
      clampDeficit k₃ chooseIncrease := by
    have hp : clampDeficit.data Scalar.increase = max 0 difference := by simp [clampDeficit,readDeficit,clampDifference,readDifference,readAmount,readAvailable,Scalar.available,Scalar.one,Scalar.paid,Scalar.amount,Scalar.increase,Scalar.targetAmount,Scalar.temporary,Scalar.targetColumnCap,Scalar.targetColumnAmount,Scalar.needed,Scalar.zero,hOne,hZero,old,paid,available,difference,deficit,increase,hHigh Scalar.available (by decide),hHigh Scalar.one (by decide),hHigh Scalar.paid (by decide),hHigh Scalar.amount (by decide),hHigh Scalar.increase (by decide),hHigh Scalar.targetAmount (by decide),hHigh Scalar.temporary (by decide),hHigh Scalar.targetColumnCap (by decide),hHigh Scalar.targetColumnAmount (by decide),hHigh Scalar.needed (by decide),hHigh Scalar.zero (by decide)]
    have hq : clampDeficit.data Scalar.temporary = max 0 deficit := by simp [clampDeficit]
    have hVal : min (clampDeficit.data Scalar.increase) (clampDeficit.data Scalar.temporary) = increase := by
      rw [hp,hq]
      exact min_comm _ _
    simpa only [upperClamp,hVal] using eChoose
  have h_chooseIncrease := e_chooseIncrease.safe_end
  let raiseAmount := chooseIncrease.putData Scalar.amount (old+increase)
  have h_raiseAmount : Safe raiseAmount := h_chooseIncrease.putData _ (hWidth (old+increase) (by simp))
  have e_raiseAmount : RAM.Block.Eval Safe (.op (.add Scalar.amount Scalar.amount Scalar.increase)) chooseIncrease 1 raiseAmount := by
    have hVal : chooseIncrease.data Scalar.amount+chooseIncrease.data Scalar.increase = old+increase := by
      simp [chooseIncrease,clampDeficit,readDeficit,clampDifference,readDifference,readAmount,readAvailable,
        Scalar.available,Scalar.one,Scalar.paid,Scalar.amount,Scalar.increase,Scalar.targetAmount,
        Scalar.temporary,Scalar.targetColumnCap,Scalar.targetColumnAmount,Scalar.needed,Scalar.zero,hOne,
        hZero,old,paid,available,difference,deficit,increase,hHigh Scalar.available (by decide),
        hHigh Scalar.one (by decide),hHigh Scalar.paid (by decide),hHigh Scalar.amount (by decide),
        hHigh Scalar.increase (by decide),hHigh Scalar.targetAmount (by decide),
        hHigh Scalar.temporary (by decide),hHigh Scalar.targetColumnCap (by decide),
        hHigh Scalar.targetColumnAmount (by decide),hHigh Scalar.needed (by decide),
        hHigh Scalar.zero (by decide)]
    simpa only [hVal] using RAM.Block.Eval.op_add chooseIncrease Scalar.amount Scalar.amount Scalar.increase h_chooseIncrease
      (hVal.symm ▸ h_raiseAmount)
  let writeAmount := raiseAmount.putData (s.index Address.amountTarget) (old+increase)
  have h_writeAmount : Safe writeAmount := h_raiseAmount.putData _ (hWidth (old+increase) (by simp))
  have e_writeAmount : RAM.Block.Eval Safe (.op (.store Address.amountTarget Scalar.amount)) raiseAmount 1 writeAmount :=
    RAM.Block.Eval.op_store raiseAmount Address.amountTarget Scalar.amount h_raiseAmount h_writeAmount
  let raiseTotal := writeAmount.putData Scalar.targetColumnAmount (paid+increase)
  have h_raiseTotal : Safe raiseTotal := h_writeAmount.putData _ (hWidth (paid+increase) (by simp))
  have e_raiseTotal : RAM.Block.Eval Safe (.op (.add Scalar.targetColumnAmount Scalar.targetColumnAmount Scalar.increase)) writeAmount 1 raiseTotal := by
    have hVal : writeAmount.data Scalar.targetColumnAmount+writeAmount.data Scalar.increase = paid+increase := by
      simp [writeAmount,raiseAmount,chooseIncrease,clampDeficit,readDeficit,clampDifference,readDifference,
        readAmount,readAvailable,Scalar.available,Scalar.one,Scalar.paid,Scalar.amount,Scalar.increase,
        Scalar.targetAmount,Scalar.temporary,Scalar.targetColumnCap,Scalar.targetColumnAmount,
        Scalar.needed,Scalar.zero,hOne,hZero,old,paid,available,difference,deficit,increase,
        hHigh Scalar.available (by decide),hHigh Scalar.one (by decide),hHigh Scalar.paid (by decide),
        hHigh Scalar.amount (by decide),hHigh Scalar.increase (by decide),
        hHigh Scalar.targetAmount (by decide),hHigh Scalar.temporary (by decide),
        hHigh Scalar.targetColumnCap (by decide),hHigh Scalar.targetColumnAmount (by decide),
        hHigh Scalar.needed (by decide),hHigh Scalar.zero (by decide)]
    simpa only [hVal] using RAM.Block.Eval.op_add writeAmount Scalar.targetColumnAmount Scalar.targetColumnAmount Scalar.increase h_writeAmount
      (hVal.symm ▸ h_raiseTotal)
  let readNeed := raiseTotal.putData Scalar.needed (increase-available)
  have h_readNeed : Safe readNeed := h_raiseTotal.putData _ (hWidth (increase-available) (by simp))
  have e_readNeed : RAM.Block.Eval Safe (.op (.sub Scalar.needed Scalar.increase Scalar.available)) raiseTotal 1 readNeed := by
    have hVal : raiseTotal.data Scalar.increase-raiseTotal.data Scalar.available = increase-available := by
      simp [raiseTotal,writeAmount,raiseAmount,chooseIncrease,clampDeficit,readDeficit,clampDifference,
        readDifference,readAmount,readAvailable,Scalar.available,Scalar.one,Scalar.paid,Scalar.amount,
        Scalar.increase,Scalar.targetAmount,Scalar.temporary,Scalar.targetColumnCap,
        Scalar.targetColumnAmount,Scalar.needed,Scalar.zero,hOne,hZero,old,paid,available,difference,
        deficit,increase,hHigh Scalar.available (by decide),hHigh Scalar.one (by decide),
        hHigh Scalar.paid (by decide),hHigh Scalar.amount (by decide),hHigh Scalar.increase (by decide),
        hHigh Scalar.targetAmount (by decide),hHigh Scalar.temporary (by decide),
        hHigh Scalar.targetColumnCap (by decide),hHigh Scalar.targetColumnAmount (by decide),
        hHigh Scalar.needed (by decide),hHigh Scalar.zero (by decide)]
    simpa only [hVal] using RAM.Block.Eval.op_sub raiseTotal Scalar.needed Scalar.increase Scalar.available h_raiseTotal
      (hVal.symm ▸ h_readNeed)
  let finish := readNeed.putData Scalar.needed (max 0 (increase-available))
  have hBefore_finish : readNeed.data Scalar.needed = increase-available := by
    simp [readNeed,raiseTotal,writeAmount,raiseAmount,chooseIncrease,clampDeficit,readDeficit,
      clampDifference,readDifference,readAmount,readAvailable,Scalar.available,Scalar.one,Scalar.paid,
      Scalar.amount,Scalar.increase,Scalar.targetAmount,Scalar.temporary,Scalar.targetColumnCap,
      Scalar.targetColumnAmount,Scalar.needed,Scalar.zero,hOne,hZero,old,paid,available,difference,
      deficit,increase,hHigh Scalar.available (by decide),hHigh Scalar.one (by decide),
      hHigh Scalar.paid (by decide),hHigh Scalar.amount (by decide),hHigh Scalar.increase (by decide),
      hHigh Scalar.targetAmount (by decide),hHigh Scalar.temporary (by decide),
      hHigh Scalar.targetColumnCap (by decide),hHigh Scalar.targetColumnAmount (by decide),
      hHigh Scalar.needed (by decide),hHigh Scalar.zero (by decide)]
  have hz_finish : readNeed.data Scalar.zero = 0 := by
    simp [readNeed,raiseTotal,writeAmount,raiseAmount,chooseIncrease,clampDeficit,readDeficit,
      clampDifference,readDifference,readAmount,readAvailable,Scalar.available,Scalar.one,Scalar.paid,
      Scalar.amount,Scalar.increase,Scalar.targetAmount,Scalar.temporary,Scalar.targetColumnCap,
      Scalar.targetColumnAmount,Scalar.needed,Scalar.zero,hOne,hZero,old,paid,available,difference,
      deficit,increase,hHigh Scalar.available (by decide),hHigh Scalar.one (by decide),
      hHigh Scalar.paid (by decide),hHigh Scalar.amount (by decide),hHigh Scalar.increase (by decide),
      hHigh Scalar.targetAmount (by decide),hHigh Scalar.temporary (by decide),
      hHigh Scalar.targetColumnCap (by decide),hHigh Scalar.targetColumnAmount (by decide),
      hHigh Scalar.needed (by decide),hHigh Scalar.zero (by decide)]
  obtain ⟨k₄,h_k₄,e_finish₀⟩ := clampZero_eval P readNeed Scalar.needed h_readNeed hz_finish
  have e_finish : RAM.Block.Eval Safe (clampZero Scalar.needed) readNeed k₄ finish := by
    simpa only [clampZero,hBefore_finish] using e_finish₀
  have h_finish := e_finish.safe_end

  have eRead : RAM.Block.Eval Safe
      (.straight [.sub Scalar.available Scalar.one Scalar.paid,.load Scalar.amount Address.amountTarget,
        .sub Scalar.increase Scalar.targetAmount Scalar.amount]) s 3 readDifference :=
    e_readAvailable.seq (e_readAmount.seq (e_readDifference.seq (RAM.Block.Eval.skip h_readDifference)))
  have eWrite : RAM.Block.Eval Safe
      (.straight [.add Scalar.amount Scalar.amount Scalar.increase,.store Address.amountTarget Scalar.amount,
        .add Scalar.targetColumnAmount Scalar.targetColumnAmount Scalar.increase,
        .sub Scalar.needed Scalar.increase Scalar.available]) chooseIncrease 4 readNeed :=
    e_raiseAmount.seq (e_writeAmount.seq (e_raiseTotal.seq (e_readNeed.seq (RAM.Block.Eval.skip h_readNeed))))
  have eAll := eRead.seq (e_clampDifference.seq (e_readDeficit.seq
    (e_clampDeficit.seq (e_chooseIncrease.seq (eWrite.seq (e_finish.seq (RAM.Block.Eval.skip h_finish)))))))
  refine ⟨finish,3+(k₁+(1+(k₂+(k₃+(4+(k₄+0)))))),by omega,eAll,?_,?_,?_,rfl,?_⟩
  · change finish.data (s.index Address.amountTarget) = old+increase
    simp [finish,readNeed,raiseTotal,writeAmount,Ne.symm (hHigh Scalar.needed (by decide)),
      Ne.symm (hHigh Scalar.targetColumnAmount (by decide))]
  · change finish.data Scalar.targetColumnAmount = paid+increase
    simp [finish,readNeed,raiseTotal,Scalar.targetColumnAmount,Scalar.needed]
  · change finish.data Scalar.needed = max 0 (increase-available)
    simp [finish]
  · intro a ha hCell
    rcases (show a ≠ Scalar.available ∧ a ≠ Scalar.amount ∧ a ≠ Scalar.increase ∧ a ≠ Scalar.temporary ∧
        a ≠ Scalar.targetColumnAmount ∧ a ≠ Scalar.needed by
      simpa only [raiseScratch,not_or] using ha) with ⟨hA,hB,hC,hD,hE,hF⟩
    simp [finish,readNeed,raiseTotal,writeAmount,raiseAmount,chooseIncrease,clampDeficit,
      readDeficit,clampDifference,readDifference,readAmount,readAvailable,hCell,hA,hB,hC,hD,hE,hF]

private theorem prepChain_append {P : RAM.Memory ℚ → Prop} (as bs : List RAM.Block)
    {s t w : RAM.Memory ℚ} {j k : ℕ}
    (ha : RAM.Block.Eval P (chain as) s j t)
    (hb : RAM.Block.Eval P (chain bs) t k w) :
    RAM.Block.Eval P (chain (as++bs)) s (j+k) w := by
  induction as generalizing s j with
  | nil =>
    cases ha with
    | skip _ => simpa using hb
  | cons a as ih =>
    cases ha with
    | seq h₁ h₂ =>
      simpa only [List.cons_append,chain,List.foldr_cons,Nat.add_assoc] using h₁.seq (ih h₂)

private def voterRaise (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m)
    (i : Fin n) (d : Fin m) : ℚ :=
  min (max 0 (q*E.cost d-∑ j,S.amount j d))
    (max 0 (E.utility i d*rationalTargetRate E S d i-S.amount i d))

private def afterRaise (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m)
    (i : Fin n) (d : Fin m) : RationalSearchState n m :=
  { S with amount := Function.update S.amount i (Function.update (S.amount i) d (S.amount i d+voterRaise E q S i d)) }

private def afterMask (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m)
    (i : Fin n) (d : Fin m) : RationalSearchState n m :=
  { afterRaise E q S i d with selected := S.selected.erase d }

private def voterNeed (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m)
    (i : Fin n) (d : Fin m) : ℚ :=
  max 0 (voterRaise E q S i d-rationalUnspent S i)

private theorem restoredWithdrawal_eq_transfer (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) (i : Fin n) (d : Fin m) (hd : d ∈ S.selected) (hx : 0 < E.utility i d) :
    let r := rationalTargetRate E S d i
    let Z := withdrawRow E (afterMask E q S i d) i r (voterNeed E q S i d)
    { Z with selected := insert d Z.selected } = rationalVoterTransfer E q d r S i := by
  dsimp only
  rw [rationalVoterTransfer,if_pos hx]
  have hSet : insert d (S.selected.erase d) = S.selected := Finset.insert_erase hd
  have hSource : ∀ c : Fin m, availableSource E (afterMask E q S i d) i (rationalTargetRate E S d i) c =
      if c ∈ S.selected.erase d then max 0 (S.amount i c-E.utility i c*rationalTargetRate E S d i) else 0 := by
    intro c
    unfold availableSource afterMask afterRaise
    dsimp only
    by_cases hc : c ∈ S.selected.erase d
    · have hne := (Finset.mem_erase.mp hc).1
      simp [hc,Function.update_of_ne hne]
    · simp [hc]
  have hPrev (c : Fin m) : previousSources E (afterMask E q S i d) i (rationalTargetRate E S d i) c.val =
      ∑ e ∈ Finset.univ.filter (fun e : Fin m => e < c),
        if e ∈ S.selected.erase d then max 0 (S.amount i e-E.utility i e*rationalTargetRate E S d i) else 0 := by
    unfold previousSources
    apply Finset.sum_congr rfl
    intro e _
    exact hSource e
  apply stateExt
  · exact hSet
  · intro j c
    by_cases hj : j=i
    · subst j
      simp only [withdrawRow,Function.update_self]
      rw [hSource,hPrev]
      by_cases hc : c=d
      · subst c
        simp [afterMask,afterRaise,voterRaise]
      · simp [afterMask,afterRaise,Function.update_of_ne hc,hc,voterNeed,voterRaise]
    · simp [withdrawRow,afterMask,afterRaise,Function.update_of_ne hj]

private theorem transfer_column_total (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) (i : Fin n) (d : Fin m) (hx : 0 < E.utility i d) :
    (∑ j, (rationalVoterTransfer E q d (rationalTargetRate E S d i) S i).amount j d) =
      (∑ j, S.amount j d)+voterRaise E q S i d := by
  have hAmount (j : Fin n) : (rationalVoterTransfer E q d (rationalTargetRate E S d i) S i).amount j d =
      S.amount j d+(if j=i then voterRaise E q S i d else 0) := by
    by_cases hj : j=i
    · subst j
      simp [rationalVoterTransfer,hx,voterRaise]
    · simp [rationalVoterTransfer,hx,Function.update_of_ne hj,hj]
  simp [hAmount,Finset.sum_add_distrib]

private theorem TargetRowAddress.ordinaryFrame {t : RAM.Memory ℚ} {i : Fin n} {d : Fin m}
    (h : TargetRowAddress s i d) (he : ∀ a, ¬ ordinaryScanIndex a → t.index a = s.index a) :
    TargetRowAddress t i d := by
  have hU : t.index Address.utilityRow = s.index Address.utilityRow :=
    he _ (by unfold ordinaryScanIndex; decide)
  have hA : t.index Address.amountRow = s.index Address.amountRow :=
    he _ (by unfold ordinaryScanIndex; decide)
  have hT : t.index Address.targetOffset = s.index Address.targetOffset :=
    he _ (by unfold ordinaryScanIndex; decide)
  have hS : t.index Address.targetSelected = s.index Address.targetSelected :=
    he _ (by unfold ordinaryScanIndex; decide)
  constructor
  · rw [hU,he _ (by unfold ordinaryScanIndex; decide),h.utility]
  · rw [hA,he _ (by unfold ordinaryScanIndex; decide),h.amount]
  · exact hT.trans h.offset
  · rw [hS,he _ (by unfold ordinaryScanIndex; decide),h.selected]

private def withdrawalBlocks : List RAM.Block :=
  [.op (.store Address.targetSelected Scalar.zero),withdrawSources,.op (.store Address.targetSelected Scalar.one)]

private theorem maskedWithdrawal_correct (P : ℚ → Prop) (i : Fin n) (d : Fin m) (rate need : ℚ)
    (hS : EncodedSearchState E q δ S s) (hs : s.AllData P) (hNeed : 0 ≤ need) (hAddr : TargetRowAddress s i d)
    (hrate : s.data ClipRAM.Scalar.result = rate) (hneed : s.data Scalar.needed = need)
    (hArith : WithdrawalArithmetic P E { S with selected := S.selected.erase d } i rate need) :
    let R := withdrawRow E { S with selected := S.selected.erase d } i rate need
    ∃ t k, k ≤ 24*m+8 ∧ RAM.Block.Eval (RAM.Memory.AllData P) (chain withdrawalBlocks) s k t ∧
      EncodedSearchState E q δ { R with selected := insert d R.selected } t ∧
      TargetRowAddress t i d ∧ t.index Address.row = s.index Address.row ∧
      t.data Scalar.targetColumnCap = s.data Scalar.targetColumnCap ∧
      t.data Scalar.targetColumnAmount = s.data Scalar.targetColumnAmount ∧
      t.data Scalar.passFinished = s.data Scalar.passFinished ∧
      t.index Address.targetCandidate = s.index Address.targetCandidate ∧
      ∀ r, r ≤ 106 → ¬ withdrawalScalar r → t.data r = s.data r := by
  let Mask := s.index Address.selectedBase+d.val
  have hHigh : 106 < Mask := by dsimp [Mask]; rw [hS.selectedBase]; unfold stagedInputBase; omega
  have hP0 : P 0 := hS.zero ▸ hs _
  have hP1 : P 1 := hS.one ▸ hs _
  let a := s.putData Mask 0
  have haSafe : a.AllData P := hs.putData _ hP0
  have eA : RAM.Block.Eval (RAM.Memory.AllData P) (.op (.store Address.targetSelected Scalar.zero)) s 1 a := by
    have hAddress : s.index Address.targetSelected = Mask := hAddr.selected
    simpa only [hAddress,hS.zero] using RAM.Block.Eval.op_store s Address.targetSelected Scalar.zero hs
      (by rw [hAddress,hS.zero]; exact haSafe)
  have haEnc : EncodedSearchState E q δ { S with selected := S.selected.erase d } a :=
    hS.writeSelection d false
  have haAddr : TargetRowAddress a i d := hAddr.frame (fun _ _ => rfl)
  have haFrame (r : ℕ) (hr : r ≤ 106) : a.data r = s.data r :=
    RAM.Memory.putData_ne _ (by omega) _
  obtain ⟨v,l,hl,eV,hV,_,hvI,hvC,hvA,hvF,hvDF⟩ :=
    withdrawSources_correct P i rate need haEnc haSafe hNeed haAddr.utility haAddr.amount
      ((haFrame _ (by decide)).trans hrate) ((haFrame _ (by decide)).trans hneed) hArith
  have hvAddr := haAddr.ordinaryFrame hvI
  have hvMask : v.index Address.targetSelected = Mask := by
    rw [hvI _ (by unfold ordinaryScanIndex; decide)]
    exact hAddr.selected
  have hvSelected : v.index Address.selectedBase+d.val = Mask := by
    rw [hvI _ (by unfold ordinaryScanIndex; decide)]
    rfl
  let t := v.putData Mask 1
  have htSafe : t.AllData P := eV.safe_end.putData _ hP1
  have eT : RAM.Block.Eval (RAM.Memory.AllData P) (.op (.store Address.targetSelected Scalar.one)) v 1 t := by
    simpa only [hvMask,hV.one] using RAM.Block.Eval.op_store v Address.targetSelected Scalar.one eV.safe_end
      (by rw [hvMask,hV.one]; exact htSafe)
  have htEnc := hV.writeSelection d true
  have htFrame (r : ℕ) (hr : r ≤ 106) : t.data r = v.data r :=
    RAM.Memory.putData_ne _ (by omega) _
  refine ⟨t,1+(l+(1+0)),by omega,eA.seq (eV.seq (eT.seq (RAM.Block.Eval.skip htSafe))),?_,
    hvAddr.frame (fun _ _ => rfl),?_,?_,?_,?_,?_,?_⟩
  · simpa only [hvSelected,Bool.coe_true,ite_true] using htEnc
  · exact hvI _ (by unfold ordinaryScanIndex; decide)
  · exact (htFrame _ (by decide)).trans (hvC.trans (haFrame _ (by decide)))
  · exact (htFrame _ (by decide)).trans (hvA.trans (haFrame _ (by decide)))
  · exact (htFrame _ (by decide)).trans (hvF.trans (haFrame _ (by decide)))

  · exact hvI _ (by unfold ordinaryScanIndex; decide)
  · intro r hr hne
    exact (htFrame _ hr).trans ((hvDF _ hr hne).trans (haFrame _ hr))

abbrev preparationControl (a : ℕ) : Prop :=
  a = Scalar.grid ∨ a = Scalar.passFuel ∨ a = Scalar.outerRemaining

abbrev preparationStepControl (a : ℕ) : Prop :=
  preparationControl a ∨ a = Scalar.passRemaining

def SupportingTransferArithmetic (P : ℚ → Prop) (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (i : Fin n) (d : Fin m) : Prop :=
  let rate := rationalTargetRate E S d i
  let paid := ∑ j, S.amount j d
  let unspent := rationalUnspent S i
  let deficit := q * E.cost d - paid
  let difference := E.utility i d * rate - S.amount i d
  let raise := min (max 0 deficit) (max 0 difference)
  let need := max 0 (raise-unspent)
  let raised := { S with
    selected := S.selected.erase d
    amount := Function.update S.amount i (Function.update (S.amount i) d (S.amount i d+raise)) }
  TargetClipArithmetic P E q δ S i d ∧
  (∀ j ≤ m, P (ordinaryPaidPrefixOf S i j)) ∧
  P (unspent / E.reserveSize S.selected i) ∧
  (∀ x ∈ [unspent,difference,max 0 difference,deficit,max 0 deficit,raise,S.amount i d+raise,
    paid+raise,raise-unspent,need], P x) ∧
  WithdrawalArithmetic P E raised i rate need

set_option maxHeartbeats 3000000 in
/-- Verify the target raise, reserve use, and source sweep for one voter. -/
theorem transferSupportingVoter_correct (P : ℚ → Prop) (i : Fin n) (d : Fin m)
    (hS : EncodedSearchState E q δ S s) (hs : s.AllData P) (hd : d ∈ S.selected)
    (hAddr : TargetRowAddress s i d)
    (hC : s.data Scalar.targetColumnCap = q*E.cost d)
    (hPaid : s.data Scalar.targetColumnAmount = ∑ j, S.amount j d)
    (hArith : SupportingTransferArithmetic P E q δ S i d) :
    let T := rationalVoterTransfer E q d (rationalTargetRate E S d i) S i
    ∃ t k, k ≤ m*(16*m+72)+68 ∧
      RAM.Block.Eval (RAM.Memory.AllData P) transferSupportingVoter s k t ∧
      EncodedSearchState E q δ T t ∧ TargetRowAddress t i d ∧
      t.index Address.row = s.index Address.row ∧
      t.data Scalar.targetColumnCap = q*E.cost d ∧
      t.data Scalar.targetColumnAmount = ∑ j, T.amount j d ∧
      t.data Scalar.passFinished = s.data Scalar.passFinished ∧
      t.index Address.targetCandidate = s.index Address.targetCandidate ∧
      (∀ a, preparationStepControl a → t.data a = s.data a) := by
  let T := rationalVoterTransfer E q d (rationalTargetRate E S d i) S i
  let gain := voterRaise E q S i d
  let need := voterNeed E q S i d
  let rate := rationalTargetRate E S d i
  let columnPaid := ∑ j, S.amount j d
  rcases hArith with ⟨hScale,hSums,hRatio,hValues,hWithdraw⟩
  obtain ⟨a,k,hk,eA,ha,hAx,hATarget,hARate,hAAddr,hAPtr,hAI,hAD⟩ :=
    rowTargetScale_correct P i d hS hs hd hAddr hScale
  have hACap : a.data Scalar.targetColumnCap = q*E.cost d :=
    (hAD _ (by decide) (by decide) (by decide)).trans hC
  have hAPaid : a.data Scalar.targetColumnAmount = columnPaid :=
    (hAD _ (by decide) (by decide) (by decide)).trans hPaid
  have hAPass : a.data Scalar.passFinished = s.data Scalar.passFinished :=
    hAD _ (by decide) (by decide) (by decide)
  have hARow : a.index Address.row = s.index Address.row := hAI _ (by decide)
  have hACand : a.index Address.targetCandidate = s.index Address.targetCandidate := hAI _ (by decide)
  have hAControl (u : ℕ) (hu : preparationStepControl u) : a.data u = s.data u := by
    unfold preparationStepControl preparationControl Scalar.grid Scalar.passFuel Scalar.outerRemaining Scalar.passRemaining at hu
    exact hAD u (by omega) (by unfold Scalar.targetUtility; omega) (by unfold Scalar.targetAmount; omega)
  by_cases hx : 0 < E.utility i d
  · have hTest : (RAM.Cond.scalarLT Scalar.zero Scalar.targetUtility).test a = true := by
      simp [RAM.Cond.test,ha.zero,hAx,hx]
    have hHiU : 106 < a.index Address.utilityRow := by
      rw [hAAddr.utility,ha.utilityBase]
      unfold stagedInputBase
      omega
    have hHiA : 106 < a.index Address.amountRow := by
      rw [hAAddr.amount,ha.amountBase]
      unfold stagedInputBase
      omega
    have hHiS : 106 < a.index Address.selectedBase := by
      rw [ha.selectedBase]
      unfold stagedInputBase
      omega
    have hPh : 0 < a.data Scalar.phantom := by
      rw [ha.phantom]
      exact_mod_cast (rationalPhantom_isPhantom E).1
    have hP0 : P 0 := ha.zero ▸ eA.safe_end _
    have hASums (j : ℕ) (hj : j ≤ m) : P (ordinaryPaidPrefix a j) := by
      rw [ha.ordinaryPaid_prefix i hAAddr.amount j hj]
      exact hSums j hj
    have hAPaidOrd := ha.ordinaryPaid i hAAddr.amount
    have hAFavoriteOrd := ha.ordinaryFavorite i hAAddr.utility
    have hRem : P (1-ordinaryPaidPrefix a m) := by
      rw [hAPaidOrd]
      exact hValues (rationalUnspent S i) (by simp)
    have hOrdRate : P ((1-ordinaryPaidPrefix a m)/ordinaryFavoritePrefix a m) := by
      rw [hAPaidOrd,hAFavoriteOrd]
      exact hRatio
    obtain ⟨b,l,hl,eB,hBOrdPaid,_,_,hBD,hBI⟩ :=
      ordinaryRowRate_correct P a m eA.safe_end ha.candidates ha.zero ha.one hPh hP0
        hHiU hHiA hHiS hASums hRem hOrdRate
    have hB : EncodedSearchState E q δ S b := ha.frame
      (fun j hj => hBD j (by
        simp only [encodedScalars,List.mem_cons,List.not_mem_nil,or_false,Scalar.zero,Scalar.one,
          Scalar.voters,Scalar.candidates,Scalar.budget,Scalar.q,Scalar.delta,Scalar.halfDelta,Scalar.phantom] at hj
        unfold ordinaryScratch Scalar.mask Scalar.amount Scalar.paid Scalar.utility Scalar.favorite Scalar.temporary Scalar.ratio
        omega))
      (fun j hj => hBI j (by
        simp only [encodedPointers,List.mem_cons,List.not_mem_nil,or_false,Address.voters,Address.candidates,
          Address.costBase,Address.utilityBase,Address.selectedBase,Address.amountBase] at hj
        unfold ordinaryScanIndex Address.utilityPointer Address.amountPointer Address.scanSelected Address.rowCounter
        omega))
    have hBAddr := hAAddr.ordinaryFrame hBI
    have hBCell : b.index Address.amountTarget = b.index Address.amountBase+i.val*m+d.val := by
      rw [hBI Address.amountTarget (by unfold ordinaryScanIndex; decide),hAPtr,
        hBI Address.amountBase (by unfold ordinaryScanIndex; decide),hAAddr.amount]
    have hBCellHigh : 106 < b.index Address.amountTarget := by
      rw [hBCell,hB.amountBase]
      unfold stagedInputBase
      omega
    have hBRead : b.data (b.index Address.amountTarget) = S.amount i d := by rw [hBCell,hB.amounts]
    have hBCap : b.data Scalar.targetColumnCap = q*E.cost d :=
      (hBD _ (by unfold ordinaryScratch; decide)).trans hACap
    have hBColPaid : b.data Scalar.targetColumnAmount = columnPaid :=
      (hBD _ (by unfold ordinaryScratch; decide)).trans hAPaid
    have hBRowPaid : b.data Scalar.paid = ∑ c ∈ S.selected, S.amount i c :=
      hBOrdPaid.trans hAPaidOrd
    have hBRate : b.data ClipRAM.Scalar.result = rate :=
      (hBD _ (by unfold ordinaryScratch; decide)).trans (hARate hx)
    have hBTarget : b.data Scalar.targetAmount = E.utility i d * rate :=
      (hBD _ (by unfold ordinaryScratch; decide)).trans hATarget
    have hBPass : b.data Scalar.passFinished = s.data Scalar.passFinished :=
      (hBD _ (by unfold ordinaryScratch; decide)).trans hAPass
    obtain ⟨r,j,hj,eR,hRAmount,hRPaid,hRNeed,hRI,hRD⟩ :=
      targetRaise_correct P b eB.safe_end hB.zero hB.one hBCellHigh (by
        dsimp only
        rw [hBRead,hBColPaid,hBRowPaid,hBCap,hBTarget]
        exact hValues)
    have hRAddr := hBAddr.frame (fun r _ => congrFun hRI r)
    have hRAfter : EncodedSearchState E q δ (afterRaise E q S i d) r := by
      have hBWrite := hB.writeAmount i d (S.amount i d+gain)
      rw [← hBCell] at hBWrite
      apply hBWrite.frame
      · intro x hEncoded
        by_cases hx' : x = b.index Address.amountTarget
        · subst x
          simpa only [RAM.Memory.putData_same,hBRead,hBColPaid,hBRowPaid,hBCap,hBTarget,gain,voterRaise,rate,columnPaid] using hRAmount
        · have hNo : ¬ raiseScratch x := by
            simp only [encodedScalars,List.mem_cons,List.not_mem_nil,or_false,Scalar.zero,Scalar.one,
              Scalar.voters,Scalar.candidates,Scalar.budget,Scalar.q,Scalar.delta,Scalar.halfDelta,Scalar.phantom] at hEncoded
            unfold raiseScratch Scalar.available Scalar.amount Scalar.increase Scalar.temporary Scalar.targetColumnAmount Scalar.needed
            omega
          rw [RAM.Memory.putData_ne _ hx']
          exact hRD x hNo hx'
      · intro x _
        exact congrFun hRI x
    have hRCap : r.data Scalar.targetColumnCap = q*E.cost d :=
      (hRD _ (by unfold raiseScratch; decide) (by unfold Scalar.targetColumnCap; omega)).trans hBCap
    have hRPaid' : r.data Scalar.targetColumnAmount = columnPaid+gain := by
      simpa only [hBRead,hBColPaid,hBCap,hBTarget,gain,voterRaise,rate,columnPaid] using hRPaid
    have hRNeed' : r.data Scalar.needed = need := by
      simpa only [hBRead,hBColPaid,hBRowPaid,hBCap,hBTarget,need,voterNeed,voterRaise,rate,columnPaid,rationalUnspent] using hRNeed
    have hRRate : r.data ClipRAM.Scalar.result = rate :=
      (hRD _ (by unfold raiseScratch; decide) (by unfold ClipRAM.Scalar.result; omega)).trans hBRate
    have hRPass : r.data Scalar.passFinished = s.data Scalar.passFinished :=
      (hRD _ (by unfold raiseScratch; decide) (by unfold Scalar.passFinished; omega)).trans hBPass
    obtain ⟨t,p,hp,eT,hT,hTAddr,hTRow,hTC,hTP,hTF,hTCand,hTFrame⟩ :=
      maskedWithdrawal_correct P i d rate need hRAfter eR.safe_end (le_max_left _ _) hRAddr
        hRRate hRNeed' hWithdraw
    have hTEnc : EncodedSearchState E q δ T t := by
      have hModel := restoredWithdrawal_eq_transfer E q S i d hd hx
      unfold T
      rw [← hModel]
      exact hT
    have eTail := prepChain_append targetRaiseBlocks withdrawalBlocks eR eT
    have eWhole : RAM.Block.Eval (RAM.Memory.AllData P) transferSupportingVoter s
        (k+(1+(l+(j+p))+1)) t := eA.seq (RAM.Block.Eval.branchTrue (b := .skip) hTest (eB.seq eTail))
    have hBound : k+(1+(l+(j+p))+1) ≤ m*(16*m+72)+68 := by
      have hm := E.candidates_pos
      rw [show m*(16*m+72)=m*(16*m+31)+41*m by ring]
      omega
    have hRow : t.index Address.row = s.index Address.row := by
      rw [hTRow,hRI,hBI _ (by unfold ordinaryScanIndex; decide),hARow]
    have hCand : t.index Address.targetCandidate = s.index Address.targetCandidate := by
      rw [hTCand,hRI,hBI _ (by unfold ordinaryScanIndex; decide),hACand]
    have hColumn : t.data Scalar.targetColumnAmount = ∑ j,T.amount j d :=
      hTP.trans (hRPaid'.trans (transfer_column_total E q S i d hx).symm)
    refine ⟨t,_,hBound,eWhole,hTEnc,hTAddr,hRow,hTC.trans hRCap,hColumn,hTF.trans hRPass,hCand,?_⟩
    intro u hu
    have hv : (u=91 ∨ u=101 ∨ u=103) ∨ u=102 := hu
    have hUb : u ≤ 106 := by omega
    have hNoW : ¬ withdrawalScalar u := by
      unfold withdrawalScalar Scalar.mask Scalar.amount Scalar.utility Scalar.temporary Scalar.needed
      omega
    have hNoR : ¬ raiseScratch u := by
      unfold raiseScratch Scalar.available Scalar.amount Scalar.increase Scalar.temporary Scalar.targetColumnAmount Scalar.needed
      omega
    have hNoO : ¬ ordinaryScratch u := by
      unfold ordinaryScratch Scalar.mask Scalar.amount Scalar.paid Scalar.utility Scalar.favorite Scalar.temporary Scalar.ratio
      omega
    rw [hTFrame u hUb hNoW,hRD u hNoR (by omega),hBD u hNoO]
    exact hAControl u hu
  · have hTest : (RAM.Cond.scalarLT Scalar.zero Scalar.targetUtility).test a = false := by
      simp [RAM.Cond.test,ha.zero,hAx,hx]
    have eWhole : RAM.Block.Eval (RAM.Memory.AllData P) transferSupportingVoter s (k+1) a := by
      unfold transferSupportingVoter
      exact eA.seq (RAM.Block.Eval.branchFalse hTest (RAM.Block.Eval.skip eA.safe_end))
    have hEq : T = S := by simp [T,rationalVoterTransfer,hx]
    have hBound : k+1 ≤ m*(16*m+72)+68 := by
      rw [show m*(16*m+72)=m*(16*m+31)+41*m by ring]
      omega
    refine ⟨a,k+1,hBound,eWhole,?_,hAAddr,hARow,hACap,?_,hAPass,hACand,hAControl⟩
    · change EncodedSearchState E q δ T a
      rw [hEq]
      exact ha
    · change a.data Scalar.targetColumnAmount = ∑ j, T.amount j d
      rw [hEq]
      exact hAPaid

end AdditamentPB.SearchRAM
