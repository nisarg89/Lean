import AdditamentCore.Proofs.Computation.ClippingRAM

/-! A fixed scan for the first exact-equality offer, and its committee update. -/

set_option autoImplicit false

namespace AdditamentPB.SearchRAM

open scoped BigOperators
open OAI.Optimization.LinearProgramming

variable {n m : ℕ}

structure OrdinaryScanSafe (P : ℚ → Prop) (E : RationalElection n m)
    (q : ℚ) (S : RationalSearchState n m) : Prop where
  zero : P 0
  one : P 1
  caps : ∀ c : Fin m, P (q * E.cost c)
  paid : ∀ (i : Fin n) j, j ≤ m → P (ordinaryPaidPrefixOf S i j)
  unspent : ∀ i, P (rationalUnspent S i)
  rates : ∀ i, P (rationalUnspent S i / E.reserveSize S.selected i)
  offers : ∀ i c, P (rationalOffer E S i c)
  totals : ∀ (c : Fin m) j, j ≤ n → P (ordinaryOfferPrefix E S c j)

def equalityCandidate (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m) :
    Option (Fin m) :=
  (List.finRange m).find? fun c =>
    decide (c ∉ S.selected ∧ (∑ i, rationalOffer E S i c) = q * E.cost c)

def EqualityRegisters (out : RAM.Memory ℚ) (c : Option (Fin m)) : Prop :=
  match c with
  | none => out.data Scalar.found = 0
  | some j => out.data Scalar.found = 1 ∧ out.index Address.targetOffset = j.val ∧
      out.index Address.targetSelected = out.index Address.selectedBase+j.val

private theorem recordEquality_correct (P : ℚ → Prop) (s : RAM.Memory ℚ)
    (hs : s.AllData P) (h1 : P 1) :
    ∃ t k, k ≤ 4 ∧ RAM.Block.Eval (RAM.Memory.AllData P) recordEquality s k t ∧
      (if s.data Scalar.offerSum = s.data Scalar.columnCap then
        t.data Scalar.found = 1 ∧ t.index Address.targetSelected = s.index Address.selectedPointer
      else t = s) ∧
      (∀ a, a ≠ Scalar.found → t.data a = s.data a) ∧
      ∀ a, a ≠ Address.targetSelected → t.index a = s.index a := by
  by_cases hlt : s.data Scalar.columnCap < s.data Scalar.offerSum
  · have hb : (RAM.Cond.scalarLT Scalar.columnCap Scalar.offerSum).test s = true := by
      simp [RAM.Cond.test,hlt]
    exact ⟨s,2,by decide,.branchTrue hb (.skip hs),
      by simp [ne_of_gt hlt],fun _ _ => rfl,fun _ _ => rfl⟩
  · have hb : (RAM.Cond.scalarLT Scalar.columnCap Scalar.offerSum).test s = false := by
      simp [RAM.Cond.test,hlt]
    by_cases hgt : s.data Scalar.offerSum < s.data Scalar.columnCap
    · have h : (RAM.Cond.scalarLT Scalar.offerSum Scalar.columnCap).test s = true := by
        simp [RAM.Cond.test,hgt]
      exact ⟨s,3,by decide,.branchFalse hb (.branchTrue h (.skip hs)),
        by simp [hgt.ne],fun _ _ => rfl,fun _ _ => rfl⟩
    · have h : (RAM.Cond.scalarLT Scalar.offerSum Scalar.columnCap).test s = false := by
        simp [RAM.Cond.test,hgt]
      have he := (le_of_not_gt hlt).antisymm (le_of_not_gt hgt)
      let s1 := s.putData Scalar.found 1
      let t := s1.putIndex Address.targetSelected (s.index Address.selectedPointer)
      have hs1 : s1.AllData P := hs.putData _ h1
      have ht : t.AllData P := hs1
      have e1 := RAM.Block.Eval.op_const s Scalar.found 1 hs hs1
      have e2 := RAM.Block.Eval.op_addrCopy s1 Address.targetSelected Address.selectedPointer hs1 ht
      refine ⟨t,4,by decide,.branchFalse hb (.branchFalse h (e1.seq (e2.seq (.skip ht)))),?_,?_,?_⟩
      · rw [ite_eq_left he]
        exact ⟨by simp [t,s1],RAM.Memory.putIndex_same ..⟩
      · intro a ha
        exact RAM.Memory.putData_ne _ ha _
      · intro a ha
        exact RAM.Memory.putIndex_ne _ ha _

theorem candidateProbe_evaluate (P : ℚ → Prop) (s : RAM.Memory ℚ)
    {E : RationalElection n m} {q δ : ℚ} {S : RationalSearchState n m} (c : Fin m)
    (hE : EncodedSearchState E q δ S s) (hs : s.AllData P) (hA : OrdinaryScanSafe P E q S)
    (hcolumn : s.index Address.column = c.val)
    (hcost : s.index Address.costPointer = s.index Address.costBase+c.val) :
    ∃ t k, k ≤ n*(28*m+27)+12 ∧ RAM.Block.Eval (RAM.Memory.AllData P) ordinaryProbe s k t ∧
      EncodedSearchState E q δ S t ∧
      (if (∑ i, rationalOffer E S i c) = q * E.cost c then
        t.data Scalar.found = 1 ∧ t.index Address.targetSelected = s.index Address.selectedPointer
      else t.data Scalar.found = s.data Scalar.found) ∧
      t.index Address.targetOffset = c.val ∧
      t.index Address.column = s.index Address.column ∧
      t.index Address.costPointer = s.index Address.costPointer ∧
      t.index Address.selectedPointer = s.index Address.selectedPointer ∧
      ∀ a, SearchControl a → t.data a = s.data a := by
  let a := s.putIndex Address.targetOffset c.val
  let b := a.putData Scalar.cost (E.cost c)
  let z := b.putData Scalar.columnCap (q*E.cost c)
  have ha : a.AllData P := hs
  have hb : b.AllData P := ha.putData _ (hE.costs c ▸ hs _)
  have hz : z.AllData P := hb.putData _ (hA.caps c)
  have e1 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.addrCopy Address.targetOffset Address.column)) s 1 a := by
    simpa only [hcolumn] using RAM.Block.Eval.op_addrCopy s Address.targetOffset Address.column hs
      (show (s.putIndex Address.targetOffset (s.index Address.column)).AllData P from hs)
  have hReadCost : a.data (a.index Address.costPointer) = E.cost c := by
    change s.data (a.index Address.costPointer) = E.cost c
    rw [RAM.Memory.putIndex_ne _ (by decide : Address.costPointer ≠ Address.targetOffset),hcost]
    exact hE.costs c
  have e2 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.load Scalar.cost Address.costPointer)) a 1 b := by
    have h : (a.putData Scalar.cost (a.data (a.index Address.costPointer))).AllData P := by
      rw [hReadCost]
      exact hb
    simpa only [hReadCost] using RAM.Block.Eval.op_load a _ _ ha h
  have hMul : b.data Scalar.q * b.data Scalar.cost = q*E.cost c := by simp [b,a,hE.rate]
  have e3 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.mul Scalar.columnCap Scalar.q Scalar.cost)) b 1 z := by
    have h : (b.putData Scalar.columnCap (b.data Scalar.q*b.data Scalar.cost)).AllData P := by
      rw [hMul]
      exact hz
    simpa only [hMul] using RAM.Block.Eval.op_mul b _ _ _ hb h
  have hEZ : EncodedSearchState E q δ S z := hE.frame
    (fun d hd => by
      rcases hd with hd | hd
      · simp [encodedScalars] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · simp only [z,b,a,RAM.Memory.putIndex_data,
          RAM.Memory.putData_ne _ (by change d ≠ 70; omega),
          RAM.Memory.putData_ne _ (by change d ≠ 69; omega)])
    (fun d hd => by
      simp [encodedPointers] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  have hTarget : z.index Address.targetOffset = c.val := by simp [z,b,a]
  obtain ⟨v,l,hl,ev,hVsum,hEV,hVD,hVI⟩ := ordinaryTargetTotal_correct P z c hEZ hz hTarget
    hA.zero hA.paid (fun i => ⟨hA.unspent i,hA.rates i,hA.offers i c⟩) (hA.totals c)
  have hVcap : v.data Scalar.columnCap = q * E.cost c := by
    rw [hVD _ (by simp [ordinaryTotalScratch,ordinaryScratch])]
    exact RAM.Memory.putData_same ..
  obtain ⟨t,r,hr,er,hR,hRD,hRI⟩ := recordEquality_correct P v ev.safe_end hA.one
  have hET : EncodedSearchState E q δ S t := hEV.frame
    (fun d hd => hRD d (by
      rcases hd with hd | hd
      · simp [encodedScalars] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · change d ≠ 78
        omega))
    (fun d hd => hRI d (by
      simp [encodedPointers] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  have hSel : v.index Address.selectedPointer = s.index Address.selectedPointer := by
    rw [hVI _ (by simp [ordinaryTotalIndex,ordinaryScanIndex])]
    simp [z,b,a]
  refine ⟨t,3+(l+r),by omega,.seq (.seq e1 (.seq e2 (.seq e3 (.skip hz)))) (.seq ev er),hET,?_,?_,?_,?_,?_,?_⟩
  · rw [hVsum,hVcap] at hR
    by_cases hEq : (∑ i, rationalOffer E S i c) = q * E.cost c
    · rw [ite_eq_left hEq] at hR ⊢
      exact ⟨hR.1,hR.2.trans hSel⟩
    · rw [ite_eq_right hEq] at hR ⊢
      rw [hR,hVD _ (by simp [ordinaryTotalScratch,ordinaryScratch])]
      rfl
  · rw [hRI _ (by decide),hVI _ (by simp [ordinaryTotalIndex,ordinaryScanIndex]),hTarget]
  · rw [hRI _ (by decide),hVI _ (by simp [ordinaryTotalIndex,ordinaryScanIndex])]
    simp [z,b,a]
  · rw [hRI _ (by decide),hVI _ (by simp [ordinaryTotalIndex,ordinaryScanIndex])]
    simp [z,b,a]
  · exact (hRI _ (by decide)).trans hSel
  · intro d hd
    have hf : d ≠ Scalar.found := by rcases hd with rfl | rfl | rfl <;> decide
    have hs : ¬ ordinaryTotalScratch d := by
      rcases hd with rfl | rfl | rfl <;> simp [ordinaryTotalScratch,ordinaryScratch]
    rw [hRD _ hf,hVD _ hs]
    rcases hd with rfl | rfl | rfl <;> rfl

private def equalityPrefix (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m)
    (j : ℕ) : Option (Fin m) :=
  ((List.finRange m).take j).find? fun c =>
    decide (c ∉ S.selected ∧ (∑ i, rationalOffer E S i c) = q * E.cost c)

private theorem equalityPrefix_succ (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) {j : ℕ} (hj : j < m) :
    let c : Fin m := ⟨j,hj⟩
    equalityPrefix E q S (j+1) = (equalityPrefix E q S j).or
      (if c ∉ S.selected ∧ (∑ i, rationalOffer E S i c) = q * E.cost c then some c else none) := by
  unfold equalityPrefix
  rw [List.take_succ_eq_append_getElem (by simpa using hj),List.find?_append]
  by_cases hc : (⟨j,hj⟩ : Fin m) ∈ S.selected <;>
    by_cases he : (∑ i, rationalOffer E S i ⟨j,hj⟩) = q * E.cost ⟨j,hj⟩ <;>
    simp [List.find?,hc,he]

private theorem encodedScalars_not_mask {a : ℕ} (ha : encodedScalars a) :
    a ≠ Scalar.mask := by
  rcases ha with hm | hm
  · simp [encodedScalars] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · change a ≠ 67
    omega

private theorem encodedScalars_not_found {a : ℕ} (ha : encodedScalars a) :
    a ≠ Scalar.found := by
  rcases ha with hm | hm
  · simp [encodedScalars] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · change a ≠ 78
    omega

private theorem advanceColumn_encoded {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} {s : RAM.Memory ℚ}
    (h : EncodedSearchState E q δ S s) : EncodedSearchState E q δ S (columnScanAdvance s) :=
  h.frame (fun _ _ => rfl) (by
    intro a ha
    simp [encodedPointers] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)

theorem advanceColumn_equality {s : RAM.Memory ℚ} {o : Option (Fin m)}
    (h : EqualityRegisters s o) : EqualityRegisters (columnScanAdvance s) o := by
  cases o with
  | none => exact h
  | some c =>
    have h' : s.data Scalar.found = 1 ∧ s.index Address.targetOffset = c.val ∧
        s.index Address.targetSelected = s.index Address.selectedBase+c.val := h
    change (columnScanAdvance s).data Scalar.found = 1 ∧
      (columnScanAdvance s).index Address.targetOffset = c.val ∧
      (columnScanAdvance s).index Address.targetSelected =
        (columnScanAdvance s).index Address.selectedBase+c.val
    simpa [columnScanAdvance] using h'

private theorem ordinaryCandidate_step {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} (P : ℚ → Prop) (s : RAM.Memory ℚ) (c : Fin m)
    (o : Option (Fin m)) (hS : EncodedSearchState E q δ S s) (hs : s.AllData P)
    (hA : OrdinaryScanSafe P E q S) (hEq : EqualityRegisters s o)
    (hCol : s.index Address.column = c.val)
    (hCost : s.index Address.costPointer = s.index Address.costBase+c.val)
    (hSel : s.index Address.selectedPointer = s.index Address.selectedBase+c.val) :
    ∃ t k, k ≤ n*(28*m+27)+15 ∧
      RAM.Block.Eval (RAM.Memory.AllData P) ordinaryCandidate s k t ∧
      EncodedSearchState E q δ S t ∧
      EqualityRegisters t (o.or (if c ∉ S.selected ∧
        (∑ i, rationalOffer E S i c) = q * E.cost c then some c else none)) ∧
      t.index Address.column = s.index Address.column ∧
      t.index Address.costPointer = s.index Address.costPointer ∧
      t.index Address.selectedPointer = s.index Address.selectedPointer ∧
      ∀ a, SearchControl a → t.data a = s.data a := by
  let u := s.putData Scalar.mask (s.data (s.index Address.selectedPointer))
  have hu : u.AllData P := hs.putData _ (hs _)
  have e1 := RAM.Block.Eval.op_load s Scalar.mask Address.selectedPointer hs hu
  have hU : EncodedSearchState E q δ S u := hS.frame
    (fun a ha => RAM.Memory.putData_ne _ (encodedScalars_not_mask ha) _) (fun _ _ => rfl)
  have hUF : u.data Scalar.found = s.data Scalar.found := by simp [u]
  have hUM : u.data Scalar.mask = if c ∈ S.selected then 1 else 0 :=
    (RAM.Memory.putData_same ..).trans ((congrArg s.data hSel).trans (hS.selected c))
  by_cases hf : 0 < s.data Scalar.found
  · have hf' : (RAM.Cond.scalarLT Scalar.zero Scalar.found).test u = true := by
      simp [RAM.Cond.test,hU.zero,hUF,hf]
    cases o with
    | none =>
      change s.data Scalar.found = 0 at hEq
      rw [hEq] at hf
      exact (lt_irrefl _ hf).elim
    | some d =>
      change s.data Scalar.found = 1 ∧ s.index Address.targetOffset = d.val ∧
        s.index Address.targetSelected = s.index Address.selectedBase+d.val at hEq
      refine ⟨u,3,by omega,e1.seq (.branchTrue hf' (.skip hu)),hU,?_,rfl,rfl,rfl,?_⟩
      · exact ⟨hUF.trans hEq.1,hEq.2⟩
      · intro a ha
        rcases ha with rfl | rfl | rfl <;> rfl
  · have hf' : (RAM.Cond.scalarLT Scalar.zero Scalar.found).test u = false := by
      simp [RAM.Cond.test,hU.zero,hUF,hf]
    have ho : o = none := by
      cases o with
      | none => rfl
      | some d =>
        change s.data Scalar.found = 1 ∧ _ at hEq
        rw [hEq.1] at hf
        norm_num at hf
    subst o
    by_cases hsel : c ∈ S.selected
    · have hsel' : (RAM.Cond.scalarLT Scalar.zero Scalar.mask).test u = true := by
        simp [RAM.Cond.test,hU.zero,hUM,hsel]
      refine ⟨u,4,by omega,e1.seq (.branchFalse hf' (.branchTrue hsel' (.skip hu))),hU,?_,rfl,rfl,rfl,?_⟩
      · simpa [hsel,EqualityRegisters] using (hUF.trans (show s.data Scalar.found = 0 from hEq))
      · intro a ha
        rcases ha with rfl | rfl | rfl <;> rfl
    · have hsel' : (RAM.Cond.scalarLT Scalar.zero Scalar.mask).test u = false := by
        simp [RAM.Cond.test,hU.zero,hUM,hsel]
      obtain ⟨v,l,hl,ev,hVE,hV,hTarget,hVcol,hVcost,hVsel,hCtrl⟩ :=
        candidateProbe_evaluate P u c hU hu hA hCol hCost
      refine ⟨v,l+3,by omega,?_,hVE,?_,hVcol,hVcost,hVsel,?_⟩
      · have hK : l+3 = 1+(1+(1+l)) := by omega
        rw [hK]
        exact e1.seq (.branchFalse hf' (.branchFalse hsel' ev))
      · by_cases heq : (∑ i, rationalOffer E S i c) = q * E.cost c
        · rw [ite_eq_left heq] at hV
          simp [hsel,heq,EqualityRegisters]
          exact ⟨hV.1,hTarget,hV.2.trans (hSel.trans (congrArg (fun a => a+c.val)
            (hEBase hVE hS)))⟩
        · rw [ite_eq_right heq] at hV
          simp [heq,EqualityRegisters]
          exact hV.trans (hUF.trans (show s.data Scalar.found = 0 from hEq))
      · intro a ha
        rw [hCtrl a ha]
        rcases ha with rfl | rfl | rfl <;> rfl
where
  hEBase {s t : RAM.Memory ℚ} {q δ : ℚ} {S : RationalSearchState n m}
      (hT : EncodedSearchState E q δ S t) (hS : EncodedSearchState E q δ S s) :
      s.index Address.selectedBase = t.index Address.selectedBase :=
    hS.selectedBase.trans hT.selectedBase.symm

theorem ordinaryFind_with_control {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} (P : ℚ → Prop) (s : RAM.Memory ℚ)
    (hS : EncodedSearchState E q δ S s) (hs : s.AllData P) (hA : OrdinaryScanSafe P E q S) :
    ∃ t k, k ≤ m*(n*(28*m+27)+20)+5 ∧ RAM.Block.Eval (RAM.Memory.AllData P) ordinaryFind s k t ∧
      EncodedSearchState E q δ S t ∧ EqualityRegisters t (equalityCandidate E q S) ∧
      ∀ a, SearchControl a → t.data a = s.data a := by
  let z := s.putData Scalar.found 0
  have hz : z.AllData P := hs.putData _ hA.zero
  have e0 := RAM.Block.Eval.op_const s Scalar.found 0 hs hz
  have hzEnc : EncodedSearchState E q δ S z :=
    hS.frame (fun a ha => RAM.Memory.putData_ne _ (encodedScalars_not_found ha) _) (fun _ _ => rfl)
  let I (j : ℕ) (s : RAM.Memory ℚ) :=
    EncodedSearchState E q δ S s ∧ EqualityRegisters s (equalityPrefix E q S j) ∧
      ∀ a, SearchControl a → s.data a = z.data a
  have hI : I 0 (columnScanStart z) := by
    refine ⟨hzEnc.frame (fun _ _ => rfl) (by
      intro a ha
      simp [encodedPointers] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl), ?_,fun _ _ => rfl⟩
    simpa [EqualityRegisters,equalityPrefix,columnScanStart,z]
  obtain ⟨t,k,hk,et,_,hT,hEq,hCtrl⟩ := forColumns_correct P z m (n*(28*m+27)+15)
    ordinaryCandidate I hz hS.candidates hI (by
      intro j hj w hw hCur hW
      obtain ⟨hEnc,hEq,hCtrl⟩ := hW
      let c : Fin m := ⟨j,hj⟩
      have hCost : w.index Address.costPointer = w.index Address.costBase+c.val := by
        rw [hCur.cost,hEnc.costBase]
        exact congrArg (fun x => x+j) hS.costBase
      have hSelected : w.index Address.selectedPointer = w.index Address.selectedBase+c.val := by
        rw [hCur.selected,hEnc.selectedBase]
        exact congrArg (fun x => x+j) hS.selectedBase
      obtain ⟨v,l,hl,ev,hV,hVeq,hVcol,hVcost,hVsel,hVctrl⟩ :=
        ordinaryCandidate_step P w c (equalityPrefix E q S j) hEnc hw hA hEq
          hCur.column hCost hSelected
      refine ⟨v,l,hl,ev,⟨hV.candidates,hVcol.trans hCur.column,hVcost.trans hCur.cost,
        hVsel.trans hCur.selected⟩,advanceColumn_encoded hV,?_,?_⟩
      · rw [equalityPrefix_succ E q S hj]
        exact advanceColumn_equality hVeq
      · intro a ha
        exact (hVctrl a ha).trans (hCtrl a ha))
  have hFin : equalityPrefix E q S m = equalityCandidate E q S := by
    unfold equalityPrefix equalityCandidate
    rw [List.take_of_length_le (by simp)]
  refine ⟨t,1+k,?_,e0.seq et,hT,hFin ▸ hEq,?_⟩
  swap
  · intro a ha
    rw [hCtrl a ha]
    rcases ha with rfl | rfl | rfl <;> rfl
  change k ≤ m*(n*(28*m+27)+15+5)+4 at hk
  have hm : n*(28*m+27)+15+5 = n*(28*m+27)+20 := by omega
  rw [hm] at hk
  omega



theorem ordinaryFind_correct {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} (P : ℚ → Prop) (s : RAM.Memory ℚ)
    (hS : EncodedSearchState E q δ S s) (hs : s.AllData P) (hA : OrdinaryScanSafe P E q S) :
    ∃ t k, k ≤ m*(n*(28*m+27)+20)+5 ∧ RAM.Block.Eval (RAM.Memory.AllData P) ordinaryFind s k t ∧
      EncodedSearchState E q δ S t ∧ EqualityRegisters t (equalityCandidate E q S) := by
  obtain ⟨t,k,hk,ev,hT,hEq,_⟩ := ordinaryFind_with_control P s hS hs hA
  exact ⟨t,k,hk,ev,hT,hEq⟩

private def ordinaryInsertPrefix (E : RationalElection n m) (S : RationalSearchState n m)
    (c : Fin m) (j : ℕ) : RationalSearchState n m :=
  { S with amount := fun i d =>
      if i.val < j ∧ d = c then rationalOffer E S i c else S.amount i d }

private theorem ordinaryInsertPrefix_zero (E : RationalElection n m)
    (S : RationalSearchState n m) (c : Fin m) : ordinaryInsertPrefix E S c 0 = S := by
  cases S
  simp [ordinaryInsertPrefix]

private theorem ordinaryInsertPrefix_succ (E : RationalElection n m)
    (S : RationalSearchState n m) (c : Fin m) (i : Fin n) :
    let T := ordinaryInsertPrefix E S c i.val;
    let newRow := Function.update (T.amount i) c (rationalOffer E S i c);
    ({T with amount := Function.update T.amount i newRow} : RationalSearchState n m) =
      ordinaryInsertPrefix E S c (i.val+1) := by
  cases S
  unfold ordinaryInsertPrefix
  congr 1
  funext a d
  by_cases ha : a = i
  · subst a
    by_cases hd : d = c
    · subst d
      simp
    · simp [Function.update_of_ne hd,hd]
  · have hne : a.val ≠ i.val := fun h => ha (Fin.ext h)
    have hlt : a.val < i.val+1 ↔ a.val < i.val := by omega
    simp only [Function.update_of_ne ha,hlt]

private theorem ordinaryFrame_index {a : ℕ} (ha : encodedPointers a) :
    ¬ ordinaryScanIndex a ∧ a ≠ Address.utilityTarget ∧ a ≠ Address.amountTarget ∧ a ≠ Address.offsetCounter := by
  simp [encodedPointers] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ordinaryScanIndex]

private theorem ordinaryFrame_data {a : ℕ} (ha : encodedScalars a) :
    ¬ ordinaryScratch a ∧ a ≠ Scalar.targetUtility ∧ a ≠ Scalar.offer := by
  rcases ha with hm | hm
  · simp [encodedScalars] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ordinaryScratch]
  · simp only [ordinaryScratch,Scalar.mask,Scalar.amount,Scalar.paid,Scalar.utility,Scalar.favorite,
      Scalar.temporary,Scalar.ratio,Scalar.targetUtility,Scalar.offer]
    omega

theorem insertOrdinary_with_control {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} (P : ℚ → Prop) (s : RAM.Memory ℚ) (c : Fin m)
    (hS : EncodedSearchState E q δ S s) (hs : s.AllData P)
    (hA : OrdinaryScanSafe P E q S)
    (hc : c ∉ S.selected) (hC : EqualityRegisters s (some c))
    (hClip : let A : RationalSearchState n m :=
      ⟨insert c S.selected, fun i d => if d = c then rationalOffer E S i c else S.amount i d⟩
      ∀ i, ClippingRowSafe P A.selected (E.utility i) (A.amount i) (E.reserveSize A.selected i)) :
    ∃ t k, k ≤ n*(m*(16*m+86)+63)+9 ∧ RAM.Block.Eval (RAM.Memory.AllData P) insertOrdinary s k t ∧
      EncodedSearchState E q δ (rationalAdd E S c) t ∧
      ∀ a, SearchControl a → t.data a = s.data a := by
  obtain ⟨_,hOffset,hSel⟩ := hC
  let I (j : ℕ) (t : RAM.Memory ℚ) :=
    EncodedSearchState E q δ (ordinaryInsertPrefix E S c j) t ∧
      t.index Address.targetOffset = c.val ∧
      t.index Address.targetSelected = t.index Address.selectedBase+c.val ∧
      ∀ a, SearchControl a → t.data a = s.data a
  have hI : I 0 (voterScanStart s) := by
    refine ⟨?_,?_,?_,fun _ _ => rfl⟩
    · rw [ordinaryInsertPrefix_zero]
      apply hS.frame (t := voterScanStart s) (fun _ _ => rfl)
      intro a ha
      simp [encodedPointers] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · simpa [voterScanStart] using hOffset
    · simpa [voterScanStart] using hSel
  obtain ⟨z,l,hl,ez,_,hZE,_,hZS,hZCtrl⟩ := forVoters_correct P s n m (20*m+18)
    (.seq ordinaryTargetOffer (.op (.store Address.amountTarget Scalar.offer))) I
    hs hS.voters hS.candidates hI (by
      intro j hj w hw hCur hW
      obtain ⟨hWE,hWT,hWS,hWCtrl⟩ := hW
      let i : Fin n := ⟨j,hj⟩
      let T := ordinaryInsertPrefix E S c j
      have hu : w.index Address.utilityRow = w.index Address.utilityBase+i.val*m := by
        rw [hCur.utility,hWE.utilityBase,hS.utilityBase] <;> rfl
      have hp : w.index Address.amountRow = w.index Address.amountBase+i.val*m := by
        rw [hCur.amount,hWE.amountBase,hS.amountBase] <;> rfl
      have hSame : T.amount i = S.amount i := by
        funext d
        simp [T,ordinaryInsertPrefix,i]
      have hPaid (j : ℕ) : ordinaryPaidPrefixOf T i j = ordinaryPaidPrefixOf S i j := by
        simp only [ordinaryPaidPrefixOf,hSame]
        rfl
      have hSpent : rationalUnspent T i = rationalUnspent S i := by
        simp only [rationalUnspent,hSame]
        rfl
      have hOffer : rationalOffer E T i c = rationalOffer E S i c := by
        simp only [rationalOffer,hSpent]
        rfl
      obtain ⟨v,p,hp',ev,hOfferV,hAaddr,hVD,hVI⟩ := ordinaryTargetOffer_correct P w i c hWE hw hu hp hWT
        hA.zero (fun r hr => by rw [hWE.ordinaryPaid_prefix i hp r hr,hPaid]; exact hA.paid i r hr)
        (by rw [hSpent]; exact hA.unspent i) (by rw [hSpent]; exact hA.rates i)
        (by rw [hOffer]; exact hA.offers i c)
      have hEV : EncodedSearchState E q δ T v := hWE.frame (fun d hd => by
        obtain ⟨h1,h2,h3⟩ := ordinaryFrame_data hd
        exact hVD d h1 h2 h3)
        (fun d hd => by
          obtain ⟨h1,h2,h3,h4⟩ := ordinaryFrame_index hd
          exact hVI d h1 h2 h3 h4)
      have hVA : v.index Address.amountTarget = v.index Address.amountBase+i.val*m+c.val := by
        rw [hAaddr,hWE.amountBase,hEV.amountBase]
      have hv := ev.safe_end
      let t := v.putData (v.index Address.amountTarget) (v.data Scalar.offer)
      have ht : t.AllData P := hv.putData _ (hv _)
      have eStore := RAM.Block.Eval.op_store v Address.amountTarget Scalar.offer hv ht
      have hTE : EncodedSearchState E q δ (ordinaryInsertPrefix E S c (j+1)) t := by
        unfold t
        rw [hVA,hOfferV,hOffer]
        have h := hEV.writeAmount i c (rationalOffer E S i c)
        have hEq := ordinaryInsertPrefix_succ E S c i
        simp only [show i.val = j from rfl] at hEq
        rw [hEq] at h
        exact h
      have hvIndex (a : ℕ) (h1 : ¬ ordinaryScanIndex a) (h2 : a ≠ Address.utilityTarget)
          (h3 : a ≠ Address.amountTarget) (h4 : a ≠ Address.offsetCounter) :
          t.index a = w.index a := hVI a h1 h2 h3 h4
      refine ⟨t,p+1,by omega,ev.seq eStore,?_,?_⟩
      · refine ⟨hTE.voters,hTE.candidates,?_,?_,?_⟩
        · exact (hvIndex _ (by simp [ordinaryScanIndex]) (by decide) (by decide) (by decide)).trans hCur.row
        · exact (hvIndex _ (by simp [ordinaryScanIndex]) (by decide) (by decide) (by decide)).trans hCur.utility
        · exact (hvIndex _ (by simp [ordinaryScanIndex]) (by decide) (by decide) (by decide)).trans hCur.amount
      · refine ⟨hTE.frame (fun _ _ => rfl) (by
          intro a ha
          simp [encodedPointers] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl),?_,?_,?_⟩
        · have hp : t.index Address.targetOffset = c.val :=
            (hvIndex _ (by simp [ordinaryScanIndex]) (by decide) (by decide) (by decide)).trans hWT
          simpa [voterScanAdvance] using hp
        · have hS : t.index Address.targetSelected = t.index Address.selectedBase+c.val := by
            rw [hvIndex _ (by simp [ordinaryScanIndex]) (by decide) (by decide) (by decide),
              hvIndex _ (by simp [ordinaryScanIndex]) (by decide) (by decide) (by decide)]
            exact hWS
          simpa [voterScanAdvance] using hS
        · intro a ha
          have hhi : 106 < v.index Address.amountTarget := by
            rw [hVA,hEV.amountBase]
            unfold stagedInputBase
            omega
          have hle := searchControl_le ha
          have hNe : a ≠ v.index Address.amountTarget := by omega
          have h1 : ¬ ordinaryScratch a := by rcases ha with rfl | rfl | rfl <;> simp [ordinaryScratch]
          have h2 : a ≠ Scalar.targetUtility := by rcases ha with rfl | rfl | rfl <;> decide
          have h3 : a ≠ Scalar.offer := by rcases ha with rfl | rfl | rfl <;> decide
          exact (RAM.Memory.putData_ne _ hNe _).trans ((hVD a h1 h2 h3).trans (hWCtrl a ha)))
  let u := z.putData (z.index Address.targetSelected) (z.data Scalar.one)
  have hu : u.AllData P := ez.safe_end.putData _ (ez.safe_end _)
  have e1 := RAM.Block.Eval.op_store z Address.targetSelected Scalar.one ez.safe_end hu
  let A : RationalSearchState n m :=
    ⟨insert c S.selected, fun i d => if d = c then rationalOffer E S i c else S.amount i d⟩
  have hAE : EncodedSearchState E q δ A u := by
    unfold u
    rw [hZS,hZE.one]
    have h := hZE.writeSelection c true
    change EncodedSearchState E q δ
      ⟨insert c S.selected, (ordinaryInsertPrefix E S c n).amount⟩
      (z.putData (z.index Address.selectedBase+c.val) 1) at h
    have hEq : (ordinaryInsertPrefix E S c n).amount = A.amount := by
      funext i d
      simp [ordinaryInsertPrefix,A,i.isLt]
    rwa [hEq] at h
  obtain ⟨t,p,hp,et,hT,hTCtrl⟩ := clipAllRows_with_control P u hAE hu hClip
  have hL : 20*m+18+8*m+9 = 28*m+27 := by omega
  rw [hL] at hl
  have hSum : n*(28*m+27)+4+1+(n*(m*(16*m+58)+36)+4) = n*(m*(16*m+86)+63)+9 := by ring
  refine ⟨t,l+(1+p),by omega,.seq ez (.seq e1 et),hT,?_⟩
  intro a ha
  have hhi : 106 < z.index Address.targetSelected := by
    rw [hZS,hZE.selectedBase]
    unfold stagedInputBase
    omega
  have hle := searchControl_le ha
  exact (hTCtrl a ha).trans ((RAM.Memory.putData_ne _ (by omega) _).trans (hZCtrl a ha))


theorem insertOrdinary_correct {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} (P : ℚ → Prop) (s : RAM.Memory ℚ) (c : Fin m)
    (hS : EncodedSearchState E q δ S s) (hs : s.AllData P)
    (hA : OrdinaryScanSafe P E q S)
    (hc : c ∉ S.selected) (hC : EqualityRegisters s (some c))
    (hClip : let A : RationalSearchState n m :=
      ⟨insert c S.selected, fun i d => if d = c then rationalOffer E S i c else S.amount i d⟩
      ∀ i, ClippingRowSafe P A.selected (E.utility i) (A.amount i) (E.reserveSize A.selected i)) :
    ∃ t k, k ≤ n*(m*(16*m+86)+63)+9 ∧ RAM.Block.Eval (RAM.Memory.AllData P) insertOrdinary s k t ∧
      EncodedSearchState E q δ (rationalAdd E S c) t := by
  obtain ⟨t,k,hk,ev,hT,_⟩ := insertOrdinary_with_control P s c hS hs hA hc hC hClip
  exact ⟨t,k,hk,ev,hT⟩

end AdditamentPB.SearchRAM
