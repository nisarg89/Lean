import AdditamentCore.Proofs.Computation.PreparationRAM
import AdditamentCore.Proofs.Computation.SelectionRAM
import Algorithms.RAMFrame

/-! The two voter scans and counted preparation passes of the voting RAM. -/

set_option autoImplicit false

namespace AdditamentPB.SearchRAM

open OAI.Optimization.LinearProgramming

variable {n m : ℕ}

def targetDemandPrefix (E : RationalElection n m) (S : RationalSearchState n m)
    (d : Fin m) (j : ℕ) : ℚ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j), E.utility i d * rationalTargetRate E S d i

def preparationPrefix (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m)
    (d : Fin m) (j : ℕ) : RationalSearchState n m :=
  ((List.finRange n).take j).foldl (fun U i => rationalVoterTransfer E q d (rationalTargetRate E S d i) U i) S

structure PreparationPassArithmetic (P : ℚ → Prop) (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) : Prop where
  positive : ∃ c ∈ S.selected, 0 < q*E.cost c-∑ i, S.amount i c
  caps : ∀ c, P (q*E.cost c)
  paid : ∀ c j, j ≤ n → P (targetPaidPrefix S c j)
  deficits : ∀ c, P (q*E.cost c-∑ i, S.amount i c)
  target : ∀ d, mostUnderfunded E q S = some d → ∀ i, TargetClipArithmetic P E q δ S i d
  demand : ∀ d, mostUnderfunded E q S = some d → ∀ j ≤ n, P (targetDemandPrefix E S d j)
  guard : ∀ d, mostUnderfunded E q S = some d → P (q*E.cost d-δ/2)
  transfer : ∀ d, mostUnderfunded E q S = some d → ∀ i : Fin n,
    SupportingTransferArithmetic P E q δ (preparationPrefix E q S d i.val) i d

/-- The target pointer and its selected cell use the output state's layout. -/
structure PreparationChoice (d : Fin m) (mem : RAM.Memory ℚ) : Prop where
  target : mem.index Address.targetCandidate = d.val
  mask : mem.index Address.targetSelected = mem.index Address.selectedBase+d.val

private theorem targetDemandPrefix_succ (E : RationalElection n m) (S : RationalSearchState n m)
    (d : Fin m) (i : Fin n) :
    targetDemandPrefix E S d (i.val+1) = targetDemandPrefix E S d i.val + E.utility i d * rationalTargetRate E S d i := by
  unfold targetDemandPrefix
  have hSet : Finset.univ.filter (fun j : Fin n => j.val < i.val+1) =
      insert i (Finset.univ.filter (fun j : Fin n => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  rw [hSet,Finset.sum_insert (by simp),add_comm]

private theorem targetDemandPrefix_done (E : RationalElection n m) (S : RationalSearchState n m) (d : Fin m) :
    targetDemandPrefix E S d n = ∑ i, E.utility i d * rationalTargetRate E S d i := by
  simp [targetDemandPrefix]

private theorem transferPreservesSelection (E : RationalElection n m) (q : ℚ) (d : Fin m)
    (r : ℚ) (S : RationalSearchState n m) (i : Fin n) :
    (rationalVoterTransfer E q d r S i).selected = S.selected := by
  unfold rationalVoterTransfer
  split <;> rfl

private theorem transferPreservesOtherRow (E : RationalElection n m) (q : ℚ) (d : Fin m)
    (r : ℚ) (S : RationalSearchState n m) (i j : Fin n) (hij : j ≠ i) :
    (rationalVoterTransfer E q d r S i).amount j = S.amount j := by
  by_cases h : 0 < E.utility i d <;> simp [rationalVoterTransfer,h,Function.update_of_ne hij]

private theorem preparationPrefix_selected (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m)
    (d : Fin m) (j : ℕ) : (preparationPrefix E q S d j).selected = S.selected := by
  let step := fun U i => rationalVoterTransfer E q d (rationalTargetRate E S d i) U i
  have hFold (xs : List (Fin n)) (U : RationalSearchState n m) :
      (xs.foldl step U).selected = U.selected := by
    induction xs generalizing U with
    | nil => rfl
    | cons a xs ih =>
      rw [List.foldl_cons,ih]
      exact transferPreservesSelection E q d _ U a
  exact hFold _ S

private theorem preparationPrefix_row (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m)
    (d : Fin m) (i : Fin n) : (preparationPrefix E q S d i.val).amount i = S.amount i := by
  let step := fun U j => rationalVoterTransfer E q d (rationalTargetRate E S d j) U j
  have hFold (xs : List (Fin n)) (U : RationalSearchState n m) (hi : i ∉ xs) :
      (xs.foldl step U).amount i = U.amount i := by
    induction xs generalizing U with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.mem_cons,not_or] at hi
      rw [List.foldl_cons,ih]
      · exact transferPreservesOtherRow E q d _ U a i hi.1
      · exact hi.2
  apply hFold
  intro hi
  obtain ⟨j,hj,hval⟩ := List.mem_take_iff_getElem.mp hi
  have hEq : i.val = j := by
    rw [← hval,List.getElem_finRange]
    rfl
  exact (Nat.ne_of_lt ((Nat.lt_min.mp hj).1)) hEq.symm

theorem preparationPrefix_succ (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m)
    (d : Fin m) (i : Fin n) :
    preparationPrefix E q S d (i.val+1) = rationalVoterTransfer E q d
      (rationalTargetRate E (preparationPrefix E q S d i.val) d i) (preparationPrefix E q S d i.val) i := by
  have hRate : rationalTargetRate E (preparationPrefix E q S d i.val) d i = rationalTargetRate E S d i := by
    simp only [rationalTargetRate,preparationPrefix_selected,preparationPrefix_row]
  rw [hRate]
  unfold preparationPrefix
  have hi : i.val < (List.finRange n).length := by simpa using i.isLt
  rw [List.take_succ_eq_append_getElem hi,List.foldl_append,List.foldl_cons,List.foldl_nil]
  have hget : (List.finRange n)[i.val] = i := by
    rw [List.getElem_finRange]
    exact Fin.ext rfl
  rw [hget]

theorem preparationPrefix_done (E : RationalElection n m) (q δ : ℚ) (S : RationalSearchState n m)
    (d : Fin m) :
    preparationPrefix E q S d n = (rationalPreparationPass E q δ d S).1 := by
  have ht : (List.finRange n).take n = List.finRange n :=
    List.take_of_length_le (by simp)
  simp [preparationPrefix,rationalPreparationPass,ht]

private def voterScanIndex (a : ℕ) : Prop :=
  a = Address.utilityRow ∨ a = Address.amountRow ∨ a = Address.offsetCounter ∨ a = Address.row

private theorem voterScanIndex_of_encoded (a : ℕ) (ha : encodedPointers a) : ¬ voterScanIndex a := by
  simp only [encodedPointers,List.mem_cons,List.not_mem_nil,or_false,Address.voters,Address.candidates,
    Address.costBase,Address.utilityBase,Address.selectedBase,Address.amountBase] at ha
  unfold voterScanIndex Address.utilityRow Address.amountRow Address.offsetCounter Address.row
  omega

private theorem voterScanStart_frame (s : RAM.Memory ℚ) (a : ℕ) (ha : ¬ voterScanIndex a) :
    (voterScanStart s).index a = s.index a := by
  rcases (show a ≠ Address.utilityRow ∧ a ≠ Address.amountRow ∧ a ≠ Address.offsetCounter ∧ a ≠ Address.row by
    simpa only [voterScanIndex,not_or] using ha) with ⟨h1,h2,_,h4⟩
  simp [voterScanStart,h1,h2,h4]

private theorem voterScanAdvance_frame (s : RAM.Memory ℚ) (a : ℕ) (ha : ¬ voterScanIndex a) :
    (voterScanAdvance s m).index a = s.index a := by
  rcases (show a ≠ Address.utilityRow ∧ a ≠ Address.amountRow ∧ a ≠ Address.offsetCounter ∧ a ≠ Address.row by
    simpa only [voterScanIndex,not_or] using ha) with ⟨h1,h2,h3,h4⟩
  simp [voterScanAdvance,h1,h2,h3,h4]

private theorem targetAddress_from_cursor {E : RationalElection n m} {q δ : ℚ}
    {S U : RationalSearchState n m} {s v : RAM.Memory ℚ} {i : Fin n} {d : Fin m}
    (hs : EncodedSearchState E q δ S s) (hv : EncodedSearchState E q δ U v)
    (hCursor : VoterCursor s n m i.val v) (hOff : v.index Address.targetOffset = d.val)
    (hTarget : PreparationChoice d v) : TargetRowAddress v i d := by
  refine ⟨?_,?_,hOff,hTarget.mask⟩
  · rw [hCursor.utility,hs.utilityBase,hv.utilityBase]
  · rw [hCursor.amount,hs.amountBase,hv.amountBase]

private structure PreparationScanFrame (d : Fin m) (start current : RAM.Memory ℚ) : Prop where
  choice : PreparationChoice d current
  offset : current.index Address.targetOffset = d.val
  cap : current.data Scalar.targetColumnCap = start.data Scalar.targetColumnCap
  done : current.data Scalar.passFinished = start.data Scalar.passFinished
  control : ∀ a, preparationStepControl a → current.data a = start.data a

private theorem PreparationScanFrame.addressFrame {d : Fin m} {s t v : RAM.Memory ℚ}
    (h : PreparationScanFrame d s t)
    (hi : ∀ a, ¬ voterScanIndex a → v.index a = t.index a)
    (hd : v.data = t.data) : PreparationScanFrame d s v := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · rw [hi _ (by unfold voterScanIndex; decide),h.choice.target]
  · rw [hi _ (by unfold voterScanIndex; decide),hi _ (by unfold voterScanIndex; decide),h.choice.mask]
  · rw [hi _ (by unfold voterScanIndex; decide),h.offset]
  · rw [hd,h.cap]
  · rw [hd,h.done]
  · intro a ha
    rw [hd,h.control a ha]

private theorem shiftVoterScan {E : RationalElection n m} {q δ : ℚ} {S : RationalSearchState n m}
    {s : RAM.Memory ℚ} (h : EncodedSearchState E q δ S s) :
    EncodedSearchState E q δ S (voterScanAdvance s m) :=
  h.frame (fun _ _ => rfl) (fun a ha => voterScanAdvance_frame s a (voterScanIndex_of_encoded a ha))

private theorem startVoterScan {E : RationalElection n m} {q δ : ℚ} {S : RationalSearchState n m}
    {s : RAM.Memory ℚ} (h : EncodedSearchState E q δ S s) :
    EncodedSearchState E q δ S (voterScanStart s) :=
  h.frame (fun _ _ => rfl) (fun a ha => voterScanStart_frame s a (voterScanIndex_of_encoded a ha))

private theorem targetDemandScan_correct (P : ℚ → Prop) (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (d : Fin m) (s : RAM.Memory ℚ) (hs : s.AllData P)
    (hS : EncodedSearchState E q δ S s) (hd : d ∈ S.selected)
    (hChoice : PreparationChoice d s) (hOffset : s.index Address.targetOffset = d.val)
    (hZero : s.data Scalar.totalTarget = 0)
    (hTarget : ∀ i, TargetClipArithmetic P E q δ S i d)
    (hDemand : ∀ j ≤ n, P (targetDemandPrefix E S d j)) :
    ∃ t k, k ≤ n*(m*(16*m+31)+8*m+41)+4 ∧
      RAM.Block.Eval (RAM.Memory.AllData P) (forVoters
        (.seq rowTargetScale (.op (.add Scalar.totalTarget Scalar.totalTarget Scalar.targetAmount)))) s k t ∧
      EncodedSearchState E q δ S t ∧ PreparationScanFrame d s t ∧
      t.data Scalar.targetColumnAmount = s.data Scalar.targetColumnAmount ∧
      t.data Scalar.totalTarget = targetDemandPrefix E S d n := by
  let I (j : ℕ) (v : RAM.Memory ℚ) := EncodedSearchState E q δ S v ∧ PreparationScanFrame d s v ∧
    v.data Scalar.targetColumnAmount = s.data Scalar.targetColumnAmount ∧
    v.data Scalar.totalTarget = targetDemandPrefix E S d j
  have hFrame : PreparationScanFrame d s s := ⟨hChoice,hOffset,rfl,rfl,fun _ _ => rfl⟩
  have hInit : I 0 (voterScanStart s) := by
    refine ⟨startVoterScan hS,hFrame.addressFrame (voterScanStart_frame s) rfl,rfl,?_⟩
    simpa [voterScanStart,targetDemandPrefix] using hZero
  let Body := RAM.Block.seq rowTargetScale (.op (.add Scalar.totalTarget Scalar.totalTarget Scalar.targetAmount))
  obtain ⟨t,k,hk,e,_,hE,hF,hPaid,hSum⟩ :=
    forVoters_correct P s n m (m*(16*m+31)+32) Body I hs hS.voters hS.candidates hInit (by
      intro j hj v hv hV ⟨hVEnc,hVFrame,hVPaid,hVSum⟩
      let i : Fin n := ⟨j,hj⟩
      obtain ⟨w,l,hl,eW,hWEnc,_,hWTarget,_,hWAddr,_,hWI,hWD⟩ :=
        rowTargetScale_correct P i d hVEnc hv hd
          (targetAddress_from_cursor hS hVEnc hV hVFrame.offset hVFrame.choice) (hTarget i)
      let t := w.putData Scalar.totalTarget (targetDemandPrefix E S d (j+1))
      have hSum : w.data Scalar.totalTarget+w.data Scalar.targetAmount = targetDemandPrefix E S d (j+1) := by
        rw [hWD Scalar.totalTarget (by decide) (by decide) (by decide),hVSum,hWTarget]
        exact (targetDemandPrefix_succ E S d i).symm
      have ht : t.AllData P := eW.safe_end.putData _ (hDemand (j+1) (by omega))
      have eT : RAM.Block.Eval (RAM.Memory.AllData P)
          (.op (.add Scalar.totalTarget Scalar.totalTarget Scalar.targetAmount)) w 1 t := by
        simpa only [hSum] using RAM.Block.Eval.op_add w Scalar.totalTarget Scalar.totalTarget
          Scalar.targetAmount eW.safe_end (hSum.symm ▸ ht)
      have hTEnc : EncodedSearchState E q δ S t := hWEnc.frame
        (fun a ha => RAM.Memory.putData_ne w (by
          simp only [encodedScalars,List.mem_cons,List.not_mem_nil,or_false,Scalar.zero,Scalar.one,
            Scalar.voters,Scalar.candidates,Scalar.budget,Scalar.q,Scalar.delta,Scalar.halfDelta,Scalar.phantom] at ha
          unfold Scalar.totalTarget
          omega) _)
        (fun _ _ => rfl)
      have hTIndex (a : ℕ) (ha : ¬ targetScaleIndex a) : t.index a = v.index a := hWI a ha
      have hTData (a : ℕ) (hHi : 55<a) (hU : a ≠ Scalar.targetUtility) (hA : a ≠ Scalar.targetAmount)
          (hZ : a ≠ Scalar.totalTarget) : t.data a = v.data a :=
        (RAM.Memory.putData_ne _ hZ _).trans (hWD _ hHi hU hA)
      have hTCursor : VoterCursor s n m j t := by
        refine ⟨hTEnc.voters,hTEnc.candidates,?_,?_,?_⟩
        · rw [hTIndex _ (by decide),hV.row]
        · rw [hTIndex _ (by decide),hV.utility]
        · rw [hTIndex _ (by decide),hV.amount]
      have hTFrame : PreparationScanFrame d s t := by
        refine ⟨⟨?_,?_⟩,hWAddr.offset,?_,?_,?_⟩
        · rw [hTIndex _ (by decide),hVFrame.choice.target]
        · exact hWAddr.selected
        · exact (hTData _ (by decide) (by decide) (by decide) (by decide)).trans hVFrame.cap
        · exact (hTData _ (by decide) (by decide) (by decide) (by decide)).trans hVFrame.done
        · intro a ha
          have han : (a=91 ∨ a=101 ∨ a=103) ∨ a=102 := ha
          have hd : t.data a = v.data a := by
            exact hTData a (by omega) (by unfold Scalar.targetUtility; omega)
              (by unfold Scalar.targetAmount; omega) (by unfold Scalar.totalTarget; omega)
          exact hd.trans (hVFrame.control a ha)
      have hTI : I (j+1) (voterScanAdvance t m) := ⟨shiftVoterScan hTEnc,
        hTFrame.addressFrame (voterScanAdvance_frame t) rfl,
        (hTData _ (by decide) (by decide) (by decide) (by decide)).trans hVPaid,
        by change t.data Scalar.totalTarget = _; exact RAM.Memory.putData_same ..⟩
      exact ⟨t,l+1,by omega,eW.seq eT,hTCursor,hTI⟩)
  have ht : m*(16*m+31)+32+8*m+9=m*(16*m+31)+8*m+41 := by omega
  exact ⟨t,k,by simpa only [ht] using hk,e,hE,hF,hPaid,hSum⟩

private theorem preparationTransferScan_correct (P : ℚ → Prop) (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (d : Fin m) (s : RAM.Memory ℚ) (hs : s.AllData P)
    (hS : EncodedSearchState E q δ S s) (hd : d ∈ S.selected)
    (hChoice : PreparationChoice d s) (hOffset : s.index Address.targetOffset = d.val)
    (hCap : s.data Scalar.targetColumnCap = q*E.cost d)
    (hPaid : s.data Scalar.targetColumnAmount = ∑ i, S.amount i d)
    (hArithmetic : ∀ i : Fin n, SupportingTransferArithmetic P E q δ (preparationPrefix E q S d i.val) i d) :
    ∃ t k, k ≤ n*(m*(16*m+72)+8*m+77)+4 ∧
      RAM.Block.Eval (RAM.Memory.AllData P) (forVoters transferSupportingVoter) s k t ∧
      EncodedSearchState E q δ (rationalPreparationPass E q δ d S).1 t ∧ PreparationScanFrame d s t := by
  let I (j : ℕ) (v : RAM.Memory ℚ) := EncodedSearchState E q δ (preparationPrefix E q S d j) v ∧
    PreparationScanFrame d s v ∧
    v.data Scalar.targetColumnAmount = ∑ i, (preparationPrefix E q S d j).amount i d
  have hFrame : PreparationScanFrame d s s := ⟨hChoice,hOffset,rfl,rfl,fun _ _ => rfl⟩
  have hInit : I 0 (voterScanStart s) := ⟨by simpa [preparationPrefix] using startVoterScan hS,
    hFrame.addressFrame (voterScanStart_frame s) rfl,by simpa [voterScanStart,preparationPrefix] using hPaid⟩
  obtain ⟨t,k,hk,e,_,hT,hF,_⟩ :=
    forVoters_correct P s n m (m*(16*m+72)+68) transferSupportingVoter I hs hS.voters hS.candidates hInit (by
      intro j hj v hv hV ⟨hVEnc,hVFrame,hVPay⟩
      let i : Fin n := ⟨j,hj⟩
      have hd' : d ∈ (preparationPrefix E q S d j).selected := by
        rw [preparationPrefix_selected]
        exact hd
      obtain ⟨w,l,hl,eW,hW,hWAddr,hWRow,hWCap,hWPaid,hWDone,hWCand,hWControl⟩ :=
        transferSupportingVoter_correct P i d hVEnc hv hd'
          (targetAddress_from_cursor hS hVEnc hV hVFrame.offset hVFrame.choice)
          (hVFrame.cap.trans hCap) hVPay (hArithmetic i)
      have hWC : VoterCursor s n m j w := by
        refine ⟨hW.voters,hW.candidates,hWRow.trans hV.row,?_,?_⟩
        · rw [hWAddr.utility,hW.utilityBase,hS.utilityBase]
        · rw [hWAddr.amount,hW.amountBase,hS.amountBase]
      have hWFrame : PreparationScanFrame d s w :=
        ⟨⟨hWCand.trans hVFrame.choice.target,hWAddr.selected⟩,hWAddr.offset,hWCap.trans hCap.symm,
          hWDone.trans hVFrame.done,fun a ha => (hWControl a ha).trans (hVFrame.control a ha)⟩
      have hUpdate : preparationPrefix E q S d (j+1) = rationalVoterTransfer E q d
          (rationalTargetRate E (preparationPrefix E q S d j) d i) (preparationPrefix E q S d j) i :=
        preparationPrefix_succ E q S d i
      have hWI : I (j+1) (voterScanAdvance w m) := by
        refine ⟨?_,hWFrame.addressFrame (voterScanAdvance_frame w) rfl,?_⟩
        · rw [hUpdate]
          exact shiftVoterScan hW
        · rw [hUpdate]
          exact hWPaid
      exact ⟨w,l,hl,eW,hWC,hWI⟩)
  have ht : m*(16*m+72)+68+8*m+9=m*(16*m+72)+8*m+77 := by omega
  rw [preparationPrefix_done E q δ S d] at hT
  exact ⟨t,k,by simpa only [ht] using hk,e,hT,hF⟩

private theorem startPreparationPass_correct (P : ℚ → Prop) (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (d : Fin m) (s : RAM.Memory ℚ)
    (hs : s.AllData P) (hS : EncodedSearchState E q δ S s) (hChoice : PreparationChoice d s) :
    ∃ t, RAM.Block.Eval (RAM.Memory.AllData P) (.straight [.addrCopy Address.targetOffset Address.targetCandidate,
      .const Scalar.totalTarget 0,.const Scalar.passFinished 0]) s 3 t ∧
      EncodedSearchState E q δ S t ∧ PreparationChoice d t ∧
      t.index Address.targetOffset = d.val ∧ t.data Scalar.totalTarget = 0 ∧ t.data Scalar.passFinished = 0 ∧
      t.data Scalar.targetColumnCap = s.data Scalar.targetColumnCap ∧
      t.data Scalar.targetColumnAmount = s.data Scalar.targetColumnAmount ∧
      ∀ a, preparationStepControl a → t.data a = s.data a := by
  let a := s.putIndex Address.targetOffset (s.index Address.targetCandidate)
  let b := a.putData Scalar.totalTarget 0
  let t := b.putData Scalar.passFinished 0
  have h0 : P 0 := hS.zero ▸ hs _
  have ha : a.AllData P := hs
  have hb : b.AllData P := ha.putData _ h0
  have ht : t.AllData P := hb.putData _ h0
  have ea := RAM.Block.Eval.op_addrCopy s Address.targetOffset Address.targetCandidate hs ha
  have eb := RAM.Block.Eval.op_const a Scalar.totalTarget 0 ha hb
  have et := RAM.Block.Eval.op_const b Scalar.passFinished 0 hb ht
  have hi (r : ℕ) (hr : r ≠ Address.targetOffset) : t.index r = s.index r := by simp [t,b,a,hr]
  have hTmp (r : ℕ) (h1 : r ≠ Scalar.totalTarget) (h2 : r ≠ Scalar.passFinished) : t.data r = s.data r := by
    simp [t,b,a,h1,h2]
  refine ⟨t,ea.seq (eb.seq (et.seq (RAM.Block.Eval.skip ht))),?_,⟨?_,?_⟩,?_,?_,by simp [t],?_,?_,?_⟩
  · apply hS.frame
    · intro r hr
      simp only [encodedScalars,List.mem_cons,List.not_mem_nil,or_false,Scalar.zero,Scalar.one,
        Scalar.voters,Scalar.candidates,Scalar.budget,Scalar.q,Scalar.delta,Scalar.halfDelta,Scalar.phantom] at hr
      apply hTmp <;> simp only [Scalar.totalTarget,Scalar.passFinished] <;> omega
    · intro r hr
      simp only [encodedPointers,List.mem_cons,List.not_mem_nil,or_false,Address.voters,Address.candidates,
        Address.costBase,Address.utilityBase,Address.selectedBase,Address.amountBase] at hr
      exact hi r (by unfold Address.targetOffset; omega)
  · rw [hi _ (by decide),hChoice.target]
  · rw [hi _ (by decide),hi _ (by decide),hChoice.mask]
  · simp [t,b,a,hChoice.target]
  · simp [t,b,Scalar.totalTarget,Scalar.passFinished]
  · exact hTmp _ (by decide) (by decide)
  · exact hTmp _ (by decide) (by decide)
  · intro r hr
    have hv : (r=91 ∨ r=101 ∨ r=103) ∨ r=102 := hr
    apply hTmp <;> simp only [Scalar.totalTarget,Scalar.passFinished] <;> omega

private theorem markPreparationPass_correct (P : ℚ → Prop) (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (d : Fin m) (s : RAM.Memory ℚ) (hs : s.AllData P)
    (hS : EncodedSearchState E q δ S s) (hChoice : PreparationChoice d s)
    (hCap : s.data Scalar.targetColumnCap = q*E.cost d) (hZero : s.data Scalar.passFinished = 0)
    (hTot : s.data Scalar.totalTarget = targetDemandPrefix E S d n) (hGuard : P (q*E.cost d-δ/2)) :
    ∃ t k, k ≤ 4 ∧ RAM.Block.Eval (RAM.Memory.AllData P)
      (.seq (.op (.sub Scalar.temporary Scalar.targetColumnCap Scalar.halfDelta))
        (.branch (.scalarLT Scalar.temporary Scalar.totalTarget) .skip (.op (.const Scalar.passFinished 1)))) s k t ∧
      EncodedSearchState E q δ S t ∧ t.index = s.index ∧ PreparationChoice d t ∧
      t.data Scalar.targetColumnCap = s.data Scalar.targetColumnCap ∧
      t.data Scalar.targetColumnAmount = s.data Scalar.targetColumnAmount ∧
      t.data Scalar.passFinished = (if (rationalPreparationPass E q δ d S).2 then 1 else 0) ∧
      ∀ a, preparationStepControl a → t.data a=s.data a := by
  let available := q*E.cost d-δ/2
  let v := s.putData Scalar.temporary available
  have hv : v.AllData P := hs.putData _ hGuard
  have hAvailable : s.data Scalar.targetColumnCap - s.data Scalar.halfDelta = available := by rw [hCap,hS.halfGap]
  have eV : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.sub Scalar.temporary Scalar.targetColumnCap Scalar.halfDelta)) s 1 v := by
    simpa only [hAvailable] using RAM.Block.Eval.op_sub s Scalar.temporary Scalar.targetColumnCap Scalar.halfDelta
      hs (hAvailable.symm ▸ hv)
  have hvData (a : ℕ) (ha : a ≠ Scalar.temporary) : v.data a = s.data a := RAM.Memory.putData_ne _ ha _
  have hEncNoTemp (r : ℕ) (hr : encodedScalars r) : r ≠ Scalar.temporary ∧ r ≠ Scalar.passFinished := by
    simp only [encodedScalars,List.mem_cons,List.not_mem_nil,or_false,Scalar.zero,Scalar.one,
      Scalar.voters,Scalar.candidates,Scalar.budget,Scalar.q,Scalar.delta,Scalar.halfDelta,Scalar.phantom] at hr
    unfold Scalar.temporary Scalar.passFinished
    omega
  have hvEnc : EncodedSearchState E q δ S v := hS.frame
    (fun a ha => hvData _ (hEncNoTemp _ ha).1) (fun _ _ => rfl)
  have hvChoice : PreparationChoice d v := ⟨hChoice.target,hChoice.mask⟩
  have hvTemp : v.data Scalar.temporary = available := RAM.Memory.putData_same ..
  have hvTotal : v.data Scalar.totalTarget = targetDemandPrefix E S d n := (hvData _ (by decide)).trans hTot
  have hComplete : (rationalPreparationPass E q δ d S).2 = decide (targetDemandPrefix E S d n ≤ available) := by
    rw [targetDemandPrefix_done]
    rfl
  by_cases hlt : available < targetDemandPrefix E S d n
  · have hTest : (RAM.Cond.scalarLT Scalar.temporary Scalar.totalTarget).test v = true := by
      simp [RAM.Cond.test,hvTemp,hvTotal,hlt]
    refine ⟨v,3,by decide,eV.seq (RAM.Block.Eval.branchTrue hTest (RAM.Block.Eval.skip hv)),
      hvEnc,rfl,hvChoice,hvData _ (by decide),hvData _ (by decide),?_,?_⟩
    · rw [hvData _ (by decide),hZero,hComplete]
      simp [not_le_of_gt hlt]
    · intro r hr
      have hv : (r=91 ∨ r=101 ∨ r=103) ∨ r=102 := hr
      exact hvData _ (by unfold Scalar.temporary; omega)
  · have hTest : (RAM.Cond.scalarLT Scalar.temporary Scalar.totalTarget).test v = false := by
      simp [RAM.Cond.test,hvTemp,hvTotal,hlt]
    let t := v.putData Scalar.passFinished 1
    have h1 : P 1 := hS.one ▸ hs _
    have ht : t.AllData P := hv.putData _ h1
    have eT := RAM.Block.Eval.op_const v Scalar.passFinished 1 hv ht
    have htEnc : EncodedSearchState E q δ S t :=
      hvEnc.frame (fun a ha => RAM.Memory.putData_ne _ (hEncNoTemp _ ha).2 _) (fun _ _ => rfl)
    have htData (a : ℕ) (h1 : a ≠ Scalar.passFinished) (h2 : a ≠ Scalar.temporary) : t.data a = s.data a :=
      (RAM.Memory.putData_ne _ h1 _).trans (hvData _ h2)
    refine ⟨t,3,by decide,eV.seq (RAM.Block.Eval.branchFalse hTest eT),
      htEnc,rfl,⟨hvChoice.target,hvChoice.mask⟩,htData _ (by decide) (by decide),
      htData _ (by decide) (by decide),?_,?_⟩
    · rw [hComplete]
      simp [t,le_of_not_gt hlt]
    · intro r hr
      have hv : (r=91 ∨ r=101 ∨ r=103) ∨ r=102 := hr
      exact htData _ (by unfold Scalar.passFinished; omega) (by unfold Scalar.temporary; omega)

set_option maxHeartbeats 2000000 in
/-- One preparation pass scans the target demand and executes the ordered row updates. -/
theorem preparationPass_correct (P : ℚ → Prop) (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (s : RAM.Memory ℚ) (hs : s.AllData P)
    (hS : EncodedSearchState E q δ S s) (hArithmetic : PreparationPassArithmetic P E q δ S) :
    ∃ (d : Fin m) (t : RAM.Memory ℚ) (k : ℕ),
      k ≤ 256*(n+1)*(m+1)^2 ∧
      RAM.Block.Eval (RAM.Memory.AllData P) preparationPass s k t ∧
      mostUnderfunded E q S = some d ∧
      EncodedSearchState E q δ (rationalPreparationPass E q δ d S).1 t ∧
      PreparationChoice d t ∧
      t.data Scalar.passFinished = (if (rationalPreparationPass E q δ d S).2 then 1 else 0) ∧
      t.data Scalar.passRemaining = s.data Scalar.passRemaining ∧
      ∀ a, preparationControl a → t.data a = s.data a := by
  have hP0 : P 0 := hS.zero ▸ hs _
  obtain ⟨d,a,j,hj,eA,hTarget,hAD,hAS,hAC,hAP,hAEnc,hAFrame⟩ :=
    mostDeficitBlock_correct P E q δ S s hs hS hArithmetic.positive hP0 hArithmetic.caps hArithmetic.paid hArithmetic.deficits
  have hd : d ∈ S.selected := by
    obtain ⟨c,hc,_⟩ := hArithmetic.positive
    obtain ⟨d',hd',he,_⟩ := mostUnderfunded_spec E q S ⟨c,hc⟩
    have hdd := Option.some.inj (he.symm.trans hTarget)
    exact hdd ▸ hd'
  have hAChoice : PreparationChoice d a := by
    refine ⟨hAD,?_⟩
    rw [hAS,hAFrame.base _ (by decide)]
  have hAControl (r : ℕ) (hr : preparationStepControl r) : a.data r = s.data r := by
    rcases hr with (he | he | he) | he <;> subst r <;> exact eA.avoidsScalar_data (by decide)
  obtain ⟨b,eB,hB,hBChoice,hBOffset,hBZ,hBFlag,hBCap,hBPaid,hBCtrl⟩ :=
    startPreparationPass_correct P E q δ S d a eA.safe_end hAEnc hAChoice
  obtain ⟨c,k,hk,eC,hC,hCF,hCPaid,hDemand⟩ := targetDemandScan_correct P E q δ S d b eB.safe_end
    hB hd hBChoice hBOffset hBZ (hArithmetic.target d hTarget) (hArithmetic.demand d hTarget)
  obtain ⟨u,l,hl,eU,hU,hUI,hUChoice,hUCap,hUPaid,hFlag,hUCtrl⟩ :=
    markPreparationPass_correct P E q δ S d c eC.safe_end hC hCF.choice
      (hCF.cap.trans (hBCap.trans hAC)) (hCF.done.trans hBFlag) hDemand (hArithmetic.guard d hTarget)
  have hUOffset : u.index Address.targetOffset = d.val := by rw [hUI,hCF.offset]
  obtain ⟨t,p,hp,eT,hT,hTF⟩ := preparationTransferScan_correct P E q δ S d u eU.safe_end hU hd hUChoice hUOffset
    (hUCap.trans (hCF.cap.trans (hBCap.trans hAC))) (hUPaid.trans (hCPaid.trans (hBPaid.trans hAP)))
    (hArithmetic.transfer d hTarget)
  have hCtrl (r : ℕ) (hr : preparationStepControl r) : t.data r = s.data r :=
    (hTF.control r hr).trans ((hUCtrl r hr).trans ((hCF.control r hr).trans ((hBCtrl r hr).trans (hAControl r hr))))
  have hTime : j+(3+(k+(l+p))) ≤ 256*(n+1)*(m+1)^2 := by
    calc
      _ ≤ m*(n*(16*m+30)+40)+5+3+(n*(m*(16*m+31)+8*m+41)+4)+4+(n*(m*(16*m+72)+8*m+77)+4) := by
        omega
      _ ≤ _ := by
        nlinarith only [Nat.zero_le (n*m*m),Nat.zero_le (n*m),Nat.zero_le n,Nat.zero_le (m*m),Nat.zero_le m]
  refine ⟨d,t,_,hTime,?_,hTarget,hT,hTF.choice,hTF.done.trans hFlag,
    hCtrl _ (Or.inr rfl),fun a ha => hCtrl a (Or.inl ha)⟩
  unfold preparationPass
  refine eA.seq (eB.seq (eC.seq ?_))
  cases eU with
  | seq eSub eMark => simpa only [Nat.add_assoc] using eSub.seq (eMark.seq eT)

def PreparationFuelArithmetic (P : ℚ → Prop) (E : RationalElection n m) (q δ : ℚ) :
    ℕ → RationalSearchState n m → Prop
  | 0, _ => True
  | k+1, S =>
    PreparationPassArithmetic P E q δ S ∧
      ∀ d, mostUnderfunded E q S = some d →
        (rationalPreparationPass E q δ d S).2 = false →
          PreparationFuelArithmetic P E q δ k (rationalPreparationPass E q δ d S).1

private def preparationLoopBody : RAM.Block :=
  .seq (.op (.sub Scalar.passRemaining Scalar.passRemaining Scalar.one))
    (.seq preparationPass
      (.branch (.scalarLT Scalar.zero Scalar.passFinished) (.op (.const Scalar.passRemaining 0)) .skip))

private theorem countdown_preserves {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} {s : RAM.Memory ℚ}
    (h : EncodedSearchState E q δ S s) (value : ℚ) :
    EncodedSearchState E q δ S (s.putData Scalar.passRemaining value) := by
  apply h.frame
  · intro a ha
    apply RAM.Memory.putData_ne
    simp only [encodedScalars,List.mem_cons,List.not_mem_nil,or_false,Scalar.zero,Scalar.one,
      Scalar.voters,Scalar.candidates,Scalar.budget,Scalar.q,Scalar.delta,Scalar.halfDelta,Scalar.phantom] at ha
    unfold Scalar.passRemaining
    omega
  · exact fun _ _ => rfl

private theorem countdown_frame (s : RAM.Memory ℚ) (value : ℚ) (a : ℕ) (ha : preparationControl a) :
    (s.putData Scalar.passRemaining value).data a = s.data a := by
  have hNum : a=91 ∨ a=101 ∨ a=103 := ha
  exact RAM.Memory.putData_ne _ (by unfold Scalar.passRemaining; omega) _

set_option maxHeartbeats 1500000 in
private theorem prepareLoop_correct (P : ℚ → Prop) (E : RationalElection n m) (q δ : ℚ)
    (fuel : ℕ) (S T : RationalSearchState n m) (d : Fin m) (s : RAM.Memory ℚ)
    (hs : s.AllData P) (hS : EncodedSearchState E q δ S s)
    (hFuel : s.data Scalar.passRemaining = (fuel : ℚ)) (hWidths : ∀ j ≤ fuel, P (j : ℚ))
    (hArithmetic : PreparationFuelArithmetic P E q δ fuel S)
    (hResult : rationalPrepare E q δ fuel S = some (d,T)) :
    ∃ t k, k ≤ fuel*(256*(n+1)*(m+1)^2+8)+1 ∧ RAM.Block.Eval (RAM.Memory.AllData P)
      (.loop (.scalarLT Scalar.zero Scalar.passRemaining) preparationLoopBody) s k t ∧
      EncodedSearchState E q δ T t ∧ PreparationChoice d t ∧
      (∀ a, preparationControl a → t.data a = s.data a) := by
  induction fuel generalizing S s with
  | zero => simp [rationalPrepare] at hResult
  | succ fuel ih =>
    let C := 256*(n+1)*(m+1)^2
    let a := s.putData Scalar.passRemaining (fuel : ℚ)
    have ha : a.AllData P := hs.putData _ (hWidths fuel (by omega))
    have hAE := countdown_preserves hS (fuel : ℚ)
    have hGuard : (RAM.Cond.scalarLT Scalar.zero Scalar.passRemaining).test s = true := by
      have hPos : (0 : ℚ) < (fuel+1 : ℕ) := by positivity
      simpa [RAM.Cond.test,hS.zero,hFuel] using hPos
    have hDifference : s.data Scalar.passRemaining-s.data Scalar.one = (fuel : ℚ) := by
      rw [hFuel,hS.one,Nat.cast_succ,add_sub_cancel_right]
    have eA : RAM.Block.Eval (RAM.Memory.AllData P)
        (.op (.sub Scalar.passRemaining Scalar.passRemaining Scalar.one)) s 1 a := by
      simpa only [hDifference] using RAM.Block.Eval.op_sub s Scalar.passRemaining Scalar.passRemaining Scalar.one
        hs (hDifference.symm ▸ ha)
    rcases hArithmetic with ⟨hPass,hRest⟩
    obtain ⟨c,u,j,hj,eU,hChoice,hU,hSelect,hFinished,hRestFuel,hUCtrl⟩ :=
      preparationPass_correct P E q δ S a ha hAE hPass
    let U := (rationalPreparationPass E q δ c S).1
    have hNow : u.data Scalar.passRemaining = (fuel : ℚ) :=
      hRestFuel.trans (RAM.Memory.putData_same ..)
    have hUKeep (r : ℕ) (hr : preparationControl r) : u.data r = s.data r :=
      (hUCtrl r hr).trans (countdown_frame s _ r hr)
    cases hComplete : (rationalPreparationPass E q δ c S).2 with
    | true =>
      have hPair : some (c,U) = some (d,T) := by
        simpa [rationalPrepare,hChoice,hComplete,U] using hResult
      obtain ⟨hcd,hUT⟩ := Prod.mk.inj (Option.some.inj hPair)
      have hTest : (RAM.Cond.scalarLT Scalar.zero Scalar.passFinished).test u = true := by
        simp [RAM.Cond.test,hU.zero,hFinished,hComplete]
      let t := u.putData Scalar.passRemaining 0
      have hZero : P 0 := hS.zero ▸ hs _
      have ht : t.AllData P := eU.safe_end.putData _ hZero
      have hT := countdown_preserves hU 0
      have hTC : PreparationChoice c t := ⟨hSelect.target,hSelect.mask⟩
      have eT := RAM.Block.Eval.op_const u Scalar.passRemaining 0 eU.safe_end ht
      have eBody : RAM.Block.Eval (RAM.Memory.AllData P) preparationLoopBody s (1+(j+3)) t :=
        eA.seq (eU.seq (RAM.Block.Eval.branchTrue hTest eT))
      have hStop : (RAM.Cond.scalarLT Scalar.zero Scalar.passRemaining).test t = false := by
        have hz : t.data Scalar.zero = 0 := hT.zero
        have hRem : t.data Scalar.passRemaining = 0 := RAM.Memory.putData_same ..
        simp [RAM.Cond.test,hz,hRem]
      have hBound : 1+(1+(j+3))+1+1 ≤ (fuel+1)*(C+8)+1 := by
        rw [Nat.succ_mul]
        dsimp only [C]
        omega
      refine ⟨t,_,hBound,RAM.Block.Eval.loopTrue hGuard eBody (RAM.Block.Eval.loopFalse hStop ht),?_,?_,?_⟩
      · change EncodedSearchState E q δ U t at hT
        rw [hUT] at hT
        exact hT
      · exact hcd ▸ hTC
      · exact fun r hr => (countdown_frame u 0 r hr).trans (hUKeep r hr)
    | false =>
      have hTest : (RAM.Cond.scalarLT Scalar.zero Scalar.passFinished).test u = false := by
        simp [RAM.Cond.test,hU.zero,hFinished,hComplete]
      have hResultRest : rationalPrepare E q δ fuel U = some (d,T) := by
        simpa [rationalPrepare,hChoice,hComplete,U] using hResult
      obtain ⟨t,l,hl,eT,hT,hTChoice,hTFrame⟩ := ih U u eU.safe_end hU hNow
        (fun j hj => hWidths j (by omega)) (hRest c hChoice hComplete) hResultRest
      have eBody : RAM.Block.Eval (RAM.Memory.AllData P) preparationLoopBody s (1+(j+1)) u :=
        eA.seq (eU.seq (RAM.Block.Eval.branchFalse hTest (RAM.Block.Eval.skip eU.safe_end)))
      have hBound : 1+(1+(j+1))+1+l ≤ (fuel+1)*(C+8)+1 := by
        rw [Nat.succ_mul]
        dsimp only [C]
        omega
      exact ⟨t,_,hBound,RAM.Block.Eval.loopTrue hGuard eBody eT,hT,hTChoice,
        fun r hr => (hTFrame r hr).trans (hUKeep r hr)⟩

/-- The bounded preparation loop stops at the target returned by the rational search. -/
theorem prepareBlock_correct (P : ℚ → Prop) (E : RationalElection n m) (q δ : ℚ)
    (fuel : ℕ) (S T : RationalSearchState n m) (d : Fin m) (s : RAM.Memory ℚ)
    (hs : s.AllData P) (hS : EncodedSearchState E q δ S s)
    (hFuel : s.data Scalar.passFuel = (fuel : ℚ)) (hWidths : ∀ j ≤ fuel, P (j : ℚ))
    (hArithmetic : PreparationFuelArithmetic P E q δ fuel S)
    (hResult : rationalPrepare E q δ fuel S = some (d,T)) :
    ∃ t k, k ≤ fuel*(256*(n+1)*(m+1)^2+8)+2 ∧
      RAM.Block.Eval (RAM.Memory.AllData P) prepareBlock s k t ∧
      EncodedSearchState E q δ T t ∧ PreparationChoice d t ∧
      (∀ a, preparationControl a → t.data a = s.data a) := by
  let a := s.putData Scalar.passRemaining (fuel : ℚ)
  have ha : a.AllData P := hs.putData _ (hWidths fuel le_rfl)
  have eA : RAM.Block.Eval (RAM.Memory.AllData P) (.op (.copy Scalar.passRemaining Scalar.passFuel)) s 1 a := by
    simpa only [hFuel] using RAM.Block.Eval.op_copy s Scalar.passRemaining Scalar.passFuel hs (hFuel.symm ▸ ha)
  obtain ⟨t,k,hk,eT,hT,hChoice,hCtrl⟩ := prepareLoop_correct P E q δ fuel S T d a ha (countdown_preserves hS _)
    (RAM.Memory.putData_same ..) hWidths hArithmetic hResult
  exact ⟨t,1+k,by omega,eA.seq eT,hT,hChoice,
    fun r hr => (hCtrl r hr).trans (countdown_frame s _ r hr)⟩

end AdditamentPB.SearchRAM
