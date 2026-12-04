import AdditamentCore.Proofs.Computation.Complexity
import AdditamentCore.Proofs.Computation.SearchTrajectory

/-! Machine scans for selected costs and the first maximal positive deficit. -/

namespace AdditamentPB.SearchRAM

open OAI.Optimization.LinearProgramming
open scoped BigOperators

variable {n m : ℕ}

/-- Memory preserved by read-only scans of the election and its payment state. -/
structure SelectionFrame (before after : RAM.Memory ℚ) : Prop where
  base : ∀ a ≤ Address.amountBase, after.index a = before.index a
  parameters : ∀ a ≤ Scalar.phantom, after.data a = before.data a
  halfGap : after.data Scalar.halfDelta = before.data Scalar.halfDelta
  arrays : ∀ a > 106, after.data a = before.data a

theorem SelectionFrame.preserves {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} {mem out : RAM.Memory ℚ}
    (frame : SelectionFrame mem out) (h : EncodedSearchState E q δ S mem) :
    EncodedSearchState E q δ S out := by
  constructor
  · exact (frame.base _ (by decide)).trans h.voters
  · exact (frame.base _ (by decide)).trans h.candidates
  · exact (frame.parameters _ (by decide)).trans h.votersScalar
  · exact (frame.parameters _ (by decide)).trans h.candidatesScalar
  · exact (frame.parameters _ (by decide)).trans h.budget
  · exact (frame.parameters _ (by decide)).trans h.rate
  · exact (frame.parameters _ (by decide)).trans h.gap
  · exact frame.halfGap.trans h.halfGap
  · exact (frame.parameters _ (by decide)).trans h.phantom
  · exact (frame.parameters _ (by decide)).trans h.zero
  · exact (frame.parameters _ (by decide)).trans h.one
  · exact (frame.base _ (by decide)).trans h.costBase
  · exact (frame.base _ (by decide)).trans h.utilityBase
  · exact (frame.base _ (by decide)).trans h.selectedBase
  · exact (frame.base _ (by decide)).trans h.amountBase
  · intro c
    rw [frame.base _ (by decide : Address.costBase ≤ Address.amountBase)]
    have ha : 106 < mem.index Address.costBase + c.val := by
      rw [h.costBase]
      unfold stagedInputBase
      omega
    exact (frame.arrays _ ha).trans (h.costs c)
  · intro i c
    rw [frame.base _ (by decide : Address.utilityBase ≤ Address.amountBase)]
    have ha : 106 < mem.index Address.utilityBase + i.val * m + c.val := by
      rw [h.utilityBase]
      unfold stagedInputBase
      omega
    exact (frame.arrays _ ha).trans (h.utilities i c)
  · intro c
    rw [frame.base _ (by decide : Address.selectedBase ≤ Address.amountBase)]
    have ha : 106 < mem.index Address.selectedBase + c.val := by
      rw [h.selectedBase]
      unfold stagedInputBase
      omega
    exact (frame.arrays _ ha).trans (h.selected c)
  · intro i c
    rw [frame.base _ (by decide : Address.amountBase ≤ Address.amountBase)]
    have ha : 106 < mem.index Address.amountBase + i.val * m + c.val := by
      rw [h.amountBase]
      unfold stagedInputBase
      omega
    exact (frame.arrays _ ha).trans (h.amounts i c)

def selectedCostPrefix (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m)
    (j : ℕ) : ℚ :=
  ∑ c ∈ S.selected.filter (fun c => c.val < j), q * E.cost c

def targetPaidPrefix (S : RationalSearchState n m) (d : Fin m) (i : ℕ) : ℚ :=
  ∑ voter ∈ Finset.univ.filter (fun voter : Fin n => voter.val < i), S.amount voter d

theorem selectedCostPrefix_succ (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) (c : Fin m) :
    selectedCostPrefix E q S (c.val + 1) =
      selectedCostPrefix E q S c.val + (if c ∈ S.selected then q * E.cost c else 0) := by
  classical
  unfold selectedCostPrefix
  by_cases hc : c ∈ S.selected
  · rw [if_pos hc]
    have he : S.selected.filter (fun d => d.val < c.val + 1) =
        insert c (S.selected.filter (fun d => d.val < c.val)) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hd, hdc⟩
        by_cases hEq : d.val = c.val
        · exact Or.inl (Fin.ext hEq)
        · exact Or.inr ⟨hd, by omega⟩
      · rintro (rfl | ⟨hd, hlt⟩)
        · exact ⟨hc, Nat.lt_succ_self _⟩
        · exact ⟨hd, Nat.lt.step hlt⟩
    rw [he, Finset.sum_insert (by simp)]
    ac_rfl
  · rw [if_neg hc, add_zero]
    congr 1
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hd, hdc⟩
      refine ⟨hd, ?_⟩
      have hne : d.val ≠ c.val := fun h => hc (Fin.ext h ▸ hd)
      omega
    · rintro ⟨hd, hdc⟩
      exact ⟨hd, Nat.lt.step hdc⟩

theorem targetPaidPrefix_succ (S : RationalSearchState n m) (d : Fin m) (i : Fin n) :
    targetPaidPrefix S d (i.val + 1) = targetPaidPrefix S d i.val + S.amount i d := by
  classical
  unfold targetPaidPrefix
  have he : Finset.univ.filter (fun j : Fin n => j.val < i.val + 1) =
      insert i (Finset.univ.filter (fun j : Fin n => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases hEq : j.val = i.val
      · exact Or.inl (Fin.ext hEq)
      · exact Or.inr (by omega)
    · rintro (rfl | h)
      · exact Nat.lt_succ_self _
      · exact Nat.lt.step h
  rw [he, Finset.sum_insert (by simp)]
  ac_rfl

private theorem SelectionFrame.refl (s : RAM.Memory ℚ) : SelectionFrame s s := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩

private theorem SelectionFrame.trans {s t u : RAM.Memory ℚ}
    (hst : SelectionFrame s t) (htu : SelectionFrame t u) : SelectionFrame s u := by
  constructor
  · exact fun a ha => (htu.base a ha).trans (hst.base a ha)
  · exact fun a ha => (htu.parameters a ha).trans (hst.parameters a ha)
  · exact htu.halfGap.trans hst.halfGap
  · exact fun a ha => (htu.arrays a ha).trans (hst.arrays a ha)

private theorem SelectionFrame.writeData {s t : RAM.Memory ℚ}
    (h : SelectionFrame s t) (a : ℕ) (x : ℚ)
    (hlo : Scalar.phantom < a) (hhi : a ≤ 106) (hn : a ≠ Scalar.halfDelta) :
    SelectionFrame s (t.putData a x) := by
  constructor
  · exact h.base
  · intro b hb
    rw [RAM.Memory.putData_ne _ (Nat.ne_of_lt (hb.trans_lt hlo))]
    exact h.parameters b hb
  · rw [RAM.Memory.putData_ne _ hn.symm]
    exact h.halfGap
  · intro b hb
    rw [RAM.Memory.putData_ne _ (Nat.ne_of_gt (hhi.trans_lt hb))]
    exact h.arrays b hb

private theorem SelectionFrame.writeIndex {s t : RAM.Memory ℚ}
    (h : SelectionFrame s t) (a x : ℕ) (ha : Address.amountBase < a) :
    SelectionFrame s (t.putIndex a x) := by
  constructor
  · intro b hb
    rw [RAM.Memory.putIndex_ne _ (Nat.ne_of_lt (hb.trans_lt ha))]
    exact h.base b hb
  · exact h.parameters
  · exact h.halfGap
  · exact h.arrays

private def selectedCostStep : RAM.Block :=
  .seq (.op (.load Scalar.mask Address.selectedPointer))
    (.branch (.scalarLT Scalar.zero Scalar.mask)
      (.straight [.load Scalar.cost Address.costPointer, .mul Scalar.columnCap Scalar.q Scalar.cost,
        .add Scalar.capCost Scalar.capCost Scalar.columnCap]) .skip)

private theorem selectedCostStep_correct (P : ℚ → Prop)
    (E : RationalElection n m) (q δ : ℚ) (S : RationalSearchState n m)
    (start s : RAM.Memory ℚ) (c : Fin m) (hs : s.AllData P)
    (hStart : EncodedSearchState E q δ S start) (hFrame : SelectionFrame start s)
    (hCursor : ColumnCursor start m c.val s)
    (hAcc : s.data Scalar.capCost = selectedCostPrefix E q S c.val)
    (hCap : P (q * E.cost c)) (hPartial : P (selectedCostPrefix E q S (c.val + 1))) :
    ∃ t k, k ≤ 6 ∧ RAM.Block.Eval (RAM.Memory.AllData P) selectedCostStep s k t ∧
      SelectionFrame start t ∧ ColumnCursor start m c.val t ∧
      t.data Scalar.capCost = selectedCostPrefix E q S (c.val + 1) := by
  classical
  have ha : 106 < start.index Address.selectedBase + c.val := by
    rw [hStart.selectedBase]
    unfold stagedInputBase
    omega
  have hcCost : 106 < start.index Address.costBase + c.val := by
    rw [hStart.costBase]
    unfold stagedInputBase
    omega
  have hSelected : s.data (s.index Address.selectedPointer) = if c ∈ S.selected then 1 else 0 := by
    rw [hCursor.selected, hFrame.arrays _ ha, hStart.selected]
  have hPtr : 106 < s.index Address.costPointer := hCursor.cost.symm ▸ hcCost
  have hCost : s.data (s.index Address.costPointer) = E.cost c := by
    rw [hCursor.cost, hFrame.arrays _ hcCost, hStart.costs]
  let s1 := s.putData Scalar.mask (s.data (s.index Address.selectedPointer))
  have hs1 : s1.AllData P := hs.putData _ (hs _)
  have e1 := RAM.Block.Eval.op_load s Scalar.mask Address.selectedPointer hs hs1
  have hf1 : SelectionFrame start s1 :=
    hFrame.writeData _ _ (by decide) (by decide) (by decide)
  have hZero : s1.data Scalar.zero = 0 := (hf1.parameters _ (by decide)).trans hStart.zero
  by_cases hc : c ∈ S.selected
  · have hMask : s1.data Scalar.mask = 1 := by simp [s1, hSelected, hc]
    have hTest : (RAM.Cond.scalarLT Scalar.zero Scalar.mask).test s1 = true := by
      simp [RAM.Cond.test, hZero, hMask]
    let s2 := s1.putData Scalar.cost (s1.data (s1.index Address.costPointer))
    have hs2 : s2.AllData P := hs1.putData _ (hs1 _)
    have e2 := RAM.Block.Eval.op_load s1 Scalar.cost Address.costPointer hs1 hs2
    have hf2 : SelectionFrame start s2 :=
      hf1.writeData _ _ (by decide) (by decide) (by decide)
    have hCost' : s2.data Scalar.cost = E.cost c := by
      simp only [s2, RAM.Memory.putData_same, s1, RAM.Memory.putData_index]
      rw [RAM.Memory.putData_ne _ (Nat.ne_of_gt ((show Scalar.mask ≤ 106 by decide).trans_lt hPtr))]
      exact hCost
    have hq : s2.data Scalar.q = q := (hf2.parameters _ (by decide)).trans hStart.rate
    let s3 := s2.putData Scalar.columnCap (s2.data Scalar.q * s2.data Scalar.cost)
    have hs3 : s3.AllData P := hs2.putData _ (by rw [hq, hCost']; exact hCap)
    have e3 := RAM.Block.Eval.op_mul s2 Scalar.columnCap Scalar.q Scalar.cost hs2 hs3
    have hf3 : SelectionFrame start s3 :=
      hf2.writeData _ _ (by decide) (by decide) (by decide)
    have hCap' : s3.data Scalar.columnCap = q * E.cost c := by
      simp only [s3, RAM.Memory.putData_same, hq, hCost']
    have hAccum : s3.data Scalar.capCost = selectedCostPrefix E q S c.val := by
      simp [s3, s2, s1, hAcc]
    let t := s3.putData Scalar.capCost (s3.data Scalar.capCost + s3.data Scalar.columnCap)
    have hNew : s3.data Scalar.capCost + s3.data Scalar.columnCap =
        selectedCostPrefix E q S (c.val + 1) := by
      rw [hAccum, hCap', selectedCostPrefix_succ, if_pos hc]
    have ht : t.AllData P := hs3.putData _ (hNew.symm ▸ hPartial)
    have e4 := RAM.Block.Eval.op_add s3 Scalar.capCost Scalar.capCost Scalar.columnCap hs3 ht
    have e : RAM.Block.Eval (RAM.Memory.AllData P) selectedCostStep s 6 t :=
      e1.seq (.branchTrue hTest (e2.seq (e3.seq (e4.seq (.skip ht)))))
    exact ⟨t, 6, le_rfl, e, hf3.writeData _ _ (by decide) (by decide) (by decide),
      ⟨hCursor.width, hCursor.column, hCursor.cost, hCursor.selected⟩,
      (RAM.Memory.putData_same ..).trans hNew⟩
  · have hMask : s1.data Scalar.mask = 0 := by simp [s1, hSelected, hc]
    have hTest : (RAM.Cond.scalarLT Scalar.zero Scalar.mask).test s1 = false := by
      simp [RAM.Cond.test, hZero, hMask]
    have e : RAM.Block.Eval (RAM.Memory.AllData P) selectedCostStep s 2 s1 :=
      e1.seq (.branchFalse hTest (.skip hs1))
    refine ⟨s1, 2, by decide, e, hf1,
      ⟨hCursor.width, hCursor.column, hCursor.cost, hCursor.selected⟩, ?_⟩
    rw [selectedCostPrefix_succ, if_neg hc, add_zero]
    exact (RAM.Memory.putData_ne _ (by decide : Scalar.capCost ≠ Scalar.mask) _).trans hAcc

theorem selectedCostBlock_correct (P : ℚ → Prop) (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (mem : RAM.Memory ℚ) (hs : mem.AllData P)
    (hmem : EncodedSearchState E q δ S mem) (h0 : P 0)
    (hCaps : ∀ c, P (q * E.cost c))
    (hPartial : ∀ j ≤ m, P (selectedCostPrefix E q S j)) :
    ∃ t k, k ≤ 11 * m + 5 ∧ RAM.Block.Eval (RAM.Memory.AllData P) selectedCostBlock mem k t ∧
      t.data Scalar.capCost = ∑ c ∈ S.selected, q * E.cost c ∧
      EncodedSearchState E q δ S t ∧ SelectionFrame mem t := by
  classical
  let start := mem.putData Scalar.capCost 0
  have hStartSafe : start.AllData P := hs.putData _ h0
  have hStartFrame : SelectionFrame mem start :=
    (SelectionFrame.refl mem).writeData _ _ (by decide) (by decide) (by decide)
  have hEncode := hStartFrame.preserves hmem
  let I (j : ℕ) (s : RAM.Memory ℚ) : Prop :=
    SelectionFrame start s ∧ s.data Scalar.capCost = selectedCostPrefix E q S j
  have hInit : I 0 (columnScanStart start) := by
    refine ⟨?_, ?_⟩
    · exact SelectionFrame.writeIndex
        (SelectionFrame.writeIndex
          (SelectionFrame.writeIndex (SelectionFrame.refl start) Address.costPointer _ (by decide))
          Address.selectedPointer _ (by decide)) Address.column _ (by decide)
    · simp [columnScanStart, start, selectedCostPrefix]
  obtain ⟨t, k, hk, hEval, _, hI⟩ :=
    forColumns_correct P start m 6 selectedCostStep I hStartSafe hEncode.candidates hInit (by
      intro j hj s hSafe hCursor hI
      let c : Fin m := ⟨j, hj⟩
      obtain ⟨u, k, hk, hRun, hMemory, hCursor', hAcc⟩ :=
        selectedCostStep_correct P E q δ S start s c hSafe hEncode hI.1 hCursor hI.2
          (hCaps c) (hPartial (j+1) (by omega))
      refine ⟨u, k, hk, hRun, hCursor', ?_, hAcc⟩
      exact SelectionFrame.writeIndex
        (SelectionFrame.writeIndex
          (SelectionFrame.writeIndex hMemory Address.costPointer _ (by decide))
          Address.selectedPointer _ (by decide)) Address.column _ (by decide))
  have hEnd := hStartFrame.trans hI.1
  have hPrefix : selectedCostPrefix E q S m = ∑ c ∈ S.selected, q * E.cost c := by
    unfold selectedCostPrefix
    rw [Finset.filter_eq_self.mpr (fun c _ => c.isLt)]
  have hZero := RAM.Block.Eval.op_const mem Scalar.capCost 0 hs hStartSafe
  refine ⟨t, 1 + k, by omega, hZero.seq hEval, hI.2.trans hPrefix,
    hEnd.preserves hmem, hEnd⟩

private def targetColumnStep : RAM.Block :=
  .seq (RAM.seekBlock Address.amountRow Address.amountTarget Address.offsetCounter Address.targetOffset)
    (.straight [.load Scalar.amount Address.amountTarget,
      .add Scalar.columnSum Scalar.columnSum Scalar.amount])

private theorem targetColumnStep_correct (P : ℚ → Prop) (S : RationalSearchState n m)
    (s : RAM.Memory ℚ) (d : Fin m) (i : Fin n)
    (hs : s.AllData P) (hOffset : s.index Address.targetOffset = d.val)
    (hAmount : s.data (s.index Address.amountRow + d.val) = S.amount i d)
    (hSum : s.data Scalar.columnSum = targetPaidPrefix S d i.val)
    (hPartial : P (targetPaidPrefix S d (i.val + 1))) :
    ∃ t, RAM.Block.Eval (RAM.Memory.AllData P) targetColumnStep s (4 * d.val + 5) t ∧
      t.data Scalar.columnSum = targetPaidPrefix S d (i.val + 1) ∧
      (∀ a, a ≠ Scalar.columnSum → a ≠ Scalar.amount → t.data a = s.data a) ∧
      (∀ a, a ≠ Address.amountTarget → a ≠ Address.offsetCounter → t.index a = s.index a) := by
  obtain ⟨u, eSeek, huData, _, huAmount, huIdx⟩ := RAM.seekBlock_correct P s
    Address.amountRow Address.amountTarget Address.offsetCounter Address.targetOffset d.val
    (by decide) (by decide) (by decide) hOffset hs
  have hu : u.AllData P := eSeek.safe_end
  let v := u.putData Scalar.amount (u.data (u.index Address.amountTarget))
  have hv : v.AllData P := hu.putData _ (hu _)
  have eLoad := RAM.Block.Eval.op_load u Scalar.amount Address.amountTarget hu hv
  let t := v.putData Scalar.columnSum (v.data Scalar.columnSum + v.data Scalar.amount)
  have hPaid : v.data Scalar.amount = S.amount i d := by
    rw [show v.data Scalar.amount = u.data (u.index Address.amountTarget) from
      RAM.Memory.putData_same .., huAmount, huData, hAmount]
  have hOld : v.data Scalar.columnSum = targetPaidPrefix S d i.val := by
    change (u.putData Scalar.amount _).data Scalar.columnSum = _
    rw [RAM.Memory.putData_ne _ (by decide : Scalar.columnSum ≠ Scalar.amount), huData, hSum]
  have hNew : v.data Scalar.columnSum + v.data Scalar.amount = targetPaidPrefix S d (i.val + 1) := by
    rw [hOld, hPaid, targetPaidPrefix_succ]
  have ht : t.AllData P := hv.putData _ (hNew.symm ▸ hPartial)
  have eAdd := RAM.Block.Eval.op_add v Scalar.columnSum Scalar.columnSum Scalar.amount hv ht
  refine ⟨t, ?_, (RAM.Memory.putData_same ..).trans hNew, ?_, ?_⟩
  · have e : RAM.Block.Eval (RAM.Memory.AllData P) targetColumnStep s (4 * d.val + 3 + (1 + (1 + 0))) t :=
      eSeek.seq (eLoad.seq (eAdd.seq (.skip ht)))
    have heq : 4 * d.val + 3 + (1 + (1 + 0)) = 4 * d.val + 5 := by omega
    exact heq ▸ e
  · intro a ha hb
    simp only [t, v, RAM.Memory.putData_ne _ ha, RAM.Memory.putData_ne _ hb, huData]
  · exact fun a ha hb => huIdx a hb ha

theorem targetColumnTotal_correct (P : ℚ → Prop) (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (mem : RAM.Memory ℚ) (d : Fin m)
    (hs : mem.AllData P) (hmem : EncodedSearchState E q δ S mem)
    (hd : mem.index Address.targetOffset = d.val)
    (hPartial : ∀ j ≤ n, P (targetPaidPrefix S d j)) :
    ∃ t k, k ≤ n * (16 * m + 30) + 10 ∧
      RAM.Block.Eval (RAM.Memory.AllData P) targetColumnTotal mem k t ∧
      t.data Scalar.columnSum = ∑ i, S.amount i d ∧
      (∀ a, a ≠ Scalar.columnSum → a ≠ Scalar.amount → t.data a = mem.data a) ∧
      (∀ a, a ≤ Address.amountBase ∨ a = Address.targetOffset ∨
        a = Address.targetCandidate ∨ a = Address.targetSelected ∨ a = Address.column ∨ a = Address.costPointer ∨ a = Address.selectedPointer →
        t.index a = mem.index a) ∧
      EncodedSearchState E q δ S t := by
  let start := mem.putData Scalar.columnSum 0
  have hP0 : P 0 := by simpa [targetPaidPrefix] using hPartial 0 (Nat.zero_le _)
  have hStart : start.AllData P := hs.putData _ hP0
  let fixed : ℕ → Prop := fun a => a ≤ Address.amountBase ∨ a = Address.targetOffset ∨
    a = Address.targetCandidate ∨ a = Address.targetSelected ∨ a = Address.column ∨
    a = Address.costPointer ∨ a = Address.selectedPointer
  have hdisj (a) (ha : fixed a) : a ≠ Address.utilityRow ∧ a ≠ Address.amountRow ∧
      a ≠ Address.offsetCounter ∧ a ≠ Address.row ∧ a ≠ Address.amountTarget := by
    change a ≤ 83 ∨ a = 98 ∨ a = 95 ∨ a = 97 ∨ a = 86 ∨ a = 87 ∨ a = 88 at ha
    change a ≠ 91 ∧ a ≠ 92 ∧ a ≠ 99 ∧ a ≠ 85 ∧ a ≠ 94
    omega
  let I (j : ℕ) (u : RAM.Memory ℚ) : Prop :=
    u.data Scalar.columnSum = targetPaidPrefix S d j ∧
    (∀ a, a ≠ Scalar.columnSum → a ≠ Scalar.amount → u.data a = mem.data a) ∧
    (∀ a, fixed a → u.index a = mem.index a)
  have hInit : I 0 (voterScanStart start) := by
    refine ⟨by simp [voterScanStart, start, targetPaidPrefix], ?_, ?_⟩
    · intro a ha _
      simp [voterScanStart, start, ha]
    · intro a ha
      obtain ⟨hu, hp, _, hr, _⟩ := hdisj a ha
      simp [voterScanStart, start, hu, hp, hr]
  obtain ⟨t, k, hk, hEval, _, hI⟩ :=
    forVoters_correct P start n m (4 * d.val + 5) targetColumnStep I hStart
      hmem.voters hmem.candidates hInit (by
      intro j hj s hSafe hCur hI
      let i : Fin n := ⟨j, hj⟩
      have hOff := (hI.2.2 _ (Or.inr (Or.inl rfl))).trans hd
      have hLocation : s.index Address.amountRow + d.val = mem.index Address.amountBase + j*m + d.val :=
        congrArg (· + d.val) hCur.amount
      have hLarge : 106 < mem.index Address.amountBase + j*m + d.val := by
        rw [hmem.amountBase]
        unfold stagedInputBase
        omega
      have hAmt : s.data (s.index Address.amountRow + d.val) = S.amount i d := by
        rw [hLocation, hI.2.1 _ (by change _ ≠ 76; omega) (by change _ ≠ 66; omega)]
        exact hmem.amounts i d
      obtain ⟨u, hStep, hA, hD, hN⟩ :=
        targetColumnStep_correct P S s d i hSafe hOff hAmt hI.1
          (hPartial (j + 1) (by omega))
      have hCur' : VoterCursor start n m j u := by
        exact ⟨(hN _ (by decide) (by decide)).trans hCur.height,
          (hN _ (by decide) (by decide)).trans hCur.width,
          (hN _ (by decide) (by decide)).trans hCur.row,
          (hN _ (by decide) (by decide)).trans hCur.utility,
          (hN _ (by decide) (by decide)).trans hCur.amount⟩
      refine ⟨u, 4 * d.val + 5, le_rfl, hStep, hCur', hA, ?_, ?_⟩
      · intro a ha hb
        exact (hD a ha hb).trans (hI.2.1 a ha hb)
      · intro a ha
        obtain ⟨hu, hp, hC, hr, ha'⟩ := hdisj a ha
        simp only [voterScanAdvance, RAM.Memory.putIndex_ne _ hu, RAM.Memory.putIndex_ne _ hp,
          RAM.Memory.putIndex_ne _ hC, RAM.Memory.putIndex_ne _ hr]
        exact (hN a ha' hC).trans (hI.2.2 a ha))
  have hSum : targetPaidPrefix S d n = ∑ i, S.amount i d := by
    unfold targetPaidPrefix
    rw [Finset.filter_eq_self.mpr (fun i _ => i.isLt)]
  have hF : SelectionFrame mem t := by
    constructor
    · exact fun a ha => hI.2.2 a (Or.inl ha)
    · intro a ha
      exact hI.2.1 a (by change a ≠ 76; change a ≤ 64 at ha; omega)
        (by change a ≠ 66; change a ≤ 64 at ha; omega)
    · exact hI.2.1 _ (by decide) (by decide)
    · intro a ha
      exact hI.2.1 a (by change a ≠ 76; omega) (by change a ≠ 66; omega)
  have hZero := RAM.Block.Eval.op_const mem Scalar.columnSum 0 hs hStart
  have hd' : d.val ≤ m := d.isLt.le
  have hB : n * (4 * d.val + 5 + 8 * m + 9) ≤ n * (16 * m + 30) :=
    Nat.mul_le_mul_left _ (by omega)
  exact ⟨t, 1 + k, by omega, hZero.seq hEval, hI.1.trans hSum, hI.2.1, hI.2.2,
    hF.preserves hmem⟩

private def candidateDeficit (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m)
    (c : Fin m) : ℚ :=
  q * E.cost c - ∑ i, S.amount i c

private def advanceDeficit (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m)
    (best : Option (Fin m)) (c : Fin m) : Option (Fin m) :=
  if c ∈ S.selected then
    match best with
    | none => some c
    | some d => if candidateDeficit E q S d < candidateDeficit E q S c then some c else best
  else best

private def deficitPrefix (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m)
    (j : ℕ) : Option (Fin m) :=
  ((List.finRange m).take j).foldl (advanceDeficit E q S) none

private theorem deficitPrefix_succ (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) (c : Fin m) :
    deficitPrefix E q S (c.val + 1) = advanceDeficit E q S (deficitPrefix E q S c.val) c := by
  have hc : c.val < (List.finRange m).length := by simpa only [List.length_finRange] using c.isLt
  rw [deficitPrefix, List.take_succ_eq_append_getElem hc, List.foldl_append]
  simp [deficitPrefix]

private theorem deficitPrefix_all (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) :
    deficitPrefix E q S m = mostUnderfunded E q S := by
  unfold deficitPrefix
  rw [List.take_of_length_le (by simp)]
  rfl

private def registeredChoice (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m)
    (start s : RAM.Memory ℚ) (d : Fin m) : Prop :=
  s.index Address.targetCandidate = d.val ∧
  s.index Address.targetSelected = start.index Address.selectedBase + d.val ∧
  s.data Scalar.targetColumnCap = q * E.cost d ∧
  s.data Scalar.targetColumnAmount = ∑ i, S.amount i d

private def bestPositiveRegisters (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m)
    (start s : RAM.Memory ℚ) (best : Option (Fin m)) : Prop :=
  match best with
  | none => s.data Scalar.targetColumnDeficit = 0
  | some d => s.data Scalar.targetColumnDeficit = max 0 (candidateDeficit E q S d) ∧
      (0 < candidateDeficit E q S d → registeredChoice E q S start s d)

private theorem bestPositiveRegisters_advance (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) (start s t : RAM.Memory ℚ) (best : Option (Fin m)) (c : Fin m)
    (hc : c ∈ S.selected) (hOld : bestPositiveRegisters E q S start s best)
    (hWrite : s.data Scalar.targetColumnDeficit < candidateDeficit E q S c →
      t.data Scalar.targetColumnDeficit = candidateDeficit E q S c ∧ registeredChoice E q S start t c)
    (hSkip : candidateDeficit E q S c ≤ s.data Scalar.targetColumnDeficit →
      t.data Scalar.targetColumnDeficit = s.data Scalar.targetColumnDeficit ∧
        ∀ d, registeredChoice E q S start s d → registeredChoice E q S start t d) :
    bestPositiveRegisters E q S start t (advanceDeficit E q S best c) := by
  classical
  unfold advanceDeficit
  rw [if_pos hc]
  cases best with
  | none =>
    dsimp only [bestPositiveRegisters] at hOld ⊢
    by_cases hcpos : 0 < candidateDeficit E q S c
    · obtain ⟨hVal, hReg⟩ := hWrite (hOld.symm ▸ hcpos)
      exact ⟨hVal.trans (max_eq_right hcpos.le).symm, fun _ => hReg⟩
    · have hcle := le_of_not_gt hcpos
      obtain ⟨hVal, _⟩ := hSkip (hOld.symm ▸ hcle)
      exact ⟨hVal.trans (hOld.trans (max_eq_left hcle).symm), fun h => (hcpos h).elim⟩
  | some d =>
    dsimp only [bestPositiveRegisters] at hOld
    dsimp only
    by_cases hBetter : candidateDeficit E q S d < candidateDeficit E q S c
    · rw [if_pos hBetter]
      dsimp only [bestPositiveRegisters]
      by_cases hcpos : 0 < candidateDeficit E q S c
      · have hlt := max_lt_iff.mpr ⟨hcpos, hBetter⟩
        obtain ⟨hVal, hReg⟩ := hWrite (hOld.1.symm ▸ hlt)
        exact ⟨hVal.trans (max_eq_right hcpos.le).symm, fun _ => hReg⟩
      · have hcle := le_of_not_gt hcpos
        have hdle := hBetter.le.trans hcle
        obtain ⟨hVal, _⟩ := hSkip (hOld.1.symm ▸ (hcle.trans (le_max_left _ _)))
        exact ⟨hVal.trans (hOld.1.trans ((max_eq_left hdle).trans (max_eq_left hcle).symm)),
          fun h => (hcpos h).elim⟩
    · rw [if_neg hBetter]
      dsimp only [bestPositiveRegisters]
      have hle := (le_of_not_gt hBetter).trans (le_max_right 0 (candidateDeficit E q S d))
      obtain ⟨hVal, hSaved⟩ := hSkip (hOld.1.symm ▸ hle)
      exact ⟨hVal.trans hOld.1, fun h => hSaved d (hOld.2 h)⟩

private def writeDeficitChoice : RAM.Block :=
  .straight [.copy Scalar.targetColumnDeficit Scalar.temporary,
    .copy Scalar.targetColumnCap Scalar.columnCap,
    .copy Scalar.targetColumnAmount Scalar.columnSum,
    .addrCopy Address.targetCandidate Address.column,
    .addrCopy Address.targetSelected Address.selectedPointer]

private theorem writeDeficitChoice_correct (P : ℚ → Prop)
    (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m)
    (start s : RAM.Memory ℚ) (c : Fin m) (hs : s.AllData P)
    (hCursor : ColumnCursor start m c.val s) (hFrame : SelectionFrame start s)
    (hDef : s.data Scalar.temporary = candidateDeficit E q S c)
    (hCap : s.data Scalar.columnCap = q * E.cost c) (hSum : s.data Scalar.columnSum = ∑ i, S.amount i c) :
    ∃ t, RAM.Block.Eval (RAM.Memory.AllData P) writeDeficitChoice s 5 t ∧
      SelectionFrame start t ∧ ColumnCursor start m c.val t ∧
      t.data Scalar.targetColumnDeficit = candidateDeficit E q S c ∧
      registeredChoice E q S start t c := by
  let s1 := s.putData Scalar.targetColumnDeficit (s.data Scalar.temporary)
  have hs1 : s1.AllData P := hs.putData _ (hs _)
  have e1 := RAM.Block.Eval.op_copy s Scalar.targetColumnDeficit Scalar.temporary hs hs1
  let s2 := s1.putData Scalar.targetColumnCap (s1.data Scalar.columnCap)
  have hs2 : s2.AllData P := hs1.putData _ (hs1 _)
  have e2 := RAM.Block.Eval.op_copy s1 Scalar.targetColumnCap Scalar.columnCap hs1 hs2
  let s3 := s2.putData Scalar.targetColumnAmount (s2.data Scalar.columnSum)
  have hs3 : s3.AllData P := hs2.putData _ (hs2 _)
  have e3 := RAM.Block.Eval.op_copy s2 Scalar.targetColumnAmount Scalar.columnSum hs2 hs3
  let s4 := s3.putIndex Address.targetCandidate (s3.index Address.column)
  have hs4 : s4.AllData P := hs3
  have e4 := RAM.Block.Eval.op_addrCopy s3 Address.targetCandidate Address.column hs3 hs4
  let t := s4.putIndex Address.targetSelected (s4.index Address.selectedPointer)
  have ht : t.AllData P := hs4
  have e5 := RAM.Block.Eval.op_addrCopy s4 Address.targetSelected Address.selectedPointer hs4 ht
  have hf1 : SelectionFrame start s1 :=
    hFrame.writeData _ _ (by decide) (by decide) (by decide)
  have hf2 : SelectionFrame start s2 :=
    hf1.writeData _ _ (by decide) (by decide) (by decide)
  have hf3 : SelectionFrame start s3 :=
    hf2.writeData _ _ (by decide) (by decide) (by decide)
  have hf4 : SelectionFrame start s4 := hf3.writeIndex _ _ (by decide)
  have hf : SelectionFrame start t := hf4.writeIndex _ _ (by decide)
  have hCursor' : ColumnCursor start m c.val t := by
    constructor <;> simp [t, s4, s3, s2, s1, hCursor.width, hCursor.column, hCursor.cost, hCursor.selected]
  refine ⟨t, e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (.skip ht))))), hf, hCursor', ?_, ?_⟩
  · simp [t, s4, s3, s2, s1, hDef]
  · unfold registeredChoice
    simp [t, s4, s3, s2, s1, hCursor.column, hCursor.selected, hCap, hSum]

private theorem considerMostDeficit_correct (P : ℚ → Prop)
    (E : RationalElection n m) (q δ : ℚ) (S : RationalSearchState n m)
    (start s : RAM.Memory ℚ) (c : Fin m) (hs : s.AllData P)
    (hStart : EncodedSearchState E q δ S start) (hFrame : SelectionFrame start s)
    (hCursor : ColumnCursor start m c.val s)
    (hCap : P (q * E.cost c)) (hPartial : ∀ j ≤ n, P (targetPaidPrefix S c j))
    (hDeficit : P (candidateDeficit E q S c)) :
    ∃ t k, k ≤ n * (16 * m + 30) + 23 ∧
      RAM.Block.Eval (RAM.Memory.AllData P) considerMostDeficit s k t ∧
      SelectionFrame start t ∧ ColumnCursor start m c.val t ∧
      (s.data Scalar.targetColumnDeficit < candidateDeficit E q S c →
        t.data Scalar.targetColumnDeficit = candidateDeficit E q S c ∧
          registeredChoice E q S start t c) ∧
      (candidateDeficit E q S c ≤ s.data Scalar.targetColumnDeficit →
        t.data Scalar.targetColumnDeficit = s.data Scalar.targetColumnDeficit ∧
          ∀ d, registeredChoice E q S start s d → registeredChoice E q S start t d) := by
  have hCostAddr : 106 < start.index Address.costBase + c.val := by
    rw [hStart.costBase]
    unfold stagedInputBase
    omega
  have hCost : s.data (s.index Address.costPointer) = E.cost c := by
    rw [hCursor.cost, hFrame.arrays _ hCostAddr, hStart.costs]
  let s1 := s.putIndex Address.targetOffset (s.index Address.column)
  have hs1 : s1.AllData P := hs
  have e1 := RAM.Block.Eval.op_addrCopy s Address.targetOffset Address.column hs hs1
  let s2 := s1.putData Scalar.cost (s1.data (s1.index Address.costPointer))
  have hs2 : s2.AllData P := hs1.putData _ (hs1 _)
  have e2 := RAM.Block.Eval.op_load s1 Scalar.cost Address.costPointer hs1 hs2
  have hCost' : s2.data Scalar.cost = E.cost c := by
    simpa [s2, s1] using hCost
  have hF1 : SelectionFrame start s1 := hFrame.writeIndex _ _ (by decide)
  have hF2 : SelectionFrame start s2 := hF1.writeData _ _ (by decide) (by decide) (by decide)
  have hq : s2.data Scalar.q = q := (hF2.parameters _ (by decide)).trans hStart.rate
  let s3 := s2.putData Scalar.columnCap (s2.data Scalar.q * s2.data Scalar.cost)
  have hs3 : s3.AllData P := hs2.putData _ (by rw [hq, hCost']; exact hCap)
  have e3 := RAM.Block.Eval.op_mul s2 Scalar.columnCap Scalar.q Scalar.cost hs2 hs3
  have hF3 : SelectionFrame start s3 := hF2.writeData _ _ (by decide) (by decide) (by decide)
  have hOff : s3.index Address.targetOffset = c.val := by
    simp [s3, s2, s1, hCursor.column]
  have hCap' : s3.data Scalar.columnCap = q * E.cost c := by simp [s3, hq, hCost']
  obtain ⟨v, k, hk, ev, hPaid, hVData, hVIdx, _⟩ :=
    targetColumnTotal_correct P E q δ S s3 c hs3 (hF3.preserves hStart) hOff hPartial
  have hVCap : v.data Scalar.columnCap = q * E.cost c :=
    (hVData _ (by decide) (by decide)).trans hCap'
  have hVF : SelectionFrame s3 v := by
    constructor
    · exact fun a ha => hVIdx a (Or.inl ha)
    · intro a ha
      exact hVData a (by change a ≠ 76; change a ≤ 64 at ha; omega)
        (by change a ≠ 66; change a ≤ 64 at ha; omega)
    · exact hVData _ (by decide) (by decide)
    · intro a ha
      exact hVData a (by change a ≠ 76; omega) (by change a ≠ 66; omega)
  let w := v.putData Scalar.temporary (v.data Scalar.columnCap - v.data Scalar.columnSum)
  have hDef : v.data Scalar.columnCap - v.data Scalar.columnSum = candidateDeficit E q S c := by
    rw [hVCap, hPaid]
    rfl
  have hw : w.AllData P := ev.safe_end.putData _ (hDef.symm ▸ hDeficit)
  have eSub := RAM.Block.Eval.op_sub v Scalar.temporary Scalar.columnCap Scalar.columnSum ev.safe_end hw
  have hWF : SelectionFrame start w :=
    (hF3.trans hVF).writeData _ _ (by decide) (by decide) (by decide)
  have hCursorW : ColumnCursor start m c.val w := by
    constructor
    · exact (hVIdx _ (Or.inl (by decide))).trans hCursor.width
    · exact (hVIdx _ (by decide)).trans hCursor.column
    · exact (hVIdx _ (by decide)).trans hCursor.cost
    · exact (hVIdx _ (by decide)).trans hCursor.selected
  have hDefW : w.data Scalar.temporary = candidateDeficit E q S c :=
    (RAM.Memory.putData_same ..).trans hDef
  have hDW (a) (h1 : a ≠ Scalar.temporary) (h2 : a ≠ Scalar.columnSum)
      (h3 : a ≠ Scalar.amount) (h4 : a ≠ Scalar.columnCap) (h5 : a ≠ Scalar.cost) :
      w.data a = s.data a := by
    rw [show w.data a = v.data a from RAM.Memory.putData_ne _ h1 _, hVData a h2 h3]
    simp [s3, s2, s1, h4, h5]
  have hOld : w.data Scalar.targetColumnDeficit = s.data Scalar.targetColumnDeficit :=
    hDW _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hSaved (d : Fin m) (hd : registeredChoice E q S start s d) :
      registeredChoice E q S start w d := by
    obtain ⟨hC, hS, hK, hA⟩ := hd
    exact ⟨(hVIdx _ (by decide)).trans hC, (hVIdx _ (by decide)).trans hS,
      (hDW _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hK,
      (hDW _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hA⟩
  have eStart : RAM.Block.Eval (RAM.Memory.AllData P)
      (.straight [.addrCopy Address.targetOffset Address.column,
        .load Scalar.cost Address.costPointer, .mul Scalar.columnCap Scalar.q Scalar.cost]) s 3 s3 :=
    e1.seq (e2.seq (e3.seq (.skip hs3)))
  let guard := RAM.Cond.scalarLT Scalar.targetColumnDeficit Scalar.temporary
  by_cases hCmp : s.data Scalar.targetColumnDeficit < candidateDeficit E q S c
  · have hTest : guard.test w = true := by simp [guard, RAM.Cond.test, hOld, hDefW, hCmp]
    have hCapW : w.data Scalar.columnCap = q * E.cost c :=
      (RAM.Memory.putData_ne _ (by decide : Scalar.columnCap ≠ Scalar.temporary) _).trans hVCap
    have hPaidW : w.data Scalar.columnSum = ∑ i, S.amount i c :=
      (RAM.Memory.putData_ne _ (by decide : Scalar.columnSum ≠ Scalar.temporary) _).trans hPaid
    obtain ⟨t, eWrite, hF, hCur, hVal, hReg⟩ :=
      writeDeficitChoice_correct P E q S start w c hw hCursorW hWF hDefW hCapW hPaidW
    refine ⟨t, 3 + (k + (1 + (1 + 5 + 1))), by omega,
      eStart.seq (ev.seq (eSub.seq (.branchTrue hTest eWrite))), hF, hCur, ?_, ?_⟩
    · exact fun _ => ⟨hVal, hReg⟩
    · exact fun h => (not_lt_of_ge h hCmp).elim
  · have hTest : guard.test w = false := by simp [guard, RAM.Cond.test, hOld, hDefW, hCmp]
    refine ⟨w, 3 + (k + (1 + (1 + 0))), by omega,
      eStart.seq (ev.seq (eSub.seq (.branchFalse hTest (.skip hw)))), hWF, hCursorW, ?_, ?_⟩
    · exact fun h => (hCmp h).elim
    · exact fun _ => ⟨hOld, hSaved⟩

theorem mostDeficitBlock_correct (P : ℚ → Prop) (E : RationalElection n m) (q δ : ℚ)
    (S : RationalSearchState n m) (mem : RAM.Memory ℚ) (hs : mem.AllData P)
    (hmem : EncodedSearchState E q δ S mem)
    (hPositive : ∃ c ∈ S.selected, 0 < q * E.cost c - ∑ i, S.amount i c)
    (h0 : P 0) (hCaps : ∀ c, P (q * E.cost c))
    (hPartial : ∀ c j, j ≤ n → P (targetPaidPrefix S c j))
    (hDeficit : ∀ c, P (q * E.cost c - ∑ i, S.amount i c)) :
    ∃ d t k, k ≤ m * (n * (16 * m + 30) + 40) + 5 ∧
      RAM.Block.Eval (RAM.Memory.AllData P) mostDeficitBlock mem k t ∧
      mostUnderfunded E q S = some d ∧
      t.index Address.targetCandidate = d.val ∧
      t.index Address.targetSelected = mem.index Address.selectedBase + d.val ∧
      t.data Scalar.targetColumnCap = q * E.cost d ∧
      t.data Scalar.targetColumnAmount = (∑ i, S.amount i d) ∧
      EncodedSearchState E q δ S t ∧ SelectionFrame mem t := by
  classical
  let start := mem.putData Scalar.targetColumnDeficit 0
  have hStart : start.AllData P := hs.putData _ h0
  have hStartFrame : SelectionFrame mem start :=
    (SelectionFrame.refl mem).writeData _ _ (by decide) (by decide) (by decide)
  have hEnc := hStartFrame.preserves hmem
  let guard := RAM.Cond.scalarLT Scalar.zero Scalar.mask
  let body : RAM.Block := .seq (.op (.load Scalar.mask Address.selectedPointer))
    (.branch guard considerMostDeficit .skip)
  let B := n * (16 * m + 30) + 26
  let I (j : ℕ) (s : RAM.Memory ℚ) : Prop :=
    SelectionFrame start s ∧ bestPositiveRegisters E q S start s (deficitPrefix E q S j)
  have hInit : I 0 (columnScanStart start) := by
    refine ⟨?_, ?_⟩
    · exact SelectionFrame.writeIndex
        (SelectionFrame.writeIndex
          (SelectionFrame.writeIndex (SelectionFrame.refl start) Address.costPointer _ (by decide))
          Address.selectedPointer _ (by decide)) Address.column _ (by decide)
    · simp [deficitPrefix, bestPositiveRegisters, columnScanStart, start]
  have keepAdvance (u : RAM.Memory ℚ) (best : Option (Fin m))
      (hf : SelectionFrame start u) (hb : bestPositiveRegisters E q S start u best) :
      SelectionFrame start (columnScanAdvance u) ∧
        bestPositiveRegisters E q S start (columnScanAdvance u) best := by
    refine ⟨?_, ?_⟩
    · exact SelectionFrame.writeIndex
        (SelectionFrame.writeIndex
          (SelectionFrame.writeIndex hf Address.costPointer _ (by decide))
          Address.selectedPointer _ (by decide)) Address.column _ (by decide)
    · cases best <;> simpa [bestPositiveRegisters, registeredChoice, columnScanAdvance] using hb
  obtain ⟨t, k, hk, hEval, _, hI⟩ :=
    forColumns_correct P start m B body I hStart hEnc.candidates hInit (by
      intro j hj s hSafe hCursor hI
      let c : Fin m := ⟨j, hj⟩
      have hAddress : 106 < start.index Address.selectedBase + j := by
        rw [hEnc.selectedBase]
        unfold stagedInputBase
        omega
      have hSelected : s.data (s.index Address.selectedPointer) = if c ∈ S.selected then 1 else 0 := by
        rw [hCursor.selected, hI.1.arrays _ hAddress]
        exact hEnc.selected c
      let u := s.putData Scalar.mask (s.data (s.index Address.selectedPointer))
      have hu : u.AllData P := hSafe.putData _ (hSafe _)
      have eLoad := RAM.Block.Eval.op_load s Scalar.mask Address.selectedPointer hSafe hu
      have hFrame : SelectionFrame start u :=
        hI.1.writeData _ _ (by decide) (by decide) (by decide)
      have hBest : bestPositiveRegisters E q S start u (deficitPrefix E q S j) := by
        have hb := hI.2
        cases h : deficitPrefix E q S j <;>
          simpa [h, bestPositiveRegisters, registeredChoice, u] using hb
      have hCursorU : ColumnCursor start m j u :=
        ⟨hCursor.width, hCursor.column, hCursor.cost, hCursor.selected⟩
      have hZero : u.data Scalar.zero = 0 := (hFrame.parameters _ (by decide)).trans hEnc.zero
      change s.data (s.index Address.selectedPointer) = if c ∈ S.selected then 1 else 0 at hSelected
      by_cases hc : c ∈ S.selected
      · have hMask : u.data Scalar.mask = 1 := by simp [u, hSelected, hc]
        have hTrue : guard.test u = true := by simp [guard, RAM.Cond.test, hMask, hZero]
        obtain ⟨v, l, hl, hRun, hFV, hCV, hWrite, hSkip⟩ :=
          considerMostDeficit_correct P E q δ S start u c hu hEnc hFrame hCursorU
            (hCaps c) (hPartial c) (hDeficit c)
        have hBestV := bestPositiveRegisters_advance E q S start u v (deficitPrefix E q S j)
          c hc hBest hWrite hSkip
        refine ⟨v, 1 + (1 + l + 1), by dsimp [B]; omega,
          eLoad.seq (.branchTrue hTrue hRun), hCV, ?_⟩
        have hNext : deficitPrefix E q S (j + 1) =
            advanceDeficit E q S (deficitPrefix E q S j) c := deficitPrefix_succ E q S c
        rw [show I (j+1) (columnScanAdvance v) =
          (SelectionFrame start (columnScanAdvance v) ∧
            bestPositiveRegisters E q S start (columnScanAdvance v) (deficitPrefix E q S (j+1))) by rfl,
          hNext]
        exact keepAdvance v _ hFV hBestV
      · have hMask : u.data Scalar.mask = 0 := by simp [u, hSelected, hc]
        have hFalse : guard.test u = false := by simp [guard, RAM.Cond.test, hMask, hZero]
        refine ⟨u, 2, by dsimp [B]; omega, eLoad.seq (.branchFalse hFalse (.skip hu)), hCursorU, ?_⟩
        have hNext : deficitPrefix E q S (j + 1) = deficitPrefix E q S j := by
          have hx := deficitPrefix_succ E q S c
          change deficitPrefix E q S (j + 1) = advanceDeficit E q S (deficitPrefix E q S j) c at hx
          simpa only [advanceDeficit, if_neg hc] using hx
        rw [show I (j+1) (columnScanAdvance u) =
          (SelectionFrame start (columnScanAdvance u) ∧
            bestPositiveRegisters E q S start (columnScanAdvance u) (deficitPrefix E q S (j+1))) by rfl,
          hNext]
        exact keepAdvance u _ hFrame hBest)
  obtain ⟨c, hc, hcPos⟩ := hPositive
  obtain ⟨d, _, hFound, hMax⟩ := mostUnderfunded_spec E q S ⟨c, hc⟩
  have hPos : 0 < candidateDeficit E q S d := hcPos.trans_le (hMax c hc)
  have hBest : bestPositiveRegisters E q S start t (some d) := by
    simpa only [deficitPrefix_all, hFound] using hI.2
  obtain ⟨hCandidate, hSelected, hCap, hPaid⟩ := hBest.2 hPos
  have hFrame := hStartFrame.trans hI.1
  have hInitEval := RAM.Block.Eval.op_const mem Scalar.targetColumnDeficit 0 hs hStart
  have hBound : m * (B + 5) ≤ m * (n * (16 * m + 30) + 40) :=
    Nat.mul_le_mul_left _ (by dsimp [B]; omega)
  exact ⟨d, t, 1 + k, by omega, hInitEval.seq hEval, hFound, hCandidate, hSelected,
    hCap, hPaid, hFrame.preserves hmem, hFrame⟩

/-- A common affine envelope for both read-only candidate scans. -/
theorem selectionScalars_envelope (E : RationalElection n m) (q : ℚ)
    (S : RationalSearchState n m) {D A P : ℕ}
    (hS : S.amountEnvelope D A) (hPrice : ∀ c, EF1FPO.V5RamSize.Height P (q * E.cost c)) :
    ∃ K : ℕ, 0 < K ∧ K ≤ 2 ^ (m * P) ∧
      let B := A + P + n + m + 1
      (∀ c, RationalEnvelope (K * D) B (q * E.cost c)) ∧
      (∀ j, RationalEnvelope (K * D) B (selectedCostPrefix E q S j)) ∧
      (∀ c j, RationalEnvelope (K * D) B (targetPaidPrefix S c j)) ∧
      (∀ c, RationalEnvelope (K * D) B (q * E.cost c - ∑ i, S.amount i c)) := by
  let f := fun c : Fin m => (q * E.cost c).den
  obtain ⟨K, hK, hKb, hDvd⟩ := common_factor_of_finite f
    (fun c => ⟨Rat.den_pos _, (hPrice c).2⟩)
  let B := A + P + n + m + 1
  have hCap (c : Fin m) : RationalEnvelope (K * D) P (q * E.cost c) :=
    ⟨(hDvd c).trans (Nat.dvd_mul_right _ _), absolute_bound_of_height (hPrice c)⟩
  have hAmt (i : Fin n) (c : Fin m) : RationalEnvelope (K * D) A (S.amount i c) :=
    (hS i c).mono ⟨K, Nat.mul_comm _ _⟩ le_rfl
  have hCapSum (j : ℕ) : RationalEnvelope (K * D) (P + m) (selectedCostPrefix E q S j) := by
    let W := S.selected.filter (fun c => c.val < j)
    have hCard : W.card ≤ m := by simpa using Finset.card_le_univ W
    exact (RationalEnvelope.sum W (fun c => q * E.cost c) (fun c _ => hCap c)).mono
      (dvd_refl _) (by omega)
  have hAmtSum (c : Fin m) (j : ℕ) :
      RationalEnvelope (K * D) (A + n) (targetPaidPrefix S c j) := by
    let V := Finset.univ.filter (fun i : Fin n => i.val < j)
    have hCard : V.card ≤ n := by simpa using Finset.card_le_univ V
    exact (RationalEnvelope.sum V (fun i => S.amount i c) (fun i _ => hAmt i c)).mono
      (dvd_refl _) (by omega)
  have hDef (c : Fin m) : RationalEnvelope (K * D) (A + P + n + 1)
      (q * E.cost c - ∑ i, S.amount i c) := by
    have hSum : targetPaidPrefix S c n = ∑ i, S.amount i c := by
      unfold targetPaidPrefix
      rw [Finset.filter_eq_self.mpr (fun i _ => i.isLt)]
    rw [← hSum]
    exact ((hCap c).mono (dvd_refl _) (show P ≤ A + P + n by omega)).sub
      ((hAmtSum c n).mono (dvd_refl _) (by omega))
  have hCap' : P ≤ B := by dsimp [B]; omega
  have hCapSum' : P + m ≤ B := by dsimp [B]; omega
  have hAmtSum' : A + n ≤ B := by dsimp [B]; omega
  have hDef' : A + P + n + 1 ≤ B := by dsimp [B]; omega
  exact ⟨K, hK, by simpa only [Fintype.card_fin] using hKb,
    fun c => (hCap c).mono (dvd_refl _) hCap',
    fun j => (hCapSum j).mono (dvd_refl _) hCapSum',
    fun c j => (hAmtSum c j).mono (dvd_refl _) hAmtSum',
    fun c => (hDef c).mono (dvd_refl _) hDef'⟩

end AdditamentPB.SearchRAM

