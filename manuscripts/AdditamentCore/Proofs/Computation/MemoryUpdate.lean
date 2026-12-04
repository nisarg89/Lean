import AdditamentCore.Proofs.Computation.Complexity

/-! Writes to the selection row and amount matrix of the encoded voting state. -/

set_option autoImplicit false

namespace AdditamentPB.SearchRAM

open OAI.Optimization.LinearProgramming

variable {n m : ℕ} {E : RationalElection n m} {q δ : ℚ}
variable {S : RationalSearchState n m} {s : RAM.Memory ℚ}

private theorem EncodedSearchState.withData {t : RAM.Memory ℚ} {T : RationalSearchState n m}
    (h : EncodedSearchState E q δ S s) (hi : t.index = s.index)
    (hLow : ∀ a ≤ 106, t.data a = s.data a)
    (hCost : ∀ c : Fin m, t.data (s.index Address.costBase+c.val) = E.cost c)
    (hUtility : ∀ (i : Fin n) (c : Fin m), t.data (s.index Address.utilityBase+i.val*m+c.val) = E.utility i c)
    (hSelected : ∀ c : Fin m, t.data (s.index Address.selectedBase+c.val) =
      if c ∈ T.selected then 1 else 0)
    (hAmount : ∀ (i : Fin n) (c : Fin m), t.data (s.index Address.amountBase+i.val*m+c.val) = T.amount i c) :
    EncodedSearchState E q δ T t := by
  refine ⟨hi.symm ▸ h.voters,hi.symm ▸ h.candidates,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    hi.symm ▸ h.costBase,hi.symm ▸ h.utilityBase,hi.symm ▸ h.selectedBase,hi.symm ▸ h.amountBase,
    hi.symm ▸ hCost,hi.symm ▸ hUtility,hi.symm ▸ hSelected,hi.symm ▸ hAmount⟩
  · exact (hLow _ (by decide)).trans h.votersScalar
  · exact (hLow _ (by decide)).trans h.candidatesScalar
  · exact (hLow _ (by decide)).trans h.budget
  · exact (hLow _ (by decide)).trans h.rate
  · exact (hLow _ (by decide)).trans h.gap
  · exact (hLow _ (by decide)).trans h.halfGap
  · exact (hLow _ (by decide)).trans h.phantom
  · exact (hLow _ (by decide)).trans h.zero
  · exact (hLow _ (by decide)).trans h.one

private theorem costBeforeSelection (h : EncodedSearchState E q δ S s) (c : Fin m) :
    s.index Address.costBase+c.val < s.index Address.selectedBase := by
  have hc := c.isLt
  rw [h.costBase,h.selectedBase]
  omega

private theorem utilityBeforeSelection (h : EncodedSearchState E q δ S s) (i : Fin n) (c : Fin m) :
    s.index Address.utilityBase+i.val*m+c.val < s.index Address.selectedBase := by
  have hRow := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at hRow
  rw [h.utilityBase,h.selectedBase]
  have hc := c.isLt
  omega

private theorem selectionBeforeAmounts (h : EncodedSearchState E q δ S s) (c : Fin m) :
    s.index Address.selectedBase+c.val < s.index Address.amountBase := by
  have hc := c.isLt
  rw [h.selectedBase,h.amountBase]
  omega

private theorem selection_afterScalars (h : EncodedSearchState E q δ S s) :
    106 < s.index Address.selectedBase := by
  rw [h.selectedBase]
  unfold stagedInputBase
  omega

private theorem matrixIndex_injective (i j : Fin n) (c d : Fin m)
    (h : i.val*m+c.val = j.val*m+d.val) : i = j ∧ c = d := by
  have hc := c.isLt
  have hd := d.isLt
  have hRow : i.val = j.val := by
    rcases lt_trichotomy i.val j.val with hs | he | hs
    · have hle := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hs)
      rw [Nat.succ_mul] at hle
      omega
    · exact he
    · have hle := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hs)
      rw [Nat.succ_mul] at hle
      omega
  refine ⟨Fin.ext hRow,Fin.ext ?_⟩
  rw [hRow] at h
  omega

theorem EncodedSearchState.writeSelection (h : EncodedSearchState E q δ S s)
    (d : Fin m) (selected : Bool) :
    EncodedSearchState E q δ
      { S with selected := if selected then insert d S.selected else S.selected.erase d }
      (s.putData (s.index Address.selectedBase+d.val) (if selected then 1 else 0)) := by
  let addr := s.index Address.selectedBase+d.val
  let v : ℚ := if selected then 1 else 0
  have hHigh : 106 < addr := (selection_afterScalars h).trans_le (Nat.le_add_right ..)
  refine h.withData rfl (fun a ha => RAM.Memory.putData_ne s (by omega) v) ?_ ?_ ?_ ?_
  · intro c
    have hc := costBeforeSelection h c
    have hne : s.index Address.costBase+c.val ≠ addr := by dsimp [addr]; omega
    rw [RAM.Memory.putData_ne _ hne]
    exact h.costs c
  · intro i c
    have hc := utilityBeforeSelection h i c
    have hne : s.index Address.utilityBase+i.val*m+c.val ≠ addr := by dsimp [addr]; omega
    rw [RAM.Memory.putData_ne _ hne]
    exact h.utilities i c
  · intro c
    by_cases hc : c = d
    · subst c
      cases selected <;> simp [addr,v]
    · have hne : s.index Address.selectedBase+c.val ≠ addr := by
        intro e
        exact hc (Fin.ext (Nat.add_left_cancel e))
      rw [RAM.Memory.putData_ne _ hne,h.selected]
      cases selected <;> simp [hc]
  · intro i c
    have hc := selectionBeforeAmounts h d
    have hne : s.index Address.amountBase+i.val*m+c.val ≠ addr := by dsimp [addr]; omega
    rw [RAM.Memory.putData_ne _ hne]
    exact h.amounts i c

theorem EncodedSearchState.writeAmount (h : EncodedSearchState E q δ S s)
    (i : Fin n) (d : Fin m) (p : ℚ) :
    EncodedSearchState E q δ
      { S with amount := Function.update S.amount i (Function.update (S.amount i) d p) }
      (s.putData (s.index Address.amountBase+i.val*m+d.val) p) := by
  let addr := s.index Address.amountBase+i.val*m+d.val
  have hBefore := selectionBeforeAmounts h d
  have hBase : s.index Address.selectedBase < s.index Address.amountBase :=
    (Nat.le_add_right ..).trans_lt hBefore
  have hHigh : 106 < addr := ((selection_afterScalars h).trans hBase).trans_le (by dsimp [addr]; omega)
  refine h.withData rfl (fun a ha => RAM.Memory.putData_ne s (by omega) p) ?_ ?_ ?_ ?_
  · intro c
    have hc := costBeforeSelection h c
    have hne : s.index Address.costBase+c.val ≠ addr := by dsimp [addr]; omega
    rw [RAM.Memory.putData_ne _ hne]
    exact h.costs c
  · intro j c
    have hc := utilityBeforeSelection h j c
    have hne : s.index Address.utilityBase+j.val*m+c.val ≠ addr := by dsimp [addr]; omega
    rw [RAM.Memory.putData_ne _ hne]
    exact h.utilities j c
  · intro c
    have hc := selectionBeforeAmounts h c
    have hne : s.index Address.selectedBase+c.val ≠ addr := by dsimp [addr]; omega
    rw [RAM.Memory.putData_ne _ hne]
    exact h.selected c
  · intro j c
    by_cases hji : j = i
    · subst j
      by_cases hcd : c = d
      · subst c
        simp [addr]
      · have hne : s.index Address.amountBase+i.val*m+c.val ≠ addr := by
          intro e
          have e' : i.val*m+c.val = i.val*m+d.val := by dsimp [addr] at e; omega
          exact hcd (matrixIndex_injective i i c d e').2
        rw [RAM.Memory.putData_ne _ hne]
        simpa [hcd] using h.amounts i c
    · have hne : s.index Address.amountBase+j.val*m+c.val ≠ addr := by
        intro e
        have e' : j.val*m+c.val = i.val*m+d.val := by dsimp [addr] at e; omega
        exact hji (matrixIndex_injective j i c d e').1
      rw [RAM.Memory.putData_ne _ hne]
      simpa [hji] using h.amounts j c

end AdditamentPB.SearchRAM
