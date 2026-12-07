import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Market.BivaluedAssignmentTable

/-! Numerical row and slot coordinates of the square assignment gadget. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.BivaluedSlotIndex
open BivaluedAssignment BivaluedAssignmentTable

abbrev LeftKind := ℕ ⊕ Option ℕ
abbrev RightKind := ℕ × Option (Bool × ℕ)

def left (n m a : ℕ) : LeftKind :=
  let h := upperSize n m
  if a < m then .inl a else if a < m+n*(h+1) then .inr (some ((a-m)/(h+1))) else .inr none

def right (n m b : ℕ) : RightKind :=
  let h := upperSize n m
  let i := b/(2*h+1)
  let c := b%(2*h+1)
  (i, if c=0 then none else some (decide (h ≤ c-1),(c-1)%h))

private theorem divmod {b s : ℕ} (i : ℕ) (hs : s < b) :
    (i*b+s)/b=i ∧ (i*b+s)%b=s := by
  have e : i*b+s=s+b*i := by ring
  rw [e,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hs),Nat.div_eq_of_lt hs,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hs]
  exact ⟨rfl,rfl⟩

theorem left_correct {n m : ℕ} (hn : 0 < n) (a : Left n m) :
    left n m ((leftCode hn m) a).val =
      a.elim (fun g => .inl g.val) (Sum.elim (fun s => .inr (some s.1.val)) (fun _ => .inr none)) := by
  let h := upperSize n m
  rcases a with g|⟨i,t⟩|b
  · have idx : ((leftCode hn m) (.inl g)).val=g.val := rfl
    simp [idx,left,g.isLt]
  · have idx : ((leftCode hn m) (.inr (.inl (i,t)))).val = m+(i.val*(h+1)+t.val) := by
      simp [leftCode,leftRaw,finSumFinEquiv,finProdFinEquiv,h] <;> ring
    have bound : i.val*(h+1)+t.val < n*(h+1) :=
      (Nat.add_lt_add_left t.isLt _).trans_le (by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt)
    rw [idx]
    simp only [left,show upperSize n m=h from rfl,Nat.add_lt_add_iff_left,if_pos bound,
      Nat.not_lt_of_ge (Nat.le_add_right _ _),if_false,Nat.add_sub_cancel_left,Sum.elim_inr,Sum.elim_inl]
    exact congrArg (fun j => (Sum.inr (some j) : LeftKind)) (divmod i.val t.isLt).1
  · have idx : ((leftCode hn m) (.inr (.inr b))).val = m+(n*(h+1)+b.val) := by
      simp [leftCode,leftRaw,finSumFinEquiv,h] <;> ring
    simp [left,idx,h]

theorem right_correct {n m : ℕ} (b : Right n m) :
    right n m ((rightCode n m) b).val =
      (b.1.val,b.2.map fun s => (s.1,s.2.val)) := by
  let h := upperSize n m
  rcases b with ⟨i,s⟩
  cases s with
  | none =>
    have idx : ((rightCode n m) (i,none)).val=i.val*(2*h+1)+0 := by
      change ((finSuccEquiv (2*h)).symm none).val+(2*h+1)*i.val=_
      rw [finSuccEquiv_symm_none]
      change 0+(2*h+1)*i.val=_
      ring
    rw [idx]
    have d := divmod (b:=2*h+1) (s:=0) i.val (by omega)
    simp only [right,show upperSize n m=h from rfl,d.1,d.2,if_true,Option.map_none]
  | some s =>
    rcases s with ⟨b,t⟩
    have hlt : t.val < h := t.isLt
    cases b with
    | false =>
      have idx : ((rightCode n m) (i,some (false,t))).val=i.val*(2*h+1)+(t.val+1) := by
        change ((finSuccEquiv (2*h)).symm (some (finProdFinEquiv (finTwoEquiv.symm false,t)))).val+(2*h+1)*i.val=_
        rw [finSuccEquiv_symm_some]
        change (t.val+h*0+1)+(2*h+1)*i.val=_
        ring
      rw [idx]
      have d := divmod (b:=2*h+1) (s:=t.val+1) i.val (by omega)
      simp [right,show upperSize n m=h from rfl,d.1,d.2,Nat.mod_eq_of_lt hlt,Nat.not_le_of_lt hlt]
    | true =>
      have idx : ((rightCode n m) (i,some (true,t))).val=i.val*(2*h+1)+(h+t.val+1) := by
        change ((finSuccEquiv (2*h)).symm (some (finProdFinEquiv (finTwoEquiv.symm true,t)))).val+(2*h+1)*i.val=_
        rw [finSuccEquiv_symm_some]
        change (t.val+h*1+1)+(2*h+1)*i.val=_
        ring
      rw [idx]
      have d := divmod (b:=2*h+1) (s:=h+t.val+1) i.val (by omega)
      have mod : (h+t.val)%h=t.val := by simp [Nat.add_mod,Nat.mod_eq_of_lt hlt]
      simp [right,show upperSize n m=h from rfl,d.1,d.2,mod]

theorem owner {n m : ℕ} (j : Fin (order n m)) :
    j.val/(2*upperSize n m+1) = ((rightCode n m).symm j).1.val := by
  have h := congrArg Prod.fst (right_correct ((rightCode n m).symm j))
  simpa only [Equiv.apply_symm_apply,right] using h

end FairDivision.FE.MixedManna.Interval.BivaluedSlotIndex
