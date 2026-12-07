import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.VertexProgram

/-! Row-major formulas for the consecutive item, signed-rank and agent arc blocks. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.VertexAddresses
open VertexNetwork VertexProgram
variable {n m H : ℕ}
def choices (n m H : ℕ) := m*(n*H)
def slots (n H : ℕ) := n*(2*H)
def item (n H e : ℕ) := e/(n*H)
def agent (n H e : ℕ) := (e%(n*H))/H
def rank (n H e : ℕ) := (e%(n*H))%H
def sourceNode (n m H e : ℕ) :=
  let A:=choices n m H
  if e<A then item n H e else m+(e-A)
def targetNode (n m H e side : ℕ) :=
  let A:=choices n m H
  let S:=slots n H
  if e<A then m+(rank n H e+H*side+(2*H)*agent n H e)
  else if e<A+S then m+(S+(e-A)/(2*H)) else m+(S+n)
def capAt (n m H L e : ℕ) := if e<choices n m H+slots n H then 1 else H-L
def supplyAt (n m H L u : ℕ) : ℤ :=
  if u < m then 1 else if u < m+slots n H then 0 else if u < m+slots n H+n then -(L:ℤ) else (n:ℤ)*L-m
private theorem edge1 (g : Fin m) (s : Choice n H) :
    (ac n m H (.inl (g,s))).val=(finProdFinEquiv s).val+(n*H)*g.val := rfl
private theorem edge2 (s : VertexNetwork.Slot n H) :
    (ac n m H (.inr (.inl s))).val=choices n m H+(slotCode n H s).val := rfl
private theorem edge3 (i : Fin n) :
    (ac n m H (.inr (.inr i))).val=choices n m H+(slots n H+i.val) := rfl
private theorem v1 (g : Fin m) : (vc n m H (.inl g)).val=g.val := rfl
private theorem v2 (s : VertexNetwork.Slot n H) : (vc n m H (.inr (.inl s))).val=m+(slotCode n H s).val := rfl
private theorem v3 (i : Fin n) : (vc n m H (.inr (.inr (.inl i)))).val=m+(slots n H+i.val) := rfl
private theorem v4 (i : Fin 1) : (vc n m H (.inr (.inr (.inr i)))).val=m+(slots n H+(n+i.val)) := rfl
private theorem quotient {a b : ℕ} (i : Fin a) (j : Fin b) :
    (j.val+b*i.val)/b=i.val ∧ (j.val+b*i.val)%b=j.val := by
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt j.isLt),Nat.div_eq_of_lt j.isLt,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]
  exact ⟨rfl,rfl⟩
theorem choice_fields (g : Fin m) (s : Choice n H) :
    let e:=(ac n m H (.inl (g,s))).val
    e<choices n m H ∧ item n H e=g.val ∧ agent n H e=s.1.val ∧ rank n H e=s.2.val := by
  dsimp only
  have bound := (finProdFinEquiv (g,finProdFinEquiv s)).isLt
  rw [edge1]
  have hs:=quotient g (finProdFinEquiv s)
  have hf:=quotient s.1 s.2
  refine ⟨bound,hs.1,?_,?_⟩
  · rw [agent,hs.2,finProdFinEquiv_apply_val]; exact hf.1
  · rw [rank,hs.2,finProdFinEquiv_apply_val]; exact hf.2
theorem source (a : Arc n m H) : sourceNode n m H (ac n m H a)=(vc n m H (tail a)).val := by
  rcases a with ⟨g,s⟩|s|i
  · have h:=choice_fields g s
    simpa [sourceNode,h.1,tail,v1] using h.2.1
  · rw [edge2,sourceNode,if_neg (by omega),tail,v2]; omega
  · rw [edge3,sourceNode,if_neg (by omega),tail,v3]; omega
theorem target (p : Fin m → ℚ) (q : ℕ→ℕ) (qok : ∀ g : Fin m,q g=(side p g).val)
    (a : Arc n m H) : targetNode n m H (ac n m H a) (q (item n H (ac n m H a)))=(vc n m H (head p a)).val := by
  rcases a with ⟨g,s⟩|s|i
  · have h:=choice_fields g s
    rw [targetNode,if_pos h.1,h.2.1,qok,h.2.2.1,h.2.2.2,head,v2]
    rfl
  · have h : (slotCode n H s).val<slots n H := (slotCode n H s).isLt
    rw [edge2,targetNode,if_neg (by omega),if_pos (by omega),head,v3,Nat.add_sub_cancel_left]
    have qu := quotient s.1 (finProdFinEquiv s.2)
    change m+(slots n H+((finProdFinEquiv s.2).val+(2*H)*s.1.val)/(2*H))=_
    rw [qu.1]
  · rw [edge3,targetNode,if_neg (by omega),if_neg (by omega),head,v4]; simp
theorem capacity (L : ℕ) (a : Arc n m H) : capAt n m H L (ac n m H a)=cap L a := by
  rcases a with ⟨g,s⟩|s|i
  · have h := (choice_fields g s).1
    simp only [capAt,if_pos (by omega : (ac n m H (.inl (g,s))).val<choices n m H+slots n H),cap]
  · have h : (slotCode n H s).val<slots n H := (slotCode n H s).isLt
    rw [edge2,capAt,if_pos (by omega),cap]
  · rw [edge3,capAt,if_neg (by omega),cap]
theorem supply_field (L : ℕ) (v : Vertex n m H) : supplyAt n m H L (vc n m H v)=supply L v := by
  rcases v with g|s|i|j
  · rw [v1,supplyAt,if_pos g.isLt,supply]
  · have h : (slotCode n H s).val<slots n H := (slotCode n H s).isLt
    rw [v2,supplyAt,if_neg (by omega),if_pos (by omega),supply]
  · rw [v3,supplyAt,if_neg (by omega),if_neg (by omega),if_pos (by omega),supply]
  · rw [v4,supplyAt,if_neg (by omega),if_neg (by omega),if_neg (by omega),supply]
end FairDivision.FE.MixedManna.Interval.VertexAddresses
