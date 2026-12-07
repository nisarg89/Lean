import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.RankedScore
import BalancedEF1fPO.Proofs.Shared.Verification.Flow.BoundedFlowProgram

/-! Integer supplies implement the lower quota in the signed-rank vertex flow. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.VertexNetwork
open FairDivision.Optimization
variable {n m H : ℕ}
abbrev Choice (n H : ℕ) := Fin n × Fin H
abbrev Slot (n H : ℕ) := Fin n × (Fin 2 × Fin H)
abbrev Vertex (n m H : ℕ) := Fin m ⊕ (Slot n H ⊕ (Fin n ⊕ Fin 1))
abbrev Arc (n m H : ℕ) := (Fin m × Choice n H) ⊕ (Slot n H ⊕ Fin n)
def side (p : Fin m → ℚ) (g : Fin m) : Fin 2 := if spernerPriceSign p g then 0 else 1
def slot (p : Fin m → ℚ) (g : Fin m) (s : Choice n H) : Slot n H := (s.1,side p g,s.2)
def tail : Arc n m H → Vertex n m H
  | .inl (g,_) => .inl g
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr i) => .inr (.inr (.inl i))
def head (p : Fin m → ℚ) : Arc n m H → Vertex n m H
  | .inl (g,s) => .inr (.inl (slot p g s))
  | .inr (.inl j) => .inr (.inr (.inl j.1))
  | .inr (.inr _) => .inr (.inr (.inr 0))
def supply (L : ℕ) : Vertex n m H → ℤ
  | .inl _ => 1
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => -(L:ℤ)
  | .inr (.inr (.inr _)) => (n:ℤ)*L-m
def cap (L : ℕ) : Arc n m H → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr _) => H-L
def csum (p : Fin m → ℚ) (y : Arc n m H → ℚ) (j : Slot n H) :=
  ∑ a : Fin m × Choice n H, if slot p a.1 a.2=j then y (.inl a) else 0
def ssum (y : Arc n m H → ℚ) (i : Fin n) :=
  ∑ s : Fin 2 × Fin H,y (.inr (.inl (i,s)))
def row (p : Fin m → ℚ) (y : Arc n m H → ℚ) : Vertex n m H → ℚ
  | .inl g => ∑ s : Choice n H,y (.inl (g,s))
  | .inr (.inl j) => y (.inr (.inl j))-csum p y j
  | .inr (.inr (.inl i)) => y (.inr (.inr i))-ssum y i
  | .inr (.inr (.inr _)) => -∑ i,y (.inr (.inr i))
theorem balance (p : Fin m → ℚ) (y : Arc n m H → ℚ) (v : Vertex n m H) :
    (∑ a,directedIncidenceRat tail (head p) v a*y a)=row p y v := by
  classical
  let outgoing (v : Vertex n m H) := ∑ a, if tail a=v then y a else 0
  let incoming (v : Vertex n m H) := ∑ a, if head p a=v then y a else 0
  have d : (∑ a,directedIncidenceRat tail (head p) v a*y a)=outgoing v-incoming v := by
    dsimp only [outgoing,incoming]
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    simp only [directedIncidenceRat,sub_mul,ite_mul,one_mul,zero_mul,eq_comm]
  rw [d]
  rcases v with g|j|i|i
  · simp [outgoing,incoming,Fintype.sum_sum_type,Fintype.sum_prod_type,tail,head,row]
  · simp [outgoing,incoming,Fintype.sum_sum_type,tail,head,row,csum]
  · simp [outgoing,incoming,Fintype.sum_sum_type,Fintype.sum_prod_type,tail,head,row,ssum,Finset.sum_add_distrib]
  · have hi : i=0 := Subsingleton.elim _ _
    subst i
    simp [outgoing,incoming,Fintype.sum_sum_type,tail,head,row]
theorem feasible (p : Fin m → ℚ) (L : ℕ) (y : Arc n m H → ℚ) :
    BoundedRationalFlowFeasible tail (head p) (supply L) (cap L) y ↔
      (∀ a, 0≤y a ∧ y a≤(cap L a:ℚ)) ∧ ∀ v, row p y v=(supply L v:ℚ) := by
  simp only [BoundedRationalFlowFeasible,balance]
end FairDivision.FE.MixedManna.Interval.VertexNetwork
