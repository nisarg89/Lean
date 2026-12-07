import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.VertexAssignment
import BalancedEF1fPO.Proofs.Shared.Verification.Flow.BoundedFlowQueries

/-! Explicit signed-slot network and arc profit in the actual numbered flow LP. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.VertexProgram
open FairDivision.Optimization VertexNetwork VertexAssignment
variable {n m H r : ℕ}
def nodes (n m H : ℕ) := m+(n*(2*H)+(n+1))
def edges (n m H : ℕ) := m*(n*H)+(n*(2*H)+n)
def sumCode {α β : Type} {a b : ℕ} (e : α≃Fin a) (f : β≃Fin b) : (α⊕β)≃Fin (a+b) :=
  (Equiv.sumCongr e f).trans finSumFinEquiv
def prodCode {α β : Type} {a b : ℕ} (e : α≃Fin a) (f : β≃Fin b) : (α×β)≃Fin (a*b) :=
  (Equiv.prodCongr e f).trans finProdFinEquiv
def slotCode (n H : ℕ) : VertexNetwork.Slot n H ≃ Fin (n*(2*H)) :=
  prodCode (Equiv.refl _) finProdFinEquiv
def vc (n m H : ℕ) : Vertex n m H ≃ Fin (nodes n m H) :=
  sumCode (Equiv.refl _) (sumCode (slotCode n H) finSumFinEquiv)
def ac (n m H : ℕ) : Arc n m H ≃ Fin (edges n m H) :=
  sumCode (prodCode (Equiv.refl _) finProdFinEquiv) (sumCode (slotCode n H) (Equiv.refl _))
def profit (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ) (p : Fin m → ℚ) (eta : ℚ) : Arc n m (r+1) → ℚ
  | .inl (g,i,j) => RankedScore.arc v w p eta g i j
  | .inr _ => 0
def radix (H : ℕ) := 2^(H+1)
def data (L r : ℕ) (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ) (p : Fin m → ℚ) (eta : ℚ) :
    BoundedFlowProgram.Data (nodes n m (r+1)) (edges n m (r+1)) where
  tail e := vc n m (r+1) (tail ((ac n m (r+1)).symm e))
  head e := vc n m (r+1) (head p ((ac n m (r+1)).symm e))
  supply i := supply L ((vc n m (r+1)).symm i)
  cap e := cap L ((ac n m (r+1)).symm e)
  primary e := profit v w p eta ((ac n m (r+1)).symm e)
  secondary := BoundedFlowRadix.tie (radix (r+1))
def decode (x : Fin (edges n m H) → ℚ) : Arc n m H → ℚ := fun a => x (ac n m H a)

theorem feasible_iff (L r : ℕ) (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ) (p : Fin m → ℚ) (eta : ℚ)
    (x : Fin (edges n m (r+1)) → ℚ) :
    let D:=data L r v w p eta
    BoundedRationalFlowFeasible D.tail D.head D.supply D.cap x ↔
      BoundedRationalFlowFeasible tail (head p) (supply L) (cap L) (decode x : Arc n m (r+1)→ℚ) := by
  let D:=data L r v w p eta
  let a:=ac n m (r+1)
  let c:=vc n m (r+1)
  have cons (u : Vertex n m (r+1)) : (∑ e,directedIncidenceRat D.tail D.head (c u) e*x e)=
      (∑ j,directedIncidenceRat tail (head p) u j *decode x j) := by
    rw [←a.sum_comp (fun e => directedIncidenceRat D.tail D.head (c u) e*x e)]
    simp only [a,c,D,data,directedIncidenceRat,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq,decode]
  constructor
  · rintro ⟨hb,he⟩
    refine ⟨fun j => ?_,fun i => ?_⟩
    · simpa only [a,D,data,Equiv.symm_apply_apply,decode] using hb (a j)
    · rw [←cons]
      simpa only [c,D,data,Equiv.symm_apply_apply] using he (c i)
  · rintro ⟨hb,he⟩
    constructor
    · intro e
      obtain ⟨j,rfl⟩ := a.surjective e
      simpa only [a,D,data,Equiv.symm_apply_apply,decode] using hb j
    · intro z
      obtain ⟨i,rfl⟩ := c.surjective z
      change (∑ e,directedIncidenceRat D.tail D.head (c i) e*x e)=(D.supply (c i):ℚ)
      rw [cons]
      simpa only [c,D,data,Equiv.symm_apply_apply] using he i

theorem fits (p : Fin m → ℚ) (W : Chosen n m (r+1)) :
    Function.Injective (fun g => slot p g (W g)) ↔ RankedScore.Fits p (owner W) (fun g => (W g).2) := by
  have mem (g : Fin m) (i : Fin n) (b : Bool) : g∈RankedScore.group p (owner W) i b ↔
      (W g).1=i ∧ spernerPriceSign p g=b := by
    change g ∈ ((Finset.univ.filter (fun g => (W g).1=i)).filter (fun g => spernerPriceSign p g=b)) ↔ _
    simp
  have hs (g h : Fin m) : side p g=side p h ↔ spernerPriceSign p g=spernerPriceSign p h := by
    cases a : spernerPriceSign p g <;> cases b : spernerPriceSign p h <;> simp [side,a,b]
  constructor
  · intro h i b g hg j hj eq
    obtain ⟨ga,gs⟩ := (mem g i b).mp hg
    obtain ⟨ja,js⟩ := (mem j i b).mp hj
    exact h (Prod.ext (ga.trans ja.symm) (Prod.ext ((hs g j).mpr (gs.trans js.symm)) eq))
  · intro h g j eq
    change ((W g).1,side p g,(W g).2)=((W j).1,side p j,(W j).2) at eq
    obtain ⟨ea,e⟩ := Prod.mk.inj eq
    obtain ⟨es,er⟩ := Prod.mk.inj e
    exact h (W j).1 (spernerPriceSign p j) ((mem g _ _).mpr ⟨ea,(hs g j).mp es⟩)
      ((mem j _ _).mpr ⟨rfl,rfl⟩) er

theorem score_of_marks (L r : ℕ) (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ) (p : Fin m → ℚ) (eta : ℚ)
    (x : Fin (edges n m (r+1)) → ℚ) (W : Chosen n m (r+1)) (h : marked (decode x) W) :
    boundedFlowObjective (data L r v w p eta).primary x=RankedScore.pay v w p eta (owner W) (fun g => (W g).2) := by
  let a:=ac n m (r+1)
  let D:=data L r v w p eta
  change (∑ e,D.primary e*x e)=_
  rw [←a.sum_comp (fun e => D.primary e*x e)]
  change (∑ j,D.primary (a j)*decode x j)=_
  simp only [a,D,data,Equiv.symm_apply_apply]
  rw [Fintype.sum_sum_type]
  simp only [profit,zero_mul,Finset.sum_const_zero,add_zero]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_eq_single (W g)]
  · rw [h g (W g)]
    simp [owner]
  · intro j _ hj
    rw [h g j]
    simp [Ne.symm hj]
  · simp

theorem small_caps (L r : ℕ) (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ) (p : Fin m → ℚ) (eta : ℚ) :
    1<radix (r+1) ∧ ∀ e,(data L r v w p eta).cap e<radix (r+1) := by
  have big : r+1 < radix (r+1) := by
    apply lt_trans (Nat.lt_succ_self _)
    exact Nat.lt_two_pow_self
  refine ⟨by omega,fun e => ?_⟩
  obtain ⟨a,rfl⟩ := (ac n m (r+1)).surjective e
  simp only [data,Equiv.symm_apply_apply]
  rcases a with a|a|i <;> simp only [cap] <;> omega
end FairDivision.FE.MixedManna.Interval.VertexProgram
