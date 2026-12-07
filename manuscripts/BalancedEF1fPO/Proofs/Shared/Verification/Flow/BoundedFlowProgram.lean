import BalancedEF1fPO.Proofs.Shared.Verification.Flow.BoundedFlowUniqueOptimum
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.LaxFiniteLPAdapter
import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotLPEdgeZeroing
import Lax109476Proofs.RamUniformSolver

/-! Two free objective coordinates make the optimum of a bounded flow available in the LP reply. -/
set_option autoImplicit false
namespace FairDivision.FE.BoundedFlowProgram
open FairDivision.Optimization Lax109476.LinearProgram
structure Data (n k : ℕ) where
  tail : Fin k → Fin n
  head : Fin k → Fin n
  supply : Fin n → ℤ
  cap : Fin k → ℕ
  primary : Fin k → ℚ
  secondary : Fin k → ℚ
variable {n k : ℕ}
abbrev Col (k : ℕ) := Fin k ⊕ Fin 2
abbrev EqRow (n : ℕ) := Fin n ⊕ Fin 2
abbrev Row (n k : ℕ) := Fin k ⊕ (EqRow n × Fin 2)
abbrev nr (n k : ℕ) := k+(n+2)*2
def rc (n k : ℕ) : Row n k ≃ Fin (nr n k) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodCongr finSumFinEquiv (Equiv.refl _)).trans finProdFinEquiv)).trans finSumFinEquiv
def sign (s : Fin 2) : ℚ := if s=0 then 1 else -1
def eqCoeff (D : Data n k) (t : Option ℚ) : EqRow n → Col k → ℚ
  | .inl v, .inl e => directedIncidenceRat D.tail D.head v e
  | .inl _, .inr _ => 0
  | .inr r, .inl e => if r=0 then D.primary e else 0
  | .inr r, .inr s => if r=0 then -sign s else if t.isSome then sign s else 0
def eqRhs (D : Data n k) (t : Option ℚ) : EqRow n → ℚ
  | .inl v => D.supply v
  | .inr r => if r=0 then 0 else t.getD 0
def coeff (D : Data n k) (t : Option ℚ) : Row n k → Col k → ℚ
  | .inl e, .inl f => if f=e then 1 else 0
  | .inl _, .inr _ => 0
  | .inr (r,s), j => sign s*eqCoeff D t r j
def rhs (D : Data n k) (t : Option ℚ) : Row n k → ℚ
  | .inl e => D.cap e
  | .inr (r,s) => sign s*eqRhs D t r
def cost (D : Data n k) (t : Option ℚ) : Col k → ℚ
  | .inl e => if t.isSome then D.secondary e else 0
  | .inr s => if t.isSome then 0 else sign s
def program (D : Data n k) (t : Option ℚ) : Program ℚ (nr n k) (k+2) where
  A i j := coeff D t ((rc n k).symm i) (finSumFinEquiv.symm j)
  b i := rhs D t ((rc n k).symm i)
  c j := cost D t (finSumFinEquiv.symm j)
def flow (z : Col k → ℚ) (e : Fin k) := z (.inl e)
def result (z : Col k → ℚ) := z (.inr 0)-z (.inr 1)
def feasible (D : Data n k) (t : Option ℚ) (z : Col k → ℚ) :=
  BoundedRationalFlowFeasible D.tail D.head D.supply D.cap (flow z) ∧
  0≤z (.inr 0) ∧ 0≤z (.inr 1) ∧ result z=boundedFlowObjective D.primary (flow z) ∧
  ∀ s, t=some s → result z=s

private theorem row (D : Data n k) (t : Option ℚ) (z : Col k → ℚ) (r : Row n k) :
    rowValue (program D t) (LaxFiniteLP.toFin finSumFinEquiv z) (rc n k r)=
      ∑ j,coeff D t r j*z j := by
  simp only [rowValue,program,LaxFiniteLP.toFin,Equiv.symm_apply_apply]
  exact finSumFinEquiv.symm.sum_comp (fun j => coeff D t r j*z j)

private theorem capRow (D : Data n k) (t : Option ℚ) (z : Col k → ℚ) (e : Fin k) :
    (∑ j,coeff D t (.inl e) j*z j)=flow z e := by
  simp [Fintype.sum_sum_type,coeff,ite_mul,flow]

private theorem lineRow (D : Data n k) (t : Option ℚ) (z : Col k → ℚ) (r : EqRow n) (s : Fin 2) :
    (∑ j,coeff D t (.inr (r,s)) j*z j)=sign s*(∑ j,eqCoeff D t r j*z j) := by
  simp only [coeff,Finset.mul_sum,mul_assoc]

private theorem mass (D : Data n k) (t : Option ℚ) (z : Col k → ℚ) (i : Fin n) :
    (∑ j,eqCoeff D t (.inl i) j*z j)=
    ∑ e,directedIncidenceRat D.tail D.head i e*flow z e := by
  simp [Fintype.sum_sum_type,eqCoeff,flow]
private theorem primary (D : Data n k) (t : Option ℚ) (z : Col k → ℚ) :
    (∑ j,eqCoeff D t (.inr 0) j*z j)=boundedFlowObjective D.primary (flow z)-result z := by
  simp [Fintype.sum_sum_type,Fin.sum_univ_two,eqCoeff,flow,result,sign,boundedFlowObjective]
  ring
private theorem fixedRow (D : Data n k) (t : Option ℚ) (z : Col k → ℚ) :
    (∑ j,eqCoeff D t (.inr 1) j*z j)= if t.isSome then result z else 0 := by
  cases t <;> simp [Fintype.sum_sum_type,Fin.sum_univ_two,eqCoeff,flow,result,sign] <;> ring
theorem feasible_iff (D : Data n k) (t : Option ℚ) (z : Col k → ℚ) :
    PrimalFeasible (program D t) (LaxFiniteLP.toFin finSumFinEquiv z) ↔ feasible D t z := by
  have rows (r : Row n k) : (program D t).b (rc n k r)=rhs D t r := by simp [program]
  constructor
  · intro h
    have nn (j : Col k) : 0 ≤ z j := by simpa [LaxFiniteLP.toFin] using h.1 (finSumFinEquiv j)
    have upper (r : Row n k) := h.2 (rc n k r)
    simp only [row,rows] at upper
    have eq (r : EqRow n) : (∑ j,eqCoeff D t r j*z j)=eqRhs D t r := by
      have h0:=upper (.inr (r,0))
      have h1:=upper (.inr (r,1))
      simp only [lineRow,rhs,sign,Fin.isValue,ite_true,one_mul,show (1:Fin 2) ≠ 0 by decide,ite_false,neg_one_mul,neg_le_neg_iff] at h0 h1
      exact le_antisymm h0 h1
    refine ⟨⟨fun e => ⟨nn _,?_⟩,fun i => ?_⟩,nn _,nn _,?_,?_⟩
    · simpa only [capRow,rhs] using upper (.inl e)
    · simpa only [mass,eqRhs] using eq (.inl i)
    · have h0:=eq (.inr 0)
      simp only [primary,eqRhs,ite_true,sub_eq_zero] at h0
      exact h0.symm
    · rintro a rfl
      have h1 := eq (.inr 1)
      rw [fixedRow] at h1
      simpa [eqRhs] using h1
  · rintro ⟨hf,hp,hm,hval,ht⟩
    have nn (j : Col k) : 0≤z j := by
      rcases j with e|s
      · exact (hf.1 e).1
      · fin_cases s <;> assumption
    have eq (r : EqRow n) : (∑ j,eqCoeff D t r j*z j)=eqRhs D t r := by
      rcases r with i|r
      · simpa only [mass,eqRhs] using hf.2 i
      · fin_cases r
        · simp only [Fin.zero_eta,primary,eqRhs,ite_true,sub_eq_zero]
          exact hval.symm
        · change (∑ j,eqCoeff D t (.inr 1) j*z j)=eqRhs D t (.inr 1)
          rw [fixedRow]
          cases t with
          | none => simp [eqRhs]
          | some a => simpa [eqRhs] using ht a rfl
    refine ⟨fun j => nn (finSumFinEquiv.symm j),fun r => ?_⟩
    obtain ⟨r,rfl⟩ := (rc n k).surjective r
    rw [row,rows]
    rcases r with e|⟨r,s⟩
    · simpa only [capRow,rhs] using (hf.1 e).2
    · rw [lineRow,eq,rhs]
theorem objective (D : Data n k) (t : Option ℚ) (z : Col k → ℚ) :
    primalValue (program D t) (LaxFiniteLP.toFin finSumFinEquiv z)=
      if t.isSome then boundedFlowObjective D.secondary (flow z) else result z := by
  unfold primalValue
  change (∑ j, (fun j => cost D t j*z j) (finSumFinEquiv.symm j))=_
  rw [finSumFinEquiv.symm.sum_comp (fun j => cost D t j*z j)]
  cases t <;> simp [Fintype.sum_sum_type,Fin.sum_univ_two,cost,sign,result,flow,boundedFlowObjective] <;> ring
theorem lift (D : Data n k) (t : Option ℚ) (x : Fin k → ℚ)
    (hf : BoundedRationalFlowFeasible D.tail D.head D.supply D.cap x)
    (ht : ∀ s, t=some s → boundedFlowObjective D.primary x=s) :
    ∃ z : Col k → ℚ, flow z=x ∧ feasible D t z := by
  let a:=boundedFlowObjective D.primary x
  let z : Col k → ℚ := Sum.elim x (fun i => if i=0 then max a 0 else max (-a) 0)
  have h : result z=a := by
    simp [result,z]
  exact ⟨z,rfl,hf,by simpa [z] using le_max_right a 0,by simpa [z] using le_max_right (-a) 0,h,fun s hs => h.trans (ht s hs)⟩
end FairDivision.FE.BoundedFlowProgram
