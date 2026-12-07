import BalancedEF1fPO.Proofs.Shared.Verification.Flow.BoundedFlowProgram

/-! Numeric addresses of all matrix and vector entries for the two bounded-flow programs. -/
set_option autoImplicit false
namespace FairDivision.FE.BoundedFlowLayout
open BoundedFlowProgram FairDivision.Optimization
def line (k i : ℕ) := (i-k)/2
def orient {T : Type} (neg : T → T) (k i : ℕ) (x : T) := if (i-k)%2=0 then x else neg x
def matrix {T : Type} (cn : ℚ→T) (neg : T→T) (fixed : Bool) (n k i j : ℕ) (inc pri : T) :=
  if i<k then if i=j then cn 1 else cn 0 else
    orient neg k i (if line k i<n then if j<k then inc else cn 0
    else if line k i=n then if j<k then pri else if j=k then cn (-1) else cn 1
    else if fixed then if j<k then cn 0 else if j=k then cn 1 else cn (-1) else cn 0)
def right {T : Type} (zero : T) (neg : T→T) (fixed : Bool) (n k i : ℕ) (cap sup target : T) :=
  if i<k then cap else orient neg k i (if line k i<n then sup else if line k i=n then zero else if fixed then target else zero)
def cost {T : Type} (cn : ℚ→T) (fixed : Bool) (k j : ℕ) (tie : T) :=
  if fixed then if j<k then tie else cn 0 else if j<k then cn 0 else if j=k then cn 1 else cn (-1)
variable {n k : ℕ}
private theorem capCode (e : Fin k) : (rc n k (.inl e)).val=e.val := rfl
private theorem eqCode (r : EqRow n) (s : Fin 2) :
    (rc n k (.inr (r,s))).val=k+(s.val+2*(finSumFinEquiv r).val) := rfl
private theorem lineAt (k e : ℕ) (s : Fin 2) : line k (k+(s.val+2*e))=e := by
  unfold line
  omega
private theorem orientAt (k e : ℕ) (s : Fin 2) (x : ℚ) :
    orient Neg.neg k (k+(s.val+2*e)) x=sign s*x := by
  have h : (k+(s.val+2*e)-k)%2=s.val := by omega
  fin_cases s <;> simp [orient,sign,h]

theorem matrix_eq (D : Data n k) (t : Option ℚ) (inc : ℕ → ℕ → ℚ) (pri : ℕ → ℚ)
    (hi : ∀ (i : Fin n) (j : Fin k),inc i j=directedIncidenceRat D.tail D.head i j)
    (hp : ∀ j : Fin k,pri j=D.primary j) (i : Fin (nr n k)) (j : Fin (k+2)) :
    matrix id Neg.neg t.isSome n k i j (inc (line k i) j) (pri j)=(program D t).A i j := by
  obtain ⟨r,rfl⟩:=(rc n k).surjective i
  obtain ⟨c,rfl⟩:=(finSumFinEquiv : Col k≃Fin (k+2)).surjective j
  simp only [program,Equiv.symm_apply_apply]
  rcases r with e|⟨r,s⟩
  · rw [capCode,matrix,if_pos e.isLt]
    rcases c with f|u
    · change (if e.val=f.val then (1:ℚ) else 0)=(if f=e then 1 else 0)
      by_cases h:e=f
      · subst f; simp
      · simp only [if_neg (show e.val ≠ f.val from fun eq => h (Fin.ext eq)),if_neg (Ne.symm h)]
    · have h : e.val≠k+u.val := by omega
      simp only [finSumFinEquiv_apply_right,Fin.val_natAdd,h,ite_false,coeff,id_eq]
  · rw [eqCode,matrix,if_neg (by omega),orientAt,lineAt]
    congr 1
    rcases r with v|a
    · rcases c with f|u
      · simpa [v.isLt,f.isLt,eqCoeff] using hi v f
      · simp [v.isLt,eqCoeff]
    · rcases c with f|u
      · fin_cases a <;> simp [eqCoeff,f.isLt,hp]
      · fin_cases a <;> fin_cases u <;> cases t <;> simp [eqCoeff,sign]
theorem right_eq (D : Data n k) (t : Option ℚ) (cap sup : ℕ → ℚ)
    (hc : ∀ e : Fin k,cap e=D.cap e) (hs : ∀ v : Fin n,sup v=D.supply v) (i : Fin (nr n k)) :
    right 0 Neg.neg t.isSome n k i (cap i) (sup (line k i)) (t.getD 0)=(program D t).b i := by
  obtain ⟨r,rfl⟩:=(rc n k).surjective i
  simp only [program,Equiv.symm_apply_apply]
  rcases r with e|⟨r,s⟩
  · rw [capCode,right,if_pos e.isLt]
    exact hc e
  · rw [eqCode,right,if_neg (by omega),orientAt,lineAt]
    congr 1
    rcases r with i|a
    · simpa [i.isLt,eqRhs] using hs i
    · fin_cases a <;> cases t <;> simp [eqRhs]
theorem cost_eq (D : Data n k) (t : Option ℚ) (tie : ℕ → ℚ) (ht : ∀ e : Fin k,tie e=D.secondary e)
    (j : Fin (k+2)) : cost id t.isSome k j (tie j)=(program D t).c j := by
  obtain ⟨c,rfl⟩:=(finSumFinEquiv : Col k≃Fin (k+2)).surjective j
  simp only [program,Equiv.symm_apply_apply]
  rcases c with e|a
  · cases t <;> simp [cost,BoundedFlowProgram.cost,e.isLt,ht]
  · fin_cases a <;> cases t <;> simp [cost,BoundedFlowProgram.cost,sign]
end FairDivision.FE.BoundedFlowLayout
