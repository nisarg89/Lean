import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedObjective
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedPriceColumns
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedPriceEntries

/-! The signed-quota price LP changes only the two first-degree costs. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.SignedFoldedColumns
open FoldedPriceProgram FoldedPriceColumns Optimization.FoldedSquare
variable {n m k : ℕ}

private theorem disjoint {a b : ℕ} (i : Fin a) (j : Fin b) : Fin.castAdd b i ≠ Fin.natAdd a j := by
  intro e
  have h := congrArg Fin.val e
  simp only [Fin.val_castAdd,Fin.val_natAdd] at h
  omega

private theorem delta (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ) (lo hi M lam : ℚ)
    (c : Fin (columnCount n m k)) :
    (FoldedObjective.program k v w lo hi M lam).c c =
      (FoldedPriceProgram.program k v w M lam).c c -
      (lo-((m/n:ℕ):ℚ))*(2*M)*
        (∑ i : Fin n, if traceCol (Fin.castAdd m i) (0:Fin (k+1)) = c then (1:ℚ) else 0) -
      (hi-lo-1)*(∑ i : Fin n, if posCol (m:=m) (k:=k) i = c then (1:ℚ) else 0) := by
  let x : Vector n m k := finiteRationalBasis c
  let q : ℚ := (m/n:ℕ)
  let ti (i : Fin n) : ℚ := if traceCol (Fin.castAdd m i) (0:Fin (k+1)) = c then 1 else 0
  let pi (i : Fin n) : ℚ := if posCol (m:=m) (k:=k) i = c then 1 else 0
  have one (i : Fin n) :
      (lo-q)*(unpack M x).original.xi i + (hi-lo-1)*(unpack M x).original.positiveXi i -
      ((lo-q)*(unpack M (0:Vector n m k)).original.xi i +
        (hi-lo-1)*(unpack M (0:Vector n m k)).original.positiveXi i) =
      ((lo-q)*(2*M))*ti i+(hi-lo-1)*pi i := by
    change (lo-q)*(M*(2*ti i-1))+(hi-lo-1)*pi i-
      ((lo-q)*(M*(2*0-1))+(hi-lo-1)*0)=_
    ring
  have sum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => one i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at sum
  change -((FoldedPriceProgram.cost M lam x + FoldedObjective.correction lo hi (unpack M x).original)-
    (FoldedPriceProgram.cost (n:=n) (m:=m) (k:=k) M lam 0 +
     FoldedObjective.correction lo hi (unpack M (0 : Vector n m k)).original)) = _
  change _= -(FoldedPriceProgram.cost M lam x-FoldedPriceProgram.cost (n:=n) (m:=m) (k:=k) M lam 0)-
    (lo-q)*(2*M)*(∑ i,ti i)-(hi-lo-1)*(∑ i,pi i)
  simp only [FoldedObjective.correction,Finset.sum_add_distrib,←Finset.mul_sum]
  dsimp only [q] at sum ⊢
  linarith only [sum]

private theorem trace_eq {s t : FieldIndex n m} {i j : Fin (k+1)} :
    traceCol s i = traceCol t j ↔ s=t ∧ i=j := by
  constructor
  · intro h
    have hh := congrArg (fun x : Fin (columnCount n m k) => x.val) h
    have e : finProdFinEquiv (s,i)=finProdFinEquiv (t,j) := Fin.ext hh
    have ep := finProdFinEquiv.injective e
    exact ⟨congrArg Prod.fst ep,congrArg Prod.snd ep⟩
  · rintro ⟨rfl,rfl⟩; rfl

private theorem pos_eq (i j : Fin n) : posCol (m:=m) (k:=k) i=posCol j ↔ i=j := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    change (n+m)*(k+1)+i.val=(n+m)*(k+1)+j.val at hv
    exact Fin.ext (Nat.add_left_cancel hv)
  · rintro rfl; rfl

theorem trace_cost (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ) (lo hi M lam : ℚ)
    (s : FieldIndex n m) (j : Fin (k+1)) :
    (FoldedObjective.program k v w lo hi M lam).c (traceCol s j) =
      -(slope lo s * (if j=0 then 2*M else 0) + lam*(4*M^2*coordinateWeight j)) := by
  rw [delta,FoldedPriceColumns.cost_trace]
  have hp (i : Fin n) : posCol (m:=m) (k:=k) i ≠ traceCol s j :=
    (disjoint (finProdFinEquiv (s,j)) i).symm
  simp only [hp,ite_false,Finset.sum_const_zero,mul_zero,sub_zero]
  refine Fin.addCases (fun a => ?_) (fun g => ?_) s
  · by_cases e : j=0
    · subst j
      simp only [trace_eq,Fin.castAdd_inj,and_true,Finset.sum_ite_eq',Finset.mem_univ,ite_true,FoldedPriceColumns.slope,Fin.addCases_left, mul_one] 
      ring
    · have ne (i : Fin n) : traceCol (Fin.castAdd m i) (0:Fin (k+1)) ≠ traceCol (Fin.castAdd m a) j := by
        exact fun h => e ((trace_eq (n:=n) (m:=m) (k:=k)).mp h).2.symm
      simp [ne,e,FoldedPriceColumns.slope]
  · have ne (i : Fin n) : traceCol (Fin.castAdd m i) (0:Fin (k+1)) ≠ traceCol (Fin.natAdd n g) j := by
      exact fun h => disjoint i g ((trace_eq (n:=n) (m:=m) (k:=k)).mp h).1
    simp [ne,FoldedPriceColumns.slope]

theorem positive_cost (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ) (lo hi M lam : ℚ) (i : Fin n) :
    (FoldedObjective.program k v w lo hi M lam).c (posCol (m:=m) (k:=k) i) = -(hi-lo) := by
  rw [delta,FoldedPriceColumns.cost_positive]
  have ht (a : Fin n) : traceCol (Fin.castAdd m a) (0:Fin (k+1)) ≠ posCol (m:=m) (k:=k) i :=
    disjoint (finProdFinEquiv (Fin.castAdd m a,(0:Fin (k+1)))) i
  simp only [ht,ite_false,Finset.sum_const_zero,mul_zero,sub_zero,pos_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_one]
  ring

end FairDivision.FE.MixedManna.Interval.SignedFoldedColumns
