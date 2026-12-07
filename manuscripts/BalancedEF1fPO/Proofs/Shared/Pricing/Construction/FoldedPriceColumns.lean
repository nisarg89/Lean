import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedPriceProgram
import FairDivision.Computation.Optimization.Convexity.FoldedSquareResponse

/-! Closed cost entries for the folded LP, including the terminal trace and constant epigraph columns. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.FoldedPriceColumns
open FoldedPriceProgram FairDivision.Optimization.FoldedSquare
variable {n m k : ℕ}

def traceCol (s : FieldIndex n m) (j : Fin (k+1)) : Fin (columnCount n m k) :=
  Fin.castAdd n (finProdFinEquiv (s,j))

def posCol (i : Fin n) : Fin (columnCount n m k) := Fin.natAdd ((n+m)*(k+1)) i

def slope (q : ℚ) : FieldIndex n m → ℚ := Fin.addCases (fun _ => q) (fun _ => 1)

private theorem difference (M lam : ℚ) (x u : Vector n m k) :
    cost M lam x - cost M lam u =
      (∑ s : FieldIndex n m, (slope ((m/n:ℕ):ℚ) s * (signed M x s - signed M u s)
        + lam * (scaled M (trace x s) - scaled M (trace u s)))) + ∑ i,(pos x i - pos u i) := by
  simp only [cost,FoldedPriceObjective.objective,unpack,Fin.sum_univ_add,slope,
    Fin.addCases_left,Fin.addCases_right,one_mul,Finset.sum_add_distrib,mul_sub,
    Finset.sum_sub_distrib,←Finset.mul_sum]
  ring

private theorem tr_basis (s r : FieldIndex n m) (j l : Fin (k+1)) :
    trace (finiteRationalBasis (traceCol s j)) r l =
      if r=s then (if l=j then 1 else 0) else 0 := by
  change (if Fin.castAdd n (finProdFinEquiv (r,l)) = Fin.castAdd n (finProdFinEquiv (s,j)) then (1:ℚ) else 0) = _
  simp only [Fin.castAdd_inj,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  by_cases e : r=s <;> simp [e]

private theorem pos_tr (s : FieldIndex n m) (j : Fin (k+1)) (i : Fin n) :
    pos (finiteRationalBasis (traceCol s j)) i = 0 := by
  change (if Fin.natAdd ((n+m)*(k+1)) i = Fin.castAdd n (finProdFinEquiv (s,j)) then (1:ℚ) else 0) = 0
  apply if_neg
  intro h
  have he := congrArg Fin.val h
  have hb := (finProdFinEquiv (s,j)).isLt
  simp only [Fin.val_natAdd,Fin.val_castAdd] at he
  omega

private theorem tr_pos (s : FieldIndex n m) (j : Fin (k+1)) (i : Fin n) :
    trace (finiteRationalBasis (posCol i)) s j = 0 := by
  change (if Fin.castAdd n (finProdFinEquiv (s,j)) = Fin.natAdd ((n+m)*(k+1)) i then (1:ℚ) else 0) = 0
  apply if_neg
  intro h
  have he := congrArg Fin.val h
  have hb := (finProdFinEquiv (s,j)).isLt
  simp only [Fin.val_natAdd,Fin.val_castAdd] at he
  omega

theorem cost_trace (v : Fin n → Fin m → ℚ) (weight : Fin n → ℚ) (M lam : ℚ)
    (s : FieldIndex n m) (j : Fin (k+1)) :
    (program k v weight M lam).c (traceCol s j) =
      -(slope (m:=m) ((m/n:ℕ):ℚ) s * (if j=0 then 2*M else 0) + lam*(4*M^2*coordinateWeight j)) := by
  let x : Vector n m k := finiteRationalBasis (traceCol s j)
  have hz (r : FieldIndex n m) : trace (0 : Vector n m k) r = fun _ => 0 := rfl
  have hs (r : FieldIndex n m) :
      slope ((m/n:ℕ):ℚ) r * (signed M x r - signed (k:=k) M 0 r) +
        lam*(scaled M (trace x r) - scaled M (trace (0 : Vector n m k) r)) =
        if r=s then slope ((m/n:ℕ):ℚ) s * (if j=0 then 2*M else 0) + lam*(4*M^2*coordinateWeight j) else 0 := by
    by_cases e : r=s
    · subst r
      have hx : trace x s = fun l => if l=j then 1 else 0 := by funext l; simp only [x,tr_basis,if_true]
      rw [if_pos rfl, hz, hx,scaled_basis]
      by_cases hj : j=0 <;> simp [signed,hx,hz,hj,eq_comm] <;> ring <;> simp
    · have hx : trace x r = fun _ => 0 := by funext l; simp only [x,tr_basis,if_neg e]
      simp [e,hx,hz,signed]
  change -(cost M lam x-cost (n:=n) (m:=m) (k:=k) M lam 0) = _
  rw [difference]
  simp only [hs,x,pos_tr,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have h0 (t : Fin n) : pos (0 : Vector n m k) t=0 := rfl
  simp [h0]

theorem cost_positive (v : Fin n → Fin m → ℚ) (weight : Fin n → ℚ) (M lam : ℚ) (i : Fin n) :
    (program k v weight M lam).c (posCol (m:=m) (k:=k) i) = -1 := by
  let x : Vector n m k := finiteRationalBasis (posCol (m:=m) (k:=k) i)
  have hx (s : FieldIndex n m) : trace x s = trace (0 : Vector n m k) s := funext (fun j => tr_pos s j i)
  have hp (t : Fin n) : pos x t = if t=i then 1 else 0 := by
    change (if Fin.natAdd ((n+m)*(k+1)) t = Fin.natAdd ((n+m)*(k+1)) i then (1:ℚ) else 0) = _
    simp
  change -(cost M lam x-cost (n:=n) (m:=m) (k:=k) M lam 0) = _
  rw [difference]
  have h0 (t : Fin n) : pos (0 : Vector n m k) t=0 := rfl
  simp [signed,hx,hp,h0]

end FairDivision.FE.MixedManna.FoldedPriceColumns
