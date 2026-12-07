import BalancedEF1fPO.Proofs.Addendum.Interval.Pricing.Construction.GridRowSums

/-! Address formulas for the unanchored signed comparison arrangement. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.FaceRowAddress
open FaceRegions HomogeneousFaces
variable {n m : ℕ}
def width (n m : ℕ) := n+n+m*(n*n)
def g (n k : ℕ) := (k-(n+n))/(n*n)
def i (n k : ℕ) := ((k-(n+n))%(n*n))/n
def j (n k : ℕ) := ((k-(n+n))%(n*n))%n
def cell {α : Type} (n k c : ℕ) (vi vj one zero : α) (sub : α→α→α) :=
  let coeff (a : ℕ) (v : α) := sub (if c=a then v else zero) (if c=n+a then one else zero)
  if k < n+n then (if c=k then one else zero) else sub (coeff (i n k) vi) (coeff (j n k) vj)
def rowSum {α : Type} (n k : ℕ) (vi vj one : α) (sub : α→α→α) :=
  if k < n+n then one else sub vi vj
private theorem decode_index (g₀ : Fin m) (i₀ j₀ : Fin n) :
    let k:Fin (width n m):=(finProdFinEquiv (g₀,finProdFinEquiv (i₀,j₀))).natAdd (n+n)
    ¬k.val < n+n ∧ g n k=g₀.val ∧ i n k=i₀.val ∧ j n k=j₀.val := by
  let ij:=finProdFinEquiv (i₀,j₀)
  have hk : ij.val < n*n:=ij.isLt
  have hn : 0<n:=Fin.pos i₀
  have hn2 : 0<n*n:=Nat.mul_pos hn hn
  have card : ij.val=j₀.val+n*i₀.val:=rfl
  dsimp only
  simp only [g,i,j,Fin.val_natAdd,Nat.add_sub_cancel_left,finProdFinEquiv_apply_val]
  rw [show j₀.val+n*i₀.val=ij.val from card.symm,Nat.add_mul_div_left _ _ hn2,Nat.div_eq_of_lt hk,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk,card,Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt j₀.isLt,
    Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j₀.isLt]
  omega
theorem row {n m : ℕ} (v : Fin n → Fin m → ℚ) (val : ℕ→ℕ→ℚ) (hv : ∀ (a:Fin n) (b:Fin m),val a b=v a b)
    (k : Fin (width n m)) (c : Fin (n+n)) :
    cell n k c (val (i n k) (g n k)) (val (j n k) (g n k)) 1 0 (·-·)=FaceRegions.rows v k c := by
  refine Fin.addCases (fun a=> ?_) (fun b=> ?_) k
  · simp only [cell,FaceRegions.rows,finSumFinEquiv_symm_apply_castAdd,Fin.val_castAdd,if_pos a.isLt,unit,Fin.ext_iff]
  · obtain ⟨⟨g₀,ij⟩,rfl⟩:=finProdFinEquiv.surjective b
    obtain ⟨⟨i₀,j₀⟩,rfl⟩:=finProdFinEquiv.surjective ij
    obtain ⟨off,hg,hi,hj⟩:=decode_index g₀ i₀ j₀
    simp only [cell,if_neg off,hi,hj,hg,hv]
    simp only [FaceRegions.rows,finSumFinEquiv_symm_apply_natAdd,Equiv.symm_apply_apply,
      scoreRow,unit,Fin.ext_iff,weight,potential,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,Fin.val_castAdd,Fin.val_natAdd]
theorem total {n m : ℕ} (v : Fin n → Fin m → ℚ) (val : ℕ→ℕ→ℚ) (hv : ∀ (a:Fin n) (b:Fin m),val a b=v a b)
    (k : Fin (width n m)) :
    rowSum n k (val (i n k) (g n k)) (val (j n k) (g n k)) 1 (·-·)=GridRowSums.total v k := by
  refine Fin.addCases (fun a=> ?_) (fun b=> ?_) k
  · simp only [rowSum,GridRowSums.total,finSumFinEquiv_symm_apply_castAdd,Fin.val_castAdd,if_pos a.isLt]
  · obtain ⟨⟨g₀,ij⟩,rfl⟩:=finProdFinEquiv.surjective b
    obtain ⟨⟨i₀,j₀⟩,rfl⟩:=finProdFinEquiv.surjective ij
    obtain ⟨off,hg,hi,hj⟩:=decode_index g₀ i₀ j₀
    simp only [rowSum,if_neg off,hi,hj,hg,hv,GridRowSums.total,finSumFinEquiv_symm_apply_natAdd,Equiv.symm_apply_apply]
end FairDivision.FE.MixedManna.Interval.FaceRowAddress
