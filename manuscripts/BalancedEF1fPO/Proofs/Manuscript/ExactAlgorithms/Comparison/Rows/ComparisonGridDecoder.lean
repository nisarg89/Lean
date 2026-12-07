import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Rows.ComparisonGridIndex
import ArithmeticPrograms.WordPrograms.BoundedLaxFieldsFP

/-! Arithmetic extraction of row kind, item, agent pair, orientation, and physical column. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.ComparisonGridDecoder
open Complexity Complexity.Tactic.PolyTime ComparisonGridIndex
abbrev W := List Bool
abbrev Selector := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
def decode (n k : ℕ) (f : Selector) :=
  if k<n then f 0 k 0 0 0 else if k<n+2 then f 1 0 0 0 (k-n) else
  let u:=k-(n+2); let t:=u/2; let ij:=t%(n*n); let i:=ij/n; let j:=ij%n
  if i<j then f 2 i j (t/(n*n)) (u%2) else f 1 0 0 0 0
def typed {n m : ℕ} (f : Selector) : ComparisonMarginRow n m → ℕ
  | .inl (.inl i) => f 0 i 0 0 0
  | .inl (.inr b) => f 1 0 0 0 b.toNat
  | .inr ((g,⟨(i,j),_⟩),b) => f 2 i j g b.toNat
def decodeCol (n k : ℕ) (f : ℕ → ℕ → ℕ) := if k<n then f 0 k else if k<n+(n-1) then f 1 (k-n+1) else f 2 0
def typedCol {n : ℕ} {a : Fin n} (f : ℕ → ℕ → ℕ) : ComparisonMarginColumn n a → ℕ
  | .inl (.inl i) => f 0 i
  | .inl (.inr i) => f 1 i.val
  | .inr _ => f 2 0
private theorem divPair {a b : ℕ} (i : Fin a) (j : Fin b) : (finProdFinEquiv (i,j)).val/b=i.val := by
  change (j.val+b*i.val)/b=i.val
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt j.isLt),Nat.div_eq_of_lt j.isLt,Nat.zero_add]
private theorem modPair {a b : ℕ} (i : Fin a) (j : Fin b) : (finProdFinEquiv (i,j)).val%b=j.val := by
  change (j.val+b*i.val)%b=j.val
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]
theorem row_exact {n m : ℕ} (k : Fin (rows n m)) (f : Selector) : decode n k f=typed f (row n m k) := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) k
  · refine Fin.addCases (fun i => ?_) (fun flag => ?_) a
    · simp [row,decode,typed,i.isLt]
    · fin_cases flag <;> simp [row,decode,typed,finTwoEquiv]
  · obtain ⟨⟨u,flag⟩,rfl⟩ := finProdFinEquiv.surjective b
    obtain ⟨⟨g,ij⟩,rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective ij
    let ij := finProdFinEquiv (i,j)
    let u := finProdFinEquiv (g,ij)
    have eq (flag : Fin 2) : decode n (n+2+(finProdFinEquiv (u,flag)).val) f =
        (if i<j then f 2 i j g flag else f 1 0 0 0 0) := by
      unfold decode
      rw [if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]
      dsimp only
      rw [divPair u flag,modPair u flag]
      change (if (u.val%(n*n))/n < (u.val%(n*n))%n then _ else _) = _
      rw [show u.val%(n*n)=ij.val from modPair g ij,show ij.val/n=i.val from divPair i j,
        show ij.val%n=j.val from modPair i j,show u.val/(n*n)=g.val from divPair g ij]
      rfl
    change decode n (n+2+(finProdFinEquiv (u,flag)).val) f = _
    rw [eq]
    by_cases h : i<j <;> fin_cases flag <;>
      simp only [row,finSumFinEquiv_symm_apply_natAdd,Equiv.symm_apply_apply,
        h, ↓reduceDIte,typed] <;> simp [h,finTwoEquiv]
theorem col_exact (p : ℕ) (k : Fin (cols p)) (f : ℕ → ℕ → ℕ) :
    decodeCol (p+1) k f=typedCol f (column p k) := by
  refine Fin.addCases (fun a => ?_) (fun u => ?_) k
  · refine Fin.addCases (fun i => ?_) (fun l => ?_) a
    · have e : column p ((i.castAdd p).castAdd 1) = .inl (.inl i) := by
        change (Equiv.sumCongr _ _) (finSumFinEquiv.symm _) = _
        rw [finSumFinEquiv_symm_apply_castAdd]
        apply congrArg Sum.inl
        change (Equiv.sumCongr (Equiv.refl _) (finSuccAboveEquiv 0)) (finSumFinEquiv.symm _) = _
        rw [finSumFinEquiv_symm_apply_castAdd]
        rfl
      rw [e]
      simp [decodeCol,typedCol,i.isLt]
    · have h : ¬ p + 1 + l.val ≤ p := by omega
      have e : column p ((l.natAdd (p+1)).castAdd 1) = .inl (.inr ((finSuccAboveEquiv 0) l)) := by
        change (Equiv.sumCongr _ _) (finSumFinEquiv.symm _) = _
        rw [finSumFinEquiv_symm_apply_castAdd]
        apply congrArg Sum.inl
        change (Equiv.sumCongr (Equiv.refl _) (finSuccAboveEquiv 0)) (finSumFinEquiv.symm _) = _
        rw [finSumFinEquiv_symm_apply_natAdd]
        rfl
      rw [e]
      simp [decodeCol,typedCol,finSuccAboveEquiv_apply,l.isLt,h]
  · have hu : u=0 := Subsingleton.elim _ _
    subst u
    have e : column p ((0:Fin 1).natAdd (p+1+p)) = .inr () := by
      change (Equiv.sumCongr _ _) (finSumFinEquiv.symm _) = _
      rw [finSumFinEquiv_symm_apply_natAdd]
      rfl
    change decodeCol (p+1) (p+1+p+0) f = typedCol f (column p ((0:Fin 1).natAdd (p+1+p)))
    rw [e]
    simp [decodeCol,typedCol]
theorem row_unary {n k : W → ℕ} (hn : UnaryFn n) (hk : UnaryFn k) (f : Selector)
    (hf : ∀ t (i j g b : W → ℕ), UnaryFn i → UnaryFn j → UnaryFn g → UnaryFn b →
      UnaryFn (fun z=>f t (i z) (j z) (g z) (b z))) : UnaryFn (fun z=>decode (n z) (k z) f) := by
  unfold decode
  repeat' first | assumption | apply UnaryFn.ite | apply FPPred.lt | apply hf | apply UnaryFn.add | apply UnaryFn.mul |
    apply UnaryFn.sub | apply UnaryFn.div | apply UnaryFn.mod | apply UnaryFn.const
theorem col_unary {n k : W → ℕ} (hn : UnaryFn n) (hk : UnaryFn k) (f : ℕ → ℕ → ℕ)
    (hf : ∀ t (i : W → ℕ), UnaryFn i → UnaryFn (fun z=>f t (i z))) :
    UnaryFn (fun z=>decodeCol (n z) (k z) f) := by
  unfold decodeCol
  repeat' first | assumption | apply UnaryFn.ite | apply FPPred.lt | apply hf | apply UnaryFn.add |
    apply UnaryFn.sub | apply UnaryFn.const
end FairDivision.FE.MixedManna.ComparisonGridDecoder
