import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedPriceProgram
import ArithmeticPrograms.WordPrograms.BoundedLaxFieldsFP

/-! Flat row arithmetic for the six blocks in the literal folded LP table. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.FoldedNativeIndices
open FoldedPriceProgram Complexity Complexity.Tactic.PolyTime

abbrev W := List Bool
def split {α : Type} (size : ℕ) (first rest : ℕ → α) (r : ℕ) := if r<size then first r else rest (r-size)
def choose (n m k r : ℕ) (f : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  split (n*m) (fun q => f 0 (q/m) (q%m))
    (split n (fun q => f 1 q 0) (split n (fun q => f 2 q 0)
      (split ((n+m)*(k+1)) (fun q => f 3 (q/(k+1)) (q%(k+1)))
        (split ((n+m)*k) (fun q => f 4 (q/k) (q%k)) (fun q => f 5 (q/k) (q%k)))))) r

def typed {n m k : ℕ} (f : ℕ → ℕ → ℕ → ℕ) : Row n m k → ℕ
  | .inl (i,g) => f 0 i g
  | .inr (.inl i) => f 1 i 0
  | .inr (.inr (.inl i)) => f 2 i 0
  | .inr (.inr (.inr (.inl (s,j)))) => f 3 s j
  | .inr (.inr (.inr (.inr (.inl (s,j))))) => f 4 s j
  | .inr (.inr (.inr (.inr (.inr (s,j))))) => f 5 s j

private theorem split_fin {α : Type} {a : ℕ} (l r : ℕ → α) (i : Fin a) :
    split a l r i.val=l i.val := if_pos i.isLt
private theorem split_add {α : Type} (a : ℕ) (l r : ℕ → α) (q : ℕ) :
    split a l r (a+q)=r q := by simp [split]
private theorem pdiv {a b : ℕ} (i : Fin a) (j : Fin b) :
    (finProdFinEquiv (i,j)).val/b=i.val := by
  change (j.val+b*i.val)/b=i.val
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt j.isLt),Nat.div_eq_of_lt j.isLt,Nat.zero_add]
private theorem pmod {a b : ℕ} (i : Fin a) (j : Fin b) :
    (finProdFinEquiv (i,j)).val%b=j.val := by
  change (j.val+b*i.val)%b=j.val
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]
theorem choose_typed {n m k : ℕ} (f : ℕ → ℕ → ℕ → ℕ) (r : Row n m k) :
    choose n m k (rowIndex n m k r).val f=typed f r  := by
  rcases r with ⟨i,g⟩ | (i | (i | (⟨s,j⟩ | (⟨s,j⟩ | ⟨s,j⟩))))
  · change choose n m k ((finProdFinEquiv (i,g)).val) f = _
    simp only [choose,split_fin,split_add,pdiv,pmod,typed]
  · change choose n m k (n*m+i.val) f = _
    simp only [choose,split_fin,split_add,pdiv,pmod,typed]
  · change choose n m k (n*m+(n+i.val)) f = _
    simp only [choose,split_fin,split_add,pdiv,pmod,typed]
  · change choose n m k (n*m+(n+(n+(finProdFinEquiv (s,j)).val))) f = _
    simp only [choose,split_fin,split_add,pdiv,pmod,typed]
  · change choose n m k (n*m+(n+(n+((n+m)*(k+1)+(finProdFinEquiv (s,j)).val)))) f = _
    simp only [choose,split_fin,split_add,pdiv,pmod,typed]
  · change choose n m k (n*m+(n+(n+((n+m)*(k+1)+((n+m)*k+(finProdFinEquiv (s,j)).val))))) f = _
    simp only [choose,split_fin,split_add,pdiv,pmod,typed]

theorem choose_unary {n m k r : W → ℕ} (hn : UnaryFn n) (hm : UnaryFn m) (hk : UnaryFn k) (hr : UnaryFn r)
    (f : ℕ → ℕ → ℕ → ℕ) (hf : ∀ c (a b : W → ℕ), UnaryFn a → UnaryFn b → UnaryFn (fun z => f c (a z) (b z))) :
    UnaryFn (fun z => choose (n z) (m z) (k z) (r z) f)  := by
  unfold choose split
  repeat' first
    | assumption
    | apply UnaryFn.ite
    | apply FPPred.lt
    | apply UnaryFn.add
    | apply UnaryFn.mul
    | apply UnaryFn.div
    | apply UnaryFn.mod
    | apply UnaryFn.sub
    | apply UnaryFn.const
    | apply hf

end FairDivision.FE.MixedManna.FoldedNativeIndices
