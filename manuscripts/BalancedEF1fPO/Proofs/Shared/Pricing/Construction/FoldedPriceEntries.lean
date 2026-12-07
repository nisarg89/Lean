import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedPriceProgram

/-! One-pass sparse matrix and right-side formulas for the physical folded-price LP. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.FoldedPriceEntries
open FoldedPriceProgram
variable {n m k : ℕ}

def hit (j z : Fin (columnCount n m k)) : ℚ := if z=j then 1 else 0
def tr (j : Fin (columnCount n m k)) (s : FieldIndex n m) (l : Fin (k+1)) :=
  hit j (Fin.castAdd n (finProdFinEquiv (s,l)))
def ep (j : Fin (columnCount n m k)) (i : Fin n) := hit j (Fin.natAdd ((n+m)*(k+1)) i)

def entry (M : ℚ) (col : Fin (columnCount n m k)) : Row n m k → ℚ
  | .inl (i,g) => -2*M*tr col (Fin.castAdd m i) 0 - 2*M*tr col (Fin.natAdd n g) 0
  | .inr (.inl i) => ep col i
  | .inr (.inr (.inl i)) => 2*M*tr col (Fin.castAdd m i) 0 - ep col i
  | .inr (.inr (.inr (.inl (s,j)))) => tr col s j
  | .inr (.inr (.inr (.inr (.inl (s,j))))) => 2*tr col s j.castSucc - tr col s j.succ
  | .inr (.inr (.inr (.inr (.inr (s,j))))) => -2*tr col s j.castSucc - tr col s j.succ

def rhs (v : Fin n → Fin m → ℚ) (weight : Fin n → ℚ) (M : ℚ) : Row n m k → ℚ
  | .inl (i,g) => -(weight i*v i g + 2*M)
  | .inr (.inl _) => M
  | .inr (.inr (.inl _)) => M
  | .inr (.inr (.inr (.inl _))) => 1
  | .inr (.inr (.inr (.inr (.inl _)))) => 1
  | .inr (.inr (.inr (.inr (.inr _)))) => -1

theorem matrix (v : Fin n → Fin m → ℚ) (weight : Fin n → ℚ) (M lam : ℚ) (r : Row n m k)
    (j : Fin (columnCount n m k)) : (program k v weight M lam).A (rowIndex n m k r) j = entry M j r := by
  have ht (s : FieldIndex n m) (l : Fin (k+1)) : trace (finiteRationalBasis j) s l = tr j s l := rfl
  have hp (i : Fin n) : pos (finiteRationalBasis j) i = ep j i := rfl
  have hz (s : FieldIndex n m) (l : Fin (k+1)) : trace (0 : Vector n m k) s l = 0 := rfl
  have hq (i : Fin n) : pos (0 : Vector n m k) i = 0 := rfl
  simp only [program,Equiv.symm_apply_apply,coefficient]
  rcases r with ⟨i,g⟩ | i | i | ⟨s,l⟩ | ⟨s,l⟩ | ⟨s,l⟩ <;>
    simp only [entry,FoldedPriceProgram.residual,signed,ht,hp,hz,hq] <;> ring

theorem right (v : Fin n → Fin m → ℚ) (weight : Fin n → ℚ) (M lam : ℚ) (r : Row n m k) :
    (program k v weight M lam).b (rowIndex n m k r) = rhs v weight M r := by
  have hz (s : FieldIndex n m) (l : Fin (k+1)) : trace (0 : Vector n m k) s l = 0 := rfl
  have hq (i : Fin n) : pos (0 : Vector n m k) i = 0 := rfl
  simp only [program,Equiv.symm_apply_apply]
  rcases r with ⟨i,g⟩ | i | i | ⟨s,l⟩ | ⟨s,l⟩ | ⟨s,l⟩ <;>
    simp only [rhs,FoldedPriceProgram.residual,signed,hz,hq] <;> ring

end FairDivision.FE.MixedManna.FoldedPriceEntries
