import Algorithms.SC.Codes
import Algorithms.SC.TowerColumns

/-! A finite generator specification for the bit program. The valuation argument
in TowerMatrices interprets this arithmetic in the function field. -/
noncomputable section
namespace SantaClaus.Tower

def validTuple {n : ℕ} (x : Fin (n+1) → CodeField) : Prop :=
  x 0 ^ 128 + x 0 ≠ 0 ∧ ∀ j : Fin n,
    x j.succ ^ 128 + x j.succ = x j.castSucc ^ 128 / (x j.castSucc ^ (128-1) + 1)

def planM (n : ℕ) := 128 * (128^n)^2
def planT (n : ℕ) := (128 * 128^n)^4
def planD (n m : ℕ) := m / 128^n + 1 + 128 * planM n
def planL (n m : ℕ) := planT n * (m + (128^n + 3 * planM n * (128 * 128^n))) + 1

abbrev PlanColumns (n m : ℕ) := Columns n (planD n m) (planD n (planT n*m))

variable {n m c : ℕ}

def planA (x : Fin (n+1) → CodeField) (π : Fin c ≃ PlanColumns n m) :
    Matrix (Fin (planL n m)) (Fin c) CodeField :=
  Matrix.of fun i j => PowerSeries.coeff i.val
    (comparison (planM n) (planT n) (chart x (planL n m)) (π j))

def planB (a : Fin (towerLength n) → Fin (n+1) → CodeField) (π : Fin c ≃ PlanColumns n m) :
    Matrix (Fin (towerLength n)) (Fin c) CodeField :=
  Matrix.of fun i j => outputColumn (planM n) (a i) (π j)

def Rows (a : Fin (towerLength n) → Fin (n+1) → CodeField)
    (m : ℕ) {k : ℕ} (u : Fin k → Symbols (towerLength n)) : Prop :=
  ∃ (c : ℕ) (π : Fin c ≃ PlanColumns n m), LinearIndependent CodeField u ∧
    Submodule.span CodeField (Set.range u) =
      (LinearMap.ker (planA (a ⟨0,by unfold towerLength; positivity⟩) π).mulVecLin).map
        (planB a π).mulVecLin

def Computed (n : ℕ) (p : CodePair) : Prop :=
  ∃ (a : Fin (towerLength n) → Fin (n+1) → CodeField)
      (k l : ℕ) (u : Fin k → Symbols (towerLength n)) (v : Fin l → Symbols (towerLength n)),
    Function.Injective a ∧ (∀ i, validTuple (a i)) ∧
    Rows a (towerLength n / 12) u ∧ Rows a (towerLength n / 4) v ∧
    p = ⟨towerLength n, k, l, u, v⟩

end SantaClaus.Tower
