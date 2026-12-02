import BalancedFairDivision.Addendum.FourAgentRankModel
import BalancedFairDivision.Addendum.FourAgentTorusAssembly

/-! Fixed-stock score weights and equivariant binary loops. -/

set_option autoImplicit false
open scoped BigOperators
noncomputable section

namespace FairDivision.BF.Addendum.FourAgentRankWeightModel

open FourAgentRankModel FourAgentTorusAssembly FourAgentStockTransport

noncomputable def rankWeight {m : ℕ} (ε : ℝ) (S : RankProfile m)
    (dir : Plane) (P : Binary m) : ℝ := by
  classical
  exact (∑ A : Half S.1, if projectedHalf A = P then max 0 (ε - rankDefect (scoreKey S dir) A)
    else 0) / ∑ A : Half S.1, max 0 (ε - rankDefect (scoreKey S dir) A)

def StockPoint {m : ℕ} (stock : Finset (Fin m)) :=
  { w : Weights (Binary m) // (∀ P, 0 < w.val P → StockPartition stock P) ∧
    (∀ P Q, 0 < w.val P → 0 < w.val Q → OneClose P Q) }

instance stockPointTopology {m : ℕ} {stock : Finset (Fin m)} :
    TopologicalSpace (StockPoint stock) := by
  unfold StockPoint
  infer_instance

def binaryPerm (m : ℕ) : Equiv.Perm (Binary m) :=
  Equiv.arrowCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl _)

def startTime : unitInterval := ⟨0, by norm_num⟩
def endTime : unitInterval := ⟨1, by norm_num⟩

def dummyMotion (x y : Plane) (t : unitInterval) : Plane :=
  ((1 - t.val) * x.1 + t.val * y.1, (1 - t.val) * x.2 + t.val * y.2)

structure StockLoop {m : ℕ} (stock : Finset (Fin m)) where
  map : C(FourAgentRankModel.Circle, StockPoint stock)
  swap : ∀ u, (map (halfTurn u)).val = relabelWeights (binaryPerm m) (map u).val

end FairDivision.BF.Addendum.FourAgentRankWeightModel
