import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLP
import Mathlib.Tactic

/-!
# Physical coordinate order of the exact common-gain LP

The query writer uses three row banks (agent quota, good quota, gain)
and two variable banks (allocation entries, split gain).  These
arithmetic equations connect its row-major loops to the finite
`Program` handed to the rational LP solver.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

/-- The common LP has three groups of `A` rational inequalities. -/
theorem row_card (A : ℕ) :
    Fintype.card (CommonLPRow A) = 3 * A := by
  simp [CommonLPRow] <;> omega

/-- Its allocation bank has `A²` variables and its gain bank two. -/
theorem var_card (A : ℕ) :
    Fintype.card (CommonLPVar A) = A * A + 2 := by
  simp [CommonLPVar]

/-- Agent-quota row `i` has physical index `i`. -/
theorem agentRow_index (A : ℕ) (i : Fin A) :
    ((rowEquiv A) (.inl (.inl i))).val = i.val := by
  simp [rowEquiv, rowOrder, finSumFinEquiv,
    Fin.val_natAdd]

/-- Good-quota row `g` follows all agent-quota rows. -/
theorem goodRow_index (A : ℕ) (g : Fin A) :
    ((rowEquiv A) (.inl (.inr g))).val = A + g.val := by
  simp [rowEquiv, rowOrder,
    finSumFinEquiv, Fin.val_natAdd, Nat.add_comm]

/-- Common-gain row `i` follows both quota banks. -/
theorem gainRow_index (A : ℕ) (i : Fin A) :
    ((rowEquiv A) (.inr i)).val = 2 * A + i.val := by
  simp [rowEquiv, rowOrder,
    finSumFinEquiv, Fin.val_natAdd]
  omega

/-- Allocation entry `(i,g)` has the usual row-major index. -/
theorem allocationVar_index (A : ℕ)
    (i g : Fin A) :
    ((varEquiv A) (.inl (i, g))).val =
      i.val * A + g.val := by
  simp [varEquiv, varOrder,
    finSumFinEquiv, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

/-- The negative and positive gain variables occupy the two final
physical columns. -/
theorem gainVar_index (A : ℕ) (flag : Bool) :
    ((varEquiv A) (.inr flag)).val =
      A * A + (finTwoEquiv.symm flag).val := by
  simp [varEquiv, varOrder,
    finSumFinEquiv, Fin.val_natAdd]

/-- Every generic solver coefficient is the corresponding structured
rational common-LP coefficient at the physical row and column codes. -/
theorem physical_matrix_entry {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (r : CommonLPRow A) (v : CommonLPVar A) :
    (program w x).A ((rowEquiv A) r) ((varEquiv A) v) =
      coefficient w r v := by
  simp [program]

/-- The same coding gives the paper's bound and split-gain objective. -/
theorem physical_bound_objective {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (r : CommonLPRow A) (v : CommonLPVar A) :
    (program w x).b ((rowEquiv A) r) = bound w x r ∧
      (program w x).c ((varEquiv A) v) = objective v := by
  constructor <;> simp [program]

end RationalCommonLP
end FairDivision.FE.Hardness
