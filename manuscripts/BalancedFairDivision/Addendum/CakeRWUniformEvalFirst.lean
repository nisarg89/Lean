import BalancedFairDivision.Addendum.CakeRWUniformProtocol
import BalancedFairDivision.Addendum.CakeRWUniformQueryBound

/-!
# Eval-first uniform Robertson–Webb protocol

For identical valuations the protocol must not depend on the valuation. The protocol
first evaluates the grid values `[0, k/cells]` for `k = 0, …, cells`, using valid oracle
replies, and then runs the uniform datum `Φ` on the collected grid vector. The first
lemma shows that the eval phase of a valid run records exactly the grid values of the
common valuation, so the uniform datum applied to those replies is the one that holds
for it.
-/

set_option autoImplicit false

namespace BalancedFairDivision.Addendum.CakeRWUniformEvalFirst

open Set FairDivision.BF.Addendum CakeQueryModel CakeGridQueryAssembly CakeGridInterpolation
open BalancedFairDivision.Addendum.CakeRWUniformPlan

theorem grid_mem_point (cells k : ℕ) (hk : k ≤ cells) :
    grid cells k ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by unfold grid; positivity, ?_⟩
  unfold grid
  rcases Nat.eq_zero_or_pos cells with hz | hpos
  · subst hz
    have : k = 0 := by omega
    subst this
    simp
  · exact (div_le_one (by exact_mod_cast hpos)).mpr (by exact_mod_cast hk)

/-- The eval query on the grid interval `[0, k/cells]` for a single agent. -/
noncomputable def gridEval {Agent : Type*} (agent : Agent) (cells k : ℕ)
    (hk : k ≤ cells) : Query Agent :=
  .eval agent cakeStart ⟨grid cells k, grid_mem_point cells k hk⟩
    (by
      show (0 : ℝ) ≤ grid cells k
      unfold grid
      positivity)

/-- A valid oracle answers every grid eval query with the true grid value of the
common valuation. -/
theorem gridEval_reply_eq {Agent : Type*} {profile : Profile Agent} {oracle : Oracle Agent}
    (hvalid : oracle.Valid profile) (history : History Agent) (agent : Agent)
    (cells k : ℕ) (hk : k ≤ cells) :
    oracle history (gridEval agent cells k hk) =
      (profile agent).value 0 (grid cells k) := by
  have := hvalid history (gridEval agent cells k hk)
  simpa [Query.Valid, gridEval, cakeStart] using this


end BalancedFairDivision.Addendum.CakeRWUniformEvalFirst
