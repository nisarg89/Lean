import Mathlib.Tactic

/-!
# Agent and good counts in the robust hardness market

The manuscript adds `k n` copies of the source agents, `k n` reference
agents, and `n (2T-1)` interpolation agents. The same number of goods is
obtained from the original copies, universally desirable goods, and
all-zero goods. These elementary identities keep the later market
construction's finite index types and size bound explicit.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- One source agent gives `2T-1` intermediate valuations. -/
def interpolationCount (n T : ℕ) : ℕ := n * (2 * T - 1)

/-- Number of agents in the expanded robust-hardness market. -/
def expandedAgentCount (n k T : ℕ) : ℕ :=
  2 * k * n + interpolationCount n T

/-- The universally desirable goods have supply `(kn)/d`, with
`θ=1/d` and `d` dividing `k` in the eventual construction. -/
def universalGoodCount (n k d : ℕ) : ℕ := k * n / d

/-- All-zero goods balance the two sides of the expanded market. -/
def zeroGoodCount (n k T d : ℕ) : ℕ :=
  k * n + interpolationCount n T - universalGoodCount n k d

/-- The total original, universal, and all-zero good count. -/
def expandedGoodCount (n k T d : ℕ) : ℕ :=
  k * n + universalGoodCount n k d + zeroGoodCount n k T d

/-- The interpolation population is at most the copy population when
`k ≥ 2T`. -/
theorem interpolationCount_le_copies (n k T : ℕ) (hk : 2 * T ≤ k) :
    interpolationCount n T ≤ k * n := by
  unfold interpolationCount
  have h : 2 * T - 1 ≤ k := by omega
  calc
    n * (2 * T - 1) ≤ n * k := Nat.mul_le_mul_left n h
    _ = k * n := by ring

/-- The paper's `A ≤ 3kn` market-size estimate. -/
theorem expandedAgentCount_le_three_copies (n k T : ℕ) (hk : 2 * T ≤ k) :
    expandedAgentCount n k T ≤ 3 * k * n := by
  unfold expandedAgentCount
  calc
    2 * k * n + interpolationCount n T ≤
        2 * k * n + k * n :=
      Nat.add_le_add_left (interpolationCount_le_copies n k T hk) _
    _ = 3 * k * n := by ring

/-- The added universally desirable and all-zero goods total the
reference plus interpolation population. -/
theorem universal_add_zeroGoodCount (n k T d : ℕ) :
    universalGoodCount n k d + zeroGoodCount n k T d =
      k * n + interpolationCount n T := by
  have hU : universalGoodCount n k d ≤ k * n := by
    unfold universalGoodCount
    exact Nat.div_le_self _ _
  unfold zeroGoodCount
  omega

/-- The balancing all-zero goods always have a nonnegative count and
make the number of goods equal the number of agents. -/
theorem expandedGoodCount_eq_agentCount (n k T d : ℕ) :
    expandedGoodCount n k T d = expandedAgentCount n k T := by
  unfold expandedGoodCount expandedAgentCount
  rw [Nat.add_assoc, universal_add_zeroGoodCount]
  ring

end FairDivision.FE.Hardness
