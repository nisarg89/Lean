import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedPhysicalArrayProducerRAM
import Mathlib.Tactic

/-!
# Fixed numeric setup for the copied FE market

From the source size and the chosen fixed-gap scales, this straight-line
program computes every count used by the category and row-array scans:
original copies, interpolation rows, good boundary, physical item count,
and complete table cell count.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedPhysicalCountSetupRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Seven bounded integer assignments; no source valuation is read. -/
def setupPhysicalCounts : Com :=
  .seq (.assign "copy.originals"
      (.mul (.var "copy.n") (.var "copy.k")))
    (.seq (.assign "copy.twice"
        (.mul (.lit 2) (.var "copy.originals")))
      (.seq (.assign "copy.interpLen"
          (.add (.var "copy.T") (.sub (.var "copy.T") (.lit 1))))
        (.seq (.assign "table.rows"
            (.add (.var "copy.twice")
              (.mul (.var "copy.n")
                (.var "copy.interpLen"))))
          (.seq (.assign "copy.goodLimit"
              (.add (.var "copy.originals")
                (.div (.var "copy.originals")
                  (.var "copy.d"))))
            (.seq (.assign "table.cols"
                (.mul (.var "table.rows")
                  (.var "copy.Q")))
              (.assign "copy.count"
                (.mul (.var "table.rows")
                  (.var "table.cols"))))))))

set_option maxHeartbeats 1600000 in
/-- Exact counts and a uniform constant instruction count. -/
theorem setupPhysicalCounts_spec
    (B n k T d Q : ℕ) (hT : 0 < T)
    (hB : 2 < B)
    (hnB : n < B) (hkB : k < B)
    (hTB : T < B) (hdB : d < B) (hQB : Q < B)
    (horiginalsB : n * k < B)
    (htwiceB : 2 * (n * k) < B)
    (hinterpLenB : 2 * T - 1 < B)
    (hinterCountB : n * (2 * T - 1) < B)
    (hAB : expandedAgentCount n k T < B)
    (huniversalB : universalGoodCount n k d < B)
    (hgoodLimitB : n * k +
      universalGoodCount n k d < B)
    (hMB : expandedAgentCount n k T * Q < B)
    (hNB : expandedAgentCount n k T *
      (expandedAgentCount n k T * Q) < B) :
    Spec B
      (fun σ =>
        σ.vars "copy.n" = n ∧
        σ.vars "copy.k" = k ∧
        σ.vars "copy.T" = T ∧
        σ.vars "copy.d" = d ∧
        σ.vars "copy.Q" = Q)
      setupPhysicalCounts
      (fun σ τ =>
        τ.vars "copy.originals" = n * k ∧
        τ.vars "copy.twice" = 2 * (n * k) ∧
        τ.vars "copy.interpLen" = 2 * T - 1 ∧
        τ.vars "table.rows" = expandedAgentCount n k T ∧
        τ.vars "copy.goodLimit" =
          n * k + universalGoodCount n k d ∧
        τ.vars "table.cols" =
          expandedAgentCount n k T * Q ∧
        τ.vars "copy.count" =
          expandedAgentCount n k T *
            (expandedAgentCount n k T * Q) ∧
        τ.vars "copy.n" = n ∧
        τ.vars "copy.k" = k ∧
        τ.vars "copy.T" = T ∧
        τ.vars "copy.Q" = Q ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      34 := by
  intro σ ⟨hn, hk, hTreg, hd, hQ⟩
  have hlen : T + (T-1) = 2*T-1 := by omega
  have hsmall : T-1 < B := by omega
  have hdivB : n * k / d < B :=
    (Nat.div_le_self (n * k) d).trans_lt horiginalsB
  have hAeq : 2 * (n * k) +
      n * (2 * T - 1) = expandedAgentCount n k T := by
    simp [expandedAgentCount, interpolationCount]
    ring
  have hgoodEq : n * k + (n * k) / d =
      n * k + universalGoodCount n k d := by
    simp [universalGoodCount, Nat.mul_comm]
  unfold setupPhysicalCounts
  run_vcg
  all_goals simp [Env.setVar, hn, hk, hTreg, hd, hQ, hlen, hAeq, hgoodEq] <;> first | assumption | omega

end ExpandedPhysicalCountSetupRAM
end FairDivision.FE.Hardness
