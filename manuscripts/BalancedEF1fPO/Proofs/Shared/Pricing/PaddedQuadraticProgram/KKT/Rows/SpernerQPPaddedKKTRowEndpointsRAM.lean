import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseRowEndpointsRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTFinEquiv
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Fixed-cost endpoints of the six padded KKT row families

The base FE row count is already `base.e7`. This command computes the
coordinate count and the five internal padded-row thresholds. The final
family ends at `fe.rows = 4R+2V`, independent of the active mask.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRowEndpointsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE
open SpernerQPBaseRowEndpointsRAM

def baseVars (n m : ℕ) : ℕ := n + (m + n)
def baseRows (n m : ℕ) : ℕ := spernerQPRowCount n m

def initializePaddedEndpoints : Com :=
  .seq (.assign "padded.V"
      (.add (.var "fe.n") (.add (.var "fe.m") (.var "fe.n"))))
  (.seq (.assign "padded.e1"
      (.add (.var "base.e7") (.var "base.e7")))
  (.seq (.assign "padded.e2"
      (.add (.var "padded.e1") (.var "padded.V")))
  (.seq (.assign "padded.e3"
      (.add (.var "padded.e2") (.var "padded.V")))
       (.assign "padded.e4"
         (.add (.var "padded.e3") (.var "base.e7"))))))

def PaddedEndpoints (n m : ℕ) (σ : Env) : Prop :=
  σ.vars "padded.V" = baseVars n m ∧
  σ.vars "padded.e1" = 2 * baseRows n m ∧
  σ.vars "padded.e2" = 2 * baseRows n m + baseVars n m ∧
  σ.vars "padded.e3" = 2 * baseRows n m + 2 * baseVars n m ∧
  σ.vars "padded.e4" = 3 * baseRows n m + 2 * baseVars n m

theorem initializePaddedEndpoints_spec (B n m : ℕ)
    (hB : spernerQPPaddedKKTRowCount n m < B)
    (hnB : n < B) (hmB : m < B) :
    Spec B
      (fun σ => Endpoints n m σ ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m)
      initializePaddedEndpoints
      (fun _ τ => PaddedEndpoints n m τ ∧
        Endpoints n m τ ∧
        τ.vars "fe.n" = n ∧ τ.vars "fe.m" = m)
      40 := by
  have hV : baseVars n m < B := by
    dsimp [baseVars, spernerQPPaddedKKTRowCount,
      spernerQPRowCount] at *
    omega
  have hR : baseRows n m < B := by
    dsimp [baseRows, spernerQPPaddedKKTRowCount] at *
    omega
  have h1 : 2 * baseRows n m < B := by
    dsimp [baseRows, spernerQPPaddedKKTRowCount] at *
    omega
  have h2 : 2 * baseRows n m + baseVars n m < B := by
    dsimp [baseRows, baseVars,
      spernerQPPaddedKKTRowCount] at *
    omega
  have h3 : 2 * baseRows n m + 2 * baseVars n m < B := by
    dsimp [baseRows, baseVars,
      spernerQPPaddedKKTRowCount] at *
    omega
  have h4 : 3 * baseRows n m + 2 * baseVars n m < B := by
    dsimp [baseRows, baseVars,
      spernerQPPaddedKKTRowCount] at *
    omega
  rintro σ ⟨hend, hn, hm⟩
  rcases hend with ⟨h0, he1, he2, he3, he4, he5, he6, he7⟩
  run_vcg
  all_goals simp_all [initializePaddedEndpoints,
    PaddedEndpoints, Endpoints, baseRows, baseVars,
    spernerQPRowCount, Env.setVar, Bop.apply_add]
  all_goals omega

end FairDivision.FE.SpernerQPPaddedKKTRowEndpointsRAM
