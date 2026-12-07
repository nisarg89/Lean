import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTFunctionPipeline
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTLaxSelectedOutput
import ArithmeticPrograms.LinearProgramming.LaxCertificateDecoder

/-!
# Total selected-coordinate parser with retained FE query dimensions

The solver's optimal certificate omits its dimensions. This parser therefore
takes the original query as context and extracts the potential and price
coordinates from the positive/negative split primal vector. It returns
`none` on malformed or nonoptimal solver words. The theorem below states
its exact selected-optimizer semantics. A costed uniform implementation must
retain the query tape through the LP call and realize this parser.


-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization
open FairDivision.Optimization.LaxCertificateDecoder
open Lax109476.RationalCertificates

def spernerQPPaddedKKTSplitVar {n m : ℕ}
    (z : Fin (spernerQPPaddedKKTSplitCount n m) → ℚ)
    (col : SpernerQPVar n m) : ℚ :=
  z ((spernerQPPaddedKKTSplitFinEquiv n m) (.inl (.inl col))) -
    z ((spernerQPPaddedKKTSplitFinEquiv n m) (.inr (.inl col)))

/-- A total parser parameterized by the preserved query metadata. -/
def SpernerQPPaddedKKTQuery.parseSelected
    (q : SpernerQPPaddedKKTQuery) (words : List ℕ) :
    Option ((Fin q.n → ℚ) × (Fin q.m → ℚ)) :=
  match readCertificate
      (spernerQPPaddedKKTRowCount q.n q.m)
      (spernerQPPaddedKKTSplitCount q.n q.m) words with
  | some (.optimal z _) =>
      some ((fun i => spernerQPPaddedKKTSplitVar z (.xi i)),
        fun g => spernerQPPaddedKKTSplitVar z (.price g))
  | _ => none

theorem SpernerQPPaddedKKTQuery.parseSelected_exact
    (q : SpernerQPPaddedKKTQuery)
    (hfeasible : ∃ z : Fin
      (spernerQPPaddedKKTSplitCount q.n q.m) → ℚ,
      Lax109476.LinearProgram.PrimalFeasible
        (spernerQPPaddedKKTProgram
          q.v q.rho q.M₀ q.lam q.w
          (spernerQPPaddedDetectedMask
            q.v q.rho q.M₀ q.w q.x q.D q.C)) z)
    (hM₀ : 0 ≤ q.M₀) (hlam : 0 < q.lam)
    (selected : DualPoint q.n q.m)
    (hselected : selected ∈ dualFeasibleBox
      (fun i g => (q.v i g : ℝ))
      (fun i => (spernerRationalWeight q.n q.rho q.w i : ℝ))
      (q.M₀ : ℝ))
    (hselectedOptimal : ∀ z ∈ dualFeasibleBox
      (fun i g => (q.v i g : ℝ))
      (fun i => (spernerRationalWeight q.n q.rho q.w i : ℝ))
      (q.M₀ : ℝ),
      regularizedDualObjective (q.lam : ℝ) selected ≤
        regularizedDualObjective (q.lam : ℝ) z) :
    ∃ xi : Fin q.n → ℚ, ∃ price : Fin q.m → ℚ,
      q.parseSelected (spernerQPPaddedKKTRecoverWords q.encode) =
        some (xi, price) ∧
      ((fun i => (xi i : ℝ)), fun g => (price g : ℝ)) = selected := by
  obtain ⟨z, dual, hwords, _, recovered, _, heq, hcoords⟩ :=
    spernerQPPaddedKKTLaxSolver_selected_of_feasible
      q.v q.rho q.M₀ q.lam q.w
      (spernerQPPaddedDetectedMask
        q.v q.rho q.M₀ q.w q.x q.D q.C)
      hfeasible hM₀ hlam selected hselected hselectedOptimal
  have hxi :
      (fun i : Fin q.n =>
        spernerQPPaddedKKTSplitVar z (.xi i)) = recovered.xi := by
    funext i
    exact (hcoords (.xi i)).symm
  have hprice :
      (fun g : Fin q.m =>
        spernerQPPaddedKKTSplitVar z (.price g)) = recovered.price := by
    funext g
    exact (hcoords (.price g)).symm
  refine ⟨recovered.xi, recovered.price, ?_, heq⟩
  simp [SpernerQPPaddedKKTQuery.parseSelected,
    spernerQPPaddedKKTRecoverWords,
    spernerQPPaddedKKTPrepareWords_encode,
    SpernerQPPaddedKKTQuery.programWords,
    hwords, readCertificate_encode, hxi, hprice]

end FairDivision.FE
