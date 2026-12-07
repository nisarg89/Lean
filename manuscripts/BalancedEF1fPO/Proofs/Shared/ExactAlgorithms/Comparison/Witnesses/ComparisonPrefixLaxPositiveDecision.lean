import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxPositiveBridge
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixReducedFeasibility
import ArithmeticPrograms.LinearProgramming.LaxCertificateDecoder
import Lax109476Proofs.RamUniformSolver
import Lax109476Proofs.Certificates
import Mathlib.Tactic

/-!
# Published rational LP solver decides FE comparison-prefix feasibility

The solver's optimal tag carries a rational primal vector. A positive
optimum is equivalent to the original bounded strict-margin Cramer
probe. The upper box row excludes an unbounded tag. This is a pure
semantic decision theorem; costed row writing, reply parsing, and
adaptive face-controller runtime remain separate.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.LinearProgram
open Lax109476.RationalEncoding
open Lax109476.RationalCertificates
open Lax109476.RecessionDirection

/-- The exact published solver's positive common-margin decision. -/
noncomputable def comparisonPrefixLaxAccepts
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering) : Bool :=
  let P := comparisonPrefixLaxProgram w anchor R k s
  let reply := Lax109476Proofs.RamUniformSolver.solve
    (encodeProgram P)
  match FairDivision.Optimization.LaxCertificateDecoder.readCertificate
      (Fintype.card (ComparisonLaxSplitRow n m anchor))
      (Fintype.card (ComparisonLaxSplitVar n anchor)) reply with
  | some (.optimal x _) => decide (0 < primalValue P x)
  | _ => false

private theorem comparisonPrefixLax_upper_margin_row
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering)
    (d : Fin (Fintype.card
      (ComparisonLaxSplitVar n anchor)) → ℚ) :
    rowValue (comparisonPrefixLaxProgram w anchor R k s) d
      (comparisonLaxRowCode n m anchor
        (.inr (.inr (), true))) =
      comparisonLaxSplitPoint
        (LaxFiniteLP.fromFin
          (comparisonLaxVarCode n anchor) d)
        (.inr ()) := by
  let rows := comparisonLaxRowCode n m anchor
  let vars := comparisonLaxVarCode n anchor
  let z := LaxFiniteLP.fromFin vars d
  have hrow := LaxFiniteLP.rowValue_toLaxProgram
    rows vars
    (comparisonLaxSplitMatrix w anchor
      (comparisonPrefixPartialSign k s))
    (comparisonLaxSplitRhs anchor R)
    comparisonLaxSplitMinCost z
    (rows (.inr (.inr (), true)))
  rw [LaxFiniteLP.toFin_fromFin] at hrow
  simp only [Equiv.symm_apply_apply] at hrow
  rw [comparisonLaxSplitRow_upper,neg_neg] at hrow
  simpa [comparisonPrefixLaxProgram, rows, vars,
    z, LaxFiniteLP.fromFin] using hrow

private theorem comparisonPrefixLax_objective
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering)
    (d : Fin (Fintype.card
      (ComparisonLaxSplitVar n anchor)) → ℚ) :
    primalValue (comparisonPrefixLaxProgram w anchor R k s) d =
      comparisonLaxSplitPoint
        (LaxFiniteLP.fromFin
          (comparisonLaxVarCode n anchor) d)
        (.inr ()) := by
  have h := comparisonPrefixLax_primalValue_eq_margin
    w anchor R k s
    (LaxFiniteLP.fromFin
      (comparisonLaxVarCode n anchor) d)
  simpa using h

private theorem comparisonPrefixLax_no_improving_direction
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering)
    (d : Fin (Fintype.card
      (ComparisonLaxSplitVar n anchor)) → ℚ) :
    ¬ IsImprovingDirection
      (comparisonPrefixLaxProgram w anchor R k s) d := by
  intro hd
  have hupper := hd.2.1
    (comparisonLaxRowCode n m anchor
      (.inr (.inr (), true)))
  have hpositive := hd.2.2
  rw [comparisonPrefixLax_upper_margin_row] at hupper
  rw [comparisonPrefixLax_objective] at hpositive
  exact (not_lt_of_ge hupper) hpositive

private theorem comparisonPrefixLax_rational_toReal
    {r s : ℕ} (P : Program ℚ r s)
    (z : Fin s → ℚ) (hz : PrimalFeasible P z) :
    PrimalFeasible (toReal P) (realVector z) := by
  constructor
  · intro j
    change (0 : ℝ) ≤ (z j : ℝ)
    exact_mod_cast hz.1 j
  · intro i
    have hrow :
        rowValue (toReal P) (realVector z) i =
          ((rowValue P z i : ℚ) : ℝ) := by
      simp [rowValue, toReal, realVector]
    rw [hrow]
    change ((rowValue P z i : ℚ) : ℝ) ≤ (P.b i : ℝ)
    exact_mod_cast hz.2 i

set_option maxHeartbeats 800000 in
/-- The actual uniform solver accepts exactly the manuscript's
strict-margin comparison-prefix faces. -/
theorem comparisonPrefixLaxAccepts_iff_reduced
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering) :
    comparisonPrefixLaxAccepts w anchor R k s = true ↔
      (comparisonPrefixReducedMarginSearch
        w anchor R k s).isSome = true := by
  let P := comparisonPrefixLaxProgram w anchor R k s
  let rows := Fintype.card (ComparisonLaxSplitRow n m anchor)
  let cols := Fintype.card (ComparisonLaxSplitVar n anchor)
  obtain ⟨cert, hwords, hvalid⟩ :=
    Lax109476Proofs.RamUniformSolver.correct
      rows cols P
  have hdecode :
      FairDivision.Optimization.LaxCertificateDecoder.readCertificate
        (Fintype.card (ComparisonLaxSplitRow n m anchor))
        (Fintype.card (ComparisonLaxSplitVar n anchor)) (Lax109476Proofs.RamUniformSolver.solve
          (encodeProgram (comparisonPrefixLaxProgram w anchor R k s))) = some cert := by
    rw [hwords]
    exact FairDivision.Optimization.LaxCertificateDecoder.readCertificate_encode cert
  constructor
  · intro hAccept
    cases cert with
    | optimal x y =>
        have hpositive : 0 < primalValue P x := by
          simpa only [comparisonPrefixLaxAccepts,hdecode,decide_eq_true_eq]
            using hAccept
        let z := LaxFiniteLP.fromFin
          (comparisonLaxVarCode n anchor) x
        have hz : PrimalFeasible P
            (LaxFiniteLP.toFin
              (comparisonLaxVarCode n anchor) z) := by
          simpa [z] using hvalid.1
        obtain ⟨u, hu⟩ :=
          comparisonPrefixReduced_some_of_lax_positive
            w anchor R k s z hz (by
              simpa only [z,LaxFiniteLP.toFin_fromFin] using hpositive)
        simp [hu]
    | infeasible y =>
        simp only [comparisonPrefixLaxAccepts,hdecode,Bool.false_eq_true] at hAccept
    | unbounded x d =>
        exact False.elim
          (comparisonPrefixLax_no_improving_direction
            w anchor R k s d hvalid.2)
  · intro hReduced
    cases hSearch :
        comparisonPrefixReducedMarginSearch w anchor R k s with
    | none => simp [hSearch] at hReduced
    | some u =>
        obtain ⟨z, hz, hpositive⟩ :=
          comparisonPrefixLax_positive_of_reduced_some
            w anchor R k s u hSearch
        cases cert with
        | optimal x y =>
            have hcorrect :=
              Lax109476Proofs.Certificates.certificate_soundness
                rows cols P (.optimal x y) hvalid
            have hzReal := comparisonPrefixLax_rational_toReal
              P (LaxFiniteLP.toFin
                (comparisonLaxVarCode n anchor) z) hz
            have hopt := hcorrect.2 _ hzReal
            have hcast (a : Fin cols → ℚ) :
                primalValue (toReal P) (realVector a) =
                  ((primalValue P a : ℚ) : ℝ) := by
              simp [primalValue, toReal, realVector]
            rw [hcast, hcast] at hopt
            have hq : primalValue P
                (LaxFiniteLP.toFin
                  (comparisonLaxVarCode n anchor) z) ≤
                primalValue P x := by
              exact_mod_cast hopt
            have hx : 0 < primalValue P x :=
              lt_of_lt_of_le hpositive hq
            simp only [comparisonPrefixLaxAccepts,hdecode]
            exact decide_eq_true hx
        | infeasible y =>
            have hcorrect :=
              Lax109476Proofs.Certificates.certificate_soundness
                rows cols P (.infeasible y) hvalid
            exact False.elim <| hcorrect
              ⟨_, comparisonPrefixLax_rational_toReal
                P (LaxFiniteLP.toFin
                  (comparisonLaxVarCode n anchor) z) hz⟩
        | unbounded x d =>
            exact False.elim
              (comparisonPrefixLax_no_improving_direction
                w anchor R k s d hvalid.2)

theorem comparisonPrefixLaxAccepts_eq_marginFeasible
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering) :
    comparisonPrefixLaxAccepts w anchor R k s =
      comparisonPrefixMarginFeasible w anchor R k s := by
  have hiff :
      comparisonPrefixLaxAccepts w anchor R k s = true ↔
        comparisonPrefixMarginFeasible
          w anchor R k s = true := by
    rw [comparisonPrefixLaxAccepts_iff_reduced,
      comparisonPrefixReducedFeasible_eq]
  cases hA : comparisonPrefixLaxAccepts
      w anchor R k s <;>
    cases hB : comparisonPrefixMarginFeasible
      w anchor R k s <;>
    simp [hA, hB] at hiff ⊢

end FairDivision.FE
