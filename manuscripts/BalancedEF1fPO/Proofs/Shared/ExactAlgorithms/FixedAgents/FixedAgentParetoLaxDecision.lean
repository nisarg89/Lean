import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoLaxMeaning
import ArithmeticPrograms.LinearProgramming.LaxCertificateDecoder
import Lax109476Proofs.RamUniformSolver
import Lax109476Proofs.Certificates
import Mathlib.Tactic

/-!
# Exact Pareto acceptance by the published rational LP solver

The output is a Boolean comparison of the optimal gain coordinate
with zero. The boxed margin rules out an unbounded certificate. The
three solver tags are interpreted through the proved certificate
decoder; no LP oracle is assumed. A polynomial-time machine for
constructing this concrete LP and parsing the comparison is a
separate obligation.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.LinearProgram
open Lax109476.RationalEncoding
open Lax109476.RationalCertificates
open Lax109476.RecessionDirection

/-- One exact Lax solve, followed by a positive-margin test on its
optimal rational primal vector. -/
noncomputable def rationalParetoLaxAccepts {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m) : Bool :=
  let P := rationalParetoLaxProgram v A
  let reply := Lax109476Proofs.RamUniformSolver.solve (encodeProgram P)
  match FairDivision.Optimization.LaxCertificateDecoder.readCertificate
      ((m*2+(n*2+(n+1)))+(n*m+1)) (n*m+1) reply with
  | some (.optimal x _) =>
      decide (0 < x (rationalParetoColumnCode n m (.inr ())))
  | _ => false

/-- An upper-box row evaluates to the margin coordinate itself. -/
private theorem rationalParetoLax_margin_upper_row
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m)
    (d : Fin (n * m + 1) → ℚ) :
    rowValue (rationalParetoLaxProgram v A) d
      (rationalParetoBoxRowCode n m (.inr (.inr ()))) =
      d (rationalParetoColumnCode n m (.inr ())) := by
  let rows := rationalParetoBoxRowCode n m
  let vars := rationalParetoColumnCode n m
  have hrow := LaxFiniteLP.rowValue_toLaxProgram
    rows vars (rationalParetoBoxMatrix v)
    (rationalParetoBoxRhs v A) rationalParetoNegMarginCost
    (LaxFiniteLP.fromFin vars d) (rows (.inr (.inr ())))
  rw [LaxFiniteLP.toFin_fromFin] at hrow
  simpa [rationalParetoLaxProgram, rows, vars,
    rationalParetoBoxMatrix, LaxFiniteLP.fromFin,
    ite_mul, Fintype.sum_ite_eq'] using hrow

/-- The same coordinate is the solver's maximized objective. -/
private theorem rationalParetoLax_margin_objective
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m)
    (d : Fin (n * m + 1) → ℚ) :
    primalValue (rationalParetoLaxProgram v A) d =
      d (rationalParetoColumnCode n m (.inr ())) := by
  have h := rationalParetoLax_primalValue_eq_margin
    v A (LaxFiniteLP.fromFin (rationalParetoColumnCode n m) d)
  simpa [LaxFiniteLP.fromFin] using h

/-- The gain margin has an upper bound, hence no rational improving
recession direction can validate an unbounded solver tag. -/
private theorem rationalParetoLax_no_improving_direction
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m)
    (d : Fin (n * m + 1) → ℚ) :
    ¬ IsImprovingDirection (rationalParetoLaxProgram v A) d := by
  intro hd
  have hupper := hd.2.1
    (rationalParetoBoxRowCode n m (.inr (.inr ())))
  have hpos := hd.2.2
  rw [rationalParetoLax_margin_upper_row] at hupper
  rw [rationalParetoLax_margin_objective] at hpos
  exact (not_lt_of_ge hupper) hpos

/-- Rational feasible points remain feasible in the solver's real
certificate interpretation. -/
private theorem rationalParetoLax_rational_toReal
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

/-- The actual decoded Boolean answer is true exactly when a
constrained fractional Pareto improvement exists. -/
theorem rationalParetoLaxAccepts_iff_not_fPO
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) :
    rationalParetoLaxAccepts v A = true ↔
      ¬ IsConstrainedFPO
        (fun i g => (v i g : ℝ)) A := by
  let P := rationalParetoLaxProgram v A
  let margin := rationalParetoColumnCode n m (.inr ())
  obtain ⟨cert, hwords, hvalid⟩ :=
    Lax109476Proofs.RamUniformSolver.correct
      ((m * 2 + (n * 2 + (n + 1))) + (n * m + 1))
      (n * m + 1) P
  have hdecode :
      FairDivision.Optimization.LaxCertificateDecoder.readCertificate
        _ _ (Lax109476Proofs.RamUniformSolver.solve
          (encodeProgram P)) = some cert := by
    rw [hwords]
    exact FairDivision.Optimization.LaxCertificateDecoder.readCertificate_encode cert
  constructor
  · intro hAccept
    cases cert with
    | optimal x y =>
        have hpos : 0 < x margin := by
          simpa [rationalParetoLaxAccepts, P, margin,
            hdecode] using hAccept
        let z := LaxFiniteLP.fromFin
          (rationalParetoColumnCode n m) x
        have hz : PrimalFeasible P
            (LaxFiniteLP.toFin (rationalParetoColumnCode n m) z) := by
          simpa [z] using hvalid.1
        exact (rationalParetoLax_positive_feasible_iff_not_fPO
          v A).mp ⟨z, hz, hpos⟩
    | infeasible y =>
        simp [rationalParetoLaxAccepts, P, hdecode] at hAccept
    | unbounded x d =>
        exact False.elim
          (rationalParetoLax_no_improving_direction v A d
            hvalid.2)
  · intro hnot
    obtain ⟨z, hz, hpos⟩ :=
      (rationalParetoLax_positive_feasible_iff_not_fPO
        v A).mpr hnot
    cases cert with
    | optimal x y =>
        have hcorrect :=
          Lax109476Proofs.Certificates.certificate_soundness
            _ _ P (.optimal x y) hvalid
        have hzReal := rationalParetoLax_rational_toReal
          P (LaxFiniteLP.toFin
            (rationalParetoColumnCode n m) z) hz
        have hopt := hcorrect.2 _ hzReal
        have hcast (u : Fin (n * m + 1) → ℚ) :
            primalValue (toReal P) (realVector u) =
              ((primalValue P u : ℚ) : ℝ) := by
          simp [primalValue, toReal, realVector]
        rw [hcast, hcast] at hopt
        have hq : primalValue P
            (LaxFiniteLP.toFin
              (rationalParetoColumnCode n m) z) ≤
            primalValue P x := by
          exact_mod_cast hopt
        rw [rationalParetoLax_primalValue_eq_margin,
          rationalParetoLax_margin_objective] at hq
        have hx : 0 < x margin := lt_of_lt_of_le hpos hq
        simp [rationalParetoLaxAccepts, P, margin,
          hdecode, hx]
    | infeasible y =>
        have hcorrect :=
          Lax109476Proofs.Certificates.certificate_soundness
            _ _ P (.infeasible y) hvalid
        exact False.elim <| hcorrect
          ⟨_, rationalParetoLax_rational_toReal
            P (LaxFiniteLP.toFin
              (rationalParetoColumnCode n m) z) hz⟩
    | unbounded x d =>
        exact False.elim
          (rationalParetoLax_no_improving_direction v A d
            hvalid.2)

def rationalParetoCertificateBit {n m : ℕ}
    (cert : Certificate
      (rationalParetoLaxRows n m)
      (rationalParetoLaxColumns n m)) : ℕ :=
  match cert with
  | .optimal x _ =>
      if 0 < x (rationalParetoColumnCode n m (.inr ()))
        then 1 else 0
  | .infeasible _ => 0
  | .unbounded _ _ => 0


theorem rationalParetoCertificateBit_of_solver
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m)
    (cert : Certificate
      (rationalParetoLaxRows n m)
      (rationalParetoLaxColumns n m))
    (hWords : Lax109476Proofs.RamUniformSolver.solve
      (encodeProgram (rationalParetoLaxProgram v A)) =
        encodeCertificate cert) :
    rationalParetoCertificateBit cert =
      if rationalParetoLaxAccepts v A then 1 else 0 := by
  have hDecode :
      FairDivision.Optimization.LaxCertificateDecoder.readCertificate
        (rationalParetoLaxRows n m)
        (rationalParetoLaxColumns n m)
        (Lax109476Proofs.RamUniformSolver.solve
          (encodeProgram (rationalParetoLaxProgram v A))) =
        some cert := by
    exact (congrArg
      (FairDivision.Optimization.LaxCertificateDecoder.readCertificate
        (rationalParetoLaxRows n m) (rationalParetoLaxColumns n m))
      hWords).trans
      (FairDivision.Optimization.LaxCertificateDecoder.readCertificate_encode cert)
  let accept : Option (Certificate
      ((m * 2 + (n * 2 + (n + 1))) + (n * m + 1))
      (n * m + 1)) → Bool := fun parsed =>
    match parsed with
    | some (.optimal x _) =>
        decide (0 < x (rationalParetoColumnCode n m (.inr ())))
    | _ => false
  have hAccepts : rationalParetoLaxAccepts v A = accept (some cert) := by
    exact congrArg accept hDecode
  cases cert with
  | optimal x y =>
      by_cases hMargin :
        0 < x (rationalParetoColumnCode n m (.inr ()))
      · simp [rationalParetoCertificateBit,
          hAccepts, accept, hMargin]
      · simp [rationalParetoCertificateBit,
          hAccepts, accept, hMargin]
  | infeasible y =>
      simp [rationalParetoCertificateBit,
        hAccepts, accept]
  | unbounded x d =>
      simp [rationalParetoCertificateBit,
        hAccepts, accept]


open FairDivision.Optimization.LaxCertificateDecoder

/-- The one-bit FE Pareto decision computed from the solver's literal
output words. The malformed-reply branch makes this total; solver
correctness proves it is unreachable on canonical program input. -/
noncomputable def rationalParetoActualReplyBit
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) : ℕ :=
  match readCertificate
      (rationalParetoLaxRows n m)
      (rationalParetoLaxColumns n m)
      (Lax109476Proofs.RamUniformSolver.solve
        (encodeProgram (rationalParetoLaxProgram v A))) with
  | some cert => rationalParetoCertificateBit cert
  | none => 1

theorem rationalParetoActualReplyBit_eq
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) :
    rationalParetoActualReplyBit v A =
      if rationalParetoLaxAccepts v A then 1 else 0 := by
  obtain ⟨cert, hWords, _⟩ :=
    Lax109476Proofs.RamUniformSolver.correct
      (rationalParetoLaxRows n m)
      (rationalParetoLaxColumns n m)
      (rationalParetoLaxProgram v A)
  have hParse :
      readCertificate (rationalParetoLaxRows n m)
        (rationalParetoLaxColumns n m)
        (Lax109476Proofs.RamUniformSolver.solve
          (encodeProgram (rationalParetoLaxProgram v A))) =
        some cert := by
    exact (congrArg
      (readCertificate (rationalParetoLaxRows n m)
        (rationalParetoLaxColumns n m)) hWords).trans
      (readCertificate_encode cert)
  simpa [rationalParetoActualReplyBit, hParse] using
    rationalParetoCertificateBit_of_solver v A cert hWords


end FairDivision.FE
