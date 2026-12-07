import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxPositiveDecision
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixWeakRowsFaceSign
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentRationalCandidates
import Mathlib.Tactic

/-!
# Rational comparison-face witness from the actual published LP solver

A positive optimal certificate contains the split nonnegative primal
coordinates. Subtracting the negative part from the positive part
returns an exact rational point inside the original comparison box.
The weak rows and positive optimum fix every assigned comparison
sign. This lets the face producer use the actual Lax result for both
prefix acceptance and final supported-assignment generation.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.LinearProgram
open Lax109476.RationalEncoding
open Lax109476.RationalCertificates

/-- Return the published solver's exact rational face point only
when its common-margin optimum is strictly positive. -/
noncomputable def comparisonPrefixLaxWitness
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering) :
    Option (ComparisonMarginColumn n anchor → ℚ) :=
  let P := comparisonPrefixLaxProgram w anchor R k s
  let reply := Lax109476Proofs.RamUniformSolver.solve
    (encodeProgram P)
  match FairDivision.Optimization.LaxCertificateDecoder.readCertificate
      (Fintype.card (ComparisonLaxSplitRow n m anchor))
      (Fintype.card (ComparisonLaxSplitVar n anchor)) reply with
  | some (.optimal x _) =>
      if 0 < primalValue P x then
        some (comparisonLaxSplitPoint
          (LaxFiniteLP.fromFin
            (comparisonLaxVarCode n anchor) x))
      else none
  | _ => none

/-- The witness-bearing parser and Boolean decision agree exactly
on every solver output, including malformed or nonoptimal tags. -/
theorem comparisonPrefixLaxWitness_isSome
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering) :
    (comparisonPrefixLaxWitness w anchor R k s).isSome =
      comparisonPrefixLaxAccepts w anchor R k s := by
  unfold comparisonPrefixLaxWitness
    comparisonPrefixLaxAccepts
  cases hcert :
      FairDivision.Optimization.LaxCertificateDecoder.readCertificate
        (Fintype.card (ComparisonLaxSplitRow n m anchor))
        (Fintype.card (ComparisonLaxSplitVar n anchor))
        (Lax109476Proofs.RamUniformSolver.solve
          (encodeProgram (comparisonPrefixLaxProgram
            w anchor R k s))) with
  | none => simp [hcert]
  | some cert =>
      cases cert with
      | optimal x y =>
          by_cases hp :
              0 < primalValue
                (comparisonPrefixLaxProgram
                  w anchor R k s) x
          · simp [hcert, hp]
          · simp [hcert, hp]
      | infeasible y => simp [hcert]
      | unbounded x d => simp [hcert]

/-- A returned Lax face point is feasible for every original weak
row and box side, with strictly positive common margin. -/
theorem comparisonPrefixLaxWitness_weak_sound
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering)
    (z : ComparisonMarginColumn n anchor → ℚ)
    (hz : comparisonPrefixLaxWitness
      w anchor R k s = some z) :
    (∀ row : ComparisonMarginRow n m,
      comparisonMarginRhs row ≤
        ∑ col : ComparisonMarginColumn n anchor,
          comparisonPartialMarginMatrix w anchor
            (comparisonPrefixPartialSign k s) row col * z col) ∧
    (∀ j : ComparisonMarginColumn n anchor,
      comparisonMarginLower anchor R j ≤ z j ∧
        z j ≤ comparisonMarginUpper anchor R j) ∧
    0 < z (.inr ()) := by
  let P := comparisonPrefixLaxProgram w anchor R k s
  let rows := Fintype.card (ComparisonLaxSplitRow n m anchor)
  let cols := Fintype.card (ComparisonLaxSplitVar n anchor)
  obtain ⟨cert, hwords, hvalid⟩ :=
    Lax109476Proofs.RamUniformSolver.correct
      rows cols P
  have hdecode :
      FairDivision.Optimization.LaxCertificateDecoder.readCertificate
        (Fintype.card (ComparisonLaxSplitRow n m anchor))
        (Fintype.card (ComparisonLaxSplitVar n anchor))
        (Lax109476Proofs.RamUniformSolver.solve
          (encodeProgram (comparisonPrefixLaxProgram w anchor R k s))) = some cert := by
    rw [hwords]
    exact FairDivision.Optimization.LaxCertificateDecoder.readCertificate_encode cert
  cases cert with
  | optimal x y =>
      by_cases hp : 0 < primalValue P x
      · let split := LaxFiniteLP.fromFin
          (comparisonLaxVarCode n anchor) x
        have hpoint :
            comparisonLaxSplitPoint split = z := by
          simpa [comparisonPrefixLaxWitness,
            P, split, hdecode, hp] using hz
        have hfeasible :
            PrimalFeasible P
              (LaxFiniteLP.toFin
                (comparisonLaxVarCode n anchor) split) := by
          simpa [split] using hvalid.1
        obtain ⟨_, hrows, hbox⟩ :=
          (comparisonPrefixLax_feasible_iff
            w anchor R k s split).mp hfeasible
        have hmargin :
            0 < comparisonLaxSplitPoint split (.inr ()) := by
          have hobj := comparisonPrefixLax_primalValue_eq_margin
            w anchor R k s split
          rw [LaxFiniteLP.toFin_fromFin] at hobj
          rw [← hobj]
          exact hp
        rw [← hpoint]
        exact ⟨hrows, hbox, hmargin⟩
      · simp [comparisonPrefixLaxWitness,
          P, hdecode, hp] at hz
  | infeasible y =>
      simp [comparisonPrefixLaxWitness,
        P, hdecode] at hz
  | unbounded x d =>
      simp [comparisonPrefixLaxWitness,
        P, hdecode] at hz

/-- Every prescribed prefix sign is realized by the rational
witness extracted from the actual Lax optimal certificate. -/
theorem comparisonPrefixLaxWitness_assigned_faceSign
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering)
    (z : ComparisonMarginColumn n anchor → ℚ)
    (hz : comparisonPrefixLaxWitness
      w anchor R k s = some z)
    (row : ComparisonEquationRow n m)
    (sign : Ordering)
    (hs : comparisonPrefixPartialSign k s row = some sign) :
    comparisonFaceSign w
      (realWeightsOfComparisonPoint anchor
        (comparisonMarginPoint z))
      (realPotentialsOfComparisonPoint anchor
        (comparisonMarginPoint z)) row = sign := by
  obtain ⟨hrows, _, hmargin⟩ :=
    comparisonPrefixLaxWitness_weak_sound
      w anchor R k s z hz
  exact comparisonPartialWeakRows_assigned_faceSign
    w anchor (comparisonPrefixPartialSign k s)
    z hrows hmargin row sign hs

end FairDivision.FE
