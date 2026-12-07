import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.BoxedWeakReducedSetup

/-!
# Executable small-order candidates for the boxed margin LP

Every selected full basis is tested against the original boxed standard-form
equations. Only its selected shifted-variable coordinates use Cramer's rule;
selected slack coordinates are recovered by one row residual each. The
small determinant has order at most the number of original coordinates.
Completeness requires the row-sign and independent-basis bridge, staged in
the companion objective-search module.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Negated upper-bound right-hand side, matching `boxedNegativeSlackMatrix`. -/
def boxedNegativeSlackRhs {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ) : Fin r ⊕ Fin c → ℚ
  | .inl i => b i - ∑ j, A i j * lo j
  | .inr j => lo j - hi j

/-- Selected shifted-variable coordinates computed by a square Cramer
solve of order at most `c`. -/
def boxedReducedVariableCandidate {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ)
    (S : Finset (Fin (c + (r + c)))) (hcard : S.card = r + c) :
    boxedBasisVariableColumns S → ℚ :=
  finiteRationalCramerCandidate (boxedReducedSquare A S hcard)
    (fun v => boxedNegativeSlackRhs A b lo hi
      ((boxedBasisReducedOrderEquiv S hcard) v).val)

/-- All selected-basis coordinates, with diagonal slacks recovered from
row residuals rather than a full `(r+c)`-order determinant. -/
def boxedReducedBasisCandidate {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ)
    (S : Finset (Fin (c + (r + c)))) (hcard : S.card = r + c) : S → ℚ :=
  let y := boxedReducedVariableCandidate A b lo hi S hcard
  let B := boxedSelectedVariableMatrix A (boxedBasisVariableColumns S)
  fun j => match boxedBasisSplitEquiv S j with
    | .inl v => y v
    | .inr l => (∑ v, B l.val v * y v) -
        boxedNegativeSlackRhs A b lo hi l.val

/-- Exact acceptance predicate; checking the original standard-form rows
makes soundness independent of the Cramer denominator. -/
def boxedReducedBasisAccepted {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ)
    (S : Finset (Fin (c + (r + c)))) : Bool :=
  if hcard : S.card = r + c then
    let z := boxedReducedBasisCandidate A b lo hi S hcard
    decide (∀ j, 0 ≤ z j) &&
      decide ((standardRestrictedMatrix (boxedWeakFinMatrix A) S).mulVec z =
        boxedWeakFinRhs A b lo hi)
  else false

/-- Passing a selected basis returns a full zero-extended boxed vector. -/
def boxedReducedBasisCandidate? {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ)
    (S : Finset (Fin (c + (r + c)))) :
    Option (Fin (c + (r + c)) → ℚ) :=
  if hcard : S.card = r + c then
    if boxedReducedBasisAccepted A b lo hi S = true then
      some (standardExtendZero S
        (boxedReducedBasisCandidate A b lo hi S hcard))
    else none
  else none

/-- Feasible reduced candidates in deterministic basis order. -/
def boxedReducedFeasibleList {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ) : List (Fin (c + (r + c)) → ℚ) :=
  (standardBasisCandidateList (r + c) (c + (r + c))).filterMap fun T =>
    boxedReducedBasisCandidate? A b lo hi (ofColex T)

/-- Return the feasible reduced candidate with maximum selected shifted
coordinate, provided that maximum is positive. -/
def boxedReducedPositiveMarginSearch {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ) (margin : Fin c) :
    Option (Fin c → ℚ) :=
  let best := (boxedReducedFeasibleList A b lo hi).argmax
    (standardObjective (boxedWeakMarginCost margin))
  best.bind fun z =>
    if 0 < standardObjective (boxedWeakMarginCost margin) z then
      some (boxedWeakSlackDecode lo
        (z ∘ (boxedWeakColumnFinEquiv r c).symm))
    else none

end FairDivision.FE
