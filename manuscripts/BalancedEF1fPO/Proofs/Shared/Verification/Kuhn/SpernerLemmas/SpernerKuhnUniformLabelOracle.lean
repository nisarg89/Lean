import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.SpernerLemmas.SpernerKuhnRationalQueryFamily
import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.CircuitWitnesses.SpernerKuhnTopPointQueryWord
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedDimensionTag
import ArithmeticPrograms.Rational.RationalDimensionStream
import Mathlib.Computability.TuringMachine.Computable

/-!
# Exact uniform polynomial-time label-oracle boundary

The manuscript's label query has a mathematical specification: obtain one
exact rational QP optimum and one exact signed-slot optimum, then output the
first minimum shifted divergence. `UniformRationalGridQueryData` packages
those results for all encoded instances and all top-grid points, together
with the separate support property. `UniformRationalGridLabelOracle` states
the additional uniform machine obligation over a concrete pair of Boolean
words. Merely constructing the query data does not inhabit the machine
structure.

The imported Mathlib predicate includes a finite TM2 and a polynomial step
bound. The later GameTheory compiler uses `Complexity.FP`; a bridge between
these exact encodings and runtime predicates remains to be proved.


-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- One instance word followed by one padded rational-grid point word. The
length prefix makes the boundary between the two payloads unambiguous. -/
def kuhnLabelQueryInputWord (instanceWord pointWord : List Bool) : List Bool :=
  lengthPrefixedNatBits instanceWord.length ++ instanceWord ++ pointWord

/-- Parse a framed instance word and leave the point word as the remainder. -/
def decodeKuhnLabelQueryInputWord? (bits : List Bool) :
    Option (List Bool × List Bool) := do
  let (length, rest) ← decodeLengthPrefixedNatPrefix bits
  if length ≤ rest.length then
    some (rest.take length, rest.drop length)
  else
    none

/-- The input framing recovers the exact instance/point pair. -/
theorem decodeKuhnLabelQueryInputWord?_encode
    (instanceWord pointWord : List Bool) :
    decodeKuhnLabelQueryInputWord?
      (kuhnLabelQueryInputWord instanceWord pointWord) =
        some (instanceWord, pointWord) := by
  simp [decodeKuhnLabelQueryInputWord?, kuhnLabelQueryInputWord,
    decodeLengthPrefixedNatPrefix_append, List.append_assoc]

/-- Parse a fixed-width color field and reject out-of-range indices. -/
def kuhnLabelOutputFromList? (n : ℕ) (bits : List Bool) : Option (Fin n) :=
  (eolWordOfList? (Nat.size n) bits).bind kuhnNestedDimensionFromBits?

/-- A genuine color field decodes to exactly its original color. -/
theorem kuhnLabelOutputFromList?_encode {n : ℕ} (i : Fin n) :
    kuhnLabelOutputFromList? n
      (eolWordToList (kuhnNestedDimensionBits i)) = some i := by
  simp [kuhnLabelOutputFromList?, eolWordOfList?_toList,
    kuhnNestedDimensionFromBits?_encode]

/-- Exact rational query outputs for every encoded FE instance and every
top-grid point. This is semantic data and contains no runtime assertion. -/
structure UniformRationalGridQueryData
    (dim scale items : List Bool → ℕ)
    (v : ∀ input, Fin (dim input + 1) → Fin (items input) → ℚ)
    (rho eps lam M₀ gamma delta : List Bool → ℚ) where
  enoughItems : ∀ input, dim input + 1 ≤ items input
  queries : ∀ input,
    SpernerRationalGridQueryFamily (v input)
      (rho input) (eps input) (lam input) (M₀ input)
  support : ∀ input (p : Pt (dim input) (scale input)),
    0 < p.1 ((queries input).color (enoughItems input)
      (gamma input) (delta input) p)

/-- The one coherent nested coloring determined by exact FE query outputs.
The support field can eventually be discharged by the H/K margin theorem. -/
def UniformRationalGridQueryData.coloring
    {dim scale items : List Bool → ℕ}
    {v : ∀ input, Fin (dim input + 1) → Fin (items input) → ℚ}
    {rho eps lam M₀ gamma delta : List Bool → ℚ}
    (D : UniformRationalGridQueryData dim scale items v
      rho eps lam M₀ gamma delta) (input : List Bool) :
    KuhnNestedColoring (dim input) (scale input) :=
  (D.queries input).nestedColoring (D.enoughItems input)
    (gamma input) (delta input) (D.support input)

/-- The exact missing uniform label machine premise. Its agreement is
required for every encoded instance and every valid lattice point, while
`polytime` is a single machine over all instance/point pairs. A family of
fixed-dimension programs would not satisfy this field. -/
structure UniformRationalGridLabelOracle
    {dim scale items : List Bool → ℕ}
    {v : ∀ input, Fin (dim input + 1) → Fin (items input) → ℚ}
    {rho eps lam M₀ gamma delta : List Bool → ℚ}
    (D : UniformRationalGridQueryData dim scale items v
      rho eps lam M₀ gamma delta) where
  run : List Bool → List Bool
  polytime : Turing.TM2ComputableInPolyTime
    (fun l : List Bool => l) (fun l : List Bool => l) run
  agreement : ∀ input (p : Pt (dim input) (scale input)),
    run (kuhnLabelQueryInputWord input (kuhnTopPointQueryList p)) =
      eolWordToList (kuhnNestedDimensionBits
        ((D.queries input).color (D.enoughItems input)
          (gamma input) (delta input) p))

/-- On valid queries the machine returns exactly one fixed-width color
field. The machine's polynomial running time is a separate structure field. -/
theorem UniformRationalGridLabelOracle.agreement_length
    {dim scale items : List Bool → ℕ}
    {v : ∀ input, Fin (dim input + 1) → Fin (items input) → ℚ}
    {rho eps lam M₀ gamma delta : List Bool → ℚ}
    {D : UniformRationalGridQueryData dim scale items v
      rho eps lam M₀ gamma delta}
    (O : UniformRationalGridLabelOracle D)
    (input : List Bool) (p : Pt (dim input) (scale input)) :
    (O.run (kuhnLabelQueryInputWord input
      (kuhnTopPointQueryList p))).length = Nat.size (dim input + 1) := by
  rw [O.agreement input p]
  exact eolWordToList_length _

end FairDivision.FE
