module
public import GameTheoryComplexity.Backend.SearchReduction.Defs
public import GameTheoryComplexity.Backend.RawEndOfLineSemantics

/-! Existing class definitions only. Membership/normalization proofs remain
in GameTheoryComplexity.PPAD; they are not prerequisites for stating a goal. -/
@[expose] public section
namespace GameTheory.Complexity
open _root_.Complexity
open Backend

/-- Polynomially verified search problems reducing to standard End-of-Line. -/
def PPAD : Set (List Bool → List Bool → Prop) :=
  {R | R ∈ FNP ∧ Nonempty (SearchReduction R rawEndOfLineRelation)}

/-- Every PPAD problem reduces to a hard relation. -/
def PPADHard (R : List Bool → List Bool → Prop) : Prop :=
  ∀ T, T ∈ PPAD → Nonempty (SearchReduction T R)

/-- A complete relation belongs to PPAD and receives all of its search reductions. -/
def PPADComplete (R : List Bool → List Bool → Prop) : Prop :=
  R ∈ PPAD ∧ PPADHard R

end GameTheory.Complexity
