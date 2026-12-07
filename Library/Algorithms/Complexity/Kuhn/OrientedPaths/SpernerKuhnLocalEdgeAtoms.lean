import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnLocalCandidatePointer
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedWord
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnSignedComparisonDecision

/-!
# Constructive equality and oriented-door atoms for local edge decisions

A recursive Kuhn state has an injective fixed-width Boolean encoding, so
state equality can be tested by comparing words without deciding equality of
proof-carrying `Cell` structures. The two door predicates use the already
compiled direct color-comparison scans. Exact Boolean directed-edge tests
will combine these atoms with the finite neighbor and face-lift decoders.
The module and its focused axiom audit compile.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Constructive equality test for nested Kuhn states via canonical words. -/
def kuhnStateWordEqBool {n q : ℕ}
    (s t : KuhnRecursiveState n q) : Bool :=
  decide (kuhnRecursiveStateWord s = kuhnRecursiveStateWord t)

/-- The word equality test is exact, including the external source. -/
theorem kuhnStateWordEqBool_eq_true_iff {n q : ℕ}
    (s t : KuhnRecursiveState n q) :
    kuhnStateWordEqBool s t = true ↔ s = t := by
  simp only [kuhnStateWordEqBool, decide_eq_true_eq]
  exact ⟨fun h => kuhnRecursiveStateWord_injective h,
    fun h => congrArg kuhnRecursiveStateWord h⟩

/-- Boolean existence of a positive ordinary door, using pairwise color
comparisons rather than a determinant. -/
def KuhnNestedColoring.positiveDoorBool {n q : ℕ}
    (C : KuhnNestedColoring n q) (j : Fin n)
    (c : Cell (j.val + 1) q) : Bool :=
  (kuhnPositiveDoorComparison? (C.color j).color c).isSome

/-- The positive scan is exact for the raw signed port relation. -/
theorem KuhnNestedColoring.positiveDoorBool_eq_true_iff {n q : ℕ}
    (C : KuhnNestedColoring n q) (j : Fin n)
    (c : Cell (j.val + 1) q) :
    C.positiveDoorBool j c = true ↔
      ∃ m : Fin (j.val + 2), 0 < C.rawSignedPort ⟨j, (c, m)⟩ := by
  constructor
  · intro h
    unfold KuhnNestedColoring.positiveDoorBool at h
    rw [kuhnPositiveDoorComparison?_eq] at h
    cases hfind : kuhnPositiveDoor? (C.color j).color c with
    | none => simp [hfind] at h
    | some m =>
        exact ⟨m, kuhnPositiveDoor?_sound (C.color j).color c m hfind⟩
  · rintro ⟨m, hm⟩
    change 0 < kuhnSignedFacet (C.color j).color c m at hm
    simp [KuhnNestedColoring.positiveDoorBool,
      kuhnPositiveDoorComparison?_eq,
      kuhnPositiveDoor?_of_positive (C.color j).color c m hm]

/-- Boolean existence of a negative ordinary door, using pairwise color
comparisons rather than a determinant. -/
def KuhnNestedColoring.negativeDoorBool {n q : ℕ}
    (C : KuhnNestedColoring n q) (j : Fin n)
    (c : Cell (j.val + 1) q) : Bool :=
  (kuhnNegativeDoorComparison? (C.color j).color c).isSome

/-- The negative scan is exact for the raw signed port relation. -/
theorem KuhnNestedColoring.negativeDoorBool_eq_true_iff {n q : ℕ}
    (C : KuhnNestedColoring n q) (j : Fin n)
    (c : Cell (j.val + 1) q) :
    C.negativeDoorBool j c = true ↔
      ∃ m : Fin (j.val + 2), C.rawSignedPort ⟨j, (c, m)⟩ < 0 := by
  constructor
  · intro h
    unfold KuhnNestedColoring.negativeDoorBool at h
    rw [kuhnNegativeDoorComparison?_eq] at h
    cases hfind : kuhnNegativeDoor? (C.color j).color c with
    | none => simp [hfind] at h
    | some m =>
        exact ⟨m, kuhnNegativeDoor?_sound (C.color j).color c m hfind⟩
  · rintro ⟨m, hm⟩
    change kuhnSignedFacet (C.color j).color c m < 0 at hm
    simp [KuhnNestedColoring.negativeDoorBool,
      kuhnNegativeDoorComparison?_eq,
      kuhnNegativeDoor?_of_negative (C.color j).color c m hm]

end FairDivision.FE
