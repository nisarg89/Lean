import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerWordRelation
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerSolution
import Mathlib.Tactic

/-!
# Deterministic first-sign selection among good copies

The source decoder scans numbered copies in increasing order and keeps
only a copy that belongs to the good set and has the requested label.
For an invalid source assignment it falls back to copy zero. For a
valid source assignment, good-copy coverage proves the search always
succeeds, and the resulting `2N` points form a StrongSperner answer.
This definition uses no classical selection and is the semantic target
for the costed answer-side scan.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {N M K : ℕ}

/-- Scan copy indices from zero and return the first good copy with
the requested coordinate label, if there is one. -/
def StrongSpernerLabel.firstGoodSignCopy?
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (good : Finset (Fin K))
    (i : Fin N) (sign : Bool) : Option (Fin K) :=
  (List.finRange K).find? (fun k =>
    decide (k ∈ good ∧ S.label (points k) i = sign))

/-- A successful scan returns a member of the good set with the
requested sign. -/
theorem StrongSpernerLabel.firstGoodSignCopy?_sound
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (good : Finset (Fin K))
    (i : Fin N) (sign : Bool) (k : Fin K)
    (hfind : S.firstGoodSignCopy? points good i sign = some k) :
    k ∈ good ∧ S.label (points k) i = sign := by
  unfold StrongSpernerLabel.firstGoodSignCopy? at hfind
  have hpass := List.find?_some hfind
  simpa only [decide_eq_true_eq] using hpass

/-- The good-copy sign coverage makes the first-match scan total on
valid source assignments. -/
theorem StrongSpernerLabel.firstGoodSignCopy?_exists
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (good : Finset (Fin K))
    (hgood : S.GoodCopiesSolve points good)
    (i : Fin N) (sign : Bool) :
    ∃ k : Fin K,
      S.firstGoodSignCopy? points good i sign = some k := by
  cases hfind : S.firstGoodSignCopy? points good i sign with
  | some k => exact ⟨k, rfl⟩
  | none =>
      obtain ⟨k, hk, hlabel⟩ := hgood.2 i sign
      unfold StrongSpernerLabel.firstGoodSignCopy? at hfind
      have hfalse :=
        (List.find?_eq_none.mp hfind) k (List.mem_finRange k)
      simp [hk, hlabel] at hfalse

/-- Total first-match selector with copy zero as the explicit fallback
on invalid assignments. Valid assignments never use that fallback. -/
def StrongSpernerLabel.firstGoodSignCopy
    (S : StrongSpernerLabel N M)
    (hK : 0 < K)
    (points : Fin K → Fin N → Fin M)
    (good : Finset (Fin K))
    (i : Fin N) (sign : Bool) : Fin K :=
  (S.firstGoodSignCopy? points good i sign).getD ⟨0, hK⟩

/-- On a valid good-copy set, the total selector belongs to that set
and has the requested sign. -/
theorem StrongSpernerLabel.firstGoodSignCopy_valid
    (S : StrongSpernerLabel N M)
    (hK : 0 < K)
    (points : Fin K → Fin N → Fin M)
    (good : Finset (Fin K))
    (hgood : S.GoodCopiesSolve points good)
    (i : Fin N) (sign : Bool) :
    S.firstGoodSignCopy hK points good i sign ∈ good ∧
      S.label
        (points (S.firstGoodSignCopy hK points good i sign)) i =
          sign := by
  obtain ⟨k, hk⟩ :=
    S.firstGoodSignCopy?_exists points good hgood i sign
  simpa [StrongSpernerLabel.firstGoodSignCopy, hk] using
    S.firstGoodSignCopy?_sound points good i sign k hk

/-- The deterministic output has exactly one negative and one positive
point per coordinate. -/
def StrongSpernerLabel.goodCopyFirstSignPoints
    (S : StrongSpernerLabel N M)
    (hK : 0 < K)
    (points : Fin K → Fin N → Fin M)
    (good : Finset (Fin K)) :
    Fin (N + N) → Fin N → Fin M :=
  fun j => points
    (Fin.addCases
      (fun i => S.firstGoodSignCopy hK points good i false)
      (fun i => S.firstGoodSignCopy hK points good i true) j)

/-- The first-match output satisfies the paper's unit-cluster and
both-sign clauses whenever the good-copy premises hold. -/
theorem StrongSpernerLabel.goodCopyFirstSignPoints_solution
    (S : StrongSpernerLabel N M)
    (hK : 0 < K)
    (points : Fin K → Fin N → Fin M)
    (good : Finset (Fin K))
    (hgood : S.GoodCopiesSolve points good) :
    S.IsSolution
      (S.goodCopyFirstSignPoints hK points good) := by
  constructor
  · intro a b i
    let choose : Fin (N + N) → Fin K :=
      Fin.addCases
        (fun j => S.firstGoodSignCopy hK points good j false)
        (fun j => S.firstGoodSignCopy hK points good j true)
    have ha : choose a ∈ good := by
      refine Fin.addCases (motive := fun j => choose j ∈ good)
        ?_ ?_ a
      · intro j
        simpa only [choose, Fin.addCases_left] using
          (S.firstGoodSignCopy_valid hK points good hgood j false).1
      · intro j
        simpa only [choose, Fin.addCases_right] using
          (S.firstGoodSignCopy_valid hK points good hgood j true).1
    have hb : choose b ∈ good := by
      refine Fin.addCases (motive := fun j => choose j ∈ good)
        ?_ ?_ b
      · intro j
        simpa only [choose, Fin.addCases_left] using
          (S.firstGoodSignCopy_valid hK points good hgood j false).1
      · intro j
        simpa only [choose, Fin.addCases_right] using
          (S.firstGoodSignCopy_valid hK points good hgood j true).1
    exact hgood.1 (choose a) ha (choose b) hb i
  · intro i sign
    cases sign with
    | false =>
        refine ⟨Fin.castAdd N i, ?_⟩
        simpa only [StrongSpernerLabel.goodCopyFirstSignPoints,
          Fin.addCases_left] using
          (S.firstGoodSignCopy_valid hK points good
            hgood i false).2
    | true =>
        refine ⟨Fin.natAdd N i, ?_⟩
        simpa only [StrongSpernerLabel.goodCopyFirstSignPoints,
          Fin.addCases_right] using
          (S.firstGoodSignCopy_valid hK points good
            hgood i true).2

/-- The deterministic selection serializes as a valid fixed-size
StrongSperner answer word. -/
theorem StrongSpernerLabel.goodCopyFirstSignAnswerWord_sound
    (S : StrongSpernerLabel N M)
    (hK : 0 < K)
    (points : Fin K → Fin N → Fin M)
    (good : Finset (Fin K))
    (hgood : S.GoodCopiesSolve points good) :
    S.IsTwoSignAnswerWord
      (strongSpernerTwoSignAnswerBits
        (S.goodCopyFirstSignPoints hK points good)) := by
  exact S.twoSignAnswerWord_of_solution _
    (S.goodCopyFirstSignPoints_solution hK points good hgood)

end FairDivision.FE.Hardness
