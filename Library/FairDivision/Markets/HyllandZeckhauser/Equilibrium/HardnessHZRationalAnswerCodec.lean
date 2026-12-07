import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRestrictedHZ
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessSourceClassPromises
import FairDivision.Computation.Optimization.Convexity.PromiseTotalization
import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZGridWitnessCodec
import ArithmeticPrograms.Rational.RationalTableReconstruction
import Mathlib.Tactic

/-!
# The existing HZ answer codec for arbitrary rational coordinates

The grid decoder already reads arbitrary canonical rational entries. Its
round-trip law therefore applies to the actual exact-LP answer as well as
to the downward-rounded existence witness. No change to the public
answer format is needed.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

def rationalHZAnswerBits {A : ℕ}
    (x : Fin A → Fin A → ℚ) (p : Fin A → ℚ) : List Bool :=
  FairDivision.FE.rationalTableBits x ++
    FairDivision.FE.rationalEntriesBits (List.ofFn p)

theorem decodeHZGridWitnessBits_rationalAnswer {A : ℕ}
    (x : Fin A → Fin A → ℚ) (p : Fin A → ℚ) :
    decodeHZGridWitnessBits A (rationalHZAnswerBits x p) =
      some (FairDivision.FE.rationalTableEntries x, List.ofFn p) := by
  unfold decodeHZGridWitnessBits rationalHZAnswerBits
  rw [FairDivision.FE.decodeRationalTableEntries_append]
  have hLen : (List.ofFn p).length = A := by simp
  have hDecodePrices : FairDivision.FE.decodeRationalEntries A
      (FairDivision.FE.rationalEntriesBits (List.ofFn p)) =
        some (List.ofFn p, []) := by
    simpa only [hLen, List.append_nil] using
      FairDivision.FE.decodeRationalEntries_append (List.ofFn p) []
  change (FairDivision.FE.decodeRationalEntries A
      (FairDivision.FE.rationalEntriesBits (List.ofFn p))).bind
      (fun priceTail => if priceTail.2.isEmpty then
        some (FairDivision.FE.rationalTableEntries x, priceTail.1) else none) = _
  rw [hDecodePrices]
  rfl

/-- Literal row-major rationals followed by the literal price vector are
exactly the coordinates recovered by the existing public answer parser. -/
theorem decodeHZGridWitnessRational_rationalAnswer {A : ℕ}
    (x : Fin A → Fin A → ℚ) (p : Fin A → ℚ) :
    decodeHZGridWitnessRational A (rationalHZAnswerBits x p) = some (x, p) := by
  unfold decodeHZGridWitnessRational
  rw [decodeHZGridWitnessBits_rationalAnswer]
  change some (FairDivision.FE.tableOfEntries A A
      (FairDivision.FE.rationalTableEntries x),
      fun g : Fin A => (List.ofFn p).getD g.val 0) = _
  apply congrArg some
  apply Prod.ext
  · exact FairDivision.FE.tableOfEntries_rationalTableEntries x
  · funext g
    change (List.ofFn p).getD g.val (0 : ℚ) = p g
    rw [List.getD_eq_getElem (List.ofFn p) (0 : ℚ)
      (n := g.val) (by simpa only [List.length_ofFn] using g.isLt)]
    simp

/-- The finite special-market promise for the FE restricted-HZ source. -/
def RestrictedHZThreeValuePromise {A : ℕ}
    (u : Fin A → Fin A → ℚ) : Prop :=
  0 < A ∧
  (∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1) ∧
  SourceClassCovered (fun i g => (u i g : ℝ)) ∧
  (∀ i, ∃ g, u i g = 1) ∧
  (∃ g₀, ∀ i, u i g₀ = 0)

/-- A rational answer to one already decoded square source market. -/
def IsRestrictedHZAnswerWordFor {A : ℕ} (ζ : ℚ)
    (u : Fin A → Fin A → ℚ) (answer : List Bool) : Prop :=
  ∃ (x : Fin A → Fin A → ℚ) (p : Fin A → ℚ),
    decodeHZGridWitnessRational A answer = some (x, p) ∧
    IsRestrictedApproxHZRational (ζ : ℝ)
      (fun i g => (u i g : ℝ)) x p

/-- The exact Boolean-word search relation, with explicit source promises.
Malformed or unpromised input words have no accepted answers. -/
def restrictedHZThreeValueWordRelation (ζ : ℚ)
    (instanceWord answerWord : List Bool) : Prop :=
  ∃ (A : ℕ) (u : Fin A → Fin A → ℚ),
    FairDivision.FE.decodeRationalInstancePrefix instanceWord =
      some ⟨A, A, (u, [])⟩ ∧
    RestrictedHZThreeValuePromise u ∧
    IsRestrictedHZAnswerWordFor ζ u answerWord

/-- Every promised valuation entry lies in the source's unit interval. -/
theorem restrictedHZThreeValuePromise_unit_interval {A : ℕ}
    {u : Fin A → Fin A → ℚ}
    (h : RestrictedHZThreeValuePromise u) :
    ∀ i g, 0 ≤ (u i g : ℝ) ∧ (u i g : ℝ) ≤ 1 := by
  intro i g
  rcases h.2.1 i g with hzero | hhalf | hone
  · simp [hzero]
  · norm_num [hhalf]
  · simp [hone]

/-- The finite source promise supplies a real-valued unit option for every
buyer and an actually zero-valued balancing good. -/
theorem restrictedHZThreeValuePromise_options {A : ℕ}
    {u : Fin A → Fin A → ℚ}
    (h : RestrictedHZThreeValuePromise u) :
    (∀ i, ∃ g, (u i g : ℝ) = 1) ∧
      (∃ g₀, ∀ i, (u i g₀ : ℝ) = 0) := by
  constructor
  · intro i
    obtain ⟨g, hg⟩ := h.2.2.2.1 i
    exact ⟨g, by exact_mod_cast hg⟩
  · obtain ⟨g₀, hg₀⟩ := h.2.2.2.2
    exact ⟨g₀, fun i => by exact_mod_cast hg₀ i⟩

/-- Every accepted answer for a canonical promised input is an actual
restricted-HZ rational answer for that input. The claim ranges over all
accepted answer words, as required by a search reduction's soundness law. -/
theorem restrictedHZThreeValueWordRelation_answer_of_canonical
    {A : ℕ} (ζ : ℚ) (u : Fin A → Fin A → ℚ)
    (answerWord : List Bool)
    (hanswer : restrictedHZThreeValueWordRelation ζ
      (FairDivision.FE.rationalInstanceBits u) answerWord) :
    ∃ (x : Fin A → Fin A → ℚ) (p : Fin A → ℚ),
      decodeHZGridWitnessRational A answerWord = some (x, p) ∧
      IsRestrictedApproxHZRational (ζ : ℝ)
        (fun i g => (u i g : ℝ)) x p := by
  obtain ⟨B, v, hparse, _, x, p, hdecode, hHZ⟩ := hanswer
  have hcanonical :
      FairDivision.FE.decodeRationalInstancePrefix
        (FairDivision.FE.rationalInstanceBits u) =
          some ⟨A, A, (u, [])⟩ := by
    simpa using
      (FairDivision.FE.decodeRationalInstancePrefix_append u [])
  rw [hcanonical] at hparse
  have hsame :
      (⟨A, A, (u, [])⟩ : FairDivision.FE.RationalDecodedInstance) =
        ⟨B, B, (v, [])⟩ := Option.some.inj hparse
  cases hsame
  exact ⟨x, p, hdecode, hHZ⟩

/-- The public input promise: a positive approximation gap and an exactly
consumed square rational instance satisfying the manuscript's restrictions.
The decoder may accept noncanonical fields; validity is not restricted to
one chosen binary spelling of a valuation table. -/
def restrictedHZThreeValueWordValid (ζ : ℚ) (instanceWord : List Bool) : Prop :=
  0 < ζ ∧ ∃ (A : ℕ) (u : Fin A → Fin A → ℚ),
    FairDivision.FE.decodeRationalInstancePrefix instanceWord =
      some ⟨A, A, (u, [])⟩ ∧ RestrictedHZThreeValuePromise u

/-- Public total search relation. The original partial relation is retained
verbatim on promised inputs; only invalid inputs use the empty dummy answer. -/
def restrictedHZThreeValuePublicRelation (ζ : ℚ) : List Bool → List Bool → Prop :=
  FairDivision.Optimization.PromiseTotalization.totalize
    (restrictedHZThreeValueWordValid ζ) (restrictedHZThreeValueWordRelation ζ)

theorem restrictedHZThreeValueWordValid_canonical {A : ℕ}
    (ζ : ℚ) (hζ : 0 < ζ) (u : Fin A → Fin A → ℚ)
    (hPromise : RestrictedHZThreeValuePromise u) :
    restrictedHZThreeValueWordValid ζ (FairDivision.FE.rationalInstanceBits u) := by
  refine ⟨hζ, A, u, ?_, hPromise⟩
  simpa using (FairDivision.FE.decodeRationalInstancePrefix_append u [])

/-- On the actual promise, totalization neither adds nor removes answers. -/
theorem restrictedHZThreeValuePublicRelation_on_valid
    {ζ : ℚ} {input answer : List Bool}
    (hValid : restrictedHZThreeValueWordValid ζ input) :
    restrictedHZThreeValuePublicRelation ζ input answer ↔
      restrictedHZThreeValueWordRelation ζ input answer :=
  FairDivision.Optimization.PromiseTotalization.on_valid hValid

/-- Exact human-review boundary on canonical promised markets: the public
relation accepts precisely the intended rational approximate HZ answers. -/
theorem restrictedHZThreeValuePublicRelation_on_canonical {A : ℕ}
    (ζ : ℚ) (hζ : 0 < ζ) (u : Fin A → Fin A → ℚ)
    (hPromise : RestrictedHZThreeValuePromise u) (answer : List Bool) :
    restrictedHZThreeValuePublicRelation ζ
      (FairDivision.FE.rationalInstanceBits u) answer ↔
      IsRestrictedHZAnswerWordFor ζ u answer := by
  rw [restrictedHZThreeValuePublicRelation_on_valid
    (restrictedHZThreeValueWordValid_canonical ζ hζ u hPromise)]
  constructor
  · exact restrictedHZThreeValueWordRelation_answer_of_canonical ζ u answer
  · intro hAnswer
    refine ⟨A, u, ?_, hPromise, hAnswer⟩
    simpa using (FairDivision.FE.decodeRationalInstancePrefix_append u [])

end FairDivision.FE.Hardness
