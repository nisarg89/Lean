import BalancedEF1fPO.Proofs.Manuscript.Hardness.Replication.NormalizedSourceFromExistingRawPromised

/-!
# Fixed finite ratio invariant of the actual ordinary normalized producer

The native old source has one fixed integer alphabet scale T. Its entries and
row maxima are bounded naturals, so row normalization emits only a/b with
0 ≤ a,b ≤ 4*T. This stronger invariant is already true of the actual program;
it introduces no runtime recognizer and changes no algorithm or encoding.

The promise below carries ONE normalized canonical table witness together
with its alphabet membership. The chores worker can therefore use finite
canonical q ↦ q-2 lookup rather than implement arbitrary rational subtraction.
The zero-denominator value is included (its rational value is zero), matching
the existing zero-row normalization convention and avoiding a special case.
-/

set_option autoImplicit false
noncomputable section

namespace FEBlueprint.NormalizedSourceFromExisting

open FairDivision FairDivision.FE FairDivision.FE.Hardness
open FEBlueprint.CurrentExactHardness
open GameTheory.Complexity GameTheory.Complexity.Backend
open RawAgreement

/-- Compile-time finite rational alphabet; both map binders are explicitly
natural so no whole-list coercion changes the literal enumeration. -/
def ratioAlphabet (T : ℕ) : List ℚ :=
  (List.range (4 * T + 1)).flatMap fun a : ℕ =>
    (List.range (4 * T + 1)).map fun b : ℕ => (a : ℚ) / (b : ℚ)

theorem ratio_mem_alphabet (T a b : ℕ) (ha : a ≤ 4 * T) (hb : b ≤ 4 * T) :
    (a : ℚ) / (b : ℚ) ∈ ratioAlphabet T := by
  have haRange : a ∈ List.range (4 * T + 1) := List.mem_range.mpr (by omega)
  have hbRange : b ∈ List.range (4 * T + 1) := List.mem_range.mpr (by omega)
  unfold ratioAlphabet
  apply List.mem_flatMap.mpr
  refine ⟨a, haRange, ?_⟩
  exact List.mem_map_of_mem (f := fun b : ℕ => (a : ℚ) / (b : ℚ)) hbRange

/-- A single canonical normalized source witness includes its fixed alphabet.
Separate existential tables never need to be reconciled by a new parser. -/
def RatioSourceValid (T : ℕ) (input : List Bool) : Prop :=
  ∃ (n : ℕ) (_hn : 0 < n) (u : Fin n → Fin n → ℚ),
    Normalized u ∧ (∀ i g, u i g ∈ ratioAlphabet T) ∧ input = rationalInstanceBits u

/-- The modest extra invariant implies the previous source promise directly. -/
theorem RatioSourceValid.sourceValid {T : ℕ} {input : List Bool}
    (h : RatioSourceValid T input) : sourceValid input := by
  obtain ⟨n, hn, u, hNormalized, _, hWord⟩ := h
  exact ⟨n, hn, u, hNormalized, hWord⟩

/-- Already written bounded-natural and row-maximum theorems provide the
finite alphabet fact for every old valid canonical table, not just a chosen
hardness witness. The literal normalized table is unchanged. -/
theorem normalizedTable_mem_ratioAlphabet
    (T : ℕ) (ε : ℝ) {n : ℕ} (hn : 0 < n) (u : Fin n → Fin n → ℚ)
    (hValid : DivisiblePublicRelations.goodsValid T ε (rationalInstanceBits u)) :
    ∀ i g, normalizedTable hn u i g ∈ ratioAlphabet T := by
  obtain ⟨a, hBound, hTable⟩ := valid_goods_natural_representation T ε u hValid
  intro i g
  rw [← hTable, normalized_natural_entry hn a i g]
  exact ratio_mem_alphabet T (a i g) (naturalMaximum a i)
    (hBound i g) (naturalMaximum_le T a hBound i)

/-- The complete literal ordinary normalizer has this stronger output promise
on every valid old word. No runtime normalization or parser is assumed here. -/
theorem raw_normalization_ratio_valid
    (T : ℕ) (ε : ℝ) (input : List Bool)
    (hValid : DivisiblePublicRelations.goodsValid T ε input) :
    RatioSourceValid T (RawLoop.normalize T input) := by
  obtain ⟨n, hn, u, hInput, hu⟩ := valid_goods_table T ε input hValid
  have hValidTable : DivisiblePublicRelations.goodsValid T ε (rationalInstanceBits u) := by
    simpa only [hInput] using hValid
  refine ⟨n, hn, normalizedTable hn u, normalizedTable_normalized hn u hu,
    normalizedTable_mem_ratioAlphabet T ε hn u hValidTable, ?_⟩
  rw [hInput, raw_normalize_on_valid T ε hn u hValidTable]

/-- Exact producer invariant for the SAME reduction supplied by RawPromised. -/
theorem promised_raw_normalization_output_ratio_valid
    {R : List Bool → List Bool → Prop} (T : ℕ) (ε : ℝ) (f : Polynomial ℚ)
    (old : SearchReduction R (DivisiblePublicRelations.publicGoodsEF T ε))
    (old_valid : ∀ input,
      DivisiblePublicRelations.goodsValid T ε (old.instanceMap input))
    (hError : ∀ n, 0 < n → (delta f n : ℝ) ≤ ε) (input : List Bool) :
    RatioSourceValid T
      ((promised_raw_normalization_reduction T ε f old old_valid hError).instanceMap input) :=
  raw_normalization_ratio_valid T ε (old.instanceMap input) (old_valid input)

/-- Optional stronger view of the existing actual source, with its invariant
proved rather than demanded of a generic normalized-source algorithm. -/
structure FixedRatioPromisedRawSourceReduction (T : ℕ)
    (R : List Bool → List Bool → Prop) (f : Polynomial ℚ) where
  source : PromisedRawSourceReduction R f
  output_ratio_valid : ∀ input, RatioSourceValid T (source.reduction.instanceMap input)

/-- Same source map and decoder, enriched only by the actual invariant. -/
def fixed_ratio_raw_normalization_source
    {R : List Bool → List Bool → Prop} (T : ℕ) (ε : ℝ) (f : Polynomial ℚ)
    (old : SearchReduction R (DivisiblePublicRelations.publicGoodsEF T ε))
    (old_valid : ∀ input,
      DivisiblePublicRelations.goodsValid T ε (old.instanceMap input))
    (hError : ∀ n, 0 < n → (delta f n : ℝ) ≤ ε)
    (hPositive : ∀ n, 0 < n → 0 < delta f n)
    (hOne : ∀ n, 0 < n → delta f n ≤ 1) : FixedRatioPromisedRawSourceReduction T R f where
  source := promised_raw_normalization_source T ε f old old_valid hError hPositive hOne
  output_ratio_valid := promised_raw_normalization_output_ratio_valid T ε f old old_valid hError

/-- The chosen linear tolerance retains actual source, runtime and alphabet
invariant together. The old source and all-output validity remain explicit. -/
theorem exists_linear_fixed_ratio_raw_source
    {R : List Bool → List Bool → Prop} (T : ℕ) (ε : ℝ) (hε : 0 < ε)
    (old : SearchReduction R (DivisiblePublicRelations.publicGoodsEF T ε))
    (old_valid : ∀ input,
      DivisiblePublicRelations.goodsValid T ε (old.instanceMap input)) :
    ∃ c : ℚ, 0 ≤ c ∧ Nonempty
      (FixedRatioPromisedRawSourceReduction T R (Polynomial.X + Polynomial.C c)) := by
  obtain ⟨c, hc, hPositive, hOne, hError⟩ := exists_linear_source_tolerance ε hε
  exact ⟨c, hc, ⟨fixed_ratio_raw_normalization_source T ε
    (Polynomial.X + Polynomial.C c) old old_valid hError hPositive hOne⟩⟩

end FEBlueprint.NormalizedSourceFromExisting

#print axioms FEBlueprint.NormalizedSourceFromExisting.ratio_mem_alphabet
#print axioms FEBlueprint.NormalizedSourceFromExisting.normalizedTable_mem_ratioAlphabet
#print axioms FEBlueprint.NormalizedSourceFromExisting.raw_normalization_ratio_valid
#print axioms FEBlueprint.NormalizedSourceFromExisting.exists_linear_fixed_ratio_raw_source
