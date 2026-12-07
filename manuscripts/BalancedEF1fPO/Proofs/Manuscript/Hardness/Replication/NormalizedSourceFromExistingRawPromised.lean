import BalancedEF1fPO.Proofs.Manuscript.Hardness.Replication.NormalizedSourceFromExistingOrdinaryAgreement
import BalancedEF1fPO.Proofs.Manuscript.Hardness.Replication.NormalizedSourceFromExistingTolerance

/-!
# Direct promised ordinary-word normalization

The actual old source ALWAYS produces a valid goods table. Normalize its
ordinary word directly with RawLoop.normalize and use the SAME old answer
decoder. The resulting concrete SearchReduction retains an explicit output
promise on every original input word. Replication can consume that promise
without recognizing arbitrary sourceValid words at runtime.

No grouped packet, TableCodecServices, shared reader/writer, or source-validity
FP predicate is used or assumed in this active parent. The old reduction and
its all-output validity remain explicit unclosed external children.
-/

set_option autoImplicit false
noncomputable section

namespace FEBlueprint.NormalizedSourceFromExisting

open FairDivision FairDivision.FE FairDivision.FE.Hardness
open FEBlueprint.CurrentExactHardness
open GameTheory.Complexity GameTheory.Complexity.Backend

/-- Preserve the actual costed source program and all-original-word promise
along with the chosen tolerance. This data is stronger than a bare hardness
statement and is what the direct replication/decoder parent consumes. -/
structure PromisedRawSourceReduction (R : List Bool → List Bool → Prop)
    (f : Polynomial ℚ) where
  reduction : SearchReduction R (sourceRelation f)
  output_valid : ∀ input, sourceValid (reduction.instanceMap input)
  delta_pos : ∀ n, 0 < n → 0 < delta f n
  delta_le_one : ∀ n, 0 < n → delta f n ≤ 1

/-- Normalize the actual old promised producer in the ordinary codec; the
returned rational matching is passed directly to its unchanged old decoder. -/
def promised_raw_normalization_reduction
    {R : List Bool → List Bool → Prop} (T : ℕ) (ε : ℝ) (f : Polynomial ℚ)
    (old : SearchReduction R (DivisiblePublicRelations.publicGoodsEF T ε))
    (old_valid : ∀ input,
      DivisiblePublicRelations.goodsValid T ε (old.instanceMap input))
    (hError : ∀ n, 0 < n → (delta f n : ℝ) ≤ ε) :
    SearchReduction R (sourceRelation f) where
  instanceMap := RawLoop.normalize T ∘ old.instanceMap
  instanceMap_mem_FP := Complexity.mem_FP_comp old.instanceMap_mem_FP (RawLoop.normalize_FP T)
  decode := old.decode
  decode_mem_FPn := old.decode_mem_FPn
  sound := by
    intro input answer hTarget
    have hValid := old_valid input
    obtain ⟨n, hn, u, hInput, hu⟩ := valid_goods_table T ε (old.instanceMap input) hValid
    have hValidTable : DivisiblePublicRelations.goodsValid T ε (rationalInstanceBits u) := by
      simpa only [hInput] using hValid
    have hMap := raw_normalize_on_valid T ε hn u hValidTable
    have hAccepted : sourceRelation f (rationalInstanceBits (normalizedTable hn u)) answer := by
      change sourceRelation f (RawLoop.normalize T (old.instanceMap input)) answer at hTarget
      rw [hInput, hMap] at hTarget
      exact hTarget
    obtain ⟨x, hWord, hProperties⟩ := source_answer_on_normalized_table f hn
      (normalizedTable hn u) (normalizedTable_normalized hn u hu) answer hAccepted
    obtain ⟨hPO, hEF⟩ := normalized_answer_original f ε hn u x hu (hError n hn) hProperties
    apply old.sound input answer
    change (DivisiblePublicRelations.goodsValid T ε (old.instanceMap input) ∧
      DivisiblePublicRelations.goodsEF T ε (old.instanceMap input) answer) ∨
      (¬ DivisiblePublicRelations.goodsValid T ε (old.instanceMap input) ∧ answer = [])
    refine Or.inl ⟨hValid, hValid.2.2.1, ?_⟩
    rw [hInput]
    exact (DivisiblePublicRelations.accepted_on_table hn u false ε answer).mpr
      ⟨x, hWord, hPO, hEF⟩

/-- All original words, including malformed original EOL words, are mapped
to genuinely valid normalized tables by this actual composed source. -/
theorem promised_raw_normalization_output_valid
    {R : List Bool → List Bool → Prop} (T : ℕ) (ε : ℝ) (f : Polynomial ℚ)
    (old : SearchReduction R (DivisiblePublicRelations.publicGoodsEF T ε))
    (old_valid : ∀ input,
      DivisiblePublicRelations.goodsValid T ε (old.instanceMap input))
    (hError : ∀ n, 0 < n → (delta f n : ℝ) ≤ ε) (input : List Bool) :
    sourceValid ((promised_raw_normalization_reduction T ε f old old_valid hError).instanceMap input) := by
  have hValid := old_valid input
  obtain ⟨n, hn, u, hInput, hu⟩ := valid_goods_table T ε (old.instanceMap input) hValid
  have hValidTable : DivisiblePublicRelations.goodsValid T ε (rationalInstanceBits u) := by
    simpa only [hInput] using hValid
  change sourceValid (RawLoop.normalize T (old.instanceMap input))
  rw [hInput, raw_normalize_on_valid T ε hn u hValidTable]
  exact ⟨n, hn, normalizedTable hn u, normalizedTable_normalized hn u hu, rfl⟩

/-- Concrete actual reduction plus its output promise, with the quantitative
facts of any chosen sufficient tolerance supplied separately. -/
def promised_raw_normalization_source
    {R : List Bool → List Bool → Prop} (T : ℕ) (ε : ℝ) (f : Polynomial ℚ)
    (old : SearchReduction R (DivisiblePublicRelations.publicGoodsEF T ε))
    (old_valid : ∀ input,
      DivisiblePublicRelations.goodsValid T ε (old.instanceMap input))
    (hError : ∀ n, 0 < n → (delta f n : ℝ) ≤ ε)
    (hPositive : ∀ n, 0 < n → 0 < delta f n)
    (hOne : ∀ n, 0 < n → delta f n ≤ 1) : PromisedRawSourceReduction R f where
  reduction := promised_raw_normalization_reduction T ε f old old_valid hError
  output_valid := promised_raw_normalization_output_valid T ε f old old_valid hError
  delta_pos := hPositive
  delta_le_one := hOne

/-- Choose the same linear tolerance already sufficient for normalization,
while retaining the ACTUAL reduction and its all-output promise as data. -/
theorem exists_linear_promised_raw_source
    {R : List Bool → List Bool → Prop} (T : ℕ) (ε : ℝ) (hε : 0 < ε)
    (old : SearchReduction R (DivisiblePublicRelations.publicGoodsEF T ε))
    (old_valid : ∀ input,
      DivisiblePublicRelations.goodsValid T ε (old.instanceMap input)) :
    ∃ c : ℚ, 0 ≤ c ∧ Nonempty (PromisedRawSourceReduction R (Polynomial.X + Polynomial.C c)) := by
  obtain ⟨c, hc, hPositive, hOne, hError⟩ := exists_linear_source_tolerance ε hε
  exact ⟨c, hc, ⟨promised_raw_normalization_source T ε
    (Polynomial.X + Polynomial.C c) old old_valid hError hPositive hOne⟩⟩

/-- A hardness view is available when needed, without discarding the concrete
source and promise needed by subsequent costed replication. -/
theorem PromisedRawSourceReduction.hardness
    {R : List Bool → List Bool → Prop} {f : Polynomial ℚ}
    (source : PromisedRawSourceReduction R f) (upstream : PPADHard R) :
    NormalizedSourceHardness f := by
  refine ⟨source.delta_pos, source.delta_le_one, ?_⟩
  intro S hS
  obtain ⟨r⟩ := upstream S hS
  exact ⟨r.trans source.reduction⟩

end FEBlueprint.NormalizedSourceFromExisting

#print axioms FEBlueprint.NormalizedSourceFromExisting.promised_raw_normalization_reduction
#print axioms FEBlueprint.NormalizedSourceFromExisting.promised_raw_normalization_output_valid
#print axioms FEBlueprint.NormalizedSourceFromExisting.exists_linear_promised_raw_source
#print axioms FEBlueprint.NormalizedSourceFromExisting.PromisedRawSourceReduction.hardness
