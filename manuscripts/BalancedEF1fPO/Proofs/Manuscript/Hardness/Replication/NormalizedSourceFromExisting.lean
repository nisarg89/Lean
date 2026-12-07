import BalancedEF1fPO.Proofs.Manuscript.Hardness.Replication.NormalizedSourceFromExistingScaling
import BalancedEF1fPO.Proofs.Shared.Hardness.DivisibleMarkets.HardnessDivisiblePublicRelationsCore

/-!
# A conditional bridge from the existing public fractional goods problem

The old `publicGoodsEF T ε` relation and current normalized matching source
share ordinary rational-matrix answers and exact PO against real fractional
competitors. The proof below normalizes each row by its maximum, cancels
positive row scales, and weakens a smaller multiplicative error to ε.

The previous public-goods hardness theorem is an explicit UNCLOSED child.
Costed ordinary-codec normalization and fallback decoding are separate exact
children. This file constructs the actual SearchReduction; no field assumes
the desired normalized-source hardness or the final indivisible hardness.

Using the totalized public relation is necessary: the older partial `goodsEF`
relation has no answers on invalid words and cannot reduce to a total target
with empty fallback answers. The decoder retains the original input and
returns [] exactly when that original public promise is false.
-/

set_option autoImplicit false
noncomputable section

namespace FEBlueprint.NormalizedSourceFromExisting

open FairDivision FairDivision.FE FairDivision.FE.Hardness
open FEBlueprint.CurrentExactHardness
open GameTheory.Complexity GameTheory.Complexity.Backend
open FairDivision.Optimization.PromiseTotalization

/-- The finite input promise already implies a canonical positive square
nonnegative rational table. The parser comparison is a codec bridge; the
old totality owner's equivalent shape helper is private to that module. -/
theorem valid_goods_table (T : ℕ) (ε : ℝ) (input : List Bool)
    (hValid : DivisiblePublicRelations.goodsValid T ε input) :
    ∃ (n : ℕ) (hn : 0 < n) (u : Fin n → Fin n → ℚ),
      input = rationalInstanceBits u ∧ (∀ i g, 0 ≤ u i g) := by
  obtain ⟨n, m, hn, _, v, hWord, hRange, _⟩ := hValid.2.2.1
  obtain ⟨k, _, w, hSquare⟩ := hValid.2.2.2
  have hCode : rationalInstanceBits (fun i g => (v i g : ℚ)) =
      rationalInstanceBits w := hWord.symm.trans hSquare
  have hLeft : decodeRationalInstancePrefix (rationalInstanceBits (fun i g => (v i g : ℚ))) =
      some (⟨n, m, ((fun i g => (v i g : ℚ)), [])⟩ : RationalDecodedInstance) := by
    simpa only [List.append_nil] using
      decodeRationalInstancePrefix_append (fun i g => (v i g : ℚ)) []
  have hRight : decodeRationalInstancePrefix (rationalInstanceBits w) =
      some (⟨k, k, (w, [])⟩ : RationalDecodedInstance) := by
    simpa only [List.append_nil] using decodeRationalInstancePrefix_append w []
  have hParsed : (⟨n, m, ((fun i g => (v i g : ℚ)), [])⟩ : RationalDecodedInstance) =
      ⟨k, k, (w, [])⟩ := by
    apply Option.some.inj
    rw [← hLeft, hCode, hRight]
  have hnEq : n = k := congrArg (fun a : RationalDecodedInstance => a.1) hParsed
  have hmEq : m = k := congrArg (fun a : RationalDecodedInstance => a.2.1) hParsed
  subst k
  subst m
  refine ⟨n, hn, (fun i g => (v i g : ℚ)), hWord, ?_⟩
  intro i g
  have hv : (0 : ℤ) ≤ v i g :=
    (by positivity : (0 : ℤ) ≤ ((2 * T : ℕ) : ℤ)).trans (hRange i g).1
  change (0 : ℚ) ≤ (v i g : ℚ)
  exact_mod_cast hv

/-- Canonical table words determine the market in an accepted source answer;
the alternative malformed-input branch is unavailable on a normalized table. -/
theorem source_answer_on_normalized_table (f : Polynomial ℚ) {n : ℕ}
    (hn : 0 < n) (u : Fin n → Fin n → ℚ) (hu : Normalized u)
    (answer : List Bool) (hAnswer : sourceRelation f (rationalInstanceBits u) answer) :
    ∃ x : Fin n → Fin n → ℚ, answer = rationalInstanceBits x ∧ SourceAnswer f u x := by
  rcases hAnswer with ⟨hInvalid, _⟩ | ⟨k, hk, v, hv, hWord, x, hx, hProperties⟩
  · exact False.elim (hInvalid ⟨n, hn, u, hu, rfl⟩)
  · have hLeft : decodeRationalInstancePrefix (rationalInstanceBits u) =
        some (⟨n, n, (u, [])⟩ : RationalDecodedInstance) := by
      simpa only [List.append_nil] using decodeRationalInstancePrefix_append u []
    have hRight : decodeRationalInstancePrefix (rationalInstanceBits v) =
        some (⟨k, k, (v, [])⟩ : RationalDecodedInstance) := by
      simpa only [List.append_nil] using decodeRationalInstancePrefix_append v []
    have hParsed : (⟨n, n, (u, [])⟩ : RationalDecodedInstance) = ⟨k, k, (v, [])⟩ := by
      apply Option.some.inj
      rw [← hLeft, hWord, hRight]
    have hnEq : n = k := congrArg (fun a : RationalDecodedInstance => a.1) hParsed
    subst k
    have hInner : (⟨n, (u, [])⟩ : Σ m : ℕ, (Fin n → Fin m → ℚ) × List Bool) =
        ⟨n, (v, [])⟩ := eq_of_heq (Sigma.mk.inj hParsed).2
    have hPair : (u, ([] : List Bool)) = (v, []) := eq_of_heq (Sigma.mk.inj hInner).2
    have hTable : u = v := congrArg Prod.fst hPair
    subst v
    exact ⟨x, hx, hProperties⟩

/-- A normalized smaller-error answer is an exact original-value PO matching
and satisfies the older native multiplicative goods condition. -/
theorem normalized_answer_original (f : Polynomial ℚ) (ε : ℝ) {n : ℕ}
    (hn : 0 < n) (u x : Fin n → Fin n → ℚ)
    (hu : ∀ i g, 0 ≤ u i g) (hError : (delta f n : ℝ) ≤ ε)
    (hAnswer : SourceAnswer f (normalizedTable hn u) x) :
    IsMatchingPO (fun i g => (u i g : ℝ)) (fun i g => (x i g : ℝ)) ∧
      DivisiblePublicRelations.fair false ε
        (fun i g => (u i g : ℝ)) (fun i g => (x i g : ℝ)) := by
  rcases hAnswer with ⟨hPO, hEF⟩
  have hc : ∀ i, (0 : ℝ) < (rowScale hn u i : ℝ) := by
    intro i
    exact_mod_cast rowScale_pos hn u hu i
  have hTable : (fun i g => (normalizedTable hn u i g : ℝ)) =
      (fun i g => (rowScale hn u i : ℝ) * (u i g : ℝ)) := by
    funext i g
    simp only [normalizedTable, Rat.cast_mul]
  rw [hTable] at hPO hEF
  have hOriginalPO := (matchingPO_rowScale_iff _ _ _ hc).mp hPO
  refine ⟨hOriginalPO, ?_⟩
  change ∀ i j, crossValue (fun a g => (u a g : ℝ)) (fun a g => (x a g : ℝ)) i j ≤
    (1 + ε) * crossValue (fun a g => (u a g : ℝ)) (fun a g => (x a g : ℝ)) i i
  intro i j
  have hSmaller := multiplicativeEF_of_rowScale
    (fun a g => (u a g : ℝ)) (fun a g => (x a g : ℝ))
    (fun a => (rowScale hn u a : ℝ)) hc (delta f n : ℝ) hEF i j
  have hOwn : 0 ≤ crossValue (fun a g => (u a g : ℝ)) (fun a g => (x a g : ℝ)) i i := by
    apply Finset.sum_nonneg
    intro g _
    exact mul_nonneg (hOriginalPO.1.1 i g) (by
      change (0 : ℝ) ≤ (u i g : ℝ)
      exact_mod_cast hu i g)
  have hBound := mul_le_mul_of_nonneg_right hError hOwn
  nlinarith only [hSmaller, hBound]

/-- The exact immediate computational children. Normalization is literal
row-maximum scaling on valid ordinary tables. The decoder returns the same
rational matching word on a valid old source and [] otherwise. Their FP
proofs use the existing Complexitylib machine class. -/
structure NormalizationPrograms (T : ℕ) (ε : ℝ) where
  instanceMap : List Bool → List Bool
  instanceMap_mem_FP : instanceMap ∈ _root_.Complexity.FP
  instance_on_table : ∀ (n : ℕ) (hn : 0 < n) (u : Fin n → Fin n → ℚ),
    (∀ i g, 0 ≤ u i g) → DivisiblePublicRelations.goodsValid T ε (rationalInstanceBits u) →
    instanceMap (rationalInstanceBits u) = rationalInstanceBits (normalizedTable hn u)
  decode : (Fin 2 → List Bool) → List Bool
  decode_mem_FPn : _root_.Complexity.Cobham.FPn decode
  decode_valid : ∀ input answer, DivisiblePublicRelations.goodsValid T ε input →
    decode ![input, answer] = answer
  decode_invalid : ∀ input answer, ¬ DivisiblePublicRelations.goodsValid T ε input →
    decode ![input, answer] = []

/-- Actual every-answer polynomial reduction from the old totalized goods
problem, with no old hardness assumption needed for its correctness. -/
def normalizationReduction (T : ℕ) (ε : ℝ) (f : Polynomial ℚ)
    (hError : ∀ n, 0 < n → (delta f n : ℝ) ≤ ε)
    (programs : NormalizationPrograms T ε) :
    SearchReduction (DivisiblePublicRelations.publicGoodsEF T ε) (sourceRelation f) where
  instanceMap := programs.instanceMap
  instanceMap_mem_FP := programs.instanceMap_mem_FP
  decode := programs.decode
  decode_mem_FPn := programs.decode_mem_FPn
  sound := by
    intro input answer hTarget
    change (DivisiblePublicRelations.goodsValid T ε input ∧
      DivisiblePublicRelations.goodsEF T ε input (programs.decode ![input, answer])) ∨
      (¬ DivisiblePublicRelations.goodsValid T ε input ∧ programs.decode ![input, answer] = [])
    by_cases hValid : DivisiblePublicRelations.goodsValid T ε input
    · obtain ⟨n, hn, u, hInput, hu⟩ := valid_goods_table T ε input hValid
      have hValidTable : DivisiblePublicRelations.goodsValid T ε (rationalInstanceBits u) := by
        simpa only [hInput] using hValid
      have hMap := programs.instance_on_table n hn u hu hValidTable
      have hAccepted : sourceRelation f (rationalInstanceBits (normalizedTable hn u)) answer := by
        rw [← hMap, ← hInput]
        exact hTarget
      obtain ⟨x, hWord, hProperties⟩ := source_answer_on_normalized_table f hn
        (normalizedTable hn u) (normalizedTable_normalized hn u hu) answer hAccepted
      obtain ⟨hPO, hEF⟩ := normalized_answer_original f ε hn u x hu (hError n hn) hProperties
      refine Or.inl ⟨hValid, hValid.2.2.1, ?_⟩
      rw [programs.decode_valid input answer hValid, hInput]
      exact (DivisiblePublicRelations.accepted_on_table hn u false ε answer).mpr
        ⟨x, hWord, hPO, hEF⟩
    · exact Or.inr ⟨hValid, programs.decode_invalid input answer hValid⟩

/-- The older source's hardness remains the explicit unclosed external
child. Composing its reductions with the actual normalization reduction
produces the desired current normalized-source hardness. -/
theorem normalized_source_from_old_public_goods
    (T : ℕ) (ε : ℝ) (f : Polynomial ℚ)
    (oldHardness : PPADHard (DivisiblePublicRelations.publicGoodsEF T ε))
    (hPositive : ∀ n, 0 < n → 0 < delta f n)
    (hOne : ∀ n, 0 < n → delta f n ≤ 1)
    (hError : ∀ n, 0 < n → (delta f n : ℝ) ≤ ε)
    (programs : NormalizationPrograms T ε) : NormalizedSourceHardness f where
  delta_pos := hPositive
  delta_le_one := hOne
  hard := by
    intro R hR
    obtain ⟨upstream⟩ := oldHardness R hR
    exact ⟨upstream.trans (normalizationReduction T ε f hError programs)⟩

end FEBlueprint.NormalizedSourceFromExisting

#print axioms FEBlueprint.NormalizedSourceFromExisting.valid_goods_table
#print axioms FEBlueprint.NormalizedSourceFromExisting.source_answer_on_normalized_table
#print axioms FEBlueprint.NormalizedSourceFromExisting.normalized_answer_original
#print axioms FEBlueprint.NormalizedSourceFromExisting.normalizationReduction
#print axioms FEBlueprint.NormalizedSourceFromExisting.normalized_source_from_old_public_goods
