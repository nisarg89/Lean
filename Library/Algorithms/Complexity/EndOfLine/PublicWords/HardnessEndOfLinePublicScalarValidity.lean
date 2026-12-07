import Algorithms.Complexity.EndOfLine.PublicWords.HardnessEndOfLinePublicSourceScoped
import Complexitylib.Circuits.Encoding.ToCircuit
import Mathlib.Tactic

/-!
# The public scalar validation algorithm has exactly upstream semantics

The FP syntax/forward-reference test accepts precisely a positive tagged,
nonempty, topologically well-formed raw circuit at the public input width.
No malformed public scalar is silently assigned a different mathematical
meaning: every rejected scalar evaluates to the upstream default false.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace PublicScalarValidity

open Complexity Complexity.CircuitCode
open GameTheory.Complexity.Backend
open PublicSourceReaders

abbrev Word := List Bool

private theorem drop_get_cons {α : Type} (xs : List α) (i : Fin xs.length) :
    xs.drop i.val = xs.get i :: xs.drop (i.val + 1) := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
      rcases i with ⟨i, hi⟩
      cases i with
      | zero => simp
      | succ i =>
          have hi' : i < xs.length := by simpa using hi
          simpa using ih ⟨i, hi'⟩

theorem count_of_scalarCode (z : Word) (raw : RawCircuit)
    (hCode : scalarCode z = true :: raw.encode) : PublicSourceReaders.count z = raw.length := by
  simp [PublicSourceReaders.count, rawCode, hCode, circuitUnaryPrefix_rawEncode_length]

theorem gateStream_of_scalarCode (z : Word) (raw : RawCircuit)
    (hCode : scalarCode z = true :: raw.encode) (i : ℕ) :
    gateStream (pair z (List.replicate i true)) = (raw.drop i).flatMap RawGate.encode := by
  simp only [gateStream, pairFst_pair, pairSnd_pair, rawBody, rawCode, hCode, List.tail_cons,
    RawCircuit.encode, circuitUnaryRest_encode, indexedSuffix, List.length_replicate]
  exact gateRest_iterate_encode raw i

/-- Every raw field is read at its exact ordered gate address. -/
theorem fields_of_scalarCode (z : Word) (raw : RawCircuit)
    (hCode : scalarCode z = true :: raw.encode) (i : Fin raw.length) :
    reference₀ (pair z (List.replicate i.val true)) = (raw.get i).input₀ ∧
    reference₁ (pair z (List.replicate i.val true)) = (raw.get i).input₁ ∧
    operation (pair z (List.replicate i.val true)) = (raw.get i).opBit ∧
    negated₀ (pair z (List.replicate i.val true)) = (raw.get i).negated₀ ∧
    negated₁ (pair z (List.replicate i.val true)) = (raw.get i).negated₁ := by
  simp only [reference₀, reference₁, operation, negated₀, negated₁,
    gateStream_of_scalarCode z raw hCode i.val, drop_get_cons raw i, List.flatMap_cons]
  exact gate_fields_encode (raw.get i) ((raw.drop (i.val + 1)).flatMap RawGate.encode)

/-- The actual unary bad-reference count is exactly the raw topological
promise, including circuits with no gates. -/
theorem badReferences_of_scalarCode (z : Word) (raw : RawCircuit)
    (hCode : scalarCode z = true :: raw.encode) :
    badReferences z = 0 ↔ raw.TopologicallyWellFormed (PublicSourceReaders.bits z) := by
  rw [badReferences_eq_zero_iff, count_of_scalarCode z raw hCode]
  constructor
  · intro h i
    have hFields := fields_of_scalarCode z raw hCode i
    have hGood := h i.val i.isLt
    exact ⟨by simpa [hFields.1] using hGood.1, by simpa [hFields.2.1] using hGood.2⟩
  · intro h j hj
    have hFields := fields_of_scalarCode z raw hCode ⟨j, hj⟩
    have hGood := h ⟨j, hj⟩
    exact ⟨by simpa [hFields.1] using hGood.1, by simpa [hFields.2.1] using hGood.2⟩

/-- Exact positive-family/scalar validity of the source parser. -/
theorem validScalar_iff (z : Word) : ValidScalar z ↔
    0 < PublicSourceReaders.bits z ∧ ∃ raw : RawCircuit,
      scalarCode z = true :: raw.encode ∧ raw.WellFormed (PublicSourceReaders.bits z) := by
  constructor
  · rintro ⟨hN, hTag, hSyntax, hCount, hRefs⟩
    obtain ⟨raw, hDecode⟩ := (circuitCodeSyntaxFlag_accept (rawCode z)).mp hSyntax
    have hRaw : rawCode z = raw.encode := (RawCircuit.decode?_eq_some_iff _ _).mp hDecode
    have hCode : scalarCode z = true :: raw.encode := by
      have hHead := hTag
      cases hScalar : scalarCode z with
      | nil => simp [hScalar] at hHead
      | cons bit tail =>
          cases bit
          · simp [hScalar] at hHead
          · simpa [rawCode, hScalar] using congrArg (List.cons true) hRaw
    have hLength : 0 < raw.length := by rwa [count_of_scalarCode z raw hCode] at hCount
    have hNonempty : raw ≠ [] := by intro h; simp [h] at hLength
    exact ⟨hN, raw, hCode, hNonempty, (badReferences_of_scalarCode z raw hCode).mp hRefs⟩
  · rintro ⟨hN, raw, hCode, hNonempty, hTopo⟩
    refine ⟨hN, by simp [hCode], ?_, ?_, (badReferences_of_scalarCode z raw hCode).mpr hTopo⟩
    · apply (circuitCodeSyntaxFlag_accept (rawCode z)).mpr
      refine ⟨raw, ?_⟩
      apply (RawCircuit.decode?_eq_some_iff _ _).mpr
      simp [rawCode, hCode]
    · rw [count_of_scalarCode z raw hCode]
      exact List.length_pos_iff.mpr hNonempty

/-- For every positive-width input word, rejection is exactly failure of
upstream optional evaluation, hence the same public default false value. -/
theorem rejected_scalar_default (z vertex : Word)
    (hWidth : vertex.length = PublicSourceReaders.bits z) (hN : 0 < PublicSourceReaders.bits z)
    (hRejected : ¬ ValidScalar z) : (evalFamilyCode (scalarCode z) vertex).getD false = false := by
  have hVertex : vertex ≠ [] := by intro h; simp [h] at hWidth; omega
  have hNone : evalFamilyCode (scalarCode z) vertex = none := by
    by_contra hNot
    have hSome : (evalFamilyCode (scalarCode z) vertex).isSome := Option.isSome_iff_ne_none.mpr hNot
    have hShape : (evalFamilyCode (scalarCode z) vertex).isSome ↔
        ∃ raw : RawCircuit, scalarCode z = true :: raw.encode ∧ raw.WellFormed vertex.length := by
      cases hScalar : scalarCode z with
      | nil => simp [evalFamilyCode, hVertex]
      | cons tag circuitCode =>
          cases tag <;> simp [evalFamilyCode, hVertex, evalCode_isSome_iff]
    obtain ⟨raw, hCode, hWell⟩ := hShape.mp hSome
    apply hRejected
    apply (validScalar_iff z).mpr
    exact ⟨hN, raw, hCode, by simpa [hWidth] using hWell⟩
  simp [hNone]

end PublicScalarValidity
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
