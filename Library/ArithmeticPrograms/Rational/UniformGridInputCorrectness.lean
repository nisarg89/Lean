import Mathlib.Data.List.GetD
import ArithmeticPrograms.Rational.UniformGridInputAtoms

/-!
# Complete native agreement of actual grid initialization

The final bank contains exactly the manuscript compiler's native fraction
registers: each coordinate reads its public input atoms in little-endian
order, zero-extends the numerator, and uses denominator M−1. The theorem
compares literal encoded fields and the complete actual graph/cache.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformGridInput

open Complexity Std.Sat AIGRawBuilder UniformAIG UniformNatTable
open UniformBitblastFrames RationalAIGMacros RationalAIGGridInput
open UniformCompilerTemplate UniformFractionRegisters

variable {D M U W T : ℕ}

/-- Actual native input data whose encoding initialize writes. -/
def nativeInput (D M U : ℕ) :
    (Fin D → FractionRegister U) × AIG (Fin (D*M.size)) :=
  let input := nativeAtoms (D*M.size) (D*M.size)
  (RationalAIGGridInput.inputRegisters input.2 input.1, input.2)

def nativeRows (D M U : ℕ) : List (FractionRegister U) := List.ofFn (nativeInput D M U).1

/-- Every input wire is valid before the first arithmetic instruction. -/
theorem nativeInput_valid (i : Fin D) :
    ValidFraction (nativeInput D M U).2 ((nativeInput D M U).1 i) := by
  let input := nativeAtoms (D*M.size) (D*M.size)
  have hAtoms := nativeAtoms_valid (D*M.size) (D*M.size)
  refine ⟨RationalAIGBooleanCall.falseWire_valid input.2, ?_, valid_write_word _⟩
  intro b
  by_cases hb : b.val < M.size
  · simpa [nativeInput, inputRegisters, hb, input] using
      hAtoms (finProdFinEquiv (i, ⟨b.val,hb⟩))
  · simpa [nativeInput, inputRegisters, hb, input] using
      RationalAIGBooleanCall.falseWire_valid input.2

/-- Point-independent validity in the exact native grid API used by the
uniform field-source composition. -/
theorem native_inputs_valid (D M U : ℕ) :
    let input := RationalAIGGridInput.atomPrefix (D*M.size) (D*M.size)
      (AIG.empty : AIG (Fin (D*M.size)))
    ∀ j : Fin D, ValidFraction input.2
      (RationalAIGGridInput.inputRegisters (w := U) input.2 input.1 j) := by
  intro input j
  exact nativeInput_valid j

/-- Closed size of the actual installed public-input graph. -/
theorem native_input_nodes (D M : ℕ) :
    (RationalAIGGridInput.atomPrefix (D*M.size) (D*M.size)
      (AIG.empty : AIG (Fin (D*M.size)))).2.decls.size ≤ D*M.size+1 := by
  simpa [nativeAtoms, Nat.add_comm] using nativeAtoms_size (D*M.size) (D*M.size)

theorem nativeRows_fit (hRoom : Room D M U W) :
    UniformFractionRegisters.Fits W (nativeRows D M U) := by
  have hSize := nativeAtoms_size (D*M.size) (D*M.size)
  apply UniformFractionRegisters.fits_of_valid (nativeInput D M U).2
  · unfold Room at hRoom; omega
  · simp [nativeRows]; unfold Room at hRoom; omega
  · dsimp [nativeInput]; unfold Room at hRoom; omega
  · intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact nativeInput_valid i

/-- Exact row field rule for the actual native fraction registers. -/
theorem nativeRow_field (i : Fin D) (c : ℕ) (hc : c < 1+2*U) :
    (UniformFractionRegisters.rowFields ((nativeInput D M U).1 i)).getD c 0 =
      if c = 0 then 0
      else if c < 1+U then
        if hb : c-1 < M.size then
          ((nativeAtoms (D*M.size) (D*M.size)).1
            (finProdFinEquiv (i, ⟨c-1,hb⟩))).val
        else 0
      else (decide ((M-1) / 2^(c-1-U) % 2 = 1)).toNat := by
  let input := nativeAtoms (D*M.size) (D*M.size)
  change (rowFields (inputRegisters (w := U) input.2 input.1 i)).getD c 0 = _
  by_cases hZero : c = 0
  · subst c
    rfl
  have hPositive : c = c - 1 + 1 := by omega
  simp only [ite_eq_right hZero]
  conv_lhs =>
    rw [hPositive, rowFields, List.getD_cons_succ]
  by_cases hNumerator : c < 1 + U
  · have hcU : c - 1 < U := by omega
    rw [ite_eq_left hNumerator, List.getD_append _ _ _ _ (by simpa only
      [UniformVectorTable.addresses_length] using hcU)]
    let j : Fin U := ⟨c - 1, hcU⟩
    rw [show c - 1 = j.val by rfl, UniformVectorTable.addresses_getD]
    change (if hb : c - 1 < M.size then input.1 (finProdFinEquiv (i, ⟨c - 1, hb⟩))
        else RationalAIGBooleanCall.falseWire).val = _
    split <;> rfl
  · have hcU : c - 1 - U < U := by omega
    rw [ite_eq_right hNumerator, List.getD_append_right _ _ _ _ (by
      simp only [UniformVectorTable.addresses_length]
      omega), UniformVectorTable.addresses_length]
    let j : Fin U := ⟨c - 1 - U, hcU⟩
    rw [show c - 1 - U = j.val by rfl, UniformVectorTable.addresses_getD]
    exact constant_word_address input.2 (M - 1) j

/-- Every nonheader output field equals the corresponding native bank
field, including the finite product coordinate/input-bit address. -/
theorem bankValue_native (hFit : ParameterFits T D M U W) (hRoom : Room D M U W)
    (r c : ℕ) (hr : r < D) (hc : c < 1+2*U) :
    bankValue (pair
      (atomCode (parameters T D M U W) W (D*M.size) (D*M.size))
      (List.replicate (2+(1+2*U)*r+c) true)) =
        (UniformFractionRegisters.rowFields ((nativeInput D M U).1 ⟨r,hr⟩)).getD c 0 := by
  have hRead := parameters_reads hFit
  have hStride : 0 < 1 + 2 * U := by omega
  have hOffset : 2 + (1 + 2 * U) * r + c - 2 = (1 + 2 * U) * r + c := by omega
  have hDiv : ((1 + 2 * U) * r + c) / (1 + 2 * U) = r := by
    rw [Nat.mul_add_div hStride, Nat.div_eq_of_lt hc, Nat.add_zero]
  have hMod : ((1 + 2 * U) * r + c) % (1 + 2 * U) = c := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  simp only [bankValue, pairFst_pair, pairSnd_pair, List.length_replicate,
    atomCode, source_pack, vector_pack, pairFst_pair, hRead.2.2.1, hRead.1,
    coordinateBits, hRead.2.1, hOffset, hDiv, hMod,
    ite_eq_right (show ¬ 2+(1+2*U)*r+c = 0 by omega),
    ite_eq_right (show ¬ 2+(1+2*U)*r+c = 1 by omega)]
  rw [nativeRow_field ⟨r,hr⟩ c hc]
  by_cases h0 : c = 0
  · simp [h0]
  by_cases hNum : c < 1 + U
  · by_cases hb : c - 1 < M.size
    · simp only [ite_eq_right h0, ite_eq_left hNum, ite_eq_left hb, dite_eq_left hb]
      let j : Fin (D*M.size) := finProdFinEquiv (⟨r,hr⟩, ⟨c-1,hb⟩)
      have hIndex : j.val = M.size*r+c-1 := by
        simp [j, finProdFinEquiv]
        omega
      let input := nativeAtoms (D*M.size) (D*M.size)
      have hRoom' : D + U + 3 * (D*M.size) + 10 ≤ W := hRoom
      have hSize : input.2.decls.size ≤ 1 + D*M.size := nativeAtoms_size _ _
      have hAig : 2 * input.2.decls.size ≤ W := by omega
      have hK : D*M.size ≤ W := by omega
      have hRefs := UniformVectorTable.addresses_fit input.2 input.1 hAig (nativeAtoms_valid _ _)
      have hGet := UniformCompilerTemplate.vectorCode_get input.1 hK hRefs j
      change UniformVectorTable.get (UniformVectorTable.encode W (UniformVectorTable.addresses input.1))
        (M.size*r+c-1) = (input.1 j).val
      simpa only [registerCode, hIndex] using hGet
    · simp [h0, hNum, hb]
  · by_cases hBit : (M - 1) / 2 ^ (c - 1 - U) % 2 = 1 <;> simp [h0, hNum, hBit]

/-- Literal complete input bank written after installing all atoms. -/
theorem bank_code (hFit : ParameterFits T D M U W) (hRoom : Room D M U W) :
    bank (atomCode (parameters T D M U W) W (D*M.size) (D*M.size)) =
      UniformFractionRegisters.encode W (nativeRows D M U) := by
  let z := parameters T D M U W
  let s := atomCode z W (D*M.size) (D*M.size)
  have hRead := parameters_reads hFit
  have hSource : source s = z := by simp [s, atomCode]
  have hWidth : tableWidth (source s) = W := hSource ▸ hRead.2.2.2
  have hCoordinateWidth : workingWidth (source s) = U := hSource ▸ hRead.2.2.1
  have hDimension : dimension (source s) = D := hSource ▸ hRead.1
  have hBank : 2 + bankStride s * dimension (source s) = 2 + (1 + 2 * U) * D := by
    simp only [bankStride, hCoordinateWidth, hDimension]
  change bank s = _
  unfold bank UniformFractionRegisters.encode
  conv_rhs => rw [← hWidth]
  apply UniformNatTable.produce_eq_encode
  · simp only [hBank, UniformFractionRegisters.fields_length, nativeRows, List.length_ofFn]
  · intro i hi
    have hCount : i < 2 + (1 + 2 * U) * D := by simpa only [hBank] using hi
    by_cases h0 : i = 0
    · subst i
      simp [bankValue, hCoordinateWidth, UniformFractionRegisters.fields]
    by_cases h1 : i = 1
    · subst i
      simp [bankValue, hDimension, UniformFractionRegisters.fields, nativeRows]
    let r := (i - 2) / (1 + 2 * U)
    let c := (i - 2) % (1 + 2 * U)
    have hStride : 0 < 1 + 2 * U := by omega
    have hc : c < 1 + 2 * U := Nat.mod_lt _ hStride
    have hr : r < D := by
      apply (Nat.div_lt_iff_lt_mul hStride).mpr
      rw [Nat.mul_comm D (1 + 2 * U)]
      omega
    have hIndex : i = 2 + (1 + 2 * U) * r + c := by
      dsimp [r,c]
      have h := Nat.mod_add_div (i - 2) (1 + 2 * U)
      omega
    change bankValue (pair (atomCode z W (D*M.size) (D*M.size)) (List.replicate i true)) =
      (UniformFractionRegisters.fields (nativeRows D M U)).getD i 0
    rw [hIndex, bankValue_native hFit hRoom r c hr hc]
    unfold UniformFractionRegisters.fields
    rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_cons, List.length_nil]
    rw [show 2 + (1 + 2 * U) * r + c - 2 = (1 + 2 * U) * r + c by omega]
    rw [flatMap_row_getD (nativeRows D M U) r c (by simpa [nativeRows] using hr) hc]
    simp [nativeRows]

/-- Complete concrete native initializer agreement on canonical parameters.
Only finite table fit and the explicit address room bound are required. -/
theorem initialize_code (hFit : ParameterFits T D M U W) (hRoom : Room D M U W) :
    «initialize» (parameters T D M U W) =
      pair (UniformFractionRegisters.encode W (nativeRows D M U))
        (UniformAIG.encode W (nativeInput D M U).2) := by
  rw [«initialize», atoms_code hFit hRoom, bank_code hFit hRoom]
  simp [atomCode, nativeInput]

/-- The complete actual bank decodes to the exact valid native input rows. -/
theorem initialized_register (hFit : ParameterFits T D M U W) (hRoom : Room D M U W)
    (i : Fin D) :
    UniformFractionRegisters.read
      (pairFst («initialize» (parameters T D M U W))) i.val = (nativeInput D M U).1 i ∧
      ValidFraction (nativeInput D M U).2 ((nativeInput D M U).1 i) := by
  refine ⟨?_, nativeInput_valid i⟩
  rw [initialize_code hFit hRoom, pairFst_pair]
  simpa [nativeRows] using UniformFractionRegisters.read_encode W (nativeRows D M U)
    (nativeRows_fit hRoom) ⟨i.val, by simp [nativeRows]⟩

end FairDivision.Optimization.UniformGridInput
