import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZArbitraryBinaryDecode

/-!
# Forward binary scan for arbitrary FE rational symbols

Mathlib's decoder reads a bit list as a low-endian positive binary numeral,
with a noncanonical trailing-zero convention. A one-pass RAM parser can
maintain the low-endian value, the current power of two, and whether the
last bit was zero. At the end it adds that power exactly in the trailing-
zero case. The theorem below proves this forward scan equals the public
natural decoder for every bit string.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Ordinary low-endian value, without Mathlib's noncanonical correction. -/
def littleEndianValue : List Bool → ℕ
  | [] => 0
  | b :: rest => (if b then 1 else 0) +
      2 * littleEndianValue rest

/-- True exactly when a nonempty stream ends in zero. -/
def finalBitZero : List Bool → Bool
  | [] => false
  | b :: [] => !b
  | _ :: rest => finalBitZero rest

/-- Appending one bit contributes its value in the next binary place. -/
theorem littleEndianValue_append_singleton
    (bits : List Bool) (b : Bool) :
    littleEndianValue (bits ++ [b]) =
      littleEndianValue bits +
        (if b then 2 ^ bits.length else 0) := by
  induction bits with
  | nil =>
      cases b <;> simp [littleEndianValue]
  | cons c rest ih =>
      cases c <;> cases b <;>
        simp [littleEndianValue, ih, pow_succ] <;>
        omega

/-- The last-bit flag is independent of the preceding prefix. -/
theorem finalBitZero_append_singleton
    (bits : List Bool) (b : Bool) :
    finalBitZero (bits ++ [b]) = !b := by
  induction bits with
  | nil => cases b <;> rfl
  | cons c rest ih =>
      cases rest with
      | nil => cases b <;> rfl
      | cons d tail =>
          simpa [finalBitZero] using ih

/-- For nonempty strings, Mathlib's positive-binary value is the ordinary
low-endian value plus the next power of two if the last bit is zero. -/
theorem decodePositiveBits_eq_littleEndian
    (bits : List Bool) (h : bits ≠ []) :
    decodePositiveBits bits = littleEndianValue bits +
      (if finalBitZero bits then 2 ^ bits.length else 0) := by
  induction bits with
  | nil => exact False.elim (h rfl)
  | cons b rest ih =>
      cases rest with
      | nil =>
          cases b <;>
            norm_num [decodePositiveBits,
              littleEndianValue, finalBitZero]
      | cons c tail =>
          have hrest : c :: tail ≠ [] := List.cons_ne_nil _ _
          have ih' := ih hrest
          have hdecode : decodePositiveBits (b :: c :: tail) =
              (if b then 1 else 0) +
                2 * decodePositiveBits (c :: tail) := by
            cases b <;> simp [decodePositiveBits, Nat.add_comm]
          have hvalue : littleEndianValue (b :: c :: tail) =
              (if b then 1 else 0) +
                2 * littleEndianValue (c :: tail) := rfl
          have hlast : finalBitZero (b :: c :: tail) =
              finalBitZero (c :: tail) := rfl
          rw [hdecode, ih', hvalue, hlast]
          cases hflag : finalBitZero (c :: tail) <;>
            simp only [hflag, Bool.false_eq_true, if_false, if_true,
              List.length_cons, pow_succ] <;> omega

/-- State of the forward RAM-compatible binary scan. -/
structure BinaryScanState where
  value : ℕ
  place : ℕ
  lastZero : Bool
  seen : Bool
  deriving DecidableEq

/-- Process one low-endian bit, keeping the value and next power of two. -/
def binaryScanStep (st : BinaryScanState) (b : Bool) :
    BinaryScanState :=
  { value := st.value + (if b then st.place else 0)
    place := 2 * st.place
    lastZero := !b
    seen := true }

/-- One forward pass over an arbitrary natural-code track. -/
def binaryScanState (bits : List Bool) : BinaryScanState :=
  bits.foldl binaryScanStep
    ⟨0, 1, false, false⟩

/-- Apply Mathlib's trailing-zero correction after the pass. -/
def finishBinaryScan (st : BinaryScanState) : ℕ :=
  if st.seen then
    st.value + (if st.lastZero then st.place else 0)
  else 0

/-- The forward-scan invariant states the ordinary value, next place,
last-bit flag, and emptiness state exactly. -/
theorem binaryScanState_invariant (bits : List Bool) :
    (binaryScanState bits).value = littleEndianValue bits ∧
    (binaryScanState bits).place = 2 ^ bits.length ∧
    (binaryScanState bits).lastZero = finalBitZero bits ∧
    (binaryScanState bits).seen = decide (bits ≠ []) := by
  induction bits using List.reverseRecOn with
  | nil =>
      simp [binaryScanState, littleEndianValue,
        finalBitZero]
  | @append_singleton «prefix» b ih =>
      rcases ih with ⟨hv, hp, hl, hs⟩
      have hStep : binaryScanState («prefix» ++ [b]) =
          binaryScanStep (binaryScanState «prefix») b := by
        simp only [binaryScanState, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hStep]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [binaryScanStep, hv,
          littleEndianValue_append_singleton, hp]
      · simp [binaryScanStep, hp, pow_succ, Nat.mul_comm]
      · simp [binaryScanStep,
          finalBitZero_append_singleton]
      · simp [binaryScanStep]

/-- The forward scan implements Mathlib's public decoder, including all
noncanonical input bit strings. -/
theorem finishBinaryScan_eq_decodeNaturalBits
    (bits : List Bool) :
    finishBinaryScan (binaryScanState bits) =
      decodeNaturalBits bits := by
  obtain ⟨hv, hp, hl, hs⟩ :=
    binaryScanState_invariant bits
  cases bits with
  | nil =>
      simp [finishBinaryScan, binaryScanState,
        decodeNaturalBits]
  | cons b rest =>
      have hnonempty : b :: rest ≠ [] :=
        List.cons_ne_nil _ _
      have hformula :=
        decodePositiveBits_eq_littleEndian
          (b :: rest) hnonempty
      simp [finishBinaryScan, decodeNaturalBits,
        hv, hp, hl, hs, hformula]

/-- The two tracks of the rational product encoding may be interleaved.
Filtering and scanning them separately returns the exact public rational. -/
def decodeRationalSymbolsByForwardScan
    (symbols : List (Bool ⊕ Bool)) : ℚ :=
  mkRat
    (Equiv.intEquivNat.symm
      (finishBinaryScan
        (binaryScanState
          (symbols.filterMap Sum.getLeft?))))
    (finishBinaryScan
      (binaryScanState
        (symbols.filterMap Sum.getRight?)))

theorem decodeRationalSymbolsByForwardScan_eq
    (symbols : List (Bool ⊕ Bool)) :
    decodeRationalSymbolsByForwardScan symbols =
      decodeRationalSymbolsDirect symbols := by
  simp [decodeRationalSymbolsByForwardScan,
    decodeRationalSymbolsDirect,
    finishBinaryScan_eq_decodeNaturalBits]

end FairDivision.FE.Hardness
