import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZBinaryForwardScan

/-!
# Two-track forward scan of arbitrary rational symbols

Mathlib's product encoding filters every `inl` bit into the signed-numerator
track and every `inr` bit into the denominator track. The order of tags need
not be canonical in an accepted answer. This state machine updates exactly
one binary track per tagged symbol. Its invariant permits a single RAM loop
over the parsed three-bit symbol blocks, even for interleaved tags.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Two independent binary-decoder tracks. -/
structure RationalTrackState where
  numerator : BinaryScanState
  denominator : BinaryScanState
  deriving DecidableEq

/-- The empty rational-symbol stream starts both tracks empty. -/
def emptyRationalTrackState : RationalTrackState :=
  ⟨binaryScanState [], binaryScanState []⟩

/-- An `inl` symbol updates only the numerator; an `inr` symbol updates
only the denominator. -/
def rationalTrackStep (st : RationalTrackState) :
    Bool ⊕ Bool → RationalTrackState
  | .inl b => { st with
      numerator := binaryScanStep st.numerator b }
  | .inr b => { st with
      denominator := binaryScanStep st.denominator b }

/-- Forward scan of the complete finite-alphabet rational stream. -/
def rationalTrackState
    (symbols : List (Bool ⊕ Bool)) : RationalTrackState :=
  symbols.foldl rationalTrackStep emptyRationalTrackState

/-- The tagged loop's numerator state is exactly the forward scan of the
Mathlib-filtered left-tag subsequence. -/
theorem rationalTrackState_numerator
    (symbols : List (Bool ⊕ Bool)) :
    (rationalTrackState symbols).numerator =
      binaryScanState (symbols.filterMap Sum.getLeft?) := by
  induction symbols using List.reverseRecOn with
  | nil => rfl
  | append_singleton «prefix» symbol ih =>
      have hStep : rationalTrackState («prefix» ++ [symbol]) =
          rationalTrackStep (rationalTrackState «prefix») symbol := by
        simp only [rationalTrackState, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hStep]
      cases symbol with
      | inl b =>
          simp [rationalTrackStep, ih, binaryScanState,
            List.filterMap_append, List.foldl_append,
            Sum.getLeft?, Sum.getRight?, List.filterMap_cons, List.filterMap_nil, List.foldl_nil]
      | inr b =>
          simp [rationalTrackStep, ih, binaryScanState,
            List.filterMap_append, List.foldl_append,
            Sum.getLeft?, Sum.getRight?, List.filterMap_cons, List.filterMap_nil, List.foldl_nil]

/-- The tagged loop's denominator state is exactly the forward scan of
the Mathlib-filtered right-tag subsequence. -/
theorem rationalTrackState_denominator
    (symbols : List (Bool ⊕ Bool)) :
    (rationalTrackState symbols).denominator =
      binaryScanState (symbols.filterMap Sum.getRight?) := by
  induction symbols using List.reverseRecOn with
  | nil => rfl
  | append_singleton «prefix» symbol ih =>
      have hStep : rationalTrackState («prefix» ++ [symbol]) =
          rationalTrackStep (rationalTrackState «prefix») symbol := by
        simp only [rationalTrackState, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hStep]
      cases symbol with
      | inl b =>
          simp [rationalTrackStep, ih, binaryScanState,
            List.filterMap_append, List.foldl_append,
            Sum.getLeft?, Sum.getRight?, List.filterMap_cons, List.filterMap_nil, List.foldl_nil]
      | inr b =>
          simp [rationalTrackStep, ih, binaryScanState,
            List.filterMap_append, List.foldl_append,
            Sum.getLeft?, Sum.getRight?, List.filterMap_cons, List.filterMap_nil, List.foldl_nil]

/-- Finish both tracks and normalize to a rational. -/
def rationalFromTrackState
    (st : RationalTrackState) : ℚ :=
  mkRat
    (Equiv.intEquivNat.symm
      (finishBinaryScan st.numerator))
    (finishBinaryScan st.denominator)

/-- The two-track scan exactly implements the public rational decoder on
arbitrary tagged symbol streams. -/
theorem rationalFromTrackState_eq
    (symbols : List (Bool ⊕ Bool)) :
    rationalFromTrackState (rationalTrackState symbols) =
      decodeRationalSymbolsDirect symbols := by
  simp [rationalFromTrackState,
    decodeRationalSymbolsDirect,
    rationalTrackState_numerator,
    rationalTrackState_denominator,
    finishBinaryScan_eq_decodeNaturalBits]

end FairDivision.FE.Hardness
