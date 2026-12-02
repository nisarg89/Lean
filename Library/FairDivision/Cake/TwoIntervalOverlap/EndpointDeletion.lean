import FairDivision.Finite.DeletionIntervalNonempty
import FairDivision.Finite.TwoOrderBlocks

/-! Discharge of the real-endpoint hypothesis of `J_nonempty_of_twoIntervals`
(`thm:items-identical`, TeX: "Deleting the dummy or a real endpoint shows that the interval is
nonempty"). Items are linearly ordered. A real part has two real intervals when it is a union
of at most two order-convex blocks (`TwoBlocks`). The dummy is ignored, so the two-interval
property of an augmented set `C` is `TwoBlocks (C \ {dummy})`. Deleting the least element of a
nonempty finite set keeps each block order-convex, which gives the endpoint case. -/

set_option autoImplicit false

namespace FairDivision.Cake.TwoIntervalOverlap.EndpointDeletion

open FairDivision.Finite.DeletionIntervalNonempty

variable {Item : Type*} [LinearOrder Item]

export FairDivision.Finite.TwoOrderBlocks (TwoBlocks realTwoBlocks ordConnected_diff_of_lowerBound
  twoBlocks_diff_of_lowerBound endpoint_realTwoBlocks ignoreDummy_realTwoBlocks)

/-- The interval `J(B)` of a two-interval augmented set is nonempty, with no hypothesis on
real endpoints: the endpoint case is discharged by `endpoint_realTwoBlocks`. -/
theorem J_nonempty_realTwoBlocks [Fintype Item] (value : Set Item → ℝ) (dummy : Item)
    (B : Set Item) (hne : B.Nonempty) (hB : realTwoBlocks dummy B) :
    (Set.Icc
      (sInf (value '' {deleted | ∃ e ∈ B, deleted = B \ {e} ∧ realTwoBlocks dummy deleted}))
      (sSup (value '' {deleted | ∃ e ∈ B, deleted = B \ {e} ∧ realTwoBlocks dummy deleted}))).Nonempty :=
  J_nonempty_of_twoIntervals value (realTwoBlocks dummy) dummy
    (fun C hC => ignoreDummy_realTwoBlocks dummy C hC) (endpoint_realTwoBlocks dummy) B hne hB


end FairDivision.Cake.TwoIntervalOverlap.EndpointDeletion
