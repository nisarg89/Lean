import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

/-! The four differing-label cuts in the exceptional mask fix the five-run word. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeExceptionalWord

theorem exceptional_word : ∀ (label : Fin 5 → Fin 3) (center : Fin 3),
    (∀ s : Fin 3, (Finset.univ.filter fun run : Fin 5 => label run = s).card ≤ 2) →
    (∀ cut : Fin 4, label cut.castSucc ≠ label cut.succ ∧
      (label cut.castSucc = center ∨ label cut.succ = center)) →
    (∀ s : Fin 3, s ≠ center →
      (Finset.univ.filter fun cut : Fin 4 => label cut.castSucc = s ∨ label cut.succ = s).card = 2) →
    ∃ outer middle : Fin 3, outer ≠ center ∧ middle ≠ center ∧ outer ≠ middle ∧
      label 0 = outer ∧ label 1 = center ∧ label 2 = middle ∧ label 3 = center ∧ label 4 = outer := by
  decide +kernel


end FairDivision.BF.Addendum.SmallThreeExceptionalWord
