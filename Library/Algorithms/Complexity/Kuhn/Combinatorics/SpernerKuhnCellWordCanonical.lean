import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellValiditySound
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellWordDecodeInverse

/-!
# Canonical accepted Kuhn-cell words

Every word accepted by the finite validity parser is exactly the flat
encoding of its returned cell. Thus a future End-of-Line circuit may isolate
rejected words without allowing aliases of valid geometric cells.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- An accepted Boolean word is the canonical encoding of its parsed cell. -/
theorem kuhnCellWord_of_accepted {d q : ℕ}
    (w : EOLWord (kuhnCellWordBits d q)) (c : Cell d q)
    (h : kuhnCellFromWord? w = some c) :
    kuhnCellFieldsWord (kuhnCellFields c) = w := by
  change kuhnCellFromFields? (kuhnCellWordFields w) = some c at h
  have hf : kuhnCellFields c = kuhnCellWordFields w :=
    kuhnCellFields_of_accepted (kuhnCellWordFields w) c h
  rw [hf]
  exact kuhnCellFieldsWord_decode w


/-- Two accepted words cannot name the same geometric Kuhn cell. -/
theorem kuhnCellWord_unique_of_accepted {d q : ℕ}
    (w₁ w₂ : EOLWord (kuhnCellWordBits d q)) (c : Cell d q)
    (h₁ : kuhnCellFromWord? w₁ = some c)
    (h₂ : kuhnCellFromWord? w₂ = some c) :
    w₁ = w₂ := by
  calc
    w₁ = kuhnCellFieldsWord (kuhnCellFields c) :=
      (kuhnCellWord_of_accepted w₁ c h₁).symm
    _ = w₂ := kuhnCellWord_of_accepted w₂ c h₂

end FairDivision.FE
