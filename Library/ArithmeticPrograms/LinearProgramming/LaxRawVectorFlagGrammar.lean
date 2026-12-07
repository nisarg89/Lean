import Lax109476Proofs.RamReadArray

/-!
# Exact success flag for a raw rational-vector parse

The pinned costed reader's flag equals one exactly when its incoming flag is
one and the pure vector parser succeeds on the same physical triples. The
successful parser consumes exactly three words per coordinate, including
unreduced representations.


-/

set_option autoImplicit false

namespace FairDivision.Optimization

open Lax109476Proofs.RamReadArray
open Lax109476Proofs.WordDecoding

theorem rawVector_flag_one_iff (n : ℕ) (xs : List ℕ)
    (v : ℕ) (hv : v ≤ 1) :
    flag xs v n = 1 ↔
      v = 1 ∧ ∃ x : Fin n → ℚ,
        readVector n xs = some (x, xs.drop (3 * n)) := by
  constructor
  · intro hflag
    have hv1 : v = 1 := by
      by_cases hzero : v = 0
      · subst v
        rw [flag_zero] at hflag
        omega
      · omega
    subst v
    obtain ⟨x, rest, hparse⟩ :=
      readVector_exists_of_flag n xs hflag
    have hrest := (readVector_correct n xs x rest hparse).2.2
    exact ⟨rfl, x, by simpa only [hrest] using hparse⟩
  · rintro ⟨rfl, x, hparse⟩
    exact (readVector_correct n xs x (xs.drop (3 * n)) hparse).1

end FairDivision.Optimization
