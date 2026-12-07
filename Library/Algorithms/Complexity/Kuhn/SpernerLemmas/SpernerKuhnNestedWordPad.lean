import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedWordWidth

/-!
# Exact padding of nested Kuhn-cell payloads

Every lower-dimensional cell payload is placed in one common width, with
zeroes in unused positions. Truncating at the tagged dimension recovers the
original canonical payload. Source and dimension tags, validity checks, and
runtime certification are separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Pad a fixed Boolean word with zero bits at the high end. -/
def eolWordPad {a b : ℕ} (h : a ≤ b) (w : EOLWord a) : EOLWord b :=
  fun i => if hi : i.val < a then w ⟨i.val, hi⟩ else false

/-- Retain the initial bits of a wider Boolean word. -/
def eolWordTrim {a b : ℕ} (h : a ≤ b) (w : EOLWord b) : EOLWord a :=
  fun i => w ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩

/-- Zero padding followed by trimming loses no bits. -/
theorem eolWordTrim_pad {a b : ℕ} (h : a ≤ b) (w : EOLWord a) :
    eolWordTrim h (eolWordPad h w) = w := by
  funext i
  simp [eolWordTrim, eolWordPad, i.isLt]

/-- The cell payload in the maximum common nested dimension. -/
def kuhnNestedCellPayload {n q : ℕ} (j : Fin n)
    (c : Cell (j.val + 1) q) :
    EOLWord ((n + 1) * Nat.size q + n * Nat.size n) :=
  eolWordPad (kuhnCellWordBits_le_nested (q := q) j)
    (kuhnCellFieldsWord (kuhnCellFields c))

/-- Trimming a padded payload at the specified dimension recovers the exact
canonical cell word. -/
theorem kuhnNestedCellPayload_trim {n q : ℕ} (j : Fin n)
    (c : Cell (j.val + 1) q) :
    eolWordTrim (kuhnCellWordBits_le_nested (q := q) j)
      (kuhnNestedCellPayload j c) =
        kuhnCellFieldsWord (kuhnCellFields c) :=
  eolWordTrim_pad _ _

end FairDivision.FE
