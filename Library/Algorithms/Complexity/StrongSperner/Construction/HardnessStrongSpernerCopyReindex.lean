import Algorithms.Complexity.StrongSperner.Feedback.HardnessStrongSpernerFeedbackPreservation
import Mathlib.Data.Fin.SuccPred

/-!
# Reindexing the concrete `q+1` copies by the paper's `K`

The actual PURIFY constructor numbers leaves by `Fin (q+1)`.
The Section 4 source reduction fixes `q = 3 N M² - 1`, so the
manuscript's `Fin (3 N M²)` copy indices are canonically equivalent.
This module carries good-copy sets and their cardinalities through
that equivalence without changing any copy values.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Canonical finite-index equivalence from actual chain leaves to
the paper's numbered copies. -/
def paperCopyEquiv
    (N M : ℕ) (hN : 0 < N) (hM : 2 ≤ M) :
    Fin (paperPurifyGates N M + 1) ≃
      Fin (paperCopyCount N M) :=
  finCongr (paperPurifyGates_add_one N M hN hM)

/-- A good-copy set on the actual finite chain leaves, mapped to
manuscript copy indices. -/
def paperGoodCopySet
    (N M : ℕ) (hN : 0 < N) (hM : 2 ≤ M)
    (raw : Finset (Fin (paperPurifyGates N M + 1))) :
    Finset (Fin (paperCopyCount N M)) :=
  raw.map (paperCopyEquiv N M hN hM).toEmbedding

/-- Membership in the reindexed good-copy set is membership of the
corresponding actual finite chain leaf. -/
theorem mem_paperGoodCopySet_iff
    (N M : ℕ) (hN : 0 < N) (hM : 2 ≤ M)
    (raw : Finset (Fin (paperPurifyGates N M + 1)))
    (k : Fin (paperCopyCount N M)) :
    k ∈ paperGoodCopySet N M hN hM raw ↔
      (paperCopyEquiv N M hN hM).symm k ∈ raw := by
  classical
  unfold paperGoodCopySet
  constructor
  · intro hk
    obtain ⟨j, hj, hmap⟩ := Finset.mem_map.mp hk
    have hsame : j = (paperCopyEquiv N M hN hM).symm k := by
      apply (paperCopyEquiv N M hN hM).injective
      simpa using hmap
    simpa [hsame] using hj
  · intro hk
    apply Finset.mem_map.mpr
    exact ⟨(paperCopyEquiv N M hN hM).symm k,
      hk, (paperCopyEquiv N M hN hM).apply_symm_apply k⟩

/-- Reindexing by the finite equivalence preserves the exact number
of good copies. -/
theorem paperGoodCopySet_card
    (N M : ℕ) (hN : 0 < N) (hM : 2 ≤ M)
    (raw : Finset (Fin (paperPurifyGates N M + 1))) :
    (paperGoodCopySet N M hN hM raw).card = raw.card := by
  simp [paperGoodCopySet]

/-- The selected-rank map is exactly the manuscript's rank after
reindexing its output to paper copy indices. -/
theorem paperFeedbackRank_reindexed
    (N M : ℕ) (hN : 0 < N) (hM : 2 ≤ M)
    (i : Fin N × Fin M) :
    paperCopyEquiv N M hN hM
      (paperFeedbackRank N M hN hM i) =
      paperSelectedRank N M hN hM i.2 := by
  rfl

end FairDivision.FE.Hardness
