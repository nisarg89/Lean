import BalancedFairDivision.Addendum.TwoAgentWitnesses

/-! Geometry of a sliding window restricted to the real items. The window
has width `q` on the `2*q` positions; at odd `m` only the final position is
omitted. Restricting first is equivalent to ignoring the dummy in every query. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum

def windowSide (m q t : ℕ) (side : Bool) : Finset (Fin m) :=
  if side then window m q t else Finset.univ \ window m q t

private theorem interval_card (m a b : ℕ) :
    (itemInterval m a b).card = min m b - a := by
  have heq : (itemInterval m a b).image Fin.val = Finset.Ico a (min m b) := by
    ext x
    simp only [Finset.mem_image, itemInterval, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_Ico, lt_min_iff]
    constructor
    · rintro ⟨g, ⟨ha, hb⟩, rfl⟩
      exact ⟨ha, g.isLt, hb⟩
    · rintro ⟨ha, hm, hb⟩
      exact ⟨⟨x, hm⟩, ⟨ha, hb⟩, rfl⟩
  rw [← Finset.card_image_of_injective (itemInterval m a b) Fin.val_injective, heq, Nat.card_Ico]

theorem windowSide_balanced_card {m q t : ℕ} (ht : t ≤ q)
    (hm : m ≤ 2 * q) (hm' : 2 * q ≤ m + 1) (s : Bool) :
    (windowSide m q t s).card = m / 2 ∨
      (windowSide m q t s).card = upperSize 2 m := by
  have hcard : (window m q t).card = min m (t + q) - t := interval_card _ _ _
  have hq : upperSize 2 m = q := by
    unfold upperSize
    split <;> omega
  have lo : q - 1 ≤ (window m q t).card := by omega
  have hi : (window m q t).card ≤ q := by omega
  have hc : (Finset.univ \ window m q t).card = m - (window m q t).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  cases s <;> simp only [windowSide, Bool.false_eq_true, ite_false, ite_true, hq]
  · omega
  · omega

theorem windowSide_end {m q : ℕ} (hm : m ≤ 2 * q) (s : Bool) :
    windowSide m q q s = windowSide m q 0 (!s) := by
  cases s <;> ext g <;>
    simp only [windowSide, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true,
      ite_false, window, itemInterval, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and, Nat.zero_le] <;> have := g.isLt <;> omega

private theorem windowSide_diff_card (m q t : ℕ) (s : Bool) :
    ((windowSide m q t s \ windowSide m q (t + 1) s).card ≤ 1) ∧
    ((windowSide m q (t + 1) s \ windowSide m q t s).card ≤ 1) := by
  cases s <;> constructor <;> apply Finset.card_le_one.mpr <;> intro a ha b hb <;>
    apply Fin.ext <;>
    simp only [windowSide, Bool.false_eq_true, ite_false, ite_true, window, itemInterval,
      Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at ha hb <;> omega

/-- Restriction to real items can turn an exact deletion into no deletion. -/
theorem windowSide_inter_witness (m q t : ℕ) (s right : Bool) :
    let B := windowSide m q (if right then t + 1 else t) s
    let S := windowSide m q t s ∩ windowSide m q (t + 1) s
    ∃ D, CanDeleteOne D B ∧ B \ D = S := by
  obtain ⟨hl, hr⟩ := windowSide_diff_card m q t s
  cases right
  · refine ⟨_, ⟨Finset.sdiff_subset, hl⟩, ?_⟩
    ext g
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  · refine ⟨_, ⟨Finset.sdiff_subset, hr⟩, ?_⟩
    ext g
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto

/-- `owner` is the side chosen by agent 2 (`1 : Fin 2`). -/
def windowAllocation (m q t : ℕ) (owner : Bool) : Allocation 2 m :=
  fun g => if (decide (g ∈ window m q t) == owner) then 1 else 0

theorem bundle_windowAllocation (m q t : ℕ) (owner : Bool) :
    bundle (windowAllocation m q t owner) 0 = windowSide m q t (!owner) ∧
    bundle (windowAllocation m q t owner) 1 = windowSide m q t owner := by
  cases owner <;> constructor <;> ext g <;> by_cases hg : g ∈ window m q t <;>
    simp [bundle, windowAllocation, windowSide, hg]

theorem windowAllocation_geometry {m q t : ℕ} (ht : t ≤ q)
    (hm : m ≤ 2 * q) (hm' : 2 * q ≤ m + 1) (owner : Bool) :
    IsBalanced (windowAllocation m q t owner) ∧
      IsIntervalConnected 2 (windowAllocation m q t owner) := by
  obtain ⟨h₀, h₁⟩ := bundle_windowAllocation m q t owner
  constructor
  · intro i
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · rw [h₀]; exact windowSide_balanced_card ht hm hm' _
    · rw [h₁]; exact windowSide_balanced_card ht hm hm' _
  · have hs (s : Bool) : HasAtMostIntervals 2 (windowSide m q t s) := by
      cases s
      · exact compl_window_hasAtMostIntervals m q t
      · obtain ⟨I, hI, h⟩ := window_hasAtMostIntervals m q t
        exact ⟨I, by omega, h⟩
    intro i
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · rw [h₀]; exact hs _
    · rw [h₁]; exact hs _

end FairDivision.BF.Addendum
