import FairDivision.Cake.Geometry.PieceMass
import FairDivision.Cake.Algorithms.OutputCompression
import RandomizedProportionalCake.Lower.ValueTreeReplay
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

/-!
# Adaptive deterministic hard run

The finite transcript is supported by completions of independent partial
value trees. Use the value-tree density, realization, and adversary contracts
for the raw queries and the extra probes made after an early return.
-/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.DeterministicHardRun

open FairDivision.Cake

open FairDivision.Cake.PieceMass FairDivision.Cake.DivisionGeometry

open MeasureTheory Set OutputCompression
open scoped BigOperators ENNReal

variable {n : ℕ}

def hardTreeDepth (n : ℕ) : ℕ := Nat.log 3 (n / 4)

abbrev HardLeaf (n : ℕ) := Fin (3 ^ hardTreeDepth n)

def hardLeafLeft (n : ℕ) (j : HardLeaf n) : ℝ :=
  (j.val : ℝ) / ((3 ^ hardTreeDepth n : ℕ) : ℝ)

def hardLeafRight (n : ℕ) (j : HardLeaf n) : ℝ :=
  (j.val + 1 : ℝ) / ((3 ^ hardTreeDepth n : ℕ) : ℝ)

def hardLeafMidpoint (n : ℕ) (j : HardLeaf n) : Point :=
  Set.projIcc 0 1 zero_le_one ((hardLeafLeft n j + hardLeafRight n j) / 2)

def touchedLeaves (n : ℕ) (a b : Point) : Finset (HardLeaf n) := by
  classical
  exact Finset.univ.filter fun j =>
    (Ioo a.val b.val ∩ Ioo (hardLeafLeft n j) (hardLeafRight n j)).Nonempty

/-- Apply the pinned bound `Nat.pow_log_le_self` to the number of leaves. -/
theorem hardLeaf_width_ge (hn : 4 ≤ n) (j : HardLeaf n) :
    4 / (n : ℝ) ≤ hardLeafRight n j - hardLeafLeft n j := by
  have hpow : 0 < (3 ^ hardTreeDepth n : ℕ) := pow_pos (by decide) _
  have hpowR : 0 < ((3 ^ hardTreeDepth n : ℕ) : ℝ) := by exact_mod_cast hpow
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hle : 3 ^ hardTreeDepth n ≤ n / 4 :=
    Nat.pow_log_le_self 3 (by omega)
  have hle' : 4 * 3 ^ hardTreeDepth n ≤ n :=
    (Nat.mul_le_mul_left 4 hle).trans (Nat.mul_div_le n 4)
  unfold hardLeafRight hardLeafLeft
  rw [← sub_div, add_sub_cancel_left]
  apply (div_le_div_iff₀ hnR hpowR).2
  exact_mod_cast (show 4 * 3 ^ hardTreeDepth n ≤ 1 * n by simpa using hle')

theorem hardLeafMidpoint_mem (j : HardLeaf n) :
    (hardLeafMidpoint n j).val ∈ Ioo (hardLeafLeft n j) (hardLeafRight n j) := by
  have hden : 0 < ((3 ^ hardTreeDepth n : ℕ) : ℝ) := by positivity
  have hl : 0 ≤ hardLeafLeft n j := by unfold hardLeafLeft; positivity
  have hr : hardLeafRight n j ≤ 1 := by
    unfold hardLeafRight
    apply (div_le_iff₀ hden).2
    rw [one_mul]
    exact_mod_cast (Nat.succ_le_of_lt j.isLt)
  have hlt : hardLeafLeft n j < hardLeafRight n j := by
    unfold hardLeafRight hardLeafLeft
    exact div_lt_div_of_pos_right (lt_add_one _) hden
  have hmid : (hardLeafLeft n j + hardLeafRight n j) / 2 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith
  rw [hardLeafMidpoint, Set.projIcc_of_mem zero_le_one hmid]
  exact ⟨by change hardLeafLeft n j < _; linarith,
    by change _ < hardLeafRight n j; linarith⟩

theorem touchedLeaves_card_le_two (hn : 4 ≤ n) (a b : Point)
    (hwidth : b.val - a.val ≤ 2 / (n : ℝ)) :
    (touchedLeaves n a b).card ≤ 2 := by
  classical
  let T := touchedLeaves n a b
  have hnear (i j : HardLeaf n) (hi : i ∈ T) (hj : j ∈ T) :
      j.val ≤ i.val + 1 := by
    by_contra! hlt
    have hden : 0 < ((3 ^ hardTreeDepth n : ℕ) : ℝ) := by positivity
    have hgap : hardLeafRight n i + (hardLeafRight n i - hardLeafLeft n i) ≤
        hardLeafLeft n j := by
      unfold hardLeafRight hardLeafLeft
      rw [← sub_div, add_sub_cancel_left, ← add_div]
      apply div_le_div_of_nonneg_right _ hden.le
      exact_mod_cast (show i.val + 1 + 1 ≤ j.val by omega)
    obtain ⟨x, hx₁, hx₂⟩ := ((Finset.mem_filter.1 hi).2 :
      (Ioo a.val b.val ∩ Ioo (hardLeafLeft n i) (hardLeafRight n i)).Nonempty)
    obtain ⟨y, hy₁, hy₂⟩ := ((Finset.mem_filter.1 hj).2 :
      (Ioo a.val b.val ∩ Ioo (hardLeafLeft n j) (hardLeafRight n j)).Nonempty)
    have hleaf := hardLeaf_width_ge hn i
    have hpos : 0 < 2 / (n : ℝ) := by
      have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      positivity
    have hdouble : 4 / (n : ℝ) = 2 * (2 / (n : ℝ)) := by ring
    linarith [hx₁.1, hx₂.2, hy₂.1, hy₁.2]
  by_cases ht : T.Nonempty
  · let i := T.min' ht
    have hi : i ∈ T := T.min'_mem ht
    have hsub : T.image Fin.val ⊆ {i.val, i.val + 1} := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
      have hle : i.val ≤ j.val := T.min'_le j hj
      have hjle := hnear i j hi hj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective] at hcard
    exact hcard.trans Finset.card_le_two
  · change T.card ≤ 2
    rw [Finset.not_nonempty_iff_eq_empty.1 ht]
    simp

/-- The left tag probes a prefix at a coordinate. The right tag probes its inverse at a value. -/
abbrev OutputProbe := Point ⊕ Point

theorem goods_output_midpoint_probes (hn : 4 ≤ n) (a b : Point)
    (hwidth : b.val - a.val ≤ 2 / (n : ℝ)) :
    ∃ probes : List OutputProbe, probes.length ≤ 2 ∧
      ∀ j ∈ touchedLeaves n a b, .inl (hardLeafMidpoint n j) ∈ probes := by
  classical
  let probes : List OutputProbe := (touchedLeaves n a b).toList.map (fun j => Sum.inl (hardLeafMidpoint n j))
  refine ⟨probes, ?_, ?_⟩
  · simpa [probes] using touchedLeaves_card_le_two hn a b hwidth
  · intro j hj
    exact List.mem_map.2 ⟨j, Finset.mem_toList.2 hj, rfl⟩

/-- Once the inverse-prefix queries at the physical endpoints return, probe the
midpoints of the leaves meeting the resulting interval. -/
theorem burnt_output_midpoint_probes (hn : 4 ≤ n) (a b : Point) (inverse : Point → Point)
    (hwidth : (inverse b).val - (inverse a).val ≤ 1 / (n : ℝ)) :
    ∃ rest : List OutputProbe, rest.length ≤ 2 ∧
      ([Sum.inr a, Sum.inr b] ++ rest).length ≤ 4 ∧
      ∀ j ∈ touchedLeaves n (inverse a) (inverse b), .inl (hardLeafMidpoint n j) ∈ rest := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hwidth' : (inverse b).val - (inverse a).val ≤ 2 / (n : ℝ) :=
    hwidth.trans (div_le_div_of_nonneg_right (by norm_num) hnR.le)
  obtain ⟨rest, hr, hrest⟩ := goods_output_midpoint_probes hn (inverse a) (inverse b) hwidth'
  exact ⟨rest, hr, by simp; omega, hrest⟩


def narrowGoodsOwners (D : Division n) : Finset (Agent n) := by
  classical
  exact Finset.univ.filter fun i => pieceWidth D i ≤ 2 / (n : ℝ)

def wideBurntOwners (D : Division n) : Finset (Agent n) := by
  classical
  exact Finset.univ.filter fun i => 1 / (2 * (n : ℝ)) ≤ pieceWidth D i

theorem narrowGoodsOwners_card_ge (hn : 0 < n) (D : Division n) (hD : D.Complete) :
    n ≤ 2 * (narrowGoodsOwners D).card := by
  classical
  let N := narrowGoodsOwners D
  let W := Finset.univ.filter fun i : Agent n => ¬ pieceWidth D i ≤ 2 / (n : ℝ)
  have hcard : N.card + W.card = n := by
    simpa [N, W, narrowGoodsOwners] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Agent n))) (fun i => pieceWidth D i ≤ 2 / (n : ℝ))
  have hsum : (W.card : ℝ) * (2 / (n : ℝ)) ≤ 1 := calc
    _ = ∑ _i ∈ W, (2 / (n : ℝ)) := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ W, pieceWidth D i :=
      Finset.sum_le_sum fun i hi => (lt_of_not_ge (Finset.mem_filter.1 hi).2).le
    _ ≤ ∑ i, pieceWidth D i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => measureReal_nonneg
    _ = 1 := sum_pieceWidth D hD
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hw : 2 * (W.card : ℝ) ≤ n := by
    simpa only [one_mul] using (div_le_iff₀ hnR).1 (show 2 * (W.card : ℝ) / n ≤ 1 by
      rwa [show 2 * (W.card : ℝ) / n = (W.card : ℝ) * (2 / (n : ℝ)) by ring])
  have hw' : 2 * W.card ≤ n := by exact_mod_cast hw
  change n ≤ 2 * N.card
  omega

theorem wideBurntOwners_card_ge (hn : 0 < n) (D : Division n) (hD : D.Complete)
    (hwidth : ∀ i, pieceWidth D i ≤ 2 / (n : ℝ)) :
    n ≤ 3 * (wideBurntOwners D).card := by
  classical
  let W := wideBurntOwners D
  let N := Finset.univ.filter fun i : Agent n => ¬ 1 / (2 * (n : ℝ)) ≤ pieceWidth D i
  have hcard : W.card + N.card = n := by
    simpa [W, N, wideBurntOwners] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Agent n))) (fun i => 1 / (2 * (n : ℝ)) ≤ pieceWidth D i)
  have hlarge : (∑ i ∈ W, pieceWidth D i) ≤ (W.card : ℝ) * (2 / (n : ℝ)) := calc
    _ ≤ ∑ _i ∈ W, (2 / (n : ℝ)) := Finset.sum_le_sum fun i _ => hwidth i
    _ = _ := by simp [nsmul_eq_mul]
  have htiny : (∑ i ∈ N, pieceWidth D i) ≤ (N.card : ℝ) * (1 / (2 * (n : ℝ))) := calc
    _ ≤ ∑ _i ∈ N, (1 / (2 * (n : ℝ))) :=
      Finset.sum_le_sum fun i hi => (lt_of_not_ge (Finset.mem_filter.1 hi).2).le
    _ = _ := by simp [nsmul_eq_mul]
  have hsum : (∑ i ∈ W, pieceWidth D i) + (∑ i ∈ N, pieceWidth D i) = 1 := by
    rw [← sum_pieceWidth D hD]
    exact Finset.sum_filter_add_sum_filter_not _ (fun i => 1 / (2 * (n : ℝ)) ≤ pieceWidth D i) _
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hscale : 0 < 2 * (n : ℝ) := by positivity
  have hw : 2 * (n : ℝ) ≤ 4 * (W.card : ℝ) + N.card := by
    simpa only [one_mul] using (le_div_iff₀ hscale).1 (show
      1 ≤ (4 * (W.card : ℝ) + N.card) / (2 * (n : ℝ)) by
      rw [show (4 * (W.card : ℝ) + N.card) / (2 * (n : ℝ)) =
        (W.card : ℝ) * (2 / (n : ℝ)) +
          (N.card : ℝ) * (1 / (2 * (n : ℝ))) by ring]
      linarith)
  have hw' : 2 * n ≤ 4 * W.card + N.card := by exact_mod_cast hw
  change n ≤ 3 * W.card
  omega

theorem output_probe_budget (q entries raw additional : ℕ) (hraw : raw ≤ 2 * q)
    (hentries : entries ≤ 2 * q + 1) (hadditional : additional ≤ 4 * entries) :
    raw + additional ≤ 10 * q + 4 := by
  omega

/-- If every candidate exceeded the heavy-edge budget, the probes paid by the
candidates alone would already exceed the available probes. -/
theorem exists_low_probe_owner (hn : 100 ≤ n) (C q : ℕ) (hC : 0 < C)
    (hdepth : 4 * C ≤ hardTreeDepth n) (hcutoff : 1000 * C * q < n * hardTreeDepth n)
    (candidates : Finset (Agent n)) (hcandidates : n ≤ 3 * candidates.card)
    (probes : Agent n → ℕ) (hprobes : (∑ i, probes i) ≤ 10 * q + 4) :
    ∃ i ∈ candidates, probes i ≤ hardTreeDepth n / (16 * C) := by
  by_contra! h
  have hpos : 0 < 16 * C := by positivity
  have hlower (i : Agent n) (hi : i ∈ candidates) : hardTreeDepth n ≤ (16 * C) * probes i :=
    by simpa [Nat.mul_comm] using ((Nat.div_lt_iff_lt_mul hpos).1 (h i hi)).le
  have hsum : candidates.card * hardTreeDepth n ≤ 16 * C * ∑ i, probes i := calc
    _ = ∑ _i ∈ candidates, hardTreeDepth n := by simp
    _ ≤ ∑ i ∈ candidates, 16 * C * probes i := Finset.sum_le_sum hlower
    _ ≤ ∑ i, 16 * C * probes i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := (Finset.mul_sum ..).symm
  have hlower' : n * hardTreeDepth n ≤ (48 * C) * (10 * q + 4) := calc
    _ ≤ (3 * candidates.card) * hardTreeDepth n := Nat.mul_le_mul_right _ hcandidates
    _ = 3 * (candidates.card * hardTreeDepth n) := by ring
    _ ≤ 3 * (16 * C * ∑ i, probes i) := Nat.mul_le_mul_left _ hsum
    _ = (48 * C) * ∑ i, probes i := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hprobes
  have hbig := Nat.mul_le_mul hn hdepth
  nlinarith


theorem goods_fails_of_low_density (hn : 0 < n) (rho : ℝ) (hpos : 0 < rho)
    (D : Division n) (hD : D.Complete) (profile : Profile n) (i : Agent n)
    (htotal : (profile i).total = 1) (hshort : i ∈ narrowGoodsOwners D)
    (hdensity : ∀ j : Fin D.1, (D.2 j).1 = i →
      (profile i).measure.real (D.2 j).2.points ≤ (rho / 4) * entryWidth D j) :
    ¬ CakeShareAtLeast rho D profile := by
  classical
  intro h
  have hwidth : pieceWidth D i ≤ 2 / (n : ℝ) := (Finset.mem_filter.1 hshort).2
  have hmass : (profile i).measure.real (D.piece i) ≤ (rho / 4) * pieceWidth D i := by
    rw [piece_mass_eq_entry_sum D hD, pieceWidth_eq_entry_sum D hD, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : (D.2 j).1 = i
    · simpa [hj] using hdensity j hj
    · simp [hj]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hstrict : (rho / 4) * (2 / (n : ℝ)) < rho / (n : ℝ) := by
    rw [show (rho / 4) * (2 / (n : ℝ)) = (rho / 2) / (n : ℝ) by ring]
    exact div_lt_div_of_pos_right (by linarith) hnR
  have hbound := hmass.trans (mul_le_mul_of_nonneg_left hwidth (by positivity : 0 ≤ rho / 4))
  have hshare := h i
  rw [htotal, mul_one] at hshare
  exact (not_lt_of_ge hshare) (hbound.trans_lt hstrict)

theorem burnt_fails_of_low_density (hn : 0 < n) (D : Division n) (hD : D.Complete)
    (profile : Profile n) (i : Agent n) (htotal : (profile i).total = 1)
    (hwide : i ∈ wideBurntOwners D)
    (hdensity : ∀ j : Fin D.1, (D.2 j).1 = i →
      entryWidth D j ≤ (1 / 4 : ℝ) * (profile i).measure.real (D.2 j).2.points) :
    ¬ D.Proportional .burntCake profile := by
  classical
  intro h
  have hwidth : 1 / (2 * (n : ℝ)) ≤ pieceWidth D i := (Finset.mem_filter.1 hwide).2
  have hmass : pieceWidth D i ≤ (1 / 4 : ℝ) * (profile i).measure.real (D.piece i) := by
    rw [pieceWidth_eq_entry_sum D hD, piece_mass_eq_entry_sum D hD, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : (D.2 j).1 = i
    · simpa [hj] using hdensity j hj
    · simp [hj]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hshare : (profile i).measure.real (D.piece i) ≤ 1 / (n : ℝ) := by
    simpa [htotal] using h i
  have hstrict : (1 / 4 : ℝ) * (1 / (n : ℝ)) < 1 / (2 * (n : ℝ)) := by
    rw [show (1 / 4 : ℝ) * (1 / (n : ℝ)) = (1 / 4 : ℝ) / (n : ℝ) by ring,
      show 1 / (2 * (n : ℝ)) = (1 / 2 : ℝ) / (n : ℝ) by ring]
    exact div_lt_div_of_pos_right (by norm_num) hnR
  have hbound := hmass.trans (mul_le_mul_of_nonneg_left hshare (by norm_num : 0 ≤ (1 / 4 : ℝ)))
  exact (not_lt_of_ge hwidth) (hbound.trans_lt hstrict)

theorem hardTreeDepth_log_growth (C : ℕ) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 100 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n →
        c * (n : ℝ) * Real.log (n : ℝ) ≤
          (n : ℝ) * (hardTreeDepth n : ℝ) / (1000 * (C : ℝ)) := by
  let L := Real.log 4 + 2 * Real.log 3
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hL : 0 < L := by dsimp [L]; positivity
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  have hscale : 0 < 1000 * (C : ℝ) := by positivity
  refine ⟨1 / ((1000 * (C : ℝ)) * L), by positivity, 100, le_rfl, ?_⟩
  intro n hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : 1 ≤ hardTreeDepth n := Nat.le_log_of_pow_le (by decide) (by simp; omega)
  have hnat : n < (3 ^ (hardTreeDepth n + 1)) * 4 :=
    (Nat.div_lt_iff_lt_mul (by decide)).1 (Nat.lt_pow_succ_log_self (by decide) (n / 4))
  have hR : (n : ℝ) ≤ 4 * (3 : ℝ) ^ (hardTreeDepth n + 1) := by
    exact_mod_cast (by simpa [Nat.mul_comm] using hnat.le : n ≤ 4 * 3 ^ (hardTreeDepth n + 1))
  have hlog := Real.log_le_log hnR hR
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
  have hdR : (1 : ℝ) ≤ hardTreeDepth n := by exact_mod_cast hd
  have hlog' : Real.log (n : ℝ) ≤ (hardTreeDepth n : ℝ) * L := by
    dsimp [L]
    nlinarith [mul_le_mul_of_nonneg_right hdR hl4.le, mul_le_mul_of_nonneg_right hdR hl3.le]
  have hscaled : Real.log (n : ℝ) / L ≤ hardTreeDepth n := (div_le_iff₀ hL).2 hlog'
  calc
    _ = ((n : ℝ) / (1000 * (C : ℝ))) * (Real.log (n : ℝ) / L) := by
      field_simp
    _ ≤ ((n : ℝ) / (1000 * (C : ℝ))) * (hardTreeDepth n : ℝ) :=
      mul_le_mul_of_nonneg_left hscaled (by positivity)
    _ = _ := by ring

open ValueTree

private theorem index_lt_pow (p : Path) : index p < 3 ^ p.length := by
  induction p using List.reverseRecOn with
  | nil => norm_num [index]
  | append_singleton p c ih =>
    simp only [index, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_append, List.length_singleton, pow_succ']
    have hc := c.isLt
    change 3 * index p + c.val < 3 * 3 ^ p.length
    omega

private def indexOfLeaf (p : Path) (hp : p.length = hardTreeDepth n) : HardLeaf n :=
  ⟨index p, hp ▸ index_lt_pow p⟩

private theorem indexOfLeaf_endpoints (p : Path) (hp : p.length = hardTreeDepth n) :
    hardLeafLeft n (indexOfLeaf p hp) = left p ∧
      hardLeafRight n (indexOfLeaf p hp) = right p := by
  constructor
  · simp [left, width, indexOfLeaf, hardLeafLeft, hp, div_eq_mul_inv]
  · simp [right, left, width, indexOfLeaf, hardLeafRight, hp, div_eq_mul_inv]
    ring

private theorem hardLeaf_ordered {i j : HardLeaf n} (hij : i < j) :
    hardLeafRight n i ≤ hardLeafLeft n j := by
  have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt hij)
  exact div_le_div_of_nonneg_right h (by positivity)

private theorem midpoint_index (p : Path) (hp : p.length = hardTreeDepth n) (i : HardLeaf n)
    (hm : hardLeafMidpoint n i ∈ physicalCell p) : indexOfLeaf p hp = i := by
  let j := indexOfLeaf p hp
  obtain ⟨hl, hr⟩ := indexOfLeaf_endpoints p hp
  have hm' : hardLeafLeft n j ≤ (hardLeafMidpoint n i).val ∧
      (hardLeafMidpoint n i).val ≤ hardLeafRight n j := by
    exact ⟨hl.trans_le hm.1, hm.2.trans_eq hr.symm⟩
  obtain ⟨hiL, hiR⟩ := hardLeafMidpoint_mem i
  rcases lt_trichotomy j i with hj | he | hj
  · exact (hiL.not_ge (hm'.2.trans (hardLeaf_ordered hj))).elim
  · exact he
  · exact (hiR.not_ge ((hardLeaf_ordered hj).trans hm'.1)).elim

private def leafInterior (g : HardLeaf n) : Set Point :=
  {x | hardLeafLeft n g < x.val ∧ x.val < hardLeafRight n g}

private theorem leafInterior_measurable (g : HardLeaf n) : MeasurableSet (leafInterior g) :=
  measurableSet_Ioo.preimage continuous_subtype_val.measurable

private theorem leafInterior_disjoint {g j : HardLeaf n} (hne : g ≠ j) :
    Disjoint (leafInterior g) (leafInterior j) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact Set.disjoint_left.mpr fun x hg hj =>
      (not_lt_of_ge (hardLeaf_ordered h)) (hj.1.trans hg.2)
  · exact Set.disjoint_left.mpr fun x hg hj =>
      (not_lt_of_ge (hardLeaf_ordered h)) (hg.1.trans hj.2)

private def gridEdges (n : ℕ) : Set Point :=
  ⋃ g : HardLeaf n, {x | x.val = hardLeafLeft n g ∨ x.val = hardLeafRight n g}

private theorem gridEdges_null (n : ℕ) (μ : Measure Point) [NullSingletonClass μ] :
    μ (gridEdges n) = 0 := by
  apply measure_iUnion_null
  intro g
  have hsub (u : ℝ) : {x : Point | x.val = u}.Subsingleton := by
    intro x hx y hy
    exact Subtype.ext (hx.trans hy.symm)
  exact measure_union_null ((hsub _).measure_zero μ) ((hsub _).measure_zero μ)

private theorem leaf_restrictions_ae (μ : Measure Point) [NullSingletonClass μ] (a b : Point)
    (S : Set Point) (hsub : S ⊆ Icc a b) :
    S =ᵐ[μ] ⋃ g ∈ touchedLeaves n a b, S ∩ leafInterior g := by
  classical
  let bad : Set Point := ({a} ∪ {b}) ∪ gridEdges n
  have hbad : μ bad = 0 := measure_union_null
    (measure_union_null (measure_singleton a) (measure_singleton b)) (gridEdges_null n μ)
  have he : ∀ᵐ x ∂μ, x ∉ bad := ae_iff.mpr (by simpa using hbad)
  filter_upwards [he] with x hx
  apply propext
  constructor
  · intro hxS
    have hax : a < x := lt_of_le_of_ne (hsub hxS).1 (fun e => hx (Or.inl (Or.inl e.symm)))
    have hxb : x < b := lt_of_le_of_ne (hsub hxS).2 (fun e => hx (Or.inl (Or.inr e)))
    obtain ⟨p, hp, hxP⟩ := gridGeometry.2.2 (hardTreeDepth n) x
    let g : HardLeaf n := indexOfLeaf p hp
    obtain ⟨hl, hr⟩ := indexOfLeaf_endpoints p hp
    have hlx : hardLeafLeft n g < x.val := lt_of_le_of_ne (hl.trans_le hxP.1)
      fun e => hx (Or.inr (mem_iUnion.mpr ⟨g, Or.inl e.symm⟩))
    have hxr : x.val < hardLeafRight n g := lt_of_le_of_ne (hxP.2.trans_eq hr.symm)
      fun e => hx (Or.inr (mem_iUnion.mpr ⟨g, Or.inr e⟩))
    have hg : g ∈ touchedLeaves n a b := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.val, ⟨hax, hxb⟩, ⟨hlx, hxr⟩⟩
    exact mem_iUnion.mpr ⟨g, mem_iUnion.mpr ⟨hg, hxS, hlx, hxr⟩⟩
  · intro hm
    obtain ⟨g, hm⟩ := mem_iUnion.mp hm
    obtain ⟨_, hm⟩ := mem_iUnion.mp hm
    exact hm.1

private theorem measure_leaf_restrictions (μ : Measure Point) [IsFiniteMeasure μ]
    [NullSingletonClass μ] (a b : Point) (S : Set Point) (hS : MeasurableSet S) (hsub : S ⊆ Icc a b) :
    μ.real S = ∑ g ∈ touchedLeaves n a b, μ.real (S ∩ leafInterior g) := by
  have hdis : Set.PairwiseDisjoint ((touchedLeaves n a b : Finset (HardLeaf n)) : Set (HardLeaf n))
      (fun g => S ∩ leafInterior g) := by
    intro g _ j _ hne
    exact (leafInterior_disjoint hne).mono inter_subset_right inter_subset_right
  exact (measureReal_congr (leaf_restrictions_ae μ a b S hsub)).trans
    (measureReal_biUnion_finset hdis (fun g _ => hS.inter (leafInterior_measurable g)))

/-- Sum two-sided density estimates on the leaves meeting a physical interval. -/
theorem span_density_bounds_of_leaves (μ : Measure Point) [IsFiniteMeasure μ]
    [NullSingletonClass μ] (d : ℕ) (hd : d = hardTreeDepth n)
    (lower upper : ℝ) (a b : Point) (S : Set Point) (hS : MeasurableSet S)
    (hsub : S ⊆ Icc a b)
    (hLocal : ∀ g ∈ touchedLeaves n a b, ∃ p : Path, p.length = d ∧
      hardLeafMidpoint n g ∈ physicalCell p ∧ ∀ U : Set Point, MeasurableSet U →
        U ⊆ physicalCell p →
        lower * (volume : Measure Point).real U ≤ μ.real U ∧
          μ.real U ≤ upper * (volume : Measure Point).real U) :
    lower * (volume : Measure Point).real S ≤ μ.real S ∧
      μ.real S ≤ upper * (volume : Measure Point).real S := by
  rw [measure_leaf_restrictions μ a b S hS hsub,
    measure_leaf_restrictions (volume : Measure Point) a b S hS hsub,
    Finset.mul_sum, Finset.mul_sum]
  have hBounds (g : HardLeaf n) (hg : g ∈ touchedLeaves n a b) :=
    show lower * (volume : Measure Point).real (S ∩ leafInterior g) ≤
        μ.real (S ∩ leafInterior g) ∧
      μ.real (S ∩ leafInterior g) ≤ upper * (volume : Measure Point).real (S ∩ leafInterior g) from by
      obtain ⟨p, hp, hmid, hDensity⟩ := hLocal g hg
      have dp : p.length = hardTreeDepth n := hp.trans hd
      have he := midpoint_index p dp g hmid
      obtain ⟨hl, hr⟩ := indexOfLeaf_endpoints p dp
      rw [he] at hl hr
      have hIntersection : S ∩ leafInterior g ⊆ physicalCell p :=
        fun _ hx => ⟨hl.symm.trans_le hx.2.1.le, hx.2.2.le.trans_eq hr⟩
      exact hDensity _ (hS.inter (leafInterior_measurable g)) hIntersection
  exact ⟨Finset.sum_le_sum fun g hg => (hBounds g hg).1,
    Finset.sum_le_sum fun g hg => (hBounds g hg).2⟩

private theorem span_density_bound {P : Parameters} {T : Selector} {F : Point ≃o Point}
    (hF : FitsCDF P T F) {goods burnt : CakeMeasure} (hμ : UsesCDF F goods burnt)
    (hd : P.depth = hardTreeDepth n) (ρ : ℝ) (a b : Point) (S : Set Point)
    (hS : MeasurableSet S) (hsub : S ⊆ Icc a b)
    (hsmall : ∀ g ∈ touchedLeaves n a b, ∃ p : Path, p.length = P.depth ∧
      hardLeafMidpoint n g ∈ physicalCell p ∧ density P T p ≤ ρ) :
    goods.measure.real S ≤ ρ * (volume : Measure Point).real S := by
  rw [measure_leaf_restrictions goods.measure a b S hS hsub,
    measure_leaf_restrictions (volume : Measure Point) a b S hS hsub, Finset.mul_sum]
  refine Finset.sum_le_sum fun g hg => ?_
  obtain ⟨p, hp, hmid, hrho⟩ := hsmall g hg
  have dp : p.length = hardTreeDepth n := hp.trans hd
  have he := midpoint_index p dp g hmid
  have ⟨hl, hr⟩ := indexOfLeaf_endpoints p dp
  rw [he] at hl hr
  have hLocal : S ∩ leafInterior g ⊆ physicalCell p := by
    intro x hx
    refine ⟨?_, ?_⟩
    · exact hl.symm.trans_le hx.2.1.le
    · exact hx.2.2.le.trans_eq hr
  rw [(measureDensity hF hμ).2 p hp _ (hS.inter (leafInterior_measurable g)) hLocal]
  exact mul_le_mul_of_nonneg_right hrho measureReal_nonneg

open ValueTreeReplay TranscriptExtension

private def RecordedMidpoint {P : Parameters} (L : Ledger P n) (i : Agent n) (g : HardLeaf n) : Prop :=
  ∃ leaf : Path, (L.trees i).Exposed leaf ∧ hardLeafMidpoint n g ∈ physicalCell leaf

private theorem RecordedMidpoint.refines {P : Parameters} {A B : Ledger P n} {i : Agent n}
    {g : HardLeaf n} (h : RecordedMidpoint A i g) (hAB : A.Refines B) : RecordedMidpoint B i g := by
  obtain ⟨leaf, hleaf, hpos⟩ := h
  exact ⟨leaf, (hAB i).exposed hleaf, hpos⟩

private theorem cover_midpoints {P : Parameters} (L : Ledger P n) (i : Agent n)
    (leaves : Finset (HardLeaf n)) :
    ∃ B : Ledger P n, L.Refines B ∧ B.total ≤ L.total + leaves.card ∧
      ∀ g ∈ leaves, RecordedMidpoint B i g := by
  classical
  induction leaves using Finset.induction_on generalizing L with
  | empty => exact ⟨L, Ledger.Refines.refl L, by simp, by simp⟩
  | insert g leaves hmem ih =>
    obtain ⟨B, leaf, _, hRef, hCount, hEx, hMid, _⟩ := L.probe i (.prefix (hardLeafMidpoint n g))
    obtain ⟨C, hRef', hCount', hDone⟩ := ih B
    refine ⟨C, hRef.trans hRef', ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hmem]
      omega
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨leaf, (hRef' i).exposed hEx, hMid⟩
      · exact hDone j hj

private def CoveredEntry {P : Parameters} (kind : Kind) (L : Ledger P n)
    (D : Division n) (j : Fin D.1) : Prop :=
  let i := (D.2 j).1
  let I := (D.2 j).2
  match kind with
  | .cake => i ∈ narrowGoodsOwners D →
    ∀ g ∈ touchedLeaves n I.1 I.2.1, RecordedMidpoint L i g
  | .burntCake => ∀ C : Completion .burntCake L,
    let a := (C i).cdf.symm I.1
    let b := (C i).cdf.symm I.2.1
    b.val - a.val ≤ 1 / (n : ℝ) → ∀ g ∈ touchedLeaves n a b, RecordedMidpoint L i g

private theorem CoveredEntry.refines {P : Parameters} {kind : Kind} {A B : Ledger P n}
    {D : Division n} {j : Fin D.1} (h : CoveredEntry kind A D j) (hAB : A.Refines B) :
    CoveredEntry kind B D j := by
  cases kind with
  | cake =>
    intro hc g hg
    exact (h hc g hg).refines hAB
  | burntCake =>
    dsimp only [CoveredEntry] at h ⊢
    intro C h' g hg
    exact (h (C.weaken hAB) h' g hg).refines hAB

theorem entry_span_width (D : Division n) (j : Fin D.1) :
    (D.2 j).2.2.1.val - (D.2 j).2.1.val ≤ pieceWidth D (D.2 j).1 := by
  by_cases h : (D.2 j).2.1 ≤ (D.2 j).2.2.1
  · have hs := measureReal_mono (μ := (volume : Measure Point)) (interval_subset_piece D j)
    rwa [interval_volume_eq_sub _ h] at hs
  · have he : (D.2 j).2.2.1.val ≤ (D.2 j).2.1.val := (not_le.mp h).le
    exact (sub_nonpos.mpr he).trans measureReal_nonneg

private theorem one_entry_probes {P : Parameters} (hn : 4 ≤ n) (kind : Kind) (L : Ledger P n)
    (D : Division n) (j : Fin D.1) :
    ∃ B : Ledger P n, L.Refines B ∧ B.total ≤ L.total + 4 ∧ CoveredEntry kind B D j := by
  let i := (D.2 j).1
  let I := (D.2 j).2
  cases kind with
  | cake =>
    by_cases hi : i ∈ narrowGoodsOwners D
    · have hspan : I.2.1.val - I.1.val ≤ 2 / (n : ℝ) :=
        (entry_span_width D j).trans (Finset.mem_filter.mp hi).2
      obtain ⟨B, hRef, hCount, hDone⟩ := cover_midpoints L i (touchedLeaves n I.1 I.2.1)
      have hCard := touchedLeaves_card_le_two hn I.1 I.2.1 hspan
      exact ⟨B, hRef, by omega, fun _ g hg => hDone g hg⟩
    · exact ⟨L, Ledger.Refines.refl L, by omega, fun hi' => (hi hi').elim⟩
  | burntCake =>
    obtain ⟨L₁, _, a, hR₁, hCost₁, _, _, hA⟩ := L.probe i (.inverse I.1)
    obtain ⟨L₂, _, b, hR₂, hCost₂, _, _, hB⟩ := L₁.probe i (.inverse I.2.1)
    have hfixed {B : Ledger P n} (hR : L₂.Refines B) (C : Completion .burntCake B) :
        (C i).cdf.symm I.1 = a ∧ (C i).cdf.symm I.2.1 = b :=
      ⟨hA .burntCake ((C.weaken hR).weaken hR₂), hB .burntCake (C.weaken hR)⟩
    by_cases hsmall : b.val - a.val ≤ 1 / (n : ℝ)
    · have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hspan : b.val - a.val ≤ 2 / (n : ℝ) :=
        hsmall.trans (div_le_div_of_nonneg_right (by norm_num) hnR.le)
      obtain ⟨B, hR, hcost, hDone⟩ := cover_midpoints L₂ i (touchedLeaves n a b)
      have hCard := touchedLeaves_card_le_two hn a b hspan
      refine ⟨B, hR₁.trans (hR₂.trans hR), by omega, ?_⟩
      dsimp only [CoveredEntry]
      intro C _ g hg
      change g ∈ touchedLeaves n ((C i).cdf.symm I.1) ((C i).cdf.symm I.2.1) at hg
      obtain ⟨ha, hb⟩ := hfixed hR C
      rw [ha, hb] at hg
      exact hDone g hg
    · refine ⟨L₂, hR₁.trans hR₂, by omega, ?_⟩
      dsimp only [CoveredEntry]
      intro C h' _ _
      change ((C i).cdf.symm I.2.1).val - ((C i).cdf.symm I.1).val ≤ 1 / (n : ℝ) at h'
      obtain ⟨ha, hb⟩ := hfixed (Ledger.Refines.refl L₂) C
      rw [ha, hb] at h'
      exact (hsmall h').elim

private theorem cover_entries {P : Parameters} (hn : 4 ≤ n) (kind : Kind) (L : Ledger P n)
    (D : Division n) (entries : Finset (Fin D.1)) :
    ∃ B : Ledger P n, L.Refines B ∧ B.total ≤ L.total + 4 * entries.card ∧
      ∀ j ∈ entries, CoveredEntry kind B D j := by
  classical
  induction entries using Finset.induction_on generalizing L with
  | empty => exact ⟨L, Ledger.Refines.refl L, by simp, by simp⟩
  | insert j entries hj ih =>
    obtain ⟨A, hRA, hCost, hCovered⟩ := one_entry_probes hn kind L D j
    obtain ⟨B, hRB, hCount, hDone⟩ := ih A
    refine ⟨B, hRA.trans hRB, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hj]
      omega
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hCovered.refines hRB
      · exact hDone k hk

private theorem burnt_entry_mass {P : Parameters} {L : Ledger P n} (C : Completion .burntCake L)
    (D : Division n) (j : Fin D.1) :
    let R := C (D.2 j).1
    let I := (D.2 j).2
    ((R.cdf.symm I.2.1).val - (R.cdf.symm I.1).val) ≤ R.burnt.measure.real I.points := by
  dsimp only
  let R := C (D.2 j).1
  let I := (D.2 j).2
  by_cases hI : I.1 ≤ I.2.1
  · rw [interval_measure_eval, (R.evals I.1 I.2.1 hI).2]
  · have hl : (R.cdf.symm I.2.1).val ≤ (R.cdf.symm I.1).val :=
      R.cdf.symm.monotone (not_le.mp hI).le
    exact (sub_nonpos.mpr hl).trans measureReal_nonneg

private theorem count_cast_bound {P : Parameters} (C : ℕ) (hC : 0 < C)
    (hd : P.depth = hardTreeDepth n) (hCc : P.C = C) (count : ℕ)
    (hcount : count ≤ hardTreeDepth n / (16 * C)) :
    (count : ℝ) ≤ (P.depth : ℝ) / (16 * P.C) := by
  rw [hd, hCc]
  have hCR : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast (Nat.le_div_iff_mul_le (by omega : 0 < 16 * C)).mp hcount

private theorem exposed_density_for_owner {P : Parameters} {L : Ledger P n} {kind : Kind}
    (C : Completion kind L) (i : Agent n) (ρ : ℝ)
    (hsmall : Real.exp (1 / 16 - 15 * P.C / 32) < ρ / 4)
    (hbound : (L.counts i : ℝ) ≤ (P.depth : ℝ) / (16 * P.C))
    (g : HardLeaf n) (hRecorded : RecordedMidpoint L i g) :
    ∃ leaf : Path, leaf.length = P.depth ∧ hardLeafMidpoint n g ∈ physicalCell leaf ∧
      density P (C i).selector leaf ≤ ρ / 4 := by
  obtain ⟨leaf, hEx, hm⟩ := hRecorded
  have h := exposedLowDensity (L.trees i) (L.counts i) ρ hsmall hbound (L.heavyBound i)
    (C i).selector (C i).agrees leaf hEx
  exact ⟨leaf, hEx.1, hm, h.2.le⟩

private theorem compressed_counterexample {P : Parameters} {kind : Kind} {p : Protocol n}
    (S : RawState kind p P) (C : ℕ) (hC : 0 < C) (h100 : 100 ≤ n)
    (hd : P.depth = hardTreeDepth n) (hCc : P.C = C) (hdepth : 4 * C ≤ hardTreeDepth n)
    (rho : ℝ) (hpos : 0 < rho) (hle : rho ≤ 1)
    (hsmall : Real.exp (1 / 16 - 15 * P.C / 32) < rho / 4)
    (hcut : 1000 * C * S.events.length < n * hardTreeDepth n)
    (D : Division n) (hD : D.Complete) (hentries : D.1 ≤ 2 * S.events.length + 1) :
    ∃ profile : Profile n, Compatible profile S.events ∧ ¬ DeterministicGoal kind rho D profile := by
  obtain ⟨B, hR, hCost, hCovered⟩ := cover_entries (by omega : 4 ≤ n) kind S.ledger D Finset.univ
  have hTotal : (∑ i, B.counts i) ≤ 10 * S.events.length + 4 := by
    have hCost' : B.total ≤ S.ledger.total + 4 * D.1 := by simpa using hCost
    exact hCost'.trans (output_probe_budget _ _ _ _ S.charge hentries le_rfl)
  have hn : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hCompat (E : Completion kind B) : Compatible E.profile S.events := by
    simpa only [Completion.weaken_profile] using S.compatible (E.weaken hR)
  cases kind with
  | cake =>
    obtain ⟨E⟩ := Completion.exists .cake B
    obtain ⟨i, hi, hFew⟩ := exists_low_probe_owner h100 C S.events.length hC hdepth hcut
      (narrowGoodsOwners D) (by have := narrowGoodsOwners_card_ge hn D hD; omega) B.counts hTotal
    have hBound := count_cast_bound C hC hd hCc (B.counts i) hFew
    refine ⟨E.profile, hCompat E, fun h => ?_⟩
    apply goods_fails_of_low_density hn rho hpos D hD E.profile i (E i).total hi ?_ h.2
    intro j hj
    let I := (D.2 j).2
    change (E i).goods.measure.real I.points ≤ (rho / 4) * (volume : Measure Point).real I.points
    apply span_density_bound (E i).fits (E i).uses hd (rho / 4) I.1 I.2.1 I.points
      (measurableSet_interval I) (interval_bounds I).2
    intro g hg
    have hrecord : RecordedMidpoint B i g := by
      have hc := hCovered j (Finset.mem_univ j)
      change (D.2 j).1 ∈ narrowGoodsOwners D →
        ∀ g ∈ touchedLeaves n I.1 I.2.1, RecordedMidpoint B (D.2 j).1 g at hc
      rw [hj] at hc
      exact hc hi g hg
    exact exposed_density_for_owner E i rho hsmall hBound g hrecord
  | burntCake =>
    obtain ⟨E⟩ := Completion.exists .burntCake B
    by_cases hfair : D.Proportional .burntCake E.profile
    · have hsmall' : Real.exp (1 / 16 - 15 * P.C / 32) < (1 : ℝ) / 4 :=
        hsmall.trans_le (div_le_div_of_nonneg_right hle (by norm_num))
      have hcost (i : Agent n) : (E i).burnt.measure.real (D.piece i) ≤ 1 / (n : ℝ) := by
        have h := hfair i
        change (E i).burnt.measure.real (D.piece i) ≤ (E i).burnt.total / (n : ℝ) at h
        rwa [(E i).burntTotal] at h
      have hwidth (i : Agent n) : pieceWidth D i ≤ 2 / (n : ℝ) := calc
        _ ≤ 2 * (E i).burnt.measure.real (D.piece i) :=
          ((measureDensity (E i).fits (E i).uses).1 _ (measurableSet_piece D i)).2
        _ ≤ 2 * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left (hcost i) (by norm_num)
        _ = _ := by ring
      obtain ⟨i, hi, hFew⟩ := exists_low_probe_owner h100 C S.events.length hC hdepth hcut
        (wideBurntOwners D) (wideBurntOwners_card_ge hn D hD hwidth) B.counts hTotal
      have hBound := count_cast_bound C hC hd hCc (B.counts i) hFew
      have hLocal (j : Fin D.1) (hj : (D.2 j).1 = i) :
          entryWidth D j ≤ (1 / 4 : ℝ) * (E.profile i).measure.real (D.2 j).2.points := by
        let I := (D.2 j).2
        let R := E i
        let a := R.cdf.symm I.1
        let b := R.cdf.symm I.2.1
        have hI : MeasurableSet I.points := measurableSet_interval I
        have hWidth : b.val - a.val ≤ 1 / (n : ℝ) := by
          have hEntry := burnt_entry_mass E D j
          dsimp only at hEntry
          rw [hj] at hEntry
          exact hEntry.trans ((measureReal_mono (μ := R.burnt.measure) (by
            simpa only [hj] using interval_subset_piece D j)).trans (hcost i))
        obtain ⟨hMeas, hGoods, hBurnt⟩ := R.dual I.points hI
        change (volume : Measure Point).real I.points ≤ (1 / 4 : ℝ) * R.burnt.measure.real I.points
        rw [← hGoods, hBurnt]
        apply span_density_bound R.fits R.uses hd (1 / 4) a b (R.cdf.symm '' I.points) hMeas
        · rintro x ⟨y, hy, rfl⟩
          exact ⟨R.cdf.symm.monotone ((interval_bounds I).2 hy).1,
            R.cdf.symm.monotone ((interval_bounds I).2 hy).2⟩
        · intro g hg
          have hc := hCovered j (Finset.mem_univ j)
          change ∀ E' : Completion .burntCake B,
              ((E' (D.2 j).1).cdf.symm I.2.1).val - ((E' (D.2 j).1).cdf.symm I.1).val ≤
                1 / (n : ℝ) →
              ∀ g ∈ touchedLeaves n ((E' (D.2 j).1).cdf.symm I.1) ((E' (D.2 j).1).cdf.symm I.2.1),
                RecordedMidpoint B (D.2 j).1 g at hc
          rw [hj] at hc
          have hsmallLeaf := exposed_density_for_owner E i 1 hsmall' hBound g (hc E hWidth g hg)
          exact hsmallLeaf
      exact (burnt_fails_of_low_density hn D hD E.profile i (E i).total hi hLocal hfair).elim
    · exact ⟨E.profile, hCompat E, fun h => hfair h.2⟩

abbrev UniversallyLegal (p : Protocol n) : Prop := ValueTreeReplay.UniversallyLegal p

/-- Run the hard trees to the cutoff or obtain a compatible obstruction to every compressed output. -/
theorem exists_valueTree_budget_trace (kind : Kind) (rho : ℝ)
    (hpos : 0 < rho) (hle : rho ≤ 1) :
    ∃ C : ℕ, 0 < C ∧ ∃ n₀ : ℕ, 100 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ p : Protocol n,
        IsDeterministic p → UniversallyLegal p →
        ∃ events : List (QueryEvent n), Follows p events ∧
          (∃ profile : Profile n, Compatible profile events) ∧
          (n * hardTreeDepth n ≤ 1000 * C * events.length ∨
            ∃ D : Division n, p.next (observedProtocolHistory events) = .inr (.inr D) ∧
              ∀ D' : Division n, D'.Complete → D'.1 ≤ 2 * events.length + 1 →
                (∀ j, (D'.2 j).2.1 ∈ traceEndpoints events ∧
                  (D'.2 j).2.2.1 ∈ traceEndpoints events) →
                ∃ profile : Profile n,
                  Compatible profile events ∧ ¬ DeterministicGoal kind rho D' profile) := by
  obtain ⟨c, hc, hsmall⟩ := smallDensityConstant rho hpos
  let C := max 1 (Nat.ceil c)
  have hC : 0 < C := (Nat.zero_lt_one).trans_le (le_max_left _ _)
  have hCc : c ≤ (C : ℝ) := (Nat.le_ceil c).trans (Nat.cast_le.mpr (le_max_right _ _))
  let n₀ := max 100 (4 * 3 ^ (4 * C))
  refine ⟨C, hC, n₀, le_max_left _ _, ?_⟩
  intro n hn p hdet hlegal
  have h100 : 100 ≤ n := (le_max_left _ _).trans hn
  have hdepth : 4 * C ≤ hardTreeDepth n := by
    refine Nat.le_log_of_pow_le (by norm_num) ((Nat.le_div_iff_mul_le (by norm_num)).mpr ?_)
    simpa only [mul_comm] using (le_max_right 100 (4 * 3 ^ (4 * C))).trans hn
  let P : Parameters := ⟨hardTreeDepth n, (C : ℝ), hc.trans hCc, by exact_mod_cast hdepth⟩
  have hSmall : Real.exp (1 / 16 - 15 * P.C / 32) < rho / 4 :=
    (Real.exp_le_exp.mpr (show 1 / 16 - 15 * (C : ℝ) / 32 ≤ 1 / 16 - 15 * c / 32 by
      linarith only [hCc])).trans_lt hsmall
  obtain ⟨S, hLen | ⟨D, hRet⟩⟩ := raw_prefix kind p P hdet hlegal (n * hardTreeDepth n)
  · obtain ⟨E⟩ := Completion.exists kind S.ledger
    refine ⟨S.events, S.follows, ⟨E.profile, S.compatible E⟩, Or.inl ?_⟩
    rw [hLen]
    have hmul : 1 ≤ 1000 * C := by nlinarith
    simpa using Nat.mul_le_mul_right (n * hardTreeDepth n) hmul
  · obtain ⟨E⟩ := Completion.exists kind S.ledger
    refine ⟨S.events, S.follows, ⟨E.profile, S.compatible E⟩, ?_⟩
    by_cases hCut : n * hardTreeDepth n ≤ 1000 * C * S.events.length
    · exact Or.inl hCut
    · refine Or.inr ⟨D, hRet, fun D' hComplete hEntries _ => ?_⟩
      exact compressed_counterexample S C hC h100 rfl rfl hdepth rho hpos hle hSmall
        (Nat.lt_of_not_ge hCut) D' hComplete hEntries

/-- The replay of a followed trace records every raw query in that trace. -/
theorem cost_ge_of_followed_trace (p : Protocol n) (profile : Profile n)
    (events : List (QueryEvent n)) (hfollows : Follows p events)
    (hcompatible : Compatible profile events) :
    ∃ policy : CutPolicy n, policy.Legal profile ∧
      (events.length : ℝ≥0∞) ≤ p.queryCost profile policy deterministicSeed := by
  obtain ⟨policy, hLegal, _, hRun⟩ := exists_replay_policy p profile events hfollows hcompatible
  refine ⟨policy, hLegal, ?_⟩
  have hQ := hRun deterministicSeed events.length le_rfl
  have hCount : (p.run profile policy deterministicSeed events.length).queryCount = events.length := by
    rw [hQ, RunState.queryCount, List.take_length, observedQueryHistory_size]
  rw [← hCount]
  exact le_iSup (fun t => ((p.run profile policy deterministicSeed t).queryCount : ℝ≥0∞)) events.length

end RandomizedProportionalCake.DeterministicHardRun
