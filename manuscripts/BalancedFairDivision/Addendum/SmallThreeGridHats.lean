import BalancedFairDivision.Addendum.SmallThreeGridCorners
import BalancedFairDivision.Addendum.SmallThreePlanarGrid
import FairDivision.Topology.NerveConnectivity.SimplicialCover
import Mathlib.Tactic.Abel

/-! The triangular lattice hat functions give an equivariant map from the cake slice. -/

set_option autoImplicit false
set_option linter.deprecated false

namespace FairDivision.BF.Addendum.SmallThreeGridHats

open FairDivision.Topology FairDivision.Topology.NerveConnectivity
open FairDivision.Topology.ConstrainedNecklace.Configuration
open SmallThreeGridModel SmallThreeHatGeometry SmallThreeGridRows SmallThreeGridChoices
open SmallThreeGridCorners FairDivision.Topology.TriangularHats.GridArithmetic FairDivision.Topology.TriangularHats SmallThreePlanarGrid
open scoped BigOperators Classical

private theorem otherRows : ∀ single : Fin 3,
    ∃ u v : Fin 3, u ≠ v ∧ ∀ s : Fin 3, s ≠ u → s ≠ v → s = single := by
  decide +kernel

private theorem bit_zero_or_one : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide +kernel

theorem hats_partition {m : ℕ} (hm : 0 < m) (x : slice 3) :
    (∑ k : GridVertex m, hat x k) = 1 ∧ IsGridFace (hatSupport (m := m) x) := by
  classical
  let R := sourceRows x
  obtain ⟨s₀, single⟩ := R.hasSingleRow
  obtain ⟨u, v, different, others₀⟩ := otherRows s₀
  have others (s : Fin 3) (su : s ≠ u) (sv : s ≠ v) : R.first s = R.last s := by
    rw [others₀ s su sv]
    exact single
  let index := cornerIndex R u v
  let corner := gridCorner hm R u v
  let coord := sourceChoice m R
  let base := lowerChoice m R
  let frac (s : Fin 3) := coord s - (base s : ℝ)
  let plane (b : Fin 2 × Fin 2) := planarHat (frac u) (frac v) (b.1.val : ℝ) (b.2.val : ℝ)
  have frac_unit (s : Fin 3) : frac s ∈ Set.Icc 0 1 := by
    have low : (base s : ℝ) ≤ coord s := Nat.floor_le (sourceChoice_bounds hm R s).1
    have high : coord s < (base s : ℝ) + 1 := Nat.lt_floor_add_one (coord s)
    exact ⟨by dsimp [frac]; linarith, by dsimp [frac]; linarith⟩
  have frac_zero (s : Fin 3) (one : R.first s = R.last s) : frac s = 0 := by
    simp [frac, coord, base, lowerChoice, sourceChoice, one]
  have cornerSupport (b : Fin 2 × Fin 2) :
      gridSupport (corner b).val ⊆ finiteSimplexSupport x.val := by
    unfold corner gridCorner
    exact gridFromChoices_supported R _
  have weight_at (b : Fin 2 × Fin 2) (hb : b ∈ index) : hat x (corner b) = plane b := by
    have exactValues := gridCorner_values hm R different hb
    change (gridChoice R (corner b) u).val = base u + b.1.val ∧
      (gridChoice R (corner b) v).val = base v + b.2.val at exactValues
    rw [hat_eq_planar R different others (corner b) (cornerSupport b), exactValues.1, exactValues.2]
    change planarHat (coord u) (coord v) ((base u + b.1.val : ℕ) : ℝ)
        ((base v + b.2.val : ℕ) : ℝ) = _
    unfold plane planarHat
    push_cast
    have first : coord u - ((base u : ℝ) + b.1.val) = frac u - b.1.val := by
      dsimp [frac]
      ring
    have second : coord v - ((base v : ℝ) + b.2.val) = frac v - b.2.val := by
      dsimp [frac]
      ring
    rw [first, second]
  have positive_corner (k : GridVertex m) (positive : 0 < hat x k) :
      ∃ b ∈ index, corner b = k := by
    have support := hat_positive_support_subset positive
    have hplanar := hat_eq_planar R different others k support
    let a := coord u - ((gridChoice R k u).val : ℝ)
    let b := coord v - ((gridChoice R k v).val : ℝ)
    rw [hplanar] at positive
    change 0 < max 0 (1 - max (max |a| |b|) |a + b|) at positive
    have small : max (max |a| |b|) |a + b| < 1 :=
      sub_pos.mp ((lt_max_iff.mp positive).resolve_left (lt_irrefl _))
    have nearU : |a| < 1 := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt small
    have nearV : |b| < 1 := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt small
    exact gridCorner_complete hm R different others k support
      (nat_candidates_of_close (sourceChoice_bounds hm R u).1 _ nearU)
      (nat_candidates_of_close (sourceChoice_bounds hm R v).1 _ nearV)
  have formula := planarHat_corners (frac_unit u) (frac_unit v)
  have p10 : plane (1, 0) = min (frac u) (1 - frac v) := by
    simpa [plane] using formula.2.1
  have p01 : plane (0, 1) = min (1 - frac u) (frac v) := by
    simpa [plane] using formula.2.2.1
  have p11 : plane (1, 1) = max 0 (frac u + frac v - 1) := by
    simpa [plane] using formula.2.2.2
  have ghost (b : Fin 2 × Fin 2) (absent : b ∉ index) : plane b = 0 := by
    rcases b with ⟨i, j⟩
    have invalid : ¬ ((R.first u = R.last u → i = 0) ∧
        (R.first v = R.last v → j = 0)) :=
      fun valid => absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _, valid⟩)
    have badSide : (R.first u = R.last u ∧ i ≠ 0) ∨ (R.first v = R.last v ∧ j ≠ 0) := by
      by_cases validI : R.first u = R.last u → i = 0
      · exact Or.inr (not_imp.mp (fun validJ => invalid ⟨validI, validJ⟩))
      · exact Or.inl (not_imp.mp validI)
    rcases badSide with ⟨one, notLow⟩ | ⟨one, notLow⟩
    · have hi : i = 1 := (bit_zero_or_one i).resolve_left notLow
      have zero := frac_zero u one
      rcases bit_zero_or_one j with hj | hj
      · rw [hi, hj, p10, zero, min_eq_left (sub_nonneg.mpr (frac_unit v).2)]
      · rw [hi, hj, p11, zero, zero_add, max_eq_left (sub_nonpos.mpr (frac_unit v).2)]
    · have hj : j = 1 := (bit_zero_or_one j).resolve_left notLow
      have zero := frac_zero v one
      rcases bit_zero_or_one i with hi | hi
      · rw [hi, hj, p01, zero, min_eq_right (sub_nonneg.mpr (frac_unit u).2)]
      · rw [hi, hj, p11, zero, add_zero, max_eq_left (sub_nonpos.mpr (frac_unit u).2)]
  have mass_and_diagonal := planar_corners_total (frac_unit u) (frac_unit v)
  have mass : (∑ b : Fin 2 × Fin 2, plane b) = 1 := by
    have four : plane (0, 0) + plane (1, 0) + plane (0, 1) + plane (1, 1) = 1 := by
      simpa [plane] using mass_and_diagonal.1
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    calc
      _ = plane (0, 0) + plane (1, 0) + plane (0, 1) + plane (1, 1) := by abel
      _ = _ := four
  have total : (∑ k : GridVertex m, hat x k) = 1 := by
    calc
      _ = ∑ k ∈ index.image corner, hat x k := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ absent
        apply le_antisymm _ (hat_nonneg x k)
        apply le_of_not_gt
        intro positive
        obtain ⟨b, hb, hbEq⟩ := positive_corner k positive
        exact absent (Finset.mem_image.mpr ⟨b, hb, hbEq⟩)
      _ = ∑ b ∈ index, hat x (corner b) :=
        Finset.sum_image (gridCorner_injOn hm R different)
      _ = ∑ b ∈ index, plane b := Finset.sum_congr rfl weight_at
      _ = ∑ b : Fin 2 × Fin 2, plane b := Finset.sum_subset (Finset.subset_univ _) (fun b _ => ghost b)
      _ = 1 := mass
  obtain ⟨k, hk, positive⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun k _ => hat_nonneg x k)).mp (show 0 < ∑ k : GridVertex m, hat x k by rw [total]; norm_num)
  have hne : (hatSupport (m := m) x).Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, positive⟩⟩
  let goodBits := index.filter fun b => 0 < plane b
  have covered : hatSupport (m := m) x ⊆ goodBits.image corner := by
    intro point member
    have weight := (Finset.mem_filter.mp member).2
    obtain ⟨b, hb, rfl⟩ := positive_corner point weight
    exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, weight_at b hb ▸ weight⟩, rfl⟩
  obtain ⟨excluded, none⟩ : ∃ b : Fin 2 × Fin 2, plane b = 0 := by
    rcases mass_and_diagonal.2 with zero₀ | zero₁
    · exact ⟨(0, 0), by simpa [plane] using zero₀⟩
    · exact ⟨(1, 1), by simpa [plane] using zero₁⟩
  have ub : goodBits ⊆ Finset.univ.erase excluded := by
    intro b hb
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro equal
    subst b
    exact (ne_of_gt (Finset.mem_filter.mp hb).2) none
  have hcard : (hatSupport (m := m) x).card ≤ 3 := by
    calc
      _ ≤ (goodBits.image corner).card := Finset.card_le_card covered
      _ ≤ goodBits.card := Finset.card_image_le
      _ ≤ (Finset.univ.erase excluded).card := Finset.card_le_card ub
      _ = 3 := by simp [Finset.card_erase_of_mem (Finset.mem_univ excluded)]
  exact ⟨total, hatSupport_isGridFace x hne hcard⟩

theorem exists_slice_to_grid {m : ℕ} (hm : 0 < m) :
    ∃ grid : C(↥(slice 3), simplicialRealization (gridComplex m)),
      ∀ (p : Equiv.Perm (Fin 3)) (x : slice 3) (k : GridVertex m),
        (grid ⟨relabel p x.val, relabel_mem_slice p x.property⟩).val.val (gridRelabel p k) =
          (grid x).val.val k := by
  let weights (x : slice 3) : stdSimplex ℝ (GridVertex m) :=
    ⟨hat x, hat_nonneg x, (hats_partition hm x).1⟩
  let toGrid (x : slice 3) : simplicialRealization (gridComplex m) := by
    refine ⟨weights x, ?_⟩
    change IsGridFace (finiteSimplexSupport (weights x))
    have same : finiteSimplexSupport (weights x) = hatSupport (m := m) x := by
      ext k
      exact (mem_finiteSimplexSupport_iff _ k).trans (by simp [hatSupport, weights])
    rw [same]
    exact (hats_partition hm x).2
  refine ⟨⟨toGrid, ?_⟩, ?_⟩
  · apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    exact hat_continuous k
  · intro p x k
    exact hat_relabel p x k


end FairDivision.BF.Addendum.SmallThreeGridHats
