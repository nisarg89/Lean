import FairDivision.Markets.Matching.FixedPoint
import Mathlib.Algebra.BigOperators.Fin

/-! Transfer a box map to simplex coordinates and extract the residual bound of a fully labeled cell. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.DivisibleMembership

def InSimplex {d : ℕ} (x : Fin (d + 1) → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

def InUnitBox {d : ℕ} (x : Fin d → ℝ) : Prop :=
  ∀ i, 0 ≤ x i ∧ x i ≤ 1

noncomputable def decodeBox {d : ℕ} (x : Fin (d + 1) → ℝ) : Fin d → ℝ :=
  fun i => clip 0 1 ((d : ℝ) * x i.castSucc)

noncomputable def encodeBox {d : ℕ} (x : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.lastCases (1 - ∑ i, x i / (d : ℝ)) (fun i => x i / (d : ℝ))

noncomputable def inducedSimplexMap {d : ℕ} (F : (Fin d → ℝ) → Fin d → ℝ)
    (x : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ := encodeBox (F (decodeBox x))

theorem decodeBox_in_box {d : ℕ} (x : Fin (d + 1) → ℝ) : InUnitBox (decodeBox x) := by
  intro i
  exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

theorem encodeBox_in_simplex {d : ℕ} (x : Fin d → ℝ) (hx : InUnitBox x) :
    InSimplex (encodeBox x) := by
  have hnonneg (i : Fin d) : 0 ≤ x i / (d : ℝ) :=
    div_nonneg (hx i).1 (Nat.cast_nonneg _)
  have hle : ∑ i, x i / (d : ℝ) ≤ 1 := by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
        div_le_div_of_nonneg_right (hx i).2 (Nat.cast_nonneg d))
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h
    apply h.trans
    by_cases hz : d = 0
    · simp [hz]
    · have hz' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz
      rw [← mul_div_assoc, mul_one, div_self hz']
  refine ⟨?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [encodeBox] using sub_nonneg.mpr hle
    · simpa [encodeBox] using hnonneg i
  · rw [Fin.sum_univ_castSucc]
    simp [encodeBox]

theorem decode_encode_box {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) (hx : InUnitBox x) :
    decodeBox (encodeBox x) = x := by
  funext i
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp only [decodeBox, encodeBox, Fin.lastCases_castSucc]
  have h : (d : ℝ) * (x i / (d : ℝ)) = x i := by field_simp
  rw [h]
  simp [clip, max_eq_right (hx i).1, min_eq_right (hx i).2]

theorem simplex_fixed_point_decodes {d : ℕ} (hd : 0 < d)
    (F : (Fin d → ℝ) → Fin d → ℝ)
    (hF : ∀ z, InUnitBox z → InUnitBox (F z))
    (x : Fin (d + 1) → ℝ) (hfix : inducedSimplexMap F x = x) :
    F (decodeBox x) = decodeBox x := by
  have h := congrArg decodeBox hfix
  rwa [inducedSimplexMap, decode_encode_box hd _ (hF _ (decodeBox_in_box x))] at h

theorem simplex_residual_has_label {d : ℕ} (x y : Fin (d + 1) → ℝ)
    (hx : InSimplex x) (hy : InSimplex y) :
    ∃ i, 0 < x i ∧ 0 ≤ x i - y i := by
  by_contra! h
  have hle (i : Fin (d + 1)) : x i ≤ y i := by
    rcases (hx.1 i).eq_or_lt with hz | hp
    · exact hz.ge.trans (hy.1 i)
    · exact (sub_neg.mp (h i hp)).le
  have hpos : ∃ i, 0 < x i := by
    by_contra! hn
    have h := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hn i)
    linarith only [h, hx.2]
  obtain ⟨i, hi⟩ := hpos
  have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => hle i)
    ⟨i, Finset.mem_univ i, sub_neg.mp (h i hi)⟩
  exact hlt.ne (hx.2.trans hy.2.symm)

theorem full_labels_bound_residual {d : ℕ}
    (r : Fin (d + 1) → Fin (d + 1) → ℝ) (lab : Fin (d + 1) → Fin (d + 1))
    (root : Fin (d + 1)) (η : ℝ) (hη : 0 ≤ η) (hzero : ∑ i, r root i = 0)
    (hcover : Function.Surjective lab) (hlabel : ∀ j, 0 ≤ r j (lab j))
    (hclose : ∀ j i, |r root i - r j i| ≤ η) :
    ∀ i, |r root i| ≤ ((d + 1 : ℕ) : ℝ) * η := by
  classical
  have lower (i : Fin (d + 1)) : -η ≤ r root i := by
    obtain ⟨j, rfl⟩ := hcover i
    linarith only [(abs_le.mp (hclose j (lab j))).1, hlabel j]
  have hD : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
  have hηD : η ≤ ((d + 1 : ℕ) : ℝ) * η := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hD hη
  intro i
  apply abs_le.mpr
  refine ⟨(neg_le_neg hηD).trans (lower i), ?_⟩
  let rest := (Finset.univ : Finset (Fin (d + 1))).erase i
  have hrest : ((rest.card : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
    have h : rest.card ≤ (Finset.univ : Finset (Fin (d + 1))).card :=
      Finset.card_le_card (Finset.erase_subset i Finset.univ)
    have h' : rest.card ≤ d + 1 := by simpa only [Finset.card_univ, Fintype.card_fin] using h
    exact_mod_cast h'
  have hsum : (rest.card : ℝ) * -η ≤ ∑ j ∈ rest, r root j := by
    have h := Finset.sum_le_sum (s := rest) (fun j _ => lower j)
    simpa only [Finset.sum_const, nsmul_eq_mul] using h
  have hsplit : (∑ j ∈ rest, r root j) + r root i = 0 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ i), hzero]
  have ht := mul_le_mul_of_nonneg_right hrest hη
  linarith only [hsum, hsplit, ht]

end FairDivision.FE.MixedManna.DivisibleMembership
