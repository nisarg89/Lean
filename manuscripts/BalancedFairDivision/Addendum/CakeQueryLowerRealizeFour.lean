import BalancedFairDivision.Addendum.CakeQueryLowerFourRow

/-!
# Can an acceptable sixteen-agent division realize four rows?

Question: does some non-identical sixteen-agent division that is complete,
two-interval, `ε`-balanced, and envy-free for some profile satisfy
`FourRowRealization`? We test the natural candidate: four equal quarter pieces for
four rows, with the remaining twelve agents given empty pieces. Its balance
fails because the empty pieces have length zero while the quarter pieces have
length `1/4`, so the spread is `1/4`, which exceeds any `ε < 1/16`.
-/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeQueryLowerRealizeFour

open MeasureTheory Set CakeQueryModel CakeQueryLowerHeadline
open FairDivision.BF.Addendum.CakeQueryLowerFourRow

/-- A quarter piece `[k/4, (k+1)/4]`. -/
def quarter (k : ℕ) : Set ℝ := Icc ((k : ℝ) / 4) (((k : ℝ) + 1) / 4)

/-- Four quarter pieces for agents `0..3`, and empty pieces for agents `4..15`. -/
def quarterDivision : Division 16 := fun i =>
  if (i : ℕ) < 4 then quarter (i : ℕ) else ∅

theorem quarterDivision_empty_length (i : Fin 16) (hi : ¬ (i : ℕ) < 4) :
    volume.real (quarterDivision i) = 0 := by
  simp [quarterDivision, hi]

theorem quarterDivision_quarter_length (i : Fin 16) (hi : (i : ℕ) < 4) :
    volume.real (quarterDivision i) = 1 / 4 := by
  simp only [quarterDivision, hi, ite_true, quarter]
  rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by
    have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    linarith [show ((i : ℕ) : ℝ) < 4 from by exact_mod_cast hi])]
  ring

/-- The quarter division is not `ε`-balanced for any `ε < 1/4`: agent `4` has an
empty piece and agent `0` has a quarter. -/
theorem quarterDivision_unbalanced (ε : ℝ) (hε : ε < 1 / 4) :
    ¬ IsBalanced ε quarterDivision := by
  intro hbal
  have h := hbal ⟨0, by norm_num⟩ ⟨4, by norm_num⟩
  rw [quarterDivision_quarter_length ⟨0, by norm_num⟩ (by norm_num),
    quarterDivision_empty_length ⟨4, by norm_num⟩ (by norm_num)] at h
  norm_num at h
  linarith

/-- A two-interval piece is null-measurable: it is a.e. equal to a finite union of
closed intervals. -/
theorem nullMeasurable_of_twoInterval {S : Set ℝ} (h : IsTwoIntervalUnion S) :
    NullMeasurableSet S volume := by
  obtain ⟨I, _, _, heq⟩ := h
  refine NullMeasurableSet.congr ?_ heq.symm
  exact (Finset.measurableSet_biUnion I fun ab _ => measurableSet_Icc).nullMeasurableSet

/-- A complete division by two-interval pieces has lengths summing to the full cake. -/
theorem sum_length_eq_one {d : Division 16} (hd : IsComplete d)
    (htwo : ∀ i, IsTwoIntervalUnion (d i)) :
    ∑ i, volume.real (d i) = 1 := by
  obtain ⟨hcover, hdisj⟩ := hd
  have hunion : volume (⋃ i, d i) = ENNReal.ofReal 1 := by
    rw [measure_congr hcover, Real.volume_Icc]
    norm_num
  have hmeas : ∀ i, NullMeasurableSet (d i) volume := fun i => nullMeasurable_of_twoInterval (htwo i)
  rw [measure_iUnion₀ hdisj hmeas, tsum_fintype] at hunion
  have hfin : ∀ i, volume (d i) ≠ ⊤ := fun i => by
    obtain ⟨I, _, hI, heq⟩ := htwo i
    have hsub : (⋃ ab ∈ I, Icc ab.1 ab.2) ⊆ Icc (0 : ℝ) 1 := by
      intro x hx
      obtain ⟨ab, hab, hxab⟩ := mem_iUnion₂.mp hx
      exact (hI ab hab).2 hxab
    have hle : volume (d i) ≤ volume (Icc (0 : ℝ) 1) :=
      (measure_congr heq).le.trans (measure_mono hsub)
    exact ne_top_of_le_ne_top (by simp [Real.volume_Icc]) hle
  have hreal : ∑ i, volume (d i) = ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]
    exact hunion.trans (by simp)
  have hsum : (∑ i, volume.real (d i)) = (∑ i, volume (d i)).toReal := by
    rw [ENNReal.toReal_sum (fun i _ => hfin i)]
    simp [Measure.real]
  rw [hsum, hreal, ENNReal.toReal_ofReal zero_le_one]

/-- A balanced division with `ε < 1/16` has every length at most `1/16 + ε`. -/
theorem length_le_of_balanced {ε : ℝ} {d : Division 16} (hbal : IsBalanced ε d)
    (htotal : ∑ i, volume.real (d i) = 1) (i : Fin 16) :
    volume.real (d i) ≤ 1 / 16 + ε := by
  have hpair : ∀ j, volume.real (d i) ≤ volume.real (d j) + ε := fun j => by
    have := hbal i j
    linarith
  have havg : ∑ _j : Fin 16, volume.real (d i) ≤ ∑ j, (volume.real (d j) + ε) :=
    Finset.sum_le_sum fun j _ => hpair j
  rw [Finset.sum_add_distrib, htotal] at havg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at havg
  push_cast at havg
  linarith

end FairDivision.BF.Addendum.CakeQueryLowerRealizeFour
