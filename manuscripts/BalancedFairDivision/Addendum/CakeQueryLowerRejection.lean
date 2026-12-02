import BalancedFairDivision.Addendum.CakeQueryLowerHeadlineStatement

/-!
# The rejection requirement for the sixteen-agent ledger adversary

`LedgerAdversary.rejects` asks, for each stopping output, for a profile that
realizes the current ledger and rejects the output. `RejectionRequirement` states
that requirement for a division. `equalBlocks_not_rejected` checks the
non-rejection side on the identical uniform profile: the equal-length consecutive
division there is acceptable, so that profile is not a rejecting witness.
-/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeQueryLowerRejection

open MeasureTheory Set CakeQueryModel CakeQueryLowerHeadline

/-- The uniform valuation on the cake, as a sixteen-agent identical profile. -/
noncomputable def uniform : Valuation := by
  refine FairDivision.Cake.Valuation.ofRealMeasure (volume.restrict (Icc (0 : ℝ) 1))
    ⟨by simp⟩ ⟨fun x => ?_⟩ ?_
  · rw [Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null inter_subset_left (measure_singleton x)
  · rw [Measure.restrict_apply measurableSet_Icc, inter_self, Real.volume_Icc]
    simp

/-- The identical profile: every agent has the uniform valuation. -/
noncomputable def identicalProfile : Profile (Fin 16) := fun _ => uniform

/-- Consecutive blocks of length `1/16`, agent `i` owning `[i/16, (i+1)/16]`. -/
def equalBlocks : Division 16 := fun i =>
  Icc (((i : ℕ) : ℝ) / 16) ((((i : ℕ) : ℝ) + 1) / 16)

/-- The rejection requirement: the profile rejects the division exactly when the
division is not acceptable. The adversary must supply a realizing profile for
which this holds at each stopping output. -/
def RejectionRequirement (ε : ℝ) (profile : Profile (Fin 16)) (d : Division 16) : Prop :=
  ¬ Acceptable ε profile d

theorem uniform_measure_apply (s : Set ℝ) :
    uniform.measure s = volume (s ∩ Icc (0 : ℝ) 1) := by
  simp only [uniform, FairDivision.Cake.Valuation.measure_ofRealMeasure]
  rw [Measure.restrict_apply' measurableSet_Icc]

theorem equalBlock_subset (i : Fin 16) : equalBlocks i ⊆ Icc (0 : ℝ) 1 := by
  intro x hx
  have hi : ((i : ℕ) : ℝ) + 1 ≤ 16 := by
    have : (i : ℕ) + 1 ≤ 16 := i.isLt
    exact_mod_cast this
  have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  obtain ⟨a, b⟩ := hx
  exact ⟨by linarith, by linarith⟩

theorem volume_equalBlock (i : Fin 16) :
    volume (equalBlocks i) = ENNReal.ofReal (1 / 16) := by
  change volume (Icc (((i : ℕ) : ℝ) / 16) ((((i : ℕ) : ℝ) + 1) / 16)) = _
  rw [Real.volume_Icc]
  congr 1
  ring

theorem equalBlock_real (i : Fin 16) : volume.real (equalBlocks i) = 1 / 16 := by
  rw [Measure.real, volume_equalBlock, ENNReal.toReal_ofReal (by norm_num)]

theorem uniform_equalBlock (i : Fin 16) : uniform.measure.real (equalBlocks i) = 1 / 16 := by
  rw [Measure.real, uniform_measure_apply, inter_eq_left.mpr (equalBlock_subset i),
    ← Measure.real, equalBlock_real]

theorem equalBlock_disjoint {i j : Fin 16} (hlt : i < j) :
    AEDisjoint volume (equalBlocks i) (equalBlocks j) := by
  unfold AEDisjoint
  have hsub : equalBlocks i ∩ equalBlocks j ⊆
      Icc ((((j : ℕ) : ℝ)) / 16) ((((i : ℕ) : ℝ) + 1) / 16) := by
    rintro x ⟨⟨_, hi⟩, ⟨hj, _⟩⟩
    exact ⟨hj, hi⟩
  have hle : (((i : ℕ) : ℝ) + 1) ≤ ((j : ℕ) : ℝ) := by
    have : (i : ℕ) + 1 ≤ (j : ℕ) := hlt
    exact_mod_cast this
  have hzero : volume (Icc ((((j : ℕ) : ℝ)) / 16) ((((i : ℕ) : ℝ) + 1) / 16)) = 0 := by
    rw [Real.volume_Icc]
    refine ENNReal.ofReal_eq_zero.mpr ?_
    linarith
  exact measure_mono_null hsub hzero

theorem equalBlocks_cover {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∃ i : Fin 16, x ∈ equalBlocks i := by
  by_cases hx : x = 1
  · refine ⟨⟨15, by norm_num⟩, ?_⟩
    subst hx
    change (1 : ℝ) ∈ Icc (((15 : ℕ) : ℝ) / 16) ((((15 : ℕ) : ℝ) + 1) / 16)
    constructor <;> norm_num
  · have hlt : x < 1 := lt_of_le_of_ne h1 hx
    set k := ⌊16 * x⌋₊ with hkdef
    have hk1 : (k : ℝ) ≤ 16 * x := Nat.floor_le (by linarith)
    have hk2 : 16 * x < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk : k < 16 := by
      have : (k : ℝ) < 16 := by linarith
      exact_mod_cast this
    refine ⟨⟨k, hk⟩, ?_⟩
    change x ∈ Icc ((k : ℝ) / 16) (((k : ℝ) + 1) / 16)
    constructor <;> linarith

theorem equalBlock_twoInterval (i : Fin 16) : IsTwoIntervalUnion (equalBlocks i) := by
  refine ⟨{(((i : ℕ) : ℝ) / 16, (((i : ℕ) : ℝ) + 1) / 16)}, by simp, ?_, ?_⟩
  · intro ab hab
    rw [Finset.mem_singleton] at hab
    subst hab
    have hi : ((i : ℕ) : ℝ) + 1 ≤ 16 := by
      have : (i : ℕ) + 1 ≤ 16 := i.isLt
      exact_mod_cast this
    have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    refine ⟨by linarith, ?_⟩
    intro x hx
    exact equalBlock_subset i hx
  · apply Filter.EventuallyEq.of_eq
    ext x
    simp only [Finset.mem_singleton, mem_iUnion, exists_prop, exists_eq_left]
    exact Iff.rfl

theorem equalBlocks_not_rejected (ε : ℝ) (hε : 0 < ε) :
    ¬ RejectionRequirement ε identicalProfile equalBlocks := by
  intro notAcceptable
  apply notAcceptable
  refine ⟨⟨?_, ?_⟩, equalBlock_twoInterval, ?_, ?_⟩
  · apply Filter.EventuallyEq.of_eq
    ext x
    simp only [mem_iUnion, mem_Icc]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨le_trans (by positivity) (hi.1), le_trans hi.2 (by
        have : ((i : ℕ) : ℝ) + 1 ≤ 16 := by
          have : (i : ℕ) + 1 ≤ 16 := i.isLt
          exact_mod_cast this
        linarith)⟩
    · rintro ⟨h0, h1⟩
      exact equalBlocks_cover h0 h1
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact equalBlock_disjoint h
    · exact (equalBlock_disjoint h).symm
  · intro i j
    rw [equalBlock_real, equalBlock_real]
    linarith
  · intro i j
    show uniform.measure.real (equalBlocks j) ≤ uniform.measure.real (equalBlocks i)
    rw [uniform_equalBlock, uniform_equalBlock]

end FairDivision.BF.Addendum.CakeQueryLowerRejection
