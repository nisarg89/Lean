import FairDivision.Markets.HyllandZeckhauser.Support.HardnessReplicatedPO
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessShiftFairness

/-!
# The common-improvement number in FE Section 4

The paper writes `t*(x)` as a maximum over matching allocations of the
minimum gain of an agent. A real supremum over all certified common gains
provides the same bound; the equivalence with the pointwise predicate is
proved below. The zero consequence of fractional Pareto optimality is also
recorded.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- `t` is attainable as a weak common improvement over `x`. -/
def FeasibleCommonGain {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (t : ℝ) : Prop :=
  ∃ y : Fin A → Fin A → ℝ, IsMatchingFractional y ∧
    ∀ i : Fin A, t ≤ crossValue w y i i - crossValue w x i i

/-- The paper's `t*(x)`, expressed as a supremum of attainable common gains. -/
noncomputable def commonGainSup {A : ℕ}
    (w x : Fin A → Fin A → ℝ) : ℝ :=
  sSup {t : ℝ | FeasibleCommonGain w x t}

/-- An allocation is a feasible zero-gain comparison with itself. -/
theorem feasibleCommonGain_zero {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (hx : IsMatchingFractional x) :
    FeasibleCommonGain w x 0 := by
  refine ⟨x, hx, ?_⟩
  intro i
  simp

/-- For nonempty matching markets with unit-bounded utilities, all common
gains are at most one. -/
theorem feasibleCommonGain_bddAbove {A : ℕ} (hA : 0 < A)
    (w x : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (hx : IsMatchingFractional x) :
    BddAbove {t : ℝ | FeasibleCommonGain w x t} := by
  let i0 : Fin A := ⟨0, hA⟩
  refine ⟨1, ?_⟩
  rintro t ⟨y, hy, ht⟩
  have hyupper := (crossValue_unit_interval w y hw hy i0 i0).2
  have hxlower := (crossValue_unit_interval w x hw hx i0 i0).1
  linarith [ht i0]

/-- `t*(x) ≤ b` is exactly the paper's pointwise common-improvement bound.
The finite minimum argument avoids assuming a maximizing allocation exists. -/
theorem commonGainSup_le_iff_of_bddAbove {A : ℕ} (hA : 0 < A)
    (w x : Fin A → Fin A → ℝ) (hx : IsMatchingFractional x)
    (hBounded : BddAbove {t : ℝ | FeasibleCommonGain w x t}) (b : ℝ) :
    commonGainSup w x ≤ b ↔ CommonImprovementAtMost b w x := by
  classical
  have hne : ({t : ℝ | FeasibleCommonGain w x t}).Nonempty :=
    ⟨0, feasibleCommonGain_zero w x hx⟩
  constructor
  · intro hsup y hy
    by_contra hnone
    have hall : ∀ i : Fin A,
        b < crossValue w y i i - crossValue w x i i := by
      intro i
      exact (not_le.mp (not_exists.mp hnone i))
    let G : Finset ℝ := Finset.univ.image
      (fun i : Fin A => crossValue w y i i - crossValue w x i i)
    have hG : G.Nonempty := by
      refine ⟨crossValue w y ⟨0, hA⟩ ⟨0, hA⟩ -
        crossValue w x ⟨0, hA⟩ ⟨0, hA⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨⟨0, hA⟩, Finset.mem_univ _, rfl⟩
    let m : ℝ := G.min' hG
    have hmb : b < m := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem G hG)
      change b < G.min' hG
      rw [← hi]
      exact hall i
    have hmt : FeasibleCommonGain w x m := by
      refine ⟨y, hy, ?_⟩
      intro i
      exact Finset.min'_le G _ (Finset.mem_image.mpr
        ⟨i, Finset.mem_univ _, rfl⟩)
    have hle : m ≤ commonGainSup w x :=
      le_csSup hBounded hmt
    linarith
  · intro hpoint
    unfold commonGainSup
    apply csSup_le hne
    intro t ht
    obtain ⟨y, hy, hall⟩ := ht
    obtain ⟨i, hi⟩ := hpoint y hy
    exact (hall i).trans hi

/-- The historical unit-bound API, using the same supremum proof. -/
theorem commonGainSup_le_iff {A : ℕ} (hA : 0 < A)
    (w x : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (hx : IsMatchingFractional x) (b : ℝ) :
    commonGainSup w x ≤ b ↔ CommonImprovementAtMost b w x  := by
  exact commonGainSup_le_iff_of_bddAbove hA w x hx
    (feasibleCommonGain_bddAbove hA w x hw hx) b

/-- Fractional Pareto optimality makes the common-improvement number zero. -/
theorem commonGainSup_eq_zero_of_matchingPO {A : ℕ} (hA : 0 < A)
    (w x : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (hPO : IsMatchingPO w x) :
    commonGainSup w x = 0 := by
  have hpoint : CommonImprovementAtMost 0 w x := by
    intro y hy
    by_contra hnone
    have hall : ∀ i : Fin A,
        crossValue w x i i < crossValue w y i i := by
      intro i
      have hi := not_le.mp (not_exists.mp hnone i)
      linarith
    exact hPO.2 y hy
      ⟨fun i => le_of_lt (hall i), ⟨⟨0, hA⟩, hall ⟨0, hA⟩⟩⟩
  have hupper := (commonGainSup_le_iff hA w x hw hPO.1 0).2 hpoint
  have hlower : 0 ≤ commonGainSup w x :=
    le_csSup (feasibleCommonGain_bddAbove hA w x hw hPO.1)
      (feasibleCommonGain_zero w x hPO.1)
  exact le_antisymm hupper hlower

end FairDivision.FE.Hardness
