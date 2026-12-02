import BalancedFairDivision.Addendum.FourAgentTorusFamilyModel

/-! Doubling the parent cylinder along the parent-exchange seam. -/

set_option autoImplicit false

open scoped Topology

namespace FairDivision.BF.Addendum.FourAgentTorusFamilyModel

open FairDivision.Topology.ThreeTorusObstruction

open FairDivision FourAgentTorusAssembly FourAgentObstructionModel FairDivision.Finite.ProjectionRanking.WeightModel

abbrev ParentLine := FairDivision.Finite.ProjectionRanking.Model.Circle × FairDivision.Finite.ProjectionRanking.Model.Circle × ℝ

/-- The relabeling preserves the flag realization and acts coordinatewise. -/
def relabelFlag {m : ℕ} (p : Equiv.Perm (Fin 4)) (x : AllocationFlagRealization m) :
    AllocationFlagRealization m := by
  refine ⟨relabelWeights (relabelAllocation p) x.1, ?_, ?_⟩
  · intro A hA
    have h := (GoodFourAllocation_relabel_iff p ((relabelAllocation p).symm A)).2
      (x.2.1 _ hA)
    simpa only [Equiv.apply_symm_apply] using h
  · intro A B hA hB s
    have h := x.2.2 _ _ hA hB (p.symm s)
    have hA' : bundle A s = bundle ((relabelAllocation p).symm A) (p.symm s) := by
      simpa only [Equiv.apply_symm_apply] using
        bundle_relabelAllocation p ((relabelAllocation p).symm A) s
    have hB' : bundle B s = bundle ((relabelAllocation p).symm B) (p.symm s) := by
      simpa only [Equiv.apply_symm_apply] using
        bundle_relabelAllocation p ((relabelAllocation p).symm B) s
    rw [hA', hB']
    exact h

theorem continuous_relabelFlag {m : ℕ} (p : Equiv.Perm (Fin 4)) :
    Continuous (relabelFlag (m := m) p) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro A
  exact (continuous_apply ((relabelAllocation p).symm A)).comp
    (continuous_subtype_val.comp continuous_subtype_val)

theorem relabelFlag_mul {m : ℕ} (p q : Equiv.Perm (Fin 4)) (x : AllocationFlagRealization m) :
    relabelFlag p (relabelFlag q x) = relabelFlag (p * q) x := by
  apply Subtype.ext
  apply Subtype.ext
  rfl

private theorem relabelFlag_one {m : ℕ} (x : AllocationFlagRealization m) :
    relabelFlag 1 x = x := by
  apply Subtype.ext
  apply Subtype.ext
  rfl

theorem parentPermutation_mul_self : parentPermutation * parentPermutation = 1 := by
  apply Equiv.ext
  intro i
  fin_cases i <;> decide

private theorem parent_mul_left : parentPermutation * leftPermutation =
    rightPermutation * parentPermutation := by
  apply Equiv.ext
  intro i
  fin_cases i <;> decide

private theorem parent_mul_right : parentPermutation * rightPermutation =
    leftPermutation * parentPermutation := by
  apply Equiv.ext
  intro i
  fin_cases i <;> decide

noncomputable def clampParent (t : ℝ) : unitInterval :=
  ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem continuous_clampParent : Continuous clampParent :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

@[simp] theorem clampParent_zero : clampParent 0 = startTime := by
  apply Subtype.ext
  norm_num [clampParent, startTime]

@[simp] theorem clampParent_one : clampParent 1 = endTime := by
  apply Subtype.ext
  norm_num [clampParent, endTime]

/-- First run the given cylinder, then run its exchanged and relabeled copy. -/
noncomputable def doubleParent {m : ℕ} (H : C(FairDivision.Finite.ProjectionRanking.Model.ParentCylinder, AllocationFlagRealization m))
    (x : ParentLine) : AllocationFlagRealization m :=
  if x.2.2 ≤ 1 then H (x.1, x.2.1, clampParent x.2.2)
  else relabelFlag parentPermutation (H (x.2.1, x.1, clampParent (x.2.2 - 1)))

private theorem seam {m : ℕ} (H : C(FairDivision.Finite.ProjectionRanking.Model.ParentCylinder, AllocationFlagRealization m))
    (hp : ∀ u v, (H (v, u, endTime)).1 =
      relabelWeights (relabelAllocation parentPermutation) (H (u, v, startTime)).1)
    (u v : FairDivision.Finite.ProjectionRanking.Model.Circle) :
    H (u, v, endTime) = relabelFlag parentPermutation (H (v, u, startTime)) :=
  Subtype.ext (hp v u)

theorem doubleParent_low {m : ℕ} (H : C(FairDivision.Finite.ProjectionRanking.Model.ParentCylinder, AllocationFlagRealization m))
    (u v : FairDivision.Finite.ProjectionRanking.Model.Circle) (t : ℝ) (ht : t ≤ 1) :
    doubleParent H (u, v, t) = H (u, v, clampParent t) := by
  simp only [doubleParent, ite_eq_left ht]

theorem doubleParent_high {m : ℕ} (H : C(FairDivision.Finite.ProjectionRanking.Model.ParentCylinder, AllocationFlagRealization m))
    (hp : ∀ u v, (H (v, u, endTime)).1 =
      relabelWeights (relabelAllocation parentPermutation) (H (u, v, startTime)).1)
    (u v : FairDivision.Finite.ProjectionRanking.Model.Circle) (t : ℝ) (ht : 1 ≤ t) :
    doubleParent H (u, v, t) = relabelFlag parentPermutation (H (v, u, clampParent (t - 1))) := by
  by_cases h : t ≤ 1
  · have heq := le_antisymm h ht
    subst t
    rw [doubleParent_low H u v 1 le_rfl, sub_self, clampParent_zero, clampParent_one]
    exact seam H hp u v
  · simp only [doubleParent, ite_eq_right h]

private def lowerParentHalf : Set ParentLine := {x | x.2.2 ≤ 1}

private noncomputable instance : DecidablePred (· ∈ lowerParentHalf) :=
  fun x => inferInstanceAs (Decidable (x.2.2 ≤ (1 : ℝ)))

theorem continuous_doubleParent {m : ℕ}
    (H : C(FairDivision.Finite.ProjectionRanking.Model.ParentCylinder, AllocationFlagRealization m))
    (hp : ∀ u v, (H (v, u, endTime)).1 =
      relabelWeights (relabelAllocation parentPermutation) (H (u, v, startTime)).1) :
    Continuous (doubleParent H) := by
  have ht : Continuous (fun x : ParentLine => x.2.2) := continuous_snd.comp continuous_snd
  have hu : Continuous (fun x : ParentLine => x.1) := continuous_fst
  have hv : Continuous (fun x : ParentLine => x.2.1) := continuous_fst.comp continuous_snd
  have hcut : IsClosed lowerParentHalf := isClosed_le ht continuous_const
  have hother : IsClosed {x : ParentLine | (1 : ℝ) ≤ x.2.2} := isClosed_le continuous_const ht
  have hsubset : lowerParentHalfᶜ ⊆ {x : ParentLine | (1 : ℝ) ≤ x.2.2} := by
    intro x hx
    change ¬ x.2.2 ≤ 1 at hx
    exact le_of_not_ge hx
  have ht_eq (x : ParentLine) (hx : x ∈ frontier lowerParentHalf) : x.2.2 = 1 := by
    have ha : x ∈ closure lowerParentHalf := frontier_subset_closure hx
    rw [hcut.closure_eq] at ha
    have hb : x ∈ closure lowerParentHalfᶜ := by
      apply frontier_subset_closure
      rwa [frontier_compl]
    exact le_antisymm ha (closure_minimal hsubset hother hb)
  have hlow : Continuous (fun x : ParentLine => H (x.1, x.2.1, clampParent x.2.2)) :=
    H.continuous.comp (hu.prodMk (hv.prodMk (continuous_clampParent.comp ht)))
  have hhigh : Continuous (fun x : ParentLine =>
      relabelFlag parentPermutation (H (x.2.1, x.1, clampParent (x.2.2 - 1)))) :=
    (continuous_relabelFlag _).comp
      (H.continuous.comp (hv.prodMk (hu.prodMk (continuous_clampParent.comp (ht.sub continuous_const)))))
  have hagree : Set.EqOn (fun x : ParentLine => H (x.1, x.2.1, clampParent x.2.2))
      (fun x => relabelFlag parentPermutation (H (x.2.1, x.1, clampParent (x.2.2 - 1))))
      (frontier lowerParentHalf) := by
    intro x hx
    have ht' := ht_eq x hx
    dsimp only
    rw [ht', sub_self, clampParent_zero, clampParent_one]
    exact seam H hp x.1 x.2.1
  exact continuous_piecewise (s := lowerParentHalf) hagree hlow.continuousOn hhigh.continuousOn

theorem doubleParent_endpoints {m : ℕ}
    (H : C(FairDivision.Finite.ProjectionRanking.Model.ParentCylinder, AllocationFlagRealization m))
    (hp : ∀ u v, (H (v, u, endTime)).1 =
      relabelWeights (relabelAllocation parentPermutation) (H (u, v, startTime)).1)
    (u v : FairDivision.Finite.ProjectionRanking.Model.Circle) : doubleParent H (u, v, 2) = doubleParent H (u, v, 0) := by
  rw [doubleParent_high H hp u v 2 (by norm_num), doubleParent_low H u v 0 (by norm_num),
    show (2 : ℝ) - 1 = 1 by norm_num, clampParent_zero, clampParent_one, seam H hp v u,
    relabelFlag_mul, parentPermutation_mul_self, relabelFlag_one]

theorem doubleParent_left {m : ℕ}
    (H : C(FairDivision.Finite.ProjectionRanking.Model.ParentCylinder, AllocationFlagRealization m))
    (hc : ChildEquivariant H)
    (hp : ∀ u v, (H (v, u, endTime)).1 =
      relabelWeights (relabelAllocation parentPermutation) (H (u, v, startTime)).1)
    (u v : FairDivision.Finite.ProjectionRanking.Model.Circle) (t : ℝ) :
    doubleParent H (FairDivision.Finite.ProjectionRanking.Model.halfTurn u, v, t) =
      relabelFlag leftPermutation (doubleParent H (u, v, t)) := by
  by_cases ht : t ≤ 1
  · rw [doubleParent_low H _ _ _ ht, doubleParent_low H _ _ _ ht]
    exact Subtype.ext (hc.1 u v (clampParent t))
  · rw [doubleParent_high H hp _ _ _ (le_of_not_ge ht),
      doubleParent_high H hp _ _ _ (le_of_not_ge ht)]
    rw [show H (v, FairDivision.Finite.ProjectionRanking.Model.halfTurn u, clampParent (t - 1)) =
        relabelFlag rightPermutation (H (v, u, clampParent (t - 1))) from
      Subtype.ext (hc.2 v u _), relabelFlag_mul, relabelFlag_mul, parent_mul_right]

theorem doubleParent_right {m : ℕ}
    (H : C(FairDivision.Finite.ProjectionRanking.Model.ParentCylinder, AllocationFlagRealization m))
    (hc : ChildEquivariant H)
    (hp : ∀ u v, (H (v, u, endTime)).1 =
      relabelWeights (relabelAllocation parentPermutation) (H (u, v, startTime)).1)
    (u v : FairDivision.Finite.ProjectionRanking.Model.Circle) (t : ℝ) :
    doubleParent H (u, FairDivision.Finite.ProjectionRanking.Model.halfTurn v, t) =
      relabelFlag rightPermutation (doubleParent H (u, v, t)) := by
  by_cases ht : t ≤ 1
  · rw [doubleParent_low H _ _ _ ht, doubleParent_low H _ _ _ ht]
    exact Subtype.ext (hc.2 u v (clampParent t))
  · rw [doubleParent_high H hp _ _ _ (le_of_not_ge ht),
      doubleParent_high H hp _ _ _ (le_of_not_ge ht)]
    rw [show H (FairDivision.Finite.ProjectionRanking.Model.halfTurn v, u, clampParent (t - 1)) =
        relabelFlag leftPermutation (H (v, u, clampParent (t - 1))) from
      Subtype.ext (hc.1 v u _), relabelFlag_mul, relabelFlag_mul, parent_mul_left]

end FairDivision.BF.Addendum.FourAgentTorusFamilyModel
