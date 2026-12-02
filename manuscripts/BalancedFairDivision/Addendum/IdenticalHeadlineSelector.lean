import BalancedFairDivision.Addendum.IdenticalItemsGraphSelection

/-! Continuous approximate selector for a compact threshold graph with convex fibers.
The approximant is a partition-of-unity average of graph points chosen at a finite
cover, and the mesh lemma keeps its graph within any prescribed accuracy. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.IdenticalHeadlineSelector

open Set
open FairDivision.BF.Addendum.IdenticalItemsGraphSelection

/-- A compact graph with convex fibers over a compact domain admits, for every accuracy,
a function continuous on the domain whose graph lies within that accuracy of the graph. -/
theorem exists_continuous_approx_selector {X : Type*} [MetricSpace X] {K : Set X}
    (hK : IsCompact K) {G : Set (X × ℝ)} (hG : IsCompact G)
    (hfiber : ∀ x : X, Convex ℝ {value : ℝ | (x, value) ∈ G})
    (hnonempty : ∀ x ∈ K, ∃ value : ℝ, (x, value) ∈ G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : X → ℝ, ContinuousOn f K ∧ ∀ x ∈ K, (x, f x) ∈ Metric.thickening ε G := by
  classical
  obtain ⟨mesh, hmesh, hinterp⟩ :=
    exists_mesh_for_finite_interpolation (ι := X) hG hfiber hε
  have hv : ∀ c : X, ∃ value : ℝ, c ∈ K → (c, value) ∈ G := by
    intro c
    by_cases hc : c ∈ K
    · obtain ⟨value, hvalue⟩ := hnonempty c hc
      exact ⟨value, fun _ => hvalue⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose v hv using hv
  obtain ⟨t, htK, htfin, hcover⟩ := finite_cover_balls_of_compact hK (half_pos hmesh)
  let T : Finset X := htfin.toFinset
  let w : X → X → ℝ := fun c x => max 0 (mesh / 2 - dist x c)
  let S : X → ℝ := fun x => ∑ c ∈ T, w c x
  have hwnonneg : ∀ c x, 0 ≤ w c x := fun c x => le_max_left _ _
  have hSpos : ∀ x ∈ K, 0 < S x := by
    intro x hx
    obtain ⟨c, hct, hxc⟩ := Set.mem_iUnion₂.mp (hcover hx)
    have hcT : c ∈ T := htfin.mem_toFinset.mpr hct
    have hdist : dist x c < mesh / 2 := Metric.mem_ball.mp hxc
    have hwpos : 0 < w c x := lt_max_of_lt_right (by linarith)
    exact lt_of_lt_of_le hwpos (Finset.single_le_sum (fun d _ => hwnonneg d x) hcT)
  have hSnonneg : ∀ x, 0 ≤ S x := fun x => Finset.sum_nonneg fun d _ => hwnonneg d x
  have hwcont : ∀ c : X, Continuous (fun x => w c x) := fun c =>
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hScont : Continuous S := continuous_finsetSum _ fun c _ => hwcont c
  have hsupport : ∀ (x : X) (g : X → ℝ), (∀ c, mesh / 2 ≤ dist c x → g c = 0) →
      ∑ c ∈ T.filter (fun c => dist c x < mesh / 2), g c = ∑ c ∈ T, g c := by
    intro x g hg
    apply Finset.sum_filter_of_ne
    intro c _ hne
    by_contra hlt
    exact hne (hg c (not_lt.mp hlt))
  have hw0 : ∀ (x c : X), mesh / 2 ≤ dist c x → w c x = 0 := by
    intro x c hc
    show max 0 (mesh / 2 - dist x c) = 0
    exact max_eq_left (by rw [dist_comm]; linarith)
  refine ⟨fun x => ∑ c ∈ T, w c x / S x * v c, ?_, ?_⟩
  · apply continuousOn_finsetSum
    intro c _
    apply ContinuousOn.mul _ continuousOn_const
    exact ((hwcont c).continuousOn).div hScont.continuousOn fun x hx => (hSpos x hx).ne'
  · intro x hx
    have hzero : ∀ c, mesh / 2 ≤ dist c x → w c x / S x * v c = 0 :=
      fun c hc => by rw [hw0 x c hc, zero_div, zero_mul]
    have hfx : ∑ c ∈ T, w c x / S x * v c =
        ∑ c ∈ T.filter (fun c => dist c x < mesh / 2), w c x / S x * v c :=
      (hsupport x _ hzero).symm
    have hsumw : ∑ c ∈ T.filter (fun c => dist c x < mesh / 2), w c x / S x = 1 := by
      have hsum : ∑ c ∈ T.filter (fun c => dist c x < mesh / 2), w c x =
          ∑ c ∈ T, w c x := hsupport x (fun c => w c x) (fun c hc => hw0 x c hc)
      calc
        _ = (∑ c ∈ T.filter (fun c => dist c x < mesh / 2), w c x) / S x := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul]
        _ = 1 := by rw [hsum]; exact div_self (hSpos x hx).ne'
    have hgraph : ∀ i ∈ T.filter (fun c => dist c x < mesh / 2), (id i, v i) ∈ G :=
      fun i hi => hv i (htK (htfin.mem_toFinset.mp (Finset.mem_filter.mp hi).1))
    have hnear : ∀ i ∈ T.filter (fun c => dist c x < mesh / 2), dist (id i) x < mesh :=
      fun i hi => (Finset.mem_filter.mp hi).2.trans (half_lt_self hmesh)
    have hnonneg : ∀ i ∈ T.filter (fun c => dist c x < mesh / 2),
        0 ≤ (fun c => w c x / S x) i :=
      fun i _ => div_nonneg (hwnonneg i x) (hSnonneg x)
    have hmem := hinterp x (T.filter (fun c => dist c x < mesh / 2)) id v
      (fun c => w c x / S x) hgraph hnear hnonneg hsumw
    show (x, ∑ c ∈ T, w c x / S x * v c) ∈ Metric.thickening ε G
    rw [hfx]
    exact hmem


end FairDivision.BF.Addendum.IdenticalHeadlineSelector
