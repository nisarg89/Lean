import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace FairDivision.Topology.SignedDistanceRecording

open Set _root_.Topology Filter

open scoped Classical in
private theorem continuous_signed
    {X : Type*} [TopologicalSpace X] {distance : X → ℝ} (hd : Continuous distance)
  {negative positive : Set X}
    (hn : IsOpen negative) (hp : IsOpen positive)
    (hdisjoint : Disjoint negative positive)
    (hcover : ∀ point, distance point ≠ 0 → point ∈ negative ∨ point ∈ positive) :
    Continuous (fun point => if point ∈ negative then -distance point else distance point) := by
  classical
  let signed : X → ℝ := fun point => if point ∈ negative then -distance point else distance point
  change Continuous signed
  rw [continuous_iff_continuousAt]
  intro point
  by_cases hz : distance point = 0
  · have hsz : signed point = 0 := by simp [signed, hz]
    have hdAt := hd.continuousAt (x := point)
    change Tendsto distance (𝓝 point) (𝓝 (distance point)) at hdAt
    rw [hz, Metric.tendsto_nhds] at hdAt
    change Tendsto signed (𝓝 point) (𝓝 (signed point))
    rw [hsz, Metric.tendsto_nhds]
    intro radius hradius
    filter_upwards [hdAt radius hradius] with other hother
    have habs : |signed other| = |distance other| := by
      by_cases hneg : other ∈ negative <;> simp [signed, hneg]
    simpa only [Real.dist_eq, sub_zero, habs] using hother
  · rcases hcover point hz with hneg | hpos
    · apply (continuousAt_congr (f := signed) (g := fun other => -distance other) ?_).2
        hd.neg.continuousAt
      filter_upwards [hn.mem_nhds hneg] with other hother
      exact ite_eq_left hother
    · apply (continuousAt_congr (f := signed) (g := distance) ?_).2 hd.continuousAt
      filter_upwards [hp.mem_nhds hpos] with other hother
      exact ite_eq_right (fun h => Set.disjoint_left.mp hdisjoint h hother)

/-- A path barrier upstairs admits a signed-distance recorder on the metric quotient.
The threshold space need only be locally compact and locally path connected, with
the two chosen thresholds joined by a path. -/
theorem exists_signed_distance_recording
    {P Q T : Type*} [TopologicalSpace P] [LocallyPathConnectedSpace P] [Nonempty P]
    [MetricSpace Q] [MetricSpace T] [LocallyCompactSpace T] [LocallyPathConnectedSpace T]
    {π : P → Q} (hπ : IsQuotientMap π)
    (hfiber : ∀ value, IsPathConnected (π ⁻¹' {value}))
    {lower upper : T} (hthreshold : Joined lower upper)
    {F : Set (Q × T)} (hF : IsClosed F)
    (hlower : ∀ value, (value, lower) ∉ F) (hupper : ∀ value, (value, upper) ∉ F)
    (hbarrier : ∀ start finish : P, ∀ path : Path (start, lower) (finish, upper),
      ∃ time, (π (path time).1, (path time).2) ∈ F) :
    ∃ record : Q × T → ℝ, Continuous record ∧
      (∀ point, |record point| = Metric.infDist point F) ∧
      (∀ point, record point = 0 ↔ point ∈ F) ∧
      (∀ value, record (value, lower) < 0) ∧
      (∀ value, 0 < record (value, upper)) := by
  classical
  let project : P × T → Q × T := fun point => (π point.1, point.2)
  have hproject : Continuous project := (hπ.continuous.comp continuous_fst).prodMk continuous_snd
  let clear : Set (P × T) := project ⁻¹' Fᶜ
  have hclear : IsOpen clear := hF.isOpen_compl.preimage hproject
  let negative : Set (P × T) := ⋃ start : P, pathComponentIn clear (start, lower)
  have hn : IsOpen negative := isOpen_iUnion (fun _ => hclear.pathComponentIn _)
  have hnsub : negative ⊆ clear := by
    intro point hpoint
    obtain ⟨start, hstart⟩ := mem_iUnion.mp hpoint
    exact pathComponentIn_subset hstart
  have hpropagate {point other : P × T} (hpoint : point ∈ negative)
      (hjoin : JoinedIn clear point other) : other ∈ negative := by
    obtain ⟨start, hstart⟩ := mem_iUnion.mp hpoint
    exact mem_iUnion.mpr ⟨start, JoinedIn.trans hstart hjoin⟩
  have hp : IsOpen (clear \ negative) := by
    rw [isOpen_iff_mem_nhds]
    intro point hpoint
    refine Filter.mem_of_superset ((hclear.pathComponentIn point).mem_nhds
      (mem_pathComponentIn_self hpoint.1)) ?_
    intro other hother
    exact ⟨pathComponentIn_subset hother, fun hneg => hpoint.2 (hpropagate hneg hother.symm)⟩
  have hsaturated {point other : P × T} (heq : project point = project other)
      (hpoint : point ∈ negative) : other ∈ negative := by
    have hfirst := congrArg Prod.fst heq
    have hsecond : point.2 = other.2 := congrArg (fun projected : Q × T => projected.2) heq
    have hjoin : JoinedIn (π ⁻¹' {π point.1}) point.1 other.1 := by
      exact (hfiber (π point.1)).joinedIn _ (by simp) _ (by simpa using hfirst.symm)
    obtain ⟨path, hpath⟩ := hjoin
    let lifted := path.map (continuous_id.prodMk
      (continuous_const : Continuous (fun _ : P => point.2)))
    refine hpropagate hpoint ⟨lifted.cast rfl (Prod.ext rfl hsecond.symm), ?_⟩
    intro time
    have hvalue : π (path time) = π point.1 := hpath time
    change (π (path time), point.2) ∉ F
    rw [hvalue]
    exact (hnsub hpoint : project point ∉ F)
  let negativeQ := project '' negative
  have hsign (point : P × T) : project point ∈ negativeQ ↔ point ∈ negative := by
    constructor
    · rintro ⟨other, hother, heq⟩
      exact hsaturated heq hother
    · exact fun hpoint => ⟨point, hpoint, rfl⟩
  obtain ⟨base⟩ := ‹Nonempty P›
  obtain ⟨vertical⟩ := hthreshold
  obtain ⟨time, htime⟩ := hbarrier base base
    (vertical.map ((continuous_const : Continuous (fun _ : T => base)).prodMk continuous_id))
  have hnonempty : F.Nonempty := ⟨_, htime⟩
  let record : Q × T → ℝ := fun point =>
    if point ∈ negativeQ then -Metric.infDist point F else Metric.infDist point F
  have hrecord : Continuous record := by
    apply hπ.continuous_lift_prod_left
    change Continuous (fun point : P × T => record (project point))
    simp only [record, hsign]
    refine continuous_signed ((Metric.continuous_infDist_pt F).comp hproject) hn hp ?_ ?_
    · exact Set.disjoint_left.mpr (fun _ hneg hpos => hpos.2 hneg)
    · intro point hdist
      by_cases hneg : point ∈ negative
      · exact Or.inl hneg
      · exact Or.inr ⟨fun hmem => hdist (Metric.infDist_zero_of_mem hmem), hneg⟩
  have habs (point : Q × T) : |record point| = Metric.infDist point F := by
    unfold record
    split <;> simp [abs_of_nonneg Metric.infDist_nonneg]
  refine ⟨record, hrecord, habs, ?_, ?_, ?_⟩
  · intro point
    rw [← abs_eq_zero, habs]
    exact (hF.mem_iff_infDist_zero hnonempty).symm
  · intro value
    obtain ⟨start, rfl⟩ := hπ.surjective value
    have hneg : (start, lower) ∈ negative :=
      mem_iUnion.mpr ⟨start, mem_pathComponentIn_self (hlower (π start))⟩
    change record (project (start, lower)) < 0
    simp only [record, ite_eq_left ((hsign _).2 hneg), neg_lt_zero]
    exact (hF.notMem_iff_infDist_pos hnonempty).1 (hlower (π start))
  · intro value
    obtain ⟨finish, rfl⟩ := hπ.surjective value
    have hpos : (finish, upper) ∉ negative := by
      intro hneg
      obtain ⟨start, path, hpath⟩ := mem_iUnion.mp hneg
      obtain ⟨time, htime⟩ := hbarrier start finish path
      exact hpath time htime
    change 0 < record (project (finish, upper))
    simp only [record, ite_eq_right (fun h => hpos ((hsign _).1 h))]
    exact (hF.notMem_iff_infDist_pos hnonempty).1 (hupper (π finish))


end FairDivision.Topology.SignedDistanceRecording
