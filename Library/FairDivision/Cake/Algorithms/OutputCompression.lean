import FairDivision.Cake.Geometry.DivisionGeometry
import FairDivision.Cake.Geometry.UniformInterval
import FairDivision.Cake.Protocol.TranscriptExtension
import Mathlib.Data.Finset.Sort

/-!
# Output compression for deterministic Robertson–Webb transcripts

Cut the cake into elementary cells using both endpoints of every observed
query. Choose a positive open subinterval of each cell belonging to one
completed output piece, then assign the entire cell to that owner. The
choices depend on the trace and the division. Reuse `UniformInterval.uniformMass`
to transfer each original cell's mass to its chosen subinterval.
-/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.OutputCompression

open MeasureTheory Set TranscriptExtension DivisionGeometry
open scoped BigOperators ENNReal

variable {n : ℕ}

def DisjointOwners (D : Division n) : Prop :=
  Pairwise (fun i j : Agent n => Disjoint (D.piece i) (D.piece j))

def CakeShareAtLeast (rho : ℝ) (D : Division n) (profile : Profile n) : Prop :=
  ∀ i, rho * (profile i).total / (n : ℝ) ≤ (profile i).measure.real (D.piece i)

def DeterministicGoal (kind : Kind) (rho : ℝ) (D : Division n) (profile : Profile n) : Prop :=
  match kind with
  | .cake => DisjointOwners D ∧ CakeShareAtLeast rho D profile
  | .burntCake => D.Complete ∧ D.Proportional .burntCake profile

def SolvesDeterministic (p : Protocol n) (kind : Kind) (rho : ℝ) : Prop :=
  IsDeterministic p ∧
    ∀ profile policy, policy.Legal profile →
      p.Legal profile policy ∧
        ∃ t h D q, p.run profile policy deterministicSeed t = .returned h D q ∧
          DeterministicGoal kind rho D profile

theorem deterministic_goal_on_return (p : Protocol n) (kind : Kind) (rho : ℝ)
    (hsolves : SolvesDeterministic p kind rho) (events : List (QueryEvent n)) (D : Division n)
    (hfollows : Follows p events) (hret : p.next (observedProtocolHistory events) = .inr (.inr D))
    (profile : Profile n) (hcompatible : Compatible profile events) :
    DeterministicGoal kind rho D profile := by
  obtain ⟨policy, hlegal, hreplay⟩ :=
    exists_replay_return_policy p profile events D hfollows hcompatible hret
  have hfixed := hreplay deterministicSeed
  obtain ⟨t, h, D', q, hrun, hgoal⟩ := (hsolves.2 profile policy hlegal).2
  rcases le_total t (events.length + 1) with hle | hle
  · have heq := Replay.runFrom_return_absorbing p profile policy deterministicSeed _ hrun hle
    rw [← Protocol.run, hfixed] at heq
    cases heq
    exact hgoal
  · have heq := Replay.runFrom_return_absorbing p profile policy deterministicSeed _ hfixed hle
    rw [← Protocol.run, hrun] at heq
    cases heq
    exact hgoal

def eventEndpoints : QueryEvent n → Point × Point
  | .inl (q, _) => (q.2.1, q.2.2)
  | .inr (q, y) => (q.2.1, y)

def traceEndpoints (events : List (QueryEvent n)) : Finset Point := by
  classical
  exact insert 0 (insert 1
    (events.flatMap fun e => [(eventEndpoints e).1, (eventEndpoints e).2]).toFinset)

structure QueryCells (events : List (QueryEvent n)) where
  count : ℕ
  boundary : Fin (count + 1) → Point
  increasing : StrictMono boundary
  endpoints : range boundary = (traceEndpoints events : Set Point)
  first : boundary 0 = 0
  last : boundary (Fin.last count) = 1
  count_le : count ≤ 2 * events.length + 1

theorem queryCells_exist (events : List (QueryEvent n)) : Nonempty (QueryCells events) := by
  classical
  let endpoints := traceEndpoints events
  have hzero : (0 : Point) ∈ endpoints := by simp [endpoints, traceEndpoints]
  have hone : (1 : Point) ∈ endpoints := by simp [endpoints, traceEndpoints]
  have hcard : 1 < endpoints.card :=
    Finset.one_lt_card.2 ⟨0, hzero, 1, hone, fun h => zero_ne_one (congrArg Subtype.val h)⟩
  have hbound : endpoints.card ≤ 2 * events.length + 2 := by
    let pairs := events.flatMap fun e => [(eventEndpoints e).1, (eventEndpoints e).2]
    have hlen : pairs.length = 2 * events.length := by
      dsimp [pairs]
      induction events with
      | nil => rfl
      | cons e events ih => simp [List.flatMap_cons]; omega
    change (insert 0 (insert 1 pairs.toFinset)).card ≤ _
    have h₀ := Finset.card_insert_le (0 : Point) (insert 1 pairs.toFinset)
    have h₁ := Finset.card_insert_le (1 : Point) pairs.toFinset
    have hp := pairs.toFinset_card_le
    omega
  let m := endpoints.card - 1
  have he : endpoints.card = m + 1 := by dsimp [m]; omega
  let embed := endpoints.orderEmbOfFin he
  have hrange : range embed = (endpoints : Set Point) := Finset.range_orderEmbOfFin _ _
  have hmin : embed 0 = 0 := by
    obtain ⟨i, hi⟩ := (show (0 : Point) ∈ range embed by rwa [hrange])
    exact le_antisymm ((embed.monotone (Fin.zero_le i)).trans_eq hi) unitInterval.nonneg'
  have hmax : embed (Fin.last m) = 1 := by
    obtain ⟨i, hi⟩ := (show (1 : Point) ∈ range embed by rwa [hrange])
    exact le_antisymm unitInterval.le_one' (hi ▸ embed.monotone (Fin.le_last i))
  exact ⟨⟨m, embed, embed.strictMono, hrange, hmin, hmax, by omega⟩⟩

def QueryCells.interval {events : List (QueryEvent n)} (cells : QueryCells events)
    (j : Fin cells.count) : Interval :=
  (cells.boundary j.castSucc, cells.boundary j.succ, true, j.val + 1 == cells.count)

private theorem QueryCells.mem_interval {events : List (QueryEvent n)} (cells : QueryCells events)
    (j : Fin cells.count) (x : Point) :
    x ∈ (cells.interval j).points ↔ cells.boundary j.castSucc ≤ x ∧
      (if j.val + 1 = cells.count then x ≤ cells.boundary j.succ else
        x < cells.boundary j.succ) := by
  simp [QueryCells.interval, Interval.points]

private theorem QueryCells.count_pos {events : List (QueryEvent n)} (cells : QueryCells events) :
    0 < cells.count := by
  by_contra! h
  have hz : (0 : Fin (cells.count + 1)) = Fin.last cells.count := Fin.ext (by simp; omega)
  exact (show (0 : Point) ≠ 1 from fun h => zero_ne_one (congrArg Subtype.val h)) (cells.first.symm.trans (hz ▸ cells.last))

private theorem QueryCells.partition {events : List (QueryEvent n)} (cells : QueryCells events)
    (x : Point) : ∃! j, x ∈ (cells.interval j).points := by
  classical
  let candidates := Finset.univ.filter fun j : Fin cells.count => cells.boundary j.castSucc ≤ x
  let zero : Fin cells.count := ⟨0, cells.count_pos⟩
  have hz : zero.castSucc = 0 := Fin.ext rfl
  have hne : candidates.Nonempty := ⟨zero, by
    simp [candidates, hz, cells.first]⟩
  let j := candidates.max' hne
  have hj : cells.boundary j.castSucc ≤ x := by
    simpa [candidates] using candidates.max'_mem hne
  refine ⟨j, (cells.mem_interval j x).2 ⟨hj, ?_⟩, ?_⟩
  · by_cases hlast : j.val + 1 = cells.count
    · have hs : j.succ = Fin.last cells.count := Fin.ext hlast
      simp [hlast, hs, cells.last, unitInterval.le_one']
    · rw [ite_eq_right hlast]
      by_contra! hright
      let k : Fin cells.count := ⟨j.val + 1, by have := j.isLt; omega⟩
      have hk : k.castSucc = j.succ := Fin.ext rfl
      have hmem : k ∈ candidates := by simp [candidates, hk, hright]
      have hle := candidates.le_max' k hmem
      change j.val + 1 ≤ j.val at hle
      omega
  · intro k hk
    have hleft := (cells.mem_interval k x).1 hk
    have hmem : k ∈ candidates := by simpa [candidates] using hleft.1
    have hle : k ≤ j := candidates.le_max' k hmem
    by_contra hne'
    have hlt : k < j := lt_of_le_of_ne hle hne'
    have hklt : k.val < j.val := hlt
    have hklast : k.val + 1 ≠ cells.count := by have := j.isLt; omega
    have hab : k.succ ≤ j.castSucc := Nat.succ_le_of_lt hklt
    have hright := hleft.2
    rw [ite_eq_right hklast] at hright
    exact (not_lt_of_ge ((cells.increasing.monotone hab).trans hj)) hright

/-- Assign the leftover cake to the default owner. For a complete division this
gives the original pieces. -/
def completedPiece (D : Division n) (fallback i : Agent n) : Set Point :=
  D.piece i ∪ (if i = fallback then (⋃ j : Agent n, D.piece j)ᶜ else ∅)

structure CompressionPlan {events : List (QueryEvent n)} (cells : QueryCells events)
    (D : Division n) (fallback : Agent n) where
  chosen : Fin cells.count → Point × Point
  owner : Fin cells.count → Agent n
  within : ∀ j, cells.boundary j.castSucc ≤ (chosen j).1 ∧
    (chosen j).1 < (chosen j).2 ∧ (chosen j).2 ≤ cells.boundary j.succ
  supported : ∀ j, Ioo (chosen j).1 (chosen j).2 ⊆ completedPiece D fallback (owner j)

theorem compressionPlan_exists {events : List (QueryEvent n)} (cells : QueryCells events)
    (D : Division n) (fallback : Agent n) (_hdisjoint : DisjointOwners D) :
    Nonempty (CompressionPlan cells D fallback) := by
  classical
  have slice (j : Fin cells.count) : ∃ l r : Point, ∃ i : Agent n,
      cells.boundary j.castSucc ≤ l ∧ l < r ∧ r ≤ cells.boundary j.succ ∧
        Ioo l r ⊆ completedPiece D fallback i := by
    let a := cells.boundary j.castSucc
    let b := cells.boundary j.succ
    have hab : a < b := cells.increasing Fin.castSucc_lt_succ
    have hpos : 0 < (volume : Measure Point).real (Ioo a b) := by
      rw [measureReal_def, unitInterval.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
      exact sub_pos.mpr hab
    obtain ⟨x, hx, u, v, hu, huv, hv, hxwin, hstable⟩ :=
      exists_window_off_endpoints D (Ioo a b) hpos
    let l : Point := ⟨u, by
      constructor
      · exact_mod_cast hu.le
      · exact_mod_cast ((huv.trans hv).le)⟩
    let r : Point := ⟨v, by
      constructor
      · exact_mod_cast (hu.trans huv).le
      · exact_mod_cast hv.le⟩
    have hxl : max a l < x := max_lt hx.1 hxwin.1
    have hxr : x < min b r := lt_min hx.2 hxwin.2
    have hsub : Ioo (max a l) (min b r) ⊆ Window u v :=
      fun y hy => ⟨(le_max_right a l).trans_lt hy.1, hy.2.trans_le (min_le_right b r)⟩
    have howner : ∃ i, x ∈ completedPiece D fallback i := by
      by_cases h : ∃ i, x ∈ D.piece i
      · obtain ⟨i, hi⟩ := h
        exact ⟨i, Or.inl hi⟩
      · refine ⟨fallback, Or.inr ?_⟩
        simpa [not_exists, mem_iUnion] using h
    obtain ⟨i, hi⟩ := howner
    refine ⟨max a l, min b r, i, le_max_left .., hxl.trans hxr, min_le_left .., ?_⟩
    intro y hy
    have hloc := hstable y (hsub hy)
    rcases hi with hp | hf
    · exact Or.inl ((hloc i).2 hp)
    · refine Or.inr ?_
      by_cases he : i = fallback
      · simp only [he, ↓reduceIte, mem_compl_iff, mem_iUnion] at hf ⊢
        rintro ⟨k, hk⟩
        exact hf ⟨k, (hloc k).1 hk⟩
      · simp [he] at hf
  choose l r owner h using slice
  exact ⟨⟨fun j => (l j, r j), owner, fun j => ⟨(h j).1, (h j).2.1, (h j).2.2.1⟩,
    fun j => (h j).2.2.2⟩⟩

def CompressionPlan.division {events : List (QueryEvent n)} {cells : QueryCells events}
    {D : Division n} {fallback : Agent n} (plan : CompressionPlan cells D fallback) : Division n :=
  ⟨cells.count, fun j => (plan.owner j, cells.interval j)⟩

theorem compressedDivision_complete {events : List (QueryEvent n)} {cells : QueryCells events}
    {D : Division n} {fallback : Agent n} (plan : CompressionPlan cells D fallback) :
    plan.division.Complete := by
  intro x
  exact cells.partition x



private abbrev spreadTerm {events : List (QueryEvent n)} {cells : QueryCells events}
    {D : Division n} {fallback : Agent n} (plan : CompressionPlan cells D fallback)
    (mu : CakeMeasure) (j : Fin cells.count) : Measure Point :=
  UniformInterval.uniformMass (plan.chosen j).1 (plan.chosen j).2
    (mu.measure.real (cells.interval j).points)

def spreadMeasure {events : List (QueryEvent n)} {cells : QueryCells events}
    {D : Division n} {fallback : Agent n} (plan : CompressionPlan cells D fallback)
    (mu : CakeMeasure) : Measure Point :=
  ∑ j : Fin cells.count, spreadTerm plan mu j

theorem spreadMeasure_regular {events : List (QueryEvent n)} {cells : QueryCells events}
    {D : Division n} {fallback : Agent n} (plan : CompressionPlan cells D fallback)
    (mu : CakeMeasure) : IsFiniteMeasure (spreadMeasure plan mu) ∧
      NullSingletonClass (spreadMeasure plan mu) := by
  constructor
  · constructor
    rw [spreadMeasure, Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.2 fun j _ => measure_lt_top (spreadTerm plan mu j) univ
  · constructor
    intro x
    simp [spreadMeasure, Measure.finsetSum_apply]

def spreadProfile {events : List (QueryEvent n)} {cells : QueryCells events}
    {D : Division n} {fallback : Agent n} (plan : CompressionPlan cells D fallback)
    (profile : Profile n) : Profile n := fun i =>
  ⟨spreadMeasure plan (profile i), (spreadMeasure_regular plan (profile i)).1,
    (spreadMeasure_regular plan (profile i)).2⟩

private theorem spreadTerm_univ {events : List (QueryEvent n)} {cells : QueryCells events}
    {D : Division n} {fallback : Agent n} (plan : CompressionPlan cells D fallback)
    (mu : CakeMeasure) (j : Fin cells.count) :
    spreadTerm plan mu j univ = mu.measure (cells.interval j).points := by
  rw [show spreadTerm plan mu j univ =
    ENNReal.ofReal (mu.measure.real (cells.interval j).points) from
      UniformInterval.uniformMass_apply_of_subset (plan.within j).2.1 measureReal_nonneg
        MeasurableSet.univ (subset_univ _)]
  exact ofReal_measureReal (measure_ne_top _ _)

private theorem spreadTerm_open {events : List (QueryEvent n)} {cells : QueryCells events}
    {D : Division n} {fallback : Agent n} (plan : CompressionPlan cells D fallback)
    (mu : CakeMeasure) (j : Fin cells.count) :
    spreadTerm plan mu j (Ioo (plan.chosen j).1 (plan.chosen j).2) =
      mu.measure (cells.interval j).points := by
  rw [measure_congr (μ := spreadTerm plan mu j) Ioo_ae_eq_Icc]
  exact (UniformInterval.uniformMass_apply_of_subset (plan.within j).2.1 measureReal_nonneg
    measurableSet_Icc (Subset.rfl)).trans (ofReal_measureReal (measure_ne_top _ _))

private theorem spreadTerm_eq_full {events : List (QueryEvent n)} {cells : QueryCells events}
    {D : Division n} {fallback : Agent n} (plan : CompressionPlan cells D fallback)
    (mu : CakeMeasure) (j : Fin cells.count) (s : Set Point)
    (hs : Ioo (plan.chosen j).1 (plan.chosen j).2 ⊆ s) :
    spreadTerm plan mu j s = mu.measure (cells.interval j).points := by
  refine le_antisymm ?_ ?_
  · rw [← spreadTerm_univ plan mu j]
    exact measure_mono (subset_univ _)
  · rw [← spreadTerm_open plan mu j]
    exact measure_mono hs

private theorem spreadTerm_eq_zero {events : List (QueryEvent n)} {cells : QueryCells events}
    {D : Division n} {fallback : Agent n} (plan : CompressionPlan cells D fallback)
    (mu : CakeMeasure) (j : Fin cells.count) (s : Set Point)
    (hs : Disjoint s (Ioo (plan.chosen j).1 (plan.chosen j).2)) :
    spreadTerm plan mu j s = 0 := by
  refine measure_mono_null (Set.disjoint_left.1 hs) ?_
  change spreadTerm plan mu j (Ioo (plan.chosen j).1 (plan.chosen j).2)ᶜ = 0
  rw [measure_compl measurableSet_Ioo (measure_ne_top _ _), spreadTerm_univ, spreadTerm_open,
    tsub_self]

private theorem QueryCells.interior_subset {events : List (QueryEvent n)} (cells : QueryCells events)
    (j : Fin cells.count) :
    Ioo (cells.boundary j.castSucc) (cells.boundary j.succ) ⊆ (cells.interval j).points := by
  intro x hx
  refine (cells.mem_interval j x).2 ⟨hx.1.le, ?_⟩
  split
  · exact hx.2.le
  · exact hx.2

private theorem QueryCells.cells_pairwise {events : List (QueryEvent n)} (cells : QueryCells events) :
    Pairwise (fun j k => Disjoint (cells.interval j).points (cells.interval k).points) := by
  intro j k hjk
  rw [Set.disjoint_left]
  intro x hj hk
  obtain ⟨_, _, hu⟩ := cells.partition x
  exact hjk ((hu j hj).trans (hu k hk).symm)

private theorem QueryCells.measure_eq_sum {events : List (QueryEvent n)} (cells : QueryCells events)
    (mu : Measure Point) {s : Set Point} (hs : MeasurableSet s) :
    mu s = ∑ j : Fin cells.count, mu (s ∩ (cells.interval j).points) := by
  have hcover : (⋃ j : Fin cells.count, s ∩ (cells.interval j).points) = s := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨_, hx, _⟩
      exact hx
    · intro hx
      obtain ⟨j, hj, _⟩ := cells.partition x
      exact ⟨j, hx, hj⟩
  have hpair : Pairwise (fun j k => Disjoint (s ∩ (cells.interval j).points)
      (s ∩ (cells.interval k).points)) := fun _ _ hjk =>
    (cells.cells_pairwise hjk).mono inter_subset_right inter_subset_right
  calc
    mu s = mu (⋃ j : Fin cells.count, s ∩ (cells.interval j).points) :=
      congrArg mu hcover.symm
    _ = ∑ j : Fin cells.count, mu (s ∩ (cells.interval j).points) := by
      rw [measure_iUnion hpair (fun j => hs.inter (measurableSet_interval (cells.interval j))),
        tsum_fintype]

private theorem QueryCells.endpoint_separates {events : List (QueryEvent n)}
    (cells : QueryCells events) (j : Fin cells.count) {a : Point}
    (ha : a ∈ traceEndpoints events) :
    a ≤ cells.boundary j.castSucc ∨ cells.boundary j.succ ≤ a := by
  obtain ⟨k, rfl⟩ := (show a ∈ range cells.boundary by rwa [cells.endpoints])
  by_cases h : k ≤ j.castSucc
  · exact Or.inl (cells.increasing.monotone h)
  · have hk : j.castSucc < k := lt_of_not_ge h
    have hstep : j.succ ≤ k := Nat.succ_le_of_lt hk
    exact Or.inr (cells.increasing.monotone hstep)

private theorem spreadTerm_eval {events : List (QueryEvent n)} {cells : QueryCells events}
    {D : Division n} {fallback : Agent n} (plan : CompressionPlan cells D fallback)
    (mu : CakeMeasure) (j : Fin cells.count) {a b : Point}
    (ha : a ∈ traceEndpoints events) (hb : b ∈ traceEndpoints events) :
    spreadTerm plan mu j (Icc a b) = mu.measure (Icc a b ∩ (cells.interval j).points) := by
  let l := cells.boundary j.castSucc
  let r := cells.boundary j.succ
  have hsub : (cells.interval j).points ⊆ Icc l r := by
    intro x hx
    obtain ⟨hl, hr⟩ := (cells.mem_interval j x).1 hx
    refine ⟨hl, ?_⟩
    split at hr
    · exact hr
    · exact hr.le
  have hinner : Ioo (plan.chosen j).1 (plan.chosen j).2 ⊆ Ioo l r := by
    intro x hx
    exact ⟨(plan.within j).1.trans_lt hx.1, hx.2.trans_le (plan.within j).2.2⟩
  rcases cells.endpoint_separates j ha with hal | hra
  · rcases cells.endpoint_separates j hb with hbl | hrb
    · have hzero : mu.measure (Icc a b ∩ (cells.interval j).points) = 0 :=
        measure_mono_null (show Icc a b ∩ (cells.interval j).points ⊆ {b} from
          fun x hx => le_antisymm hx.1.2 (hbl.trans (hsub hx.2).1)) (measure_singleton _)
      rw [hzero]
      exact spreadTerm_eq_zero plan mu j _ (Set.disjoint_left.2 fun x hx h =>
        (not_lt_of_ge (hx.2.trans hbl)) (hinner h).1)
    · have hfull : (cells.interval j).points ⊆ Icc a b :=
        fun x hx => ⟨hal.trans (hsub hx).1, (hsub hx).2.trans hrb⟩
      rw [inter_eq_right.mpr hfull]
      exact spreadTerm_eq_full plan mu j _ (hinner.trans ((cells.interior_subset j).trans hfull))
  · have hzero : mu.measure (Icc a b ∩ (cells.interval j).points) = 0 :=
      measure_mono_null (show Icc a b ∩ (cells.interval j).points ⊆ {a} from
        fun x hx => le_antisymm ((hsub hx.2).2.trans hra) hx.1.1) (measure_singleton _)
    rw [hzero]
    exact spreadTerm_eq_zero plan mu j _ (Set.disjoint_left.2 fun x hx h =>
      (not_lt_of_ge (hra.trans hx.1)) (hinner h).2)

theorem spreadProfile_eval {events : List (QueryEvent n)} {cells : QueryCells events}
    {D : Division n} {fallback : Agent n} (plan : CompressionPlan cells D fallback)
    (profile : Profile n) (i : Agent n) {a b : Point}
    (ha : a ∈ traceEndpoints events) (hb : b ∈ traceEndpoints events) :
    (spreadProfile plan profile i).eval a b = (profile i).eval a b := by
  apply congrArg ENNReal.toReal
  change spreadMeasure plan (profile i) (Icc a b) = (profile i).measure (Icc a b)
  rw [spreadMeasure, Measure.finsetSum_apply,
    cells.measure_eq_sum (profile i).measure measurableSet_Icc]
  exact Finset.sum_congr rfl fun j _ => spreadTerm_eval plan (profile i) j ha hb

theorem spreadProfile_total {events : List (QueryEvent n)} {cells : QueryCells events}
    {D : Division n} {fallback : Agent n} (plan : CompressionPlan cells D fallback)
    (profile : Profile n) (i : Agent n) :
    (spreadProfile plan profile i).total = (profile i).total := by
  have heq (m : CakeMeasure) : m.eval 0 1 = m.total := by
    unfold CakeMeasure.eval CakeMeasure.total
    rw [show Icc (0 : Point) 1 = univ from eq_univ_of_forall fun _ =>
      ⟨unitInterval.nonneg', unitInterval.le_one'⟩]
  rw [← heq, ← heq, spreadProfile_eval]
  · simp [traceEndpoints]
  · simp [traceEndpoints]

private theorem eventEndpoints_mem {events : List (QueryEvent n)} {e : QueryEvent n}
    (he : e ∈ events) :
    (eventEndpoints e).1 ∈ traceEndpoints events ∧
      (eventEndpoints e).2 ∈ traceEndpoints events := by
  classical
  unfold traceEndpoints
  constructor <;> apply Finset.mem_insert_of_mem <;> apply Finset.mem_insert_of_mem <;>
    exact List.mem_toFinset.2 (List.mem_flatMap.2 ⟨e, he, by simp⟩)

theorem spreadProfile_compatible {events : List (QueryEvent n)} {cells : QueryCells events}
    {D : Division n} {fallback : Agent n} (plan : CompressionPlan cells D fallback)
    (profile : Profile n) (hcompatible : Compatible profile events) :
    Compatible (spreadProfile plan profile) events := by
  intro e he
  have hm := eventEndpoints_mem he
  have hc := hcompatible e he
  cases e with
  | inl e =>
    rcases e with ⟨q, v⟩
    exact ⟨hc.1, (spreadProfile_eval plan profile q.1 hm.1 hm.2).trans hc.2⟩
  | inr e =>
    rcases e with ⟨q, y⟩
    exact ⟨hc.1, (spreadProfile_eval plan profile q.1 hm.1 hm.2).trans hc.2⟩

private theorem completedPiece_pairwise (D : Division n) (fallback : Agent n)
    (hD : DisjointOwners D) :
    Pairwise (Function.onFun Disjoint (completedPiece D fallback)) := by
  intro i k hik
  rw [Function.onFun, Set.disjoint_left]
  intro x hi hk
  have fill (j : Agent n) (hx : x ∈ if j = fallback then (⋃ l, D.piece l)ᶜ else ∅) :
      j = fallback ∧ ∀ l, x ∉ D.piece l := by
    split at hx
    · rename_i he
      refine ⟨he, fun l hl => ?_⟩
      exact hx (mem_iUnion.2 ⟨l, hl⟩)
    · exact False.elim hx
  rcases hi with hi | hi <;> rcases hk with hk | hk
  · exact (Set.disjoint_left.1 (hD hik)) hi hk
  · exact (fill k hk).2 i hi
  · exact (fill i hi).2 k hk
  · exact hik ((fill i hi).1.trans (fill k hk).1.symm)

private theorem completedPiece_eq_of_complete (D : Division n) (fallback i : Agent n)
    (hD : D.Complete) : completedPiece D fallback i = D.piece i := by
  simp [completedPiece, complete_cover D hD]

private theorem compressed_piece_iff_of_mem_interval {events : List (QueryEvent n)}
    {cells : QueryCells events} {D : Division n} {fallback : Agent n}
    (plan : CompressionPlan cells D fallback) (i : Agent n) (j : Fin cells.count)
    {x : Point} (hx : x ∈ (cells.interval j).points) :
    x ∈ plan.division.piece i ↔ plan.owner j = i := by
  constructor
  · intro hp
    obtain ⟨k, hk⟩ := mem_iUnion.mp hp
    change x ∈ (if plan.owner k = i then (cells.interval k).points else ∅) at hk
    split at hk
    · rename_i hki
      obtain ⟨_, _, hu⟩ := cells.partition x
      have hkj : k = j := (hu k hk).trans (hu j hx).symm
      exact hkj ▸ hki
    · exact False.elim hk
  · intro hi
    apply mem_iUnion.mpr
    refine ⟨j, ?_⟩
    change x ∈ (if plan.owner j = i then (cells.interval j).points else ∅)
    simpa only [ite_eq_left hi] using hx

theorem spreadProfile_completedPiece {events : List (QueryEvent n)} {cells : QueryCells events}
    {D : Division n} {fallback : Agent n} (plan : CompressionPlan cells D fallback)
    (hdisjoint : DisjointOwners D) (profile : Profile n) (i : Agent n) :
    (spreadProfile plan profile i).measure.real (completedPiece D fallback i) =
      (profile i).measure.real (plan.division.piece i) := by
  apply congrArg ENNReal.toReal
  change spreadMeasure plan (profile i) (completedPiece D fallback i) =
    (profile i).measure (plan.division.piece i)
  rw [spreadMeasure, Measure.finsetSum_apply,
    cells.measure_eq_sum (profile i).measure (measurableSet_piece plan.division i)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : plan.owner j = i
  · have hsubset : (cells.interval j).points ⊆ plan.division.piece i :=
      fun _ hx => (compressed_piece_iff_of_mem_interval plan i j hx).2 he
    rw [inter_eq_right.mpr hsubset]
    exact spreadTerm_eq_full plan (profile i) j _ (he ▸ plan.supported j)
  · have hd : Disjoint (plan.division.piece i) (cells.interval j).points :=
      Set.disjoint_left.2 fun x hx hy =>
        he ((compressed_piece_iff_of_mem_interval plan i j hy).1 hx)
    rw [Set.disjoint_iff_inter_eq_empty.1 hd, measure_empty]
    apply spreadTerm_eq_zero
    exact (completedPiece_pairwise D fallback hdisjoint (Ne.symm he)).mono
      (Subset.rfl) (plan.supported j)

/-- The compressed division depends on the transcript and its output. The
guarantee holds simultaneously for every profile compatible with that transcript. -/
theorem exists_compressed_output (p : Protocol n) (kind : Kind) (rho : ℝ)
    (hsolves : SolvesDeterministic p kind rho) (fallback : Agent n)
    (events : List (QueryEvent n)) (D : Division n) (hfollows : Follows p events)
    (hret : p.next (observedProtocolHistory events) = .inr (.inr D))
    (hfeasible : ∃ profile : Profile n, Compatible profile events) :
    ∃ D' : Division n, D'.Complete ∧ D'.1 ≤ 2 * events.length + 1 ∧
      (∀ j, (D'.2 j).2.1 ∈ traceEndpoints events ∧ (D'.2 j).2.2.1 ∈ traceEndpoints events) ∧
      ∀ profile : Profile n, Compatible profile events → DeterministicGoal kind rho D' profile := by
  obtain ⟨profile, htrace⟩ := hfeasible
  have hgoal := deterministic_goal_on_return p kind rho hsolves events D hfollows hret profile htrace
  have hdisjoint : DisjointOwners D := by
    cases kind with
    | cake => exact hgoal.1
    | burntCake => exact complete_pairwise D hgoal.1
  obtain ⟨cells⟩ := queryCells_exist events
  obtain ⟨plan⟩ := compressionPlan_exists cells D fallback hdisjoint
  have hcomplete := compressedDivision_complete plan
  refine ⟨plan.division, hcomplete, cells.count_le, ?_, ?_⟩
  · intro j
    have he (k : Fin (cells.count + 1)) : cells.boundary k ∈ traceEndpoints events := by
      change cells.boundary k ∈ (traceEndpoints events : Set Point)
      rw [← cells.endpoints]
      exact ⟨k, rfl⟩
    exact ⟨he j.castSucc, he j.succ⟩
  · intro original htrace'
    have hshift := deterministic_goal_on_return p kind rho hsolves events D hfollows hret
      (spreadProfile plan original) (spreadProfile_compatible plan original htrace')
    cases kind with
    | cake =>
      refine ⟨complete_pairwise plan.division hcomplete, fun i => ?_⟩
      have hi := hshift.2 i
      rw [spreadProfile_total plan original i] at hi
      exact hi.trans (by
        rw [← spreadProfile_completedPiece plan hdisjoint original i]
        exact measureReal_mono subset_union_left)
    | burntCake =>
      refine ⟨hcomplete, fun i => ?_⟩
      have hi := hshift.2 i
      change (spreadProfile plan original i).measure.real (D.piece i) ≤
        (spreadProfile plan original i).total / (n : ℝ) at hi
      rw [spreadProfile_total plan original i, ← completedPiece_eq_of_complete D fallback i hshift.1,
        spreadProfile_completedPiece plan hdisjoint original i] at hi
      exact hi

end FairDivision.Cake.OutputCompression
