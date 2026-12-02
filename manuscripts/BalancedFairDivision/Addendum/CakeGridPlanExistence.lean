import BalancedFairDivision.Addendum.CakeIdenticalExistence
import BalancedFairDivision.Addendum.CakeGridQueryAssembly
import BalancedFairDivision.Addendum.CakeGridInterpolation

namespace BalancedFairDivision.Addendum.CakeGridPlanExistence

open Set MeasureTheory
open CakePhysicalPieces CakeFeasibilityClosed CakeIdenticalExistence
open FairDivision.BF.Addendum CakeQueryModel CakeGridQueryAssembly CakeGridInterpolation
open scoped BigOperators ENNReal

private theorem not_ae_avoid_open {left right : ℝ} (hlt : left < right)
    (havoid : ∀ᵐ point ∂volume, point ∉ Ioo left right) : False := by
  have hnull : volume (Ioo left right) = 0 := by
    simpa only [not_not, Set.ofPred_mem_eq] using (ae_iff.mp havoid)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull
  linarith

/-- Positive intervals in a finite a.e. partition become consecutive slots.
    The indexing equivalence preserves labels even when neighboring endpoints touch. -/
theorem order_intervals {Index : Type*} [Fintype Index] (left right : Index → ℝ)
    (bounds : ∀ index, 0 ≤ left index ∧ left index < right index ∧ right index ≤ 1)
    (separate : ∀ ⦃first second⦄, first ≠ second → left first ≤ left second →
      right first ≤ left second)
    (cover : ∀ᵐ point ∂volume, point ∈ Icc (0 : ℝ) 1 →
      ∃ index, point ∈ Icc (left index) (right index)) :
    ∃ order : Fin (Fintype.card Index) ≃ Index,
      ∃ cuts : Fin (Fintype.card Index + 1) → ℝ,
        Monotone cuts ∧ cuts 0 = 0 ∧ cuts (Fin.last _) = 1 ∧
        ∀ slot, cuts slot.castSucc = left (order slot) ∧ cuts slot.succ = right (order slot) := by
  classical
  have injective : Function.Injective left := by
    intro first second heq
    by_contra hne
    exact ((bounds first).2.1.not_ge) (heq ▸ separate hne heq.le)
  let starts := Finset.univ.image left
  have hcard : starts.card = Fintype.card Index := by
    rw [Finset.card_image_of_injective _ injective, Finset.card_univ]
  let leftEquiv : Index ≃ starts := Equiv.ofBijective
    (fun index => ⟨left index, Finset.mem_image.mpr ⟨index, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ eq => injective (congrArg Subtype.val eq), by
      rintro ⟨value, hvalue⟩
      obtain ⟨index, _, rfl⟩ := Finset.mem_image.mp hvalue
      exact ⟨index, rfl⟩⟩
  let order := (starts.orderIsoOfFin hcard).toEquiv.trans leftEquiv.symm
  have hleft (slot : Fin (Fintype.card Index)) :
      left (order slot) = (starts.orderIsoOfFin hcard slot : ℝ) :=
    congrArg Subtype.val (leftEquiv.apply_symm_apply _)
  have hsep {first second : Fin (Fintype.card Index)} (hlt : first < second) :
      right (order first) ≤ left (order second) := by
    apply separate (fun eq => hlt.ne (order.injective eq))
    rw [hleft, hleft]
    exact (starts.orderIsoOfFin hcard).monotone hlt.le
  have hn : 0 < Fintype.card Index := by
    by_contra! hzero
    apply not_ae_avoid_open (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [cover] with point hp hpoint
    obtain ⟨index, _⟩ := hp ⟨hpoint.1.le, hpoint.2.le⟩
    have := (order.symm index).isLt
    omega
  let cuts (cut : Fin (Fintype.card Index + 1)) : ℝ :=
    if hc : cut.val < Fintype.card Index then left (order ⟨cut.val, hc⟩) else 1
  have hcast (slot : Fin (Fintype.card Index)) : cuts slot.castSucc = left (order slot) := by
    simp [cuts, slot.isLt]
  have hfinish : cuts (Fin.last _) = 1 := by simp [cuts]
  have hstart : cuts 0 = 0 := by
    let first : Fin (Fintype.card Index) := ⟨0, hn⟩
    have hfirst : first.castSucc = 0 := Fin.ext rfl
    rw [← hfirst, hcast]
    apply le_antisymm _ (bounds _).1
    by_contra! hgap
    apply not_ae_avoid_open hgap
    filter_upwards [cover] with point hp hpoint
    obtain ⟨index, hi⟩ := hp ⟨hpoint.1.le, hpoint.2.le.trans
      ((bounds (order first)).2.1.le.trans (bounds (order first)).2.2)⟩
    let slot := order.symm index
    have heq : order slot = index := order.apply_symm_apply index
    rcases (show first ≤ slot from Nat.zero_le _).eq_or_lt with eq | lt
    · rw [← heq, ← eq] at hi
      exact hpoint.2.not_ge hi.1
    · rw [← heq] at hi
      exact hpoint.2.not_ge ((bounds (order first)).2.1.le.trans ((hsep lt).trans hi.1))
  have hright (slot : Fin (Fintype.card Index)) : cuts slot.succ = right (order slot) := by
    have hlow : right (order slot) ≤ cuts slot.succ := by
      dsimp [cuts]
      split_ifs with hnext
      · exact hsep (show slot.val < slot.val + 1 by omega)
      · exact (bounds _).2.2
    have htop : cuts slot.succ ≤ 1 := by
      dsimp [cuts]
      split_ifs
      · exact (bounds _).2.1.le.trans (bounds _).2.2
      · rfl
    apply le_antisymm _ hlow
    by_contra! hgap
    apply not_ae_avoid_open hgap
    filter_upwards [cover] with point hp hpoint
    obtain ⟨index, hi⟩ := hp ⟨(bounds (order slot)).1.trans
      ((bounds (order slot)).2.1.le.trans hpoint.1.le), hpoint.2.le.trans htop⟩
    let other := order.symm index
    have heq : order other = index := order.apply_symm_apply index
    rw [← heq] at hi
    rcases lt_trichotomy other slot with hbefore | hequal | hafter
    · exact hpoint.1.not_ge (hi.2.trans ((hsep hbefore).trans (bounds _).2.1.le))
    · change point ∈ Icc (left (order other)) (right (order other)) at hi
      rw [hequal] at hi
      exact hpoint.1.not_ge hi.2
    · have hnext : slot.val + 1 < Fintype.card Index := by
        have := other.isLt
        change slot.val < other.val at hafter
        omega
      have hcuts : cuts slot.succ = left (order ⟨slot.val + 1, hnext⟩) := by
        simp [cuts, hnext]
      rw [hcuts] at hpoint
      have hle : (⟨slot.val + 1, hnext⟩ : Fin (Fintype.card Index)) ≤ other := hafter
      rcases hle.eq_or_lt with heq' | hlt
      · rw [heq'] at hpoint
        exact hpoint.2.not_ge hi.1
      · exact hpoint.2.not_ge ((bounds _).2.1.le.trans ((hsep hlt).trans hi.1))
  refine ⟨order, cuts, Fin.monotone_iff_le_succ.mpr ?_, hstart, hfinish,
    fun slot => ⟨hcast slot, hright slot⟩⟩
  intro slot
  rw [hcast, hright]
  exact (bounds _).2.1.le

private theorem indicator_ae (cake : CakeSet) :
    ⇑(indicator (SeparationQuotient.mk cake)) =ᵐ[volume] cake.val.indicator (fun _ => (1 : ℝ)) := by
  have finite : volume cake.val ≠ ∞ := ne_top_of_le_ne_top
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono cake.property.2)
  exact indicatorConstLp_coeFn (p := 1) (hs := cake.property.1) (hμs := finite) (c := (1 : ℝ))

private def start (ends : Endpoints) (side : Fin 2) : ℝ :=
  if side = 0 then ends.1 else ends.2.2.1

private def finish (ends : Endpoints) (side : Fin 2) : ℝ :=
  if side = 0 then ends.2.1 else ends.2.2.2

private theorem interval_bounds (ends : {ends : Endpoints // Ordered ends}) (side : Fin 2) :
    0 ≤ start ends.val side ∧ start ends.val side ≤ finish ends.val side ∧
      finish ends.val side ≤ 1 := by
  obtain ⟨ha, hab, hbc, hcd, hd⟩ := ends.property
  fin_cases side
  · exact ⟨ha, hab, hbc.trans (hcd.trans hd)⟩
  · exact ⟨ha.trans (hab.trans hbc), hcd, hd⟩

private theorem mem_endpointSet {ends : Endpoints} {point : ℝ} :
    point ∈ endpointSet ends ↔ ∃ side, point ∈ Icc (start ends side) (finish ends side) := by
  constructor
  · rintro (hfirst | hsecond)
    · exact ⟨0, hfirst⟩
    · exact ⟨1, hsecond⟩
  · rintro ⟨side, hside⟩
    fin_cases side
    · exact Or.inl hside
    · exact Or.inr hside

private theorem partition_ae {n : ℕ} (positive : 0 < n) (pieces : Fin n → Parent n 1)
    (hp : IsPartition (wholeCake positive) (fun agent => project (pieces agent))) :
    ∀ᵐ point ∂volume,
      (∑ agent, (endpointSet (pieces agent).val.val).indicator (fun _ => (1 : ℝ)) point) =
        (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) point := by
  have hpieces : ∀ᵐ point ∂volume, ∀ agent,
      indicator (project (pieces agent)).val point =
        (endpointSet (pieces agent).val.val).indicator (fun _ => (1 : ℝ)) point :=
    ae_all_iff.mpr fun agent => indicator_ae (cakeSet (pieces agent).val)
  have hwhole := indicator_ae unitCakeSet
  rw [← wholeCake_eq positive] at hwhole
  have hsum := Lp.coeFn_fun_finsetSum Finset.univ (fun agent => indicator (project (pieces agent)).val)
  change (∑ agent, indicator (project (pieces agent)).val) = indicator (wholeCake positive).val at hp
  rw [hp] at hsum
  filter_upwards [hpieces, hwhole, hsum] with point hpieces hwhole hsum
  change indicator (wholeCake positive).val point =
    (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) point at hwhole
  change indicator (wholeCake positive).val point =
    ∑ agent, indicator (project (pieces agent)).val point at hsum
  rw [← hwhole, hsum]
  exact Finset.sum_congr rfl (fun agent _ => (hpieces agent).symm)

private abbrev PositiveSlots {n : ℕ} (pieces : Fin n → Parent n 1) :=
  {index : Fin n × Fin 2 // start (pieces index.1).val.val index.2 <
    finish (pieces index.1).val.val index.2}

private theorem positive_slot_geometry {n : ℕ} (positive : 0 < n) (pieces : Fin n → Parent n 1)
    (hp : IsPartition (wholeCake positive) (fun agent => project (pieces agent))) :
    let left := fun index : PositiveSlots pieces => start (pieces index.val.1).val.val index.val.2
    let right := fun index : PositiveSlots pieces => finish (pieces index.val.1).val.val index.val.2
    (∀ ⦃first second⦄, first ≠ second → left first ≤ left second → right first ≤ left second) ∧
      (∀ᵐ point ∂volume, point ∈ Icc (0 : ℝ) 1 → ∃ index, point ∈ Icc (left index) (right index)) := by
  classical
  dsimp only
  have hpartition := partition_ae positive pieces hp
  constructor
  · intro first second hne hleft
    by_contra! hover
    let ends := fun index : PositiveSlots pieces => (pieces index.val.1).val.val
    let left := fun index : PositiveSlots pieces => start (ends index) index.val.2
    let right := fun index : PositiveSlots pieces => finish (ends index) index.val.2
    change left first ≤ left second at hleft
    change left second < right first at hover
    have hneAgent : first.val.1 ≠ second.val.1 := by
      intro heq
      have hneSide : first.val.2 ≠ second.val.2 := fun hs => hne (Subtype.ext (Prod.ext heq hs))
      have horder (firstSide secondSide : Fin 2) (hne : firstSide ≠ secondSide) :
          finish (ends first) firstSide ≤ start (ends first) secondSide ∨
            finish (ends first) secondSide ≤ start (ends first) firstSide := by
        have hmiddle := (pieces first.val.1).val.property.2.2.1
        fin_cases firstSide <;> fin_cases secondSide <;> simp_all [start, finish, ends]
      have hab := horder first.val.2 second.val.2 hneSide
      have hend : ends first = ends second := congrArg (fun agent => (pieces agent).val.val) heq
      change right first ≤ start (ends first) second.val.2 ∨
        finish (ends first) second.val.2 ≤ left first at hab
      rw [hend] at hab
      exact hab.elim hover.not_ge (fun hh => second.property.not_ge (hh.trans hleft))
    apply not_ae_avoid_open (lt_min hover second.property)
    filter_upwards [hpartition] with point hpoint hmem
    have hfirst : point ∈ endpointSet (ends first) := mem_endpointSet.mpr
      ⟨first.val.2, hleft.trans hmem.1.le, (lt_min_iff.mp hmem.2).1.le⟩
    have hsecond : point ∈ endpointSet (ends second) := mem_endpointSet.mpr
      ⟨second.val.2, hmem.1.le, (lt_min_iff.mp hmem.2).2.le⟩
    have hunit : point ∈ Icc (0 : ℝ) 1 := (cakeSet (pieces first.val.1).val).property.2 hfirst
    rw [indicator_of_mem hunit] at hpoint
    let score := fun agent => (endpointSet (pieces agent).val.val).indicator (fun _ => (1 : ℝ)) point
    have nonneg (agent : Fin n) : 0 ≤ score agent := by
      by_cases hm : point ∈ endpointSet (pieces agent).val.val <;> simp [score, hm]
    have hsum : (∑ agent ∈ {first.val.1, second.val.1}, score agent) ≤ ∑ agent, score agent :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun agent _ _ => nonneg agent)
    rw [Finset.sum_pair hneAgent] at hsum
    change score first.val.1 + score second.val.1 ≤ _ at hsum
    change point ∈ endpointSet (pieces first.val.1).val.val at hfirst
    change point ∈ endpointSet (pieces second.val.1).val.val at hsecond
    simp only [score, indicator_of_mem hfirst, indicator_of_mem hsecond] at hsum
    linarith
  · have hnull : ∀ᵐ point ∂volume, ∀ index : Fin n × Fin 2,
        ¬ start (pieces index.1).val.val index.2 < finish (pieces index.1).val.val index.2 →
          point ∉ Icc (start (pieces index.1).val.val index.2) (finish (pieces index.1).val.val index.2) := by
      apply ae_all_iff.mpr
      intro index
      by_cases hlt : start (pieces index.1).val.val index.2 < finish (pieces index.1).val.val index.2
      · exact Filter.Eventually.of_forall fun _ h => (h hlt).elim
      · have heq := (interval_bounds (pieces index.1).val index.2).2.1.antisymm (le_of_not_gt hlt)
        have hae : ∀ᵐ point ∂(volume : Measure ℝ),
            point ∉ ({start (pieces index.1).val.val index.2} : Set ℝ) := by simp [ae_iff]
        filter_upwards [hae] with point hpoint _ hmem
        apply hpoint
        simpa [← heq] using hmem
    filter_upwards [hpartition, hnull] with point hpoint hnull hunit
    by_contra! hnone
    have hnone' (agent : Fin n) : point ∉ endpointSet (pieces agent).val.val := by
      intro hm
      obtain ⟨side, hs⟩ := mem_endpointSet.mp hm
      by_cases hlt : start (pieces agent).val.val side < finish (pieces agent).val.val side
      · exact hnone ⟨(agent, side), hlt⟩ hs
      · exact hnull (agent, side) hlt hs
    simp [hnone', hunit] at hpoint

def ownedSlots {n slots : ℕ} (label : Fin slots → Fin n) (agent : Fin n) : Finset (Fin slots) :=
  Finset.univ.filter fun slot => label slot = agent

def endpointScore (cumulative : ℝ → ℝ) (ends : Endpoints) : ℝ :=
  ∑ side : Fin 2, (cumulative (finish ends side) - cumulative (start ends side))

/-- Normalize exact physical representatives into labeled slots, preserving all
    sums of endpoint differences, including length and interpolated value. -/
theorem exists_labeled_slots {n : ℕ} (positive : 0 < n) (pieces : Fin n → Parent n 1)
    (hp : IsPartition (wholeCake positive) (fun agent => project (pieces agent))) :
    ∃ slots ≤ 2 * n, ∃ (label : Fin slots → Fin n) (cuts : Fin (slots + 1) → Point),
      StrictMono cuts ∧ (cuts 0 : ℝ) = 0 ∧ (cuts (Fin.last slots) : ℝ) = 1 ∧
      (∀ agent, (ownedSlots label agent).card ≤ 2) ∧
      ∀ cumulative agent, (∑ slot ∈ ownedSlots label agent,
        (cumulative (cuts slot.succ) - cumulative (cuts slot.castSucc))) =
          endpointScore cumulative (pieces agent).val.val := by
  classical
  let left := fun index : PositiveSlots pieces => start (pieces index.val.1).val.val index.val.2
  let right := fun index : PositiveSlots pieces => finish (pieces index.val.1).val.val index.val.2
  obtain ⟨hsep, hcover⟩ := positive_slot_geometry positive pieces hp
  obtain ⟨order, cuts, hmono, hstart, hfinish, hcuts⟩ := order_intervals left right
    (fun index => ⟨(interval_bounds _ _).1, index.property, (interval_bounds _ _).2.2⟩)
    hsep hcover
  let label := fun slot => (order slot).val.1
  let points : Fin (Fintype.card (PositiveSlots pieces) + 1) → Point := fun index =>
    ⟨cuts index, ⟨hstart ▸ hmono (Fin.zero_le index), hfinish ▸ hmono (Fin.le_last index)⟩⟩
  have hstrict : StrictMono points := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro slot
    change cuts slot.castSucc < cuts slot.succ
    rw [(hcuts slot).1, (hcuts slot).2]
    exact (order slot).property
  have hcard := Fintype.card_le_of_injective (fun index : PositiveSlots pieces => index.val)
    Subtype.val_injective
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at hcard
  have hlabel {agent : Fin n} {slot : Fin (Fintype.card (PositiveSlots pieces))}
      (hm : slot ∈ ownedSlots label agent) : (order slot).val.1 = agent :=
    (Finset.mem_filter.mp hm).2
  have hinj (agent : Fin n) : (ownedSlots label agent : Set _).InjOn
      (fun slot => (order slot).val.2) := by
    intro first hf second hs heq
    apply order.injective
    exact Subtype.ext (Prod.ext ((hlabel hf).trans (hlabel hs).symm) heq)
  refine ⟨_, hcard, label, points, hstrict, hstart, hfinish, ?_, ?_⟩
  · intro agent
    simpa using Finset.card_le_card_of_injOn (fun slot => (order slot).val.2)
      (t := (Finset.univ : Finset (Fin 2))) (fun _ _ => Finset.mem_univ _) (hinj agent)
  · intro cumulative agent
    let ends := (pieces agent).val.val
    let sides := Finset.univ.filter fun side => start ends side < finish ends side
    calc
      _ = ∑ side ∈ sides, (cumulative (finish ends side) - cumulative (start ends side)) := by
        apply Finset.sum_bij (fun slot _ => (order slot).val.2)
        · intro slot hm
          have hpos := (order slot).property
          change left (order slot) < right (order slot) at hpos
          simpa [sides, left, right, ends, hlabel hm] using hpos
        · exact fun first hf second hs heq => hinj agent hf hs heq
        · intro side hs
          let index : PositiveSlots pieces := ⟨(agent, side), (Finset.mem_filter.mp hs).2⟩
          refine ⟨order.symm index, ?_, ?_⟩
          · simp [ownedSlots, label, index]
          · rw [order.apply_symm_apply]
        · intro slot hm
          change cumulative (cuts slot.succ) - cumulative (cuts slot.castSucc) = _
          rw [(hcuts slot).1, (hcuts slot).2]
          simp [left, right, ends, hlabel hm]
      _ = endpointScore cumulative ends := by
        rw [endpointScore, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro side _
        split_ifs with hside
        · rfl
        · have heq : start ends side = finish ends side :=
            (interval_bounds (pieces agent).val side).2.1.antisymm (le_of_not_gt hside)
          rw [heq, sub_self]

private theorem score_eq_measure (valuation : Valuation) (ends : {ends : Endpoints // Ordered ends}) :
    endpointScore (valuation.value 0) ends.val = valuation.measure.real (endpointSet ends.val) := by
  obtain ⟨ha, hab, hbc, hcd, _⟩ := ends.property
  have hnull : valuation.measure
      (Icc ends.val.1 ends.val.2.1 ∩ Icc ends.val.2.2.1 ends.val.2.2.2) = 0 := by
    apply measure_mono_null (t := {ends.val.2.1}) _ (measure_singleton _)
    intro point hp
    exact mem_singleton_iff.mpr (le_antisymm hp.1.2 (hbc.trans hp.2.1))
  have hadd := measureReal_union_add_inter (μ := valuation.measure)
    (s := Icc ends.val.1 ends.val.2.1) (t := Icc ends.val.2.2.1 ends.val.2.2.2) measurableSet_Icc
  rw [endpointScore, Fin.sum_univ_two]
  change (valuation.value 0 ends.val.2.1 - valuation.value 0 ends.val.1) +
    (valuation.value 0 ends.val.2.2.2 - valuation.value 0 ends.val.2.2.1) = _
  have hunion : valuation.measure.real (endpointSet ends.val) =
      valuation.value ends.val.1 ends.val.2.1 + valuation.value ends.val.2.2.1 ends.val.2.2.2 := by
    simpa only [endpointSet, Valuation.value, Measure.real, hnull, ENNReal.toReal_zero, add_zero] using hadd
  rw [hunion]
  linarith [valuation.value_add ha hab, valuation.value_add (ha.trans (hab.trans hbc)) hcd]

private theorem endpointSet_ae_transfer (valuation : Valuation)
    {first second : {ends : Endpoints // Ordered ends}}
    (heq : endpointSet first.val =ᵐ[volume] endpointSet second.val) :
    endpointSet first.val =ᵐ[valuation.measure] endpointSet second.val := by
  have transfer (source target : {ends : Endpoints // Ordered ends})
      (eq : endpointSet source.val =ᵐ[volume] endpointSet target.val) :
      ∀ᵐ point ∂valuation.measure, point ∈ endpointSet source.val → point ∈ endpointSet target.val := by
    have sideIncluded (side : Fin 2) : ∀ᵐ point ∂valuation.measure,
        point ∈ Icc (start source.val side) (finish source.val side) → point ∈ endpointSet target.val := by
      rcases (interval_bounds source side).2.1.eq_or_lt with hz | hpos
      · have hnull : ∀ᵐ point ∂valuation.measure, point ∉ ({start source.val side} : Set ℝ) := by
          simp [ae_iff]
        filter_upwards [hnull] with point hpoint hmem
        exact (hpoint (by simpa [← hz] using hmem)).elim
      · have closed : IsClosed (endpointSet target.val) := isClosed_Icc.union isClosed_Icc
        have hEmpty : Ioo (start source.val side) (finish source.val side) \ endpointSet target.val
            =ᵐ[volume] (∅ : Set ℝ) := by
          filter_upwards [eq] with point hpoint
          exact propext ⟨fun hm => hm.2 (hpoint.mp (mem_endpointSet.mpr
            ⟨side, Ioo_subset_Icc_self hm.1⟩)), fun hm => hm.elim⟩
        have hsubset := sdiff_eq_empty.mp
          (((isOpen_Ioo.sdiff closed).ae_eq_empty_iff_eq (μ := volume)).mp hEmpty)
        have hclosed : Icc (start source.val side) (finish source.val side) ⊆ endpointSet target.val := by
          rw [← closure_Ioo hpos.ne]
          exact closure_minimal hsubset closed
        exact Filter.Eventually.of_forall fun _ hm => hclosed hm
    filter_upwards [ae_all_iff.mpr sideIncluded] with point hpoint hmem
    obtain ⟨side, hm⟩ := mem_endpointSet.mp hmem
    exact hpoint side hm
  filter_upwards [transfer first second heq, transfer second first heq.symm] with point hf hs
  exact propext ⟨hf, hs⟩

private theorem exact_pieces {n : ℕ} (positive : 0 < n) (valuation : Valuation) :
    ∃ (commonValue : ℝ) (pieces : Fin n → Parent n 1),
      IsPartition (wholeCake positive) (fun agent => project (pieces agent)) ∧
      ∀ agent, endpointScore (valuation.value 0) (pieces agent).val.val = commonValue := by
  let representative := fun child : Q n 1 => Classical.choose ((project_quotient n 1).surjective child)
  have hrep (child : Q n 1) : project (representative child) = child :=
    Classical.choose_spec ((project_quotient n 1).surjective child)
  let score := fun child : Q n 1 => endpointScore (valuation.value 0) (representative child).val.val
  have hscore (parent : Parent n 1) : score (project parent) =
      endpointScore (valuation.value 0) parent.val.val := by
    change endpointScore (valuation.value 0) (representative (project parent)).val.val = _
    rw [score_eq_measure valuation (representative (project parent)).val, score_eq_measure valuation parent.val]
    exact measureReal_congr (endpointSet_ae_transfer valuation
      ((mk_eq_mk_iff _ _).mp (congrArg Subtype.val (hrep (project parent)))))
  have hcontinuous : Continuous (fun parent : Parent n 1 =>
      endpointScore (valuation.value 0) parent.val.val) := by
    have comp (coord : Parent n 1 → ℝ) (hc : Continuous coord) (hb : ∀ parent, coord parent ∈ Icc 0 1) :
        Continuous (fun parent => valuation.value 0 (coord parent)) :=
      (valuation.continuousOn_cumulative 0 1).comp_continuous hc hb
    have hb (parent : Parent n 1) := parent.val.property
    have first := comp (fun parent => parent.val.val.1) (continuous_subtype_val.comp continuous_subtype_val).fst
      (fun parent => ⟨(hb parent).1, (interval_bounds parent.val 0).2.1.trans (interval_bounds parent.val 0).2.2⟩)
    have second := comp (fun parent => parent.val.val.2.1) (continuous_subtype_val.comp continuous_subtype_val).snd.fst
      (fun parent => ⟨(hb parent).1.trans (hb parent).2.1, (interval_bounds parent.val 0).2.2⟩)
    have third := comp (fun parent => parent.val.val.2.2.1) (continuous_subtype_val.comp continuous_subtype_val).snd.snd.fst
      (fun parent => ⟨(interval_bounds parent.val 1).1, (hb parent).2.2.2.1.trans (hb parent).2.2.2.2⟩)
    have fourth := comp (fun parent => parent.val.val.2.2.2) (continuous_subtype_val.comp continuous_subtype_val).snd.snd.snd
      (fun parent => ⟨(interval_bounds parent.val 1).1.trans (interval_bounds parent.val 1).2.1, (hb parent).2.2.2.2⟩)
    have score_formula (parent : Parent n 1) :
        endpointScore (valuation.value 0) parent.val.val =
          valuation.value 0 parent.val.val.2.1 - valuation.value 0 parent.val.val.1 +
            (valuation.value 0 parent.val.val.2.2.2 - valuation.value 0 parent.val.val.2.2.1) := by
        simp [endpointScore, start, finish, Fin.sum_univ_two]
        ring
    rw [show (fun parent : Parent n 1 => endpointScore (valuation.value 0) parent.val.val) =
      (fun parent => valuation.value 0 parent.val.val.2.1 - valuation.value 0 parent.val.val.1 +
        (valuation.value 0 parent.val.val.2.2.2 - valuation.value 0 parent.val.val.2.2.1)) by
      funext parent
      exact score_formula parent]
    exact (second.sub first).add (fourth.sub third)
  obtain ⟨commonValue, children, hp, hs⟩ := cake_identical_of_endpoint_continuous positive score
    (hcontinuous.congr fun parent => (hscore parent).symm)
  exact ⟨commonValue, representative ∘ children,
    by simpa only [Function.comp_apply, hrep] using hp, hs⟩

private noncomputable def gridPoint (cells index : ℕ) (positive : 0 < cells) (hi : index ≤ cells) :
    Point := ⟨grid cells index, by
  have hc : (0 : ℝ) < cells := by exact_mod_cast positive
  exact ⟨by unfold grid; positivity, (div_le_iff₀ hc).mpr (by simpa using (Nat.cast_le.mpr hi :
    (index : ℝ) ≤ cells))⟩⟩

private noncomputable def pointCell (cells : ℕ) (positive : 0 < cells) (point : Point) : Fin cells :=
  ⟨min ⌊(cells : ℝ) * point.val⌋₊ (cells - 1),
    lt_of_le_of_lt (min_le_right _ _) (by omega)⟩

private theorem pointCell_mono {cells : ℕ} (positive : 0 < cells) :
    Monotone (pointCell cells positive) := by
  intro first second hle
  have hle' : first.val ≤ second.val := hle
  exact min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_left hle' (Nat.cast_nonneg cells))) le_rfl

private theorem pointCell_mem {cells : ℕ} (positive : 0 < cells) (point : Point) :
    point.val ∈ Icc (grid cells (pointCell cells positive point).val)
      (grid cells ((pointCell cells positive point).val + 1)) := by
  let scaled := (cells : ℝ) * point.val
  let index := min ⌊scaled⌋₊ (cells - 1)
  have hc : (0 : ℝ) < cells := by exact_mod_cast positive
  change ((index : ℝ) / cells ≤ point.val) ∧ (point.val ≤ ((index + 1 : ℕ) : ℝ) / cells)
  constructor
  · apply (div_le_iff₀ hc).mpr
    rw [mul_comm]
    exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (mul_nonneg hc.le point.property.1))
  · apply (le_div_iff₀ hc).mpr
    rw [mul_comm]
    by_cases hfloor : ⌊scaled⌋₊ ≤ cells - 1
    · rw [show index = ⌊scaled⌋₊ from min_eq_left hfloor, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one scaled).le
    · rw [show index = cells - 1 from min_eq_right (le_of_not_ge hfloor),
        show cells - 1 + 1 = cells by omega]
      exact mul_le_of_le_one_right hc.le point.property.2

private noncomputable def uniformPlan {slots cells : ℕ} (positive : 0 < cells)
    (valuation : Valuation) (cuts : Fin (slots + 1) → Point) : GridPlan (Fin (slots + 1)) (Fin cells) where
  original := cuts
  cell := pointCell cells positive ∘ cuts
  lower := fun cell => gridPoint cells cell.val positive cell.isLt.le
  upper := fun cell => gridPoint cells (cell.val + 1) positive cell.isLt
  interpolated := interpolate cells (valuation.value 0)
  internal := Finset.Ioo 0 (Fin.last slots)

private theorem uniformPlan_valid {slots cells : ℕ} (positive : 0 < cells)
    (valuation : Valuation) (cuts : Fin (slots + 1) → Point) (mono : Monotone cuts)
    (hstart : (cuts 0 : ℝ) = 0) (hfinish : (cuts (Fin.last slots) : ℝ) = 1) :
    (uniformPlan positive valuation cuts).Valid valuation := by
  let plan := uniformPlan positive valuation cuts
  have cumulative_mono : Monotone (valuation.value 0) := fun _ _ hle => valuation.value_mono le_rfl hle
  have lowerMatch (cell : Fin cells) : valuation.value 0 (plan.lower cell) =
      plan.interpolated (plan.lower cell) :=
    (interpolate_at_grid positive cell.isLt.le (valuation.value 0)).symm
  have upperMatch (cell : Fin cells) : valuation.value 0 (plan.upper cell) =
      plan.interpolated (plan.upper cell) :=
    (interpolate_at_grid positive cell.isLt (valuation.value 0)).symm
  have inCell (index : Fin (slots + 1)) : (plan.original index : ℝ) ∈
      Icc (plan.lower (plan.cell index) : ℝ) (plan.upper (plan.cell index) : ℝ) :=
    pointCell_mem positive (cuts index)
  refine ⟨mono, (pointCell_mono positive).comp mono, ?_,
    monotone_interpolate cells cumulative_mono, inCell, lowerMatch, upperMatch, ?_⟩
  · intro first second hlt
    exact grid_monotone cells (show first.val + 1 ≤ second.val from hlt)
  · intro index hnot
    have hmem := inCell index
    by_cases hin : index ∈ plan.internal
    · by_cases hlo : plan.original index = plan.lower (plan.cell index)
      · exact Or.inl hlo
      by_cases hhi : plan.original index = plan.upper (plan.cell index)
      · exact Or.inr (Or.inl hhi)
      right; right
      have hle := cumulative_mono (grid_monotone cells (Nat.le_succ (plan.cell index).val))
      rw [← lowerMatch, ← upperMatch]
      apply le_antisymm hle
      by_contra! hstrict
      have hinterior : (plan.original index : ℝ) ∈
          Ioo (plan.lower (plan.cell index) : ℝ) (plan.upper (plan.cell index) : ℝ) :=
        ⟨lt_of_le_of_ne hmem.1 (fun eq => hlo (Subtype.ext eq.symm)),
          lt_of_le_of_ne hmem.2 (fun eq => hhi (Subtype.ext eq))⟩
      have htarget := interpolate_strictly_inside_cell (plan.cell index).isLt hinterior hstrict
      apply hnot
      refine ⟨hin, ?_⟩
      change plan.interpolated (plan.lower (plan.cell index)) < plan.target index ∧
        plan.target index < plan.interpolated (plan.upper (plan.cell index))
      rw [← lowerMatch, ← upperMatch]
      exact htarget
    · have hend : index = 0 ∨ index = Fin.last slots := by
        by_contra! hne
        exact hin (Finset.mem_Ioo.mpr ⟨lt_of_le_of_ne (Fin.zero_le index) hne.1.symm,
          lt_of_le_of_ne (Fin.le_last index) hne.2⟩)
      rcases hend with rfl | rfl
      · left
        apply Subtype.ext
        exact le_antisymm (hstart ▸ (plan.lower (plan.cell 0)).property.1) hmem.1
      · right; left
        apply Subtype.ext
        exact le_antisymm hmem.2 (hfinish ▸ (plan.upper (plan.cell (Fin.last slots))).property.2)

/-- The geometric input to cut replacement, independent of the query upper bound. -/
structure LabeledGridContract {n slots cells : ℕ} (label : Fin slots → Fin n)
    (plan : GridPlan (Fin (slots + 1)) (Fin cells)) (valuation : Valuation)
    (epsilon commonValue : ℝ) : Prop where
  valid : plan.Valid valuation
  width : ∀ cell, (plan.upper cell : ℝ) - plan.lower cell ≤ epsilon / 8
  start : (plan.original 0 : ℝ) = 0
  finish : (plan.original (Fin.last slots) : ℝ) = 1
  start_fixed : 0 ∉ plan.internal
  finish_fixed : Fin.last slots ∉ plan.internal
  internal_count : plan.internal.card ≤ slots - 1
  two : ∀ agent, (ownedSlots label agent).card ≤ 2
  length_eq : ∀ agent, (∑ slot ∈ ownedSlots label agent,
    ((plan.original slot.succ : ℝ) - plan.original slot.castSucc)) = 1 / (n : ℝ)
  value_eq : ∀ agent, (∑ slot ∈ ownedSlots label agent,
    (plan.target slot.succ - plan.target slot.castSucc)) = commonValue

/-- For positive tolerance, an exact partition for the interpolated valuation
    yields a valid grid plan with at most two slots per agent. -/
theorem exists_labeled_grid_plan {n : ℕ} (positive : 0 < n) (valuation : Valuation)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ slots ≤ 2 * n, ∃ (label : Fin slots → Fin n)
      (plan : GridPlan (Fin (slots + 1)) (Fin ⌈8 / epsilon⌉₊)) (commonValue : ℝ),
      LabeledGridContract label plan valuation epsilon commonValue := by
  let cells := ⌈8 / epsilon⌉₊
  have hlarge : (8 : ℝ) / epsilon ≤ (cells : ℝ) := Nat.le_ceil _
  have hc : 0 < cells := by
    exact_mod_cast ((show (0 : ℝ) < 8 / epsilon by positivity).trans_le hlarge)
  obtain ⟨commonValue, pieces, hp, hvalue⟩ := exact_pieces positive (interpolatedValuation valuation hc)
  obtain ⟨slots, hslots, label, cuts, hmono, hstart, hfinish, htwo, hscores⟩ :=
    exists_labeled_slots positive pieces hp
  let plan := uniformPlan hc valuation cuts
  refine ⟨slots, hslots, label, plan, commonValue,
    ⟨uniformPlan_valid hc valuation cuts hmono.monotone hstart hfinish, ?_, hstart, hfinish,
      by simp [plan, uniformPlan], by simp [plan, uniformPlan], ?_, htwo, ?_, ?_⟩⟩
  · intro cell
    exact grid_width_le cell.val hepsilon
  · change (Finset.Ioo (0 : Fin (slots + 1)) (Fin.last slots)).card ≤ slots - 1
    rw [Fin.card_Ioo]
    simp
  · intro agent
    have hlength : endpointLength (pieces agent).val.val = ((1 : ℕ) : ℝ) / (n : ℝ) :=
      (pieces agent).property
    refine (hscores id agent).trans ?_
    rw [endpointScore, Fin.sum_univ_two]
    simpa [endpointLength, start, finish] using hlength
  · intro agent
    let ends := (pieces agent).val.val
    have hf (left right : ℝ) (hleft : 0 ≤ left) (hm : left ≤ right) (hr : right ≤ 1) :
        (interpolatedValuation valuation hc).value 0 right -
          (interpolatedValuation valuation hc).value 0 left =
          interpolate cells (valuation.value 0) right - interpolate cells (valuation.value 0) left := by
      rw [interpolatedValuation_value valuation hc le_rfl (hleft.trans hm) hr,
        interpolatedValuation_value valuation hc le_rfl hleft (hm.trans hr)]
      ring
    have hscore : endpointScore (interpolate cells (valuation.value 0)) ends =
        endpointScore ((interpolatedValuation valuation hc).value 0) ends := by
      apply Finset.sum_congr rfl
      intro side _
      exact (hf _ _ (interval_bounds (pieces agent).val side).1
        (interval_bounds (pieces agent).val side).2.1 (interval_bounds (pieces agent).val side).2.2).symm
    exact (hscores (interpolate cells (valuation.value 0)) agent).trans (hscore.trans (hvalue agent))


end BalancedFairDivision.Addendum.CakeGridPlanExistence
