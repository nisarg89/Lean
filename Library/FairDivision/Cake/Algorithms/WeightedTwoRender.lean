import FairDivision.Cake.Geometry.CanonicalCuts
import FairDivision.Cake.Algorithms.PhysicalArcTrial

/-! Canonical rendering of a finite physical two-agent arc split. -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.WeightedTwoRender

open Set MeasureTheory

abbrev Input := Interval × (Agent 2 × Agent 2) × (Fin 8 → Point) ×
  (PhysicalArcTrial.Slot → PhysicalArcTrial.Span)

open Classical in
def renderCake (x : Input) : Division 2 :=
  CanonicalCuts.render x.1 x.2.2.1 fun y =>
    if y ∈ PhysicalArcTrial.offer x.2.2.2 then x.2.1.1 else x.2.1.2


private theorem mem_offer {F : PhysicalArcTrial.Slot → PhysicalArcTrial.Span} {y : Point} :
    y ∈ PhysicalArcTrial.offer F ↔ ∃ j, (F j).1 ≤ y ∧ y < (F j).2 :=
  mem_iUnion

private theorem measurable_offer :
    MeasurableSet {z : (PhysicalArcTrial.Slot → PhysicalArcTrial.Span) × Point |
      z.2 ∈ PhysicalArcTrial.offer z.1} := by
  rw [show {z : (PhysicalArcTrial.Slot → PhysicalArcTrial.Span) × Point |
      z.2 ∈ PhysicalArcTrial.offer z.1} =
      (⋃ j : PhysicalArcTrial.Slot, {z | (z.1 j).1 ≤ z.2} ∩ {z | z.2 < (z.1 j).2}) by
        ext z
        rw [mem_ofPred_eq, mem_offer, mem_iUnion]
        rfl]
  apply MeasurableSet.iUnion
  intro j
  have hm : Measurable (fun z : (PhysicalArcTrial.Slot → PhysicalArcTrial.Span) × Point => z.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  exact (measurableSet_le hm.fst measurable_snd).inter (measurableSet_lt measurable_snd hm.snd)

private theorem interior_mem {I : Interval} {y : Point} (h : y ∈ Ioo I.1 I.2.1) :
    y ∈ I.points := by
  obtain ⟨hl, hr⟩ := h
  constructor <;> split <;> first | exact hl | exact hl.le | exact hr | exact hr.le

private theorem interval_mem_closed {I : Interval} {y : Point} (h : y ∈ I.points) :
    y ∈ Icc I.1 I.2.1 := by
  obtain ⟨hl, hr⟩ := h
  constructor
  · split at hl <;> first | exact hl | exact hl.le
  · split at hr <;> first | exact hr | exact hr.le

private theorem canonical_cut_sides {d : ℕ} (c : Fin (d + 1) → Point) (hc : StrictMono c)
    (j : Fin d) {a : Point} (ha : a ∈ range c) :
    a ≤ c j.castSucc ∨ c j.succ ≤ a := by
  obtain ⟨k, rfl⟩ := ha
  rcases le_or_gt k j.castSucc with h | h
  · exact Or.inl (hc.monotone h)
  · exact Or.inr (hc.monotone (Nat.succ_le_of_lt h : j.succ ≤ k))

private theorem offer_on_slot {d : ℕ} (c : Fin (d + 1) → Point) (hc : StrictMono c)
    (F : PhysicalArcTrial.Slot → PhysicalArcTrial.Span)
    (hF : ∀ i, (F i).1 ∈ range c ∧ (F i).2 ∈ range c)
    (j : Fin d) {y : Point} (hy : y ∈ Ioo (c j.castSucc) (c j.succ)) :
    y ∈ PhysicalArcTrial.offer F ↔ c j.castSucc ∈ PhysicalArcTrial.offer F := by
  rw [mem_offer, mem_offer]
  apply exists_congr
  intro i
  have hl : (F i).1 ≤ y ↔ (F i).1 ≤ c j.castSucc := by
    rcases canonical_cut_sides c hc j (hF i).1 with h | h
    · exact ⟨fun _ => h, fun _ => h.trans hy.1.le⟩
    · have hlt : y < (F i).1 := hy.2.trans_le h
      have ha : c j.castSucc < (F i).1 := hy.1.trans hlt
      exact ⟨fun hy' => (hlt.not_ge hy').elim, fun ha' => (ha.not_ge ha').elim⟩
  have hr : y < (F i).2 ↔ c j.castSucc < (F i).2 := by
    rcases canonical_cut_sides c hc j (hF i).2 with h | h
    · have hy' : (F i).2 ≤ y := h.trans hy.1.le
      exact ⟨fun h' => (h'.not_ge hy').elim, fun h' => (h'.not_ge h).elim⟩
    · have hy' := hy.2.trans_le h
      exact ⟨fun _ => hy.1.trans hy', fun _ => hy'⟩
  exact and_congr hl hr

private theorem exists_adjacent_cut {d : ℕ} (c : Fin (d + 1) → Point) {y : Point}
    (hl : c 0 < y) (hr : y < c (Fin.last d)) (hn : y ∉ range c) :
    ∃ j : Fin d, y ∈ Ioo (c j.castSucc) (c j.succ) := by
  classical
  let S := Finset.univ.filter fun j : Fin (d + 1) => c j < y
  have hs : S.Nonempty := ⟨0, by simp [S, hl]⟩
  let j := S.max' hs
  have hj : c j < y := (Finset.mem_filter.1 (S.max'_mem hs)).2
  have hjlast : j ≠ Fin.last d := fun h => (hj.not_ge (h ▸ hr.le))
  have hj' : j.val < d := by
    by_contra! hle
    apply hjlast
    apply Fin.ext
    have hlt := j.isLt
    simp
    omega
  let i : Fin d := ⟨j.val, hj'⟩
  have hi : i.castSucc = j := Fin.ext rfl
  have his : j < i.succ := Nat.lt_succ_self _
  have hge : y ≤ c i.succ := by
    by_contra! hlt
    have hmem : i.succ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
    exact his.not_ge (S.le_max' i.succ hmem)
  refine ⟨i, hi ▸ hj, lt_of_le_of_ne hge ?_⟩
  exact fun he => hn ⟨i.succ, he.symm⟩

private theorem slot_off_cuts {d : ℕ} (I : Interval) (c : Fin (d + 1) → Point)
    (j : Fin d) {y : Point} (hn : y ∉ range c) :
    y ∈ CanonicalCuts.slot I (c j.castSucc) (c j.succ) (j.val + 1 = d) ↔
      y ∈ I.points ∧ y ∈ Ioo (c j.castSucc) (c j.succ) := by
  refine ⟨?_, fun h => ⟨h.1, Or.inl ⟨h.2.1.le, h.2.2⟩⟩⟩
  rintro ⟨hy, hco | hlast⟩
  · exact ⟨hy, lt_of_le_of_ne hco.1 (fun he => hn ⟨j.castSucc, he⟩), hco.2⟩
  · exfalso
    by_cases h : j.val + 1 = d
    · have he : y = c j.succ := by simpa [h] using hlast
      exact hn ⟨j.succ, he.symm⟩
    · simp [h] at hlast

theorem measurable_renderCake : Measurable renderCake := by
  classical
  let X := (Agent 2 × Agent 2) × (PhysicalArcTrial.Slot → PhysicalArcTrial.Span)
  let owner (z : X × Point) := if z.2 ∈ PhysicalArcTrial.offer z.1.2 then z.1.1.1 else z.1.1.2
  have hF : Measurable (fun z : X × Point => z.1.2) := measurable_fst.snd
  have hL : Measurable (fun z : X × Point => z.1.1.1) := measurable_fst.fst.fst
  have hR : Measurable (fun z : X × Point => z.1.1.2) := measurable_fst.fst.snd
  have howner : Measurable owner :=
    Measurable.ite (measurable_offer.preimage (hF.prodMk measurable_snd)) hL hR
  let args : Input → Interval × (Fin 8 → Point) × X :=
    fun x => (x.1, x.2.2.1, (x.2.1, x.2.2.2))
  have hI : Measurable (fun x : Input => x.1) := measurable_fst
  have hP : Measurable (fun x : Input => x.2.2.1) := measurable_snd.snd.fst
  have hM : Measurable (fun x : Input => x.2.1) := measurable_snd.fst
  have hG : Measurable (fun x : Input => x.2.2.2) := measurable_snd.snd.snd
  have hargs : Measurable args := hI.prodMk (hP.prodMk (hM.prodMk hG))
  have h := (CanonicalCuts.measurable_render (d := 8) owner howner).comp hargs
  convert h using 1
  rfl

/-- The physical half-open fragment convention affects ownership only on finitely many
endpoints, and the rendered division keeps the parent's exact endpoint flags. -/
theorem renderCake_spec (x : Input) (hne : x.2.1.1 ≠ x.2.1.2)
    (hbounded : ∀ j, x.2.2.1 j ∈ Icc x.1.1 x.1.2.1)
    (hleft : x.1.1 ∈ range x.2.2.1) (hright : x.1.2.1 ∈ range x.2.2.1)
    (hfragments : ∀ j, (x.2.2.2 j).1 ∈ range x.2.2.1 ∧
      (x.2.2.2 j).2 ∈ range x.2.2.1) :
    let D := renderCake x
    CanonicalCuts.CanonicalOn x.1 D ∧ D.1 ≤ 7 ∧
      (∀ j : Fin D.1, (D.2 j).2.1 ∈ range x.2.2.1 ∧
        (D.2 j).2.2.1 ∈ range x.2.2.1) ∧
      ∀ μ : CakeMeasure,
        D.piece x.2.1.1 =ᵐ[μ.measure] PhysicalArcTrial.offer x.2.2.2 ∧
        D.piece x.2.1.2 =ᵐ[μ.measure]
          x.1.points \ PhysicalArcTrial.offer x.2.2.2 := by
  classical
  let I := x.1
  let labels := x.2.1
  have hne' : labels.1 ≠ labels.2 := hne
  let p := x.2.2.1
  let F := x.2.2.2
  let owner (y : Point) := if y ∈ PhysicalArcTrial.offer F then labels.1 else labels.2
  let D := CanonicalCuts.render I p owner
  have hd : renderCake x = D := rfl
  simp only [hd]
  obtain ⟨hcount, cuts, hmono, hL, hR, hrange, hslots⟩ :=
    CanonicalCuts.render_labels_spec I p owner hbounded hleft hright
  have hF (j : PhysicalArcTrial.Slot) : (F j).1 ∈ range cuts ∧ (F j).2 ∈ range cuts := by
    rw [hrange]
    exact hfragments j
  have hinterior (y : Point) (hy : y ∈ I.points) (hn : y ∉ range p) : y ∈ Ioo I.1 I.2.1 := by
    have hy' := interval_mem_closed hy
    exact ⟨lt_of_le_of_ne hy'.1 (fun h => hn (h ▸ hleft)),
      lt_of_le_of_ne hy'.2 (fun h => hn (h.symm ▸ hright))⟩
  have hoffer (y : Point) (hy : y ∈ PhysicalArcTrial.offer F) (hn : y ∉ range p) :
      y ∈ I.points := by
    obtain ⟨j, hj, hj'⟩ := mem_offer.1 hy
    obtain ⟨l, hl⟩ := (hfragments j).1
    obtain ⟨r, hr⟩ := (hfragments j).2
    have hL' : I.1 ≤ (F j).1 := hl ▸ (hbounded l).1
    have hR' : (F j).2 ≤ I.2.1 := hr ▸ (hbounded r).2
    exact interior_mem ⟨lt_of_le_of_ne (hL'.trans hj) (fun h => hn (h ▸ hleft)),
      hj'.trans_le hR'⟩
  have hpieces (y : Point) (hn : y ∉ range p) (i : Agent 2) :
      y ∈ D.piece i ↔ y ∈ I.points ∧ owner y = i := by
    have hn' : y ∉ range cuts := by rwa [hrange]
    have howner (j : Fin D.1) (hy : y ∈ Ioo (cuts j.castSucc) (cuts j.succ)) :
        owner (cuts j.castSucc) = owner y := by
      have h := offer_on_slot cuts hmono F hF j hy
      simp only [owner]
      rw [← h]
    constructor
    · intro hy
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      split at hj
      · rename_i hlabel
        rw [(hslots j).2.1] at hj
        have hy' := (slot_off_cuts I cuts j hn').1 hj
        exact ⟨hy'.1, (howner j hy'.2).symm.trans ((hslots j).1.symm.trans hlabel)⟩
      · exact False.elim hj
    · rintro ⟨hy, hlabel⟩
      have hy' := hinterior y hy hn
      obtain ⟨j, hj⟩ := exists_adjacent_cut cuts (hL.symm ▸ hy'.1) (hR.symm ▸ hy'.2) hn'
      have he : (D.2 j).1 = i := (hslots j).1.trans ((howner j hj).trans hlabel)
      refine mem_iUnion.2 ⟨j, ?_⟩
      simp only [ite_eq_left he]
      exact (hslots j).2.1.symm ▸ (slot_off_cuts I cuts j hn').2 ⟨hy, hj⟩
  refine ⟨⟨cuts, hmono, hL, hR, fun j => (hslots j).2.1⟩, hcount, ?_, ?_⟩
  · intro j
    change (D.2 j).2.1 ∈ range p ∧ (D.2 j).2.2.1 ∈ range p
    rw [← hrange]
    exact ⟨(hslots j).2.2.1.symm ▸ mem_range_self _, (hslots j).2.2.2.symm ▸ mem_range_self _⟩
  · intro μ
    have ha : ∀ᵐ y ∂μ.measure, y ∉ range p := (finite_range p).countable.ae_notMem μ.measure
    constructor
    · filter_upwards [ha] with y hn
      have hs : owner y = labels.1 ↔ y ∈ PhysicalArcTrial.offer F := by
        by_cases h : y ∈ PhysicalArcTrial.offer F <;> simp [owner, h, hne'.symm]
      exact propext ((hpieces y hn labels.1).trans
        ⟨fun h => hs.1 h.2, fun h => ⟨hoffer y h hn, hs.2 h⟩⟩)
    · filter_upwards [ha] with y hn
      have hs : owner y = labels.2 ↔ y ∉ PhysicalArcTrial.offer F := by
        by_cases h : y ∈ PhysicalArcTrial.offer F <;> simp [owner, h, hne']
      exact propext ((hpieces y hn labels.2).trans (and_congr Iff.rfl hs))


end FairDivision.Cake.WeightedTwoRender
