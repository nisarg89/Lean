import FairDivision.Cake.Protocol.Replay
import FairDivision.Cake.Geometry.GridCells

/-! # Canonical output from finitely many physical endpoints -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.CanonicalCuts

open Set MeasureTheory

/-- Common endpoint ownership, intersected with the original owned span. -/
def slot (I : Interval) (a b : Point) (last : Prop) [Decidable last] : Set Point :=
  I.points ∩ (Ico a b ∪ if last then {b} else ∅)

def CanonicalOn {n : ℕ} (I : Interval) (D : Division n) : Prop :=
  ∃ cuts : Fin (D.1 + 1) → Point, StrictMono cuts ∧
    cuts 0 = I.1 ∧ cuts (Fin.last D.1) = I.2.1 ∧
    ∀ j : Fin D.1, (D.2 j).2.points =
      slot I (cuts j.castSucc) (cuts j.succ) (j.val + 1 = D.1)

variable {d : ℕ}

private def keys (p : Fin d → Point) : Finset (Fin d) :=
  Finset.univ.filter fun i => ∀ j < i, p i ≠ p j

private theorem key_for (p : Fin d → Point) (i : Fin d) :
    ∃ j ∈ keys p, p j = p i := by
  let s := Finset.univ.filter fun j => p j = p i
  have hs : s.Nonempty := ⟨i, by simp [s]⟩
  let j := s.min' hs
  have hj_mem : j ∈ s := Finset.min'_mem s hs
  have hj : p j = p i := (Finset.mem_filter.1 hj_mem).2
  refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hj⟩
  intro k hk he
  have hit : k ∈ s := by simp [s, he.symm.trans hj]
  exact hk.not_ge (Finset.min'_le _ _ hit)

private theorem measurable_keys : Measurable (keys : (Fin d → Point) → Finset (Fin d)) := by
  apply measurable_finset_iff.2
  intro i
  apply measurableSet_setOfPred.1
  simp only [keys, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [show {p : Fin d → Point | ∀ j < i, p i ≠ p j} =
    ⋂ j : Fin d, {p : Fin d → Point | j < i → p i ≠ p j} from by ext p; simp]
  refine MeasurableSet.iInter fun (j : Fin d) => ?_
  by_cases hj : j < i
  · rw [show {p : Fin d → Point | j < i → p i ≠ p j} = {p | p i = p j}ᶜ by
      ext p
      simp [hj]]
    exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
  · simp [hj]

private def retained (s : Finset (Fin d)) (p : Fin d → Point) (i : Fin s.card) : Point :=
  p (s.orderEmbOfFin rfl i)

private theorem retained_injective (p : Fin d → Point) :
    Function.Injective (retained (keys p) p) := by
  intro i j hij
  let s := keys p
  let a := s.orderEmbOfFin rfl i
  let b := s.orderEmbOfFin rfl j
  have ha := (Finset.mem_filter.1 (s.orderEmbOfFin_mem rfl i)).2
  have hb := (Finset.mem_filter.1 (s.orderEmbOfFin_mem rfl j)).2
  rcases lt_trichotomy a b with ht | ht | ht
  · exact (hb a ht hij.symm).elim
  · exact (s.orderEmbOfFin rfl).injective ht
  · exact (ha b ht hij).elim

private theorem retained_range (p : Fin d → Point) : range (retained (keys p) p) = range p := by
  apply le_antisymm
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj, he⟩ := key_for p i
    have h : j ∈ range ((keys p).orderEmbOfFin rfl) := by
      simpa [Finset.range_orderEmbOfFin] using hj
    obtain ⟨a, ha⟩ := h
    exact ⟨a, by simp [retained, ha, he]⟩

private def cutAt (s : Finset (Fin d)) (p : Fin d → Point) (j : ℕ) : Point :=
  if hj : j < s.card then
    retained s p (Tuple.sort (retained s p) ⟨j, hj⟩)
  else 0

private theorem measurable_sorted (s : Finset (Fin d)) (i : Fin s.card) :
    Measurable (fun p : Fin d → Point => retained s p (Tuple.sort (retained s p) i)) := by
  have hr : Measurable (retained s) :=
    Measurable.of_eval fun j => measurable_pi_apply (s.orderEmbOfFin rfl j)
  simpa only [Function.comp_def] using
    (measurable_pi_apply i).comp (GridCells.measurable_sortedTuple.comp hr)

private theorem measurable_cutAt (s : Finset (Fin d)) (j : ℕ) :
    Measurable (fun p : Fin d → Point => cutAt s p j) := by
  by_cases hj : j < s.card
  · simp only [cutAt, dite_eq_left hj]
    exact measurable_sorted s ⟨j, hj⟩
  · simp only [cutAt, dite_eq_right hj]
    exact measurable_const

private def interval (I : Interval) (a b : Point) : Interval :=
  (a, b, if a = I.1 then I.2.2.1 else true, if b = I.2.1 then I.2.2.2 else false)

private theorem measurable_interval :
    Measurable (fun z : Interval × Point × Point => interval z.1 z.2.1 z.2.2) := by
  have ha : Measurable (fun z : Interval × Point × Point => z.2.1) := measurable_snd.fst
  have hb : Measurable (fun z : Interval × Point × Point => z.2.2) := measurable_snd.snd
  have hL : Measurable (fun z : Interval × Point × Point => if z.2.1 = z.1.1
      then z.1.2.2.1 else true) :=
    Measurable.ite (measurableSet_eq_fun ha measurable_fst.fst)
      measurable_fst.snd.snd.fst measurable_const
  have hR : Measurable (fun z : Interval × Point × Point => if z.2.2 = z.1.2.1
      then z.1.2.2.2 else false) :=
    Measurable.ite (measurableSet_eq_fun hb measurable_fst.snd.fst)
      measurable_fst.snd.snd.snd measurable_const
  exact ha.prodMk (hb.prodMk (hL.prodMk hR))

private theorem interval_points (I : Interval) {a b : Point} (ha : I.1 ≤ a)
    (hab : a < b) (hb : b ≤ I.2.1) (last : Prop) [Decidable last]
    (hlast : last ↔ b = I.2.1) :
    (interval I a b).points = slot I a b last := by
  ext x
  by_cases h₃ : last
  · have h₂ := hlast.mp h₃
    by_cases h₁ : a = I.1 <;> cases hL : I.2.2.1 <;> cases hR : I.2.2.2 <;>
      simp [interval, Interval.points, slot, h₁, h₂, h₃, hL, hR] <;> grind
  · have h₂ := mt hlast.mpr h₃
    by_cases h₁ : a = I.1 <;> cases hL : I.2.2.1 <;> cases hR : I.2.2.2 <;>
      simp [interval, Interval.points, slot, h₁, h₂, h₃, hL, hR] <;> grind

private def renderWith {n : ℕ} (s : Finset (Fin d)) (I : Interval) (p : Fin d → Point)
    (owner : Point → Agent n) : Division n :=
  ⟨s.card - 1, fun j =>
    let a := cutAt s p j.val
    let b := cutAt s p (j.val + 1)
    (owner a, interval I a b)⟩

/-- Drop duplicate boundaries and label each positive-length slot by its left endpoint. -/
def render {n : ℕ} (I : Interval) (p : Fin d → Point) (owner : Point → Agent n) : Division n :=
  renderWith (keys p) I p owner

theorem measurable_render {X : Type*} [MeasurableSpace X] {n : ℕ}
    (owner : X × Point → Agent n) (howner : Measurable owner) :
    Measurable (fun z : Interval × (Fin d → Point) × X =>
      render z.1 z.2.1 (fun a => owner (z.2.2, a))) := by
  let Y := Interval × (Fin d → Point) × X
  suffices h : Measurable (fun z : Finset (Fin d) × Y =>
      renderWith z.1 z.2.1 z.2.2.1 (fun a => owner (z.2.2.2, a))) by
    exact h.comp (((measurable_keys).comp measurable_snd.fst).prodMk measurable_id)
  apply measurable_from_prod_countable_right
  intro s
  let Z (i : ℕ) := Fin i → Agent n × Interval
  have hσ : Measurable (Sigma.mk (s.card - 1) : Z (s.card - 1) → Sigma Z) :=
    Measurable.of_le_map (iInf_le (fun j => (inferInstance : MeasurableSpace (Z j)).map
      (Sigma.mk j)) (s.card - 1))
  apply hσ.comp
  apply Measurable.of_eval
  intro j
  have ha : Measurable (fun z : Y => cutAt s z.2.1 j.val) :=
    (measurable_cutAt s j.val).comp measurable_snd.fst
  have hb : Measurable (fun z : Y => cutAt s z.2.1 (j.val + 1)) :=
    (measurable_cutAt s (j.val + 1)).comp measurable_snd.fst
  exact (howner.comp (measurable_snd.snd.prodMk ha)).prodMk
    (measurable_interval.comp (measurable_fst.prodMk (ha.prodMk hb)))

theorem render_labels_spec {n : ℕ} (I : Interval) (p : Fin d → Point) (owner : Point → Agent n)
    (hbounded : ∀ j, p j ∈ Icc I.1 I.2.1)
    (hleft : I.1 ∈ range p) (hright : I.2.1 ∈ range p) :
    let D := render I p owner
    D.1 ≤ d - 1 ∧ ∃ cuts : Fin (D.1 + 1) → Point, StrictMono cuts ∧
      cuts 0 = I.1 ∧ cuts (Fin.last D.1) = I.2.1 ∧ range cuts = range p ∧
      ∀ j : Fin D.1, (D.2 j).1 = owner (cuts j.castSucc) ∧
        (D.2 j).2.points = slot I (cuts j.castSucc) (cuts j.succ) (j.val + 1 = D.1) ∧
        (D.2 j).2.1 = cuts j.castSucc ∧ (D.2 j).2.2.1 = cuts j.succ := by
  let s := keys p
  have hpos : 0 < s.card := by
    obtain ⟨i, _⟩ := hleft
    obtain ⟨j, hj, _⟩ := key_for p i
    exact Finset.card_pos.2 ⟨j, hj⟩
  let c (j : Fin (s.card-1+1)) : Point := cutAt s p j.val
  have hc (j : Fin (s.card-1+1)) : c j =
      retained s p (Tuple.sort (retained s p) ⟨j.val, by have := j.isLt; omega⟩) := by
    simp only [c, cutAt, dite_eq_left (show j.val < s.card by have := j.isLt; omega)]
  have hstrict : StrictMono c := by
    intro j k h
    rw [hc, hc]
    exact ((Tuple.monotone_sort (retained s p)).strictMono_of_injective
      ((retained_injective p).comp (Tuple.sort (retained s p)).injective)) h
  have hs_range : range c = range p := by
    rw [← retained_range p]
    apply le_antisymm
    · rintro _ ⟨j, rfl⟩
      exact ⟨_, (hc j).symm⟩
    · rintro _ ⟨j, rfl⟩
      let t := (Tuple.sort (retained s p)).symm j
      let i : Fin (s.card-1+1) := ⟨t.val, by have := t.isLt; omega⟩
      refine ⟨i, ?_⟩
      rw [hc]
      exact congrArg (retained s p) ((Tuple.sort (retained s p)).apply_symm_apply j)
  have hc_mem (j : Fin (s.card-1+1)) : c j ∈ range p :=
    hs_range ▸ mem_range_self j
  have hdates (j : Fin (s.card-1+1)) : c j ∈ Icc I.1 I.2.1 := by
    obtain ⟨i, hi⟩ := hc_mem j
    rw [← hi]
    exact hbounded i
  obtain ⟨l, hl⟩ : I.1 ∈ range c := hs_range.symm ▸ hleft
  obtain ⟨r, hr⟩ : I.2.1 ∈ range c := hs_range.symm ▸ hright
  have hl' : c 0 = I.1 := le_antisymm (hl ▸ hstrict.monotone (Fin.zero_le l)) (hdates 0).1
  have hr' : c (Fin.last (s.card-1)) = I.2.1 :=
    le_antisymm (hdates _).2 (hr ▸ hstrict.monotone (Fin.le_last r))
  refine ⟨Nat.sub_le_sub_right (by simpa using Finset.card_le_univ s) _,
    c, hstrict, hl', hr', hs_range, ?_⟩
  intro j
  change Fin (s.card - 1) at j
  have heq : j.val + 1 = s.card - 1 ↔ c j.succ = I.2.1 := by
    rw [← hr', hstrict.injective.eq_iff, Fin.ext_iff]
    rfl
  exact ⟨rfl, interval_points I (hdates j.castSucc).1 (hstrict j.castSucc_lt_succ)
    (hdates j.succ).2 _ heq, rfl, rfl⟩

theorem render_spec {n : ℕ} (I : Interval) (p : Fin d → Point) (owner : Point → Agent n)
    (hbounded : ∀ j, p j ∈ Icc I.1 I.2.1)
    (hleft : I.1 ∈ range p) (hright : I.2.1 ∈ range p) :
    let D := render I p owner
    CanonicalOn I D ∧ D.1 ≤ d - 1 ∧
      ∀ j : Fin D.1, (D.2 j).2.1 ∈ range p ∧ (D.2 j).2.2.1 ∈ range p := by
  obtain ⟨hcount, cuts, hm, hL, hR, hrange, hslots⟩ :=
    render_labels_spec I p owner hbounded hleft hright
  refine ⟨⟨cuts, hm, hL, hR, fun j => (hslots j).2.1⟩, hcount, fun j => ?_⟩
  rw [(hslots j).2.2.1, (hslots j).2.2.2, ← hrange]
  exact ⟨mem_range_self _, mem_range_self _⟩

end FairDivision.Cake.CanonicalCuts
