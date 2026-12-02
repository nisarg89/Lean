import FairDivision.Cake.Geometry.CanonicalCuts
import FairDivision.Cake.Geometry.DivisionGeometry
import FairDivision.Cake.Geometry.Concatenation
import Mathlib.Topology.Order.DenselyOrdered

/-! # Measurable refinement of disjoint observed physical slots -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

noncomputable section

namespace FairDivision.Cake.SlotRefinement

open MeasureTheory Set Concatenation
open DivisionGeometry (endpoints)
open CanonicalCuts (CanonicalOn slot)
open scoped BigOperators

/-- Both outer endpoints of the virtual cake are included. -/
def whole : Interval := (0, 1, true, true)

private theorem whole_points : whole.points = univ := by
  ext x
  change (0 : Point) ≤ x ∧ x ≤ (1 : Point) ↔ True
  exact iff_true_intro ⟨x.2.1, x.2.2⟩

theorem interval_le {I : Interval} {x : Point} (hx : x ∈ I.points) :
    I.1 ≤ x ∧ x ≤ I.2.1 := by
  cases hL : I.2.2.1 <;> cases hR : I.2.2.2 <;>
    simp [Interval.points, hL, hR] at hx
  all_goals exact ⟨by first | exact hx.1 | exact hx.1.le,
    by first | exact hx.2 | exact hx.2.le⟩

theorem interior_mem {I : Interval} {x : Point} (hL : I.1 < x) (hR : x < I.2.1) :
    x ∈ I.points := by
  cases hl : I.2.2.1 <;> cases hr : I.2.2.2 <;>
    simp [Interval.points, hl, hr, hL, hR, hL.le, hR.le]

theorem in_slot_le {I : Interval} {a b x : Point} (last : Prop) [Decidable last]
    (h : x ∈ slot I a b last) (hab : a ≤ b) : a ≤ x ∧ x ≤ b := by
  have hx := h.2
  by_cases hl : last
  · rcases (show x ∈ Ico a b ∨ x = b by simpa [hl, or_comm] using hx) with hi | rfl
    · exact ⟨hi.1, hi.2.le⟩
    · exact ⟨hab, le_rfl⟩
  · have hi : x ∈ Ico a b := by simpa [hl] using hx
    exact ⟨hi.1, hi.2.le⟩

theorem canonical_raw {n : ℕ} {D : Division n} (span : Interval)
    (cuts : Fin (D.1 + 1) → Point) (hStrict : StrictMono cuts)
    (hStart : cuts 0 = span.1) (hEnd : cuts (Fin.last D.1) = span.2.1)
    (hslots : ∀ j : Fin D.1, (D.2 j).2.points =
      slot span (cuts j.castSucc) (cuts j.succ) (j.val + 1 = D.1)) :
    ∀ j : Fin D.1, (D.2 j).2.1 = cuts j.castSucc ∧ (D.2 j).2.2.1 = cuts j.succ := by
  intro j
  let I := (D.2 j).2
  let a := cuts j.castSucc
  let b := cuts j.succ
  have hab : a < b := hStrict j.castSucc_lt_succ
  have hsub : Ioo a b ⊆ I.points := by
    intro x hx
    rw [hslots j]
    have hLow : span.1 ≤ a := hStart ▸ hStrict.monotone (Fin.zero_le _)
    have hUp : b ≤ span.2.1 := hEnd ▸ hStrict.monotone (Fin.le_last _)
    exact ⟨interior_mem (hLow.trans_lt hx.1) (hx.2.trans_le hUp),
      Or.inl ⟨hx.1.le, hx.2⟩⟩
  have hsup : I.points ⊆ Icc a b := by
    intro x hx
    rw [hslots j] at hx
    exact in_slot_le _ hx hab.le
  have hraw : I.1 < I.2.1 := by
    obtain ⟨x, hx⟩ := exists_between hab
    obtain ⟨y, hy⟩ := exists_between hx.2
    exact ((interval_le (hsub hx)).1.trans_lt hy.1).trans_le
      (interval_le (hsub ⟨hx.1.trans hy.1, hy.2⟩)).2
  have hclosure (l r : Point) {S : Set Point} (hlt : l < r)
      (hlo : Ioo l r ⊆ S) (hhi : S ⊆ Icc l r) : closure S = Icc l r := by
    apply le_antisymm (closure_minimal hhi isClosed_Icc)
    rw [← closure_Ioo hlt.ne]
    exact closure_mono hlo
  have he := (hclosure I.1 I.2.1 hraw (fun _ h => interior_mem h.1 h.2)
    (fun _ h => interval_le h)).symm.trans (hclosure a b hab hsub hsup)
  have hL : I.1 ≤ a ∧ a ≤ I.2.1 := by
    change a ∈ Icc I.1 I.2.1
    rw [he]
    exact ⟨le_rfl, hab.le⟩
  have hR : I.1 ≤ b ∧ b ≤ I.2.1 := by
    change b ∈ Icc I.1 I.2.1
    rw [he]
    exact ⟨hab.le, le_rfl⟩
  have hLI : a ≤ I.1 ∧ I.1 ≤ b := by
    change I.1 ∈ Icc a b
    rw [← he]
    exact ⟨le_rfl, hraw.le⟩
  have hRI : a ≤ I.2.1 ∧ I.2.1 ≤ b := by
    change I.2.1 ∈ Icc a b
    rw [← he]
    exact ⟨hraw.le, le_rfl⟩
  exact ⟨hL.1.antisymm hLI.1, hRI.2.antisymm hR.2⟩

/-- The last cell owns a right endpoint if the original interval does. -/
theorem sorted_cell {m : ℕ} (I : Interval) (c : Fin (m + 1) → Point)
    (hc : StrictMono c) (h₀ : c 0 = I.1) (h₁ : c (Fin.last m) = I.2.1)
    (hI : I.1 < I.2.1) {x : Point} (hx : x ∈ I.points) :
    ∃ j : Fin m, x ∈ slot I (c j.castSucc) (c j.succ) (j.val + 1 = m) := by
  cases m with
  | zero =>
    have h : (0 : Fin 1) = Fin.last 0 := Subsingleton.elim _ _
    rw [h, h₁] at h₀
    exact (hI.ne h₀.symm).elim
  | succ m =>
    let s : Finset (Fin (m + 1)) := Finset.univ.filter fun j => c j.castSucc ≤ x
    have hs : s.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      convert (interval_le hx).1 using 1
      exact h₀⟩⟩
    let j := s.max' hs
    have hleft : c j.castSucc ≤ x := (Finset.mem_filter.1 (s.max'_mem hs)).2
    refine ⟨j, hx, ?_⟩
    by_cases hj : j.val + 1 = m + 1
    · have he : j.succ = Fin.last (m + 1) := Fin.ext hj
      have hle : x ≤ c j.succ := by rw [he, h₁]; exact (interval_le hx).2
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨hleft, hlt⟩
      · right
        simpa [hj] using heq
    · left
      refine ⟨hleft, ?_⟩
      by_contra! hcon
      let k : Fin (m + 1) := ⟨j.val + 1, by have := j.isLt; omega⟩
      have he : k.castSucc = j.succ := Fin.ext rfl
      have hk : k ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, he ▸ hcon⟩
      exact (show j < k by exact Nat.lt_succ_self _).not_ge (s.le_max' _ hk)

theorem sorted_disjoint {m : ℕ} (I : Interval) (c : Fin (m + 1) → Point)
    (hc : StrictMono c) {j k : Fin m} (hjk : j < k) :
    Disjoint (slot I (c j.castSucc) (c j.succ) (j.val + 1 = m))
      (slot I (c k.castSucc) (c k.succ) (k.val + 1 = m)) := by
  have hnl : ¬j.val + 1 = m := by have := k.isLt; have := hjk; omega
  rw [disjoint_left]
  intro x hx hy
  have hx' : x ∈ Ico (c j.castSucc) (c j.succ) := by simpa [hnl] using hx.2
  have hy' := in_slot_le _ hy (hc k.castSucc_lt_succ).le
  exact (hx'.2.trans_le (hc.monotone (show j.succ ≤ k.castSucc from hjk))).not_ge hy'.1

theorem mem_endpoints {n : ℕ} {D : Division n} {x : Point} :
    x ∈ endpoints D ↔ ∃ j : Fin D.1, x = (D.2 j).2.1 ∨ x = (D.2 j).2.2.1 := by
  simp [endpoints]

private def inner (I : Interval) (D : Division 2) : Finset Point :=
  (endpoints D).filter fun x => I.1 < x ∧ x < I.2.1

private def keepInside (I : Interval) (x : Point) : Point :=
  if I.1 < x ∧ x < I.2.1 then x else I.1

private def candidate {m : ℕ} (I : Interval) (V : Fin m → Agent 2 × Interval) :
    Fin (2 + (m + m)) → Point :=
  Fin.append (Fin.cons I.1 (Fin.cons I.2.1 Fin.elim0))
    (Fin.append (fun j => keepInside I (V j).2.1) (fun j => keepInside I (V j).2.2.1))

private theorem measurable_candidate {m : ℕ} :
    Measurable (fun z : Interval × (Fin m → Agent 2 × Interval) => candidate z.1 z.2) := by
  have hm (p : Interval × (Fin m → Agent 2 × Interval) → Point) (hp : Measurable p) :
      Measurable (fun z => keepInside z.1 (p z)) := by
    have hL : Measurable (fun z : Interval × (Fin m → Agent 2 × Interval) => z.1.1) :=
      measurable_fst.fst
    have hR : Measurable (fun z : Interval × (Fin m → Agent 2 × Interval) => z.1.2.1) :=
      measurable_fst.snd.fst
    have hp' := (measurable_subtype_coe : Measurable (Subtype.val : Point → ℝ)).comp hp
    have hL' := (measurable_subtype_coe : Measurable (Subtype.val : Point → ℝ)).comp hL
    have hR' := (measurable_subtype_coe : Measurable (Subtype.val : Point → ℝ)).comp hR
    exact Measurable.ite ((measurableSet_lt hL' hp').inter (measurableSet_lt hp' hR')) hp hL
  refine Measurable.of_eval (Fin.addCases (fun j => ?_) (Fin.addCases (fun k => ?_) (fun k => ?_)))
  · fin_cases j
    · simpa [candidate] using
        (measurable_fst.fst : Measurable (fun z : Interval × (Fin m → Agent 2 × Interval) => z.1.1))
    · simpa [candidate] using
        (measurable_fst.snd.fst : Measurable (fun z : Interval × (Fin m → Agent 2 × Interval) =>
          z.1.2.1))
  · simpa only [candidate, Fin.append_left, Fin.append_right, Function.comp_def] using hm _
      ((measurable_pi_apply k).comp measurable_snd).snd.fst
  · simpa only [candidate, Fin.append_right, Function.comp_def] using hm _
      ((measurable_pi_apply k).comp measurable_snd).snd.snd.fst

private theorem candidate_range (I : Interval) (D : Division 2) :
    range (candidate I D.2) = (↑(insert I.1 (insert I.2.1 (inner I D))) : Set Point) := by
  ext x
  simp only [mem_range, Finset.coe_insert, mem_insert_iff, Finset.mem_coe]
  constructor
  · rintro ⟨j, rfl⟩
    refine Fin.addCases (fun k => ?_) (Fin.addCases (fun k => ?_) (fun k => ?_)) j
    · fin_cases k <;> simp [candidate]
    · simp only [candidate, Fin.append_left, Fin.append_right, keepInside]
      split_ifs with hx
      · exact Or.inr (Or.inr (Finset.mem_filter.2 ⟨mem_endpoints.2 ⟨k, Or.inl rfl⟩, hx⟩))
      · exact Or.inl rfl
    · simp only [candidate, Fin.append_right, keepInside]
      split_ifs with hx
      · exact Or.inr (Or.inr (Finset.mem_filter.2 ⟨mem_endpoints.2 ⟨k, Or.inr rfl⟩, hx⟩))
      · exact Or.inl rfl
  · rintro (rfl | rfl | hx)
    · exact ⟨Fin.castAdd _ (0 : Fin 2), by simp [candidate]⟩
    · exact ⟨Fin.castAdd _ (1 : Fin 2), by simp [candidate]⟩
    obtain ⟨hk, hinside⟩ := Finset.mem_filter.1 hx
    obtain ⟨j, hj | hj⟩ := mem_endpoints.1 hk
    · refine ⟨Fin.natAdd 2 (Fin.castAdd D.1 j), ?_⟩
      simp [candidate, keepInside, ← hj, hinside]
    · refine ⟨Fin.natAdd 2 (Fin.natAdd D.1 j), ?_⟩
      rw [candidate, Fin.append_right, Fin.append_right]
      simp [keepInside, ← hj, hinside]

private def activeAt {m n : ℕ} (V : Fin m → Agent n × Interval) (a : Point) :
    Finset (Fin m) :=
  Finset.univ.filter fun j => (V j).2.1 ≤ a ∧ a < (V j).2.2.1

private theorem measurable_activeAt {m n : ℕ} :
    Measurable (fun z : (Fin m → Agent n × Interval) × Point => activeAt z.1 z.2) := by
  apply measurable_finset_iff.2
  intro j
  apply measurableSet_setOfPred.1
  simp only [activeAt, Finset.mem_filter, Finset.mem_univ, true_and]
  have hV : Measurable (fun z : (Fin m → Agent n × Interval) × Point => (z.1 j).2) :=
    ((measurable_pi_apply j).comp measurable_fst).snd
  have hx : Measurable (fun z : (Fin m → Agent n × Interval) × Point => z.2.val) :=
    (measurable_subtype_coe : Measurable (Subtype.val : Point → ℝ)).comp measurable_snd
  have hR := (measurable_subtype_coe : Measurable (Subtype.val : Point → ℝ)).comp hV.snd.fst
  exact (measurableSet_le hV.fst measurable_snd).inter (measurableSet_lt hx hR)

private def ownerFrom {m n : ℕ} (default : Agent n) (s : Finset (Fin m)) (V : Fin m → Agent n × Interval) :
    Agent n :=
  if hs : s.Nonempty then (V (s.min' hs)).1 else default

def ownerAt {m n : ℕ} (default : Agent n) (V : Fin m → Agent n × Interval) (a : Point) : Agent n :=
  ownerFrom default (activeAt V a) V

theorem measurable_ownerAt {m n : ℕ} (default : Agent n) :
    Measurable (fun z : (Fin m → Agent n × Interval) × Point => ownerAt default z.1 z.2) := by
  have h : Measurable
      (fun z : Finset (Fin m) × (Fin m → Agent n × Interval) => ownerFrom default z.1 z.2) := by
    apply measurable_from_prod_countable_right
    intro s
    by_cases hs : s.Nonempty
    · simp only [ownerFrom, dite_eq_left hs]
      exact (measurable_pi_apply (X := fun _ : Fin m => Agent n × Interval) (s.min' hs)).fst
    · simp only [ownerFrom, dite_eq_right hs]
      exact measurable_const
  exact h.comp (measurable_activeAt.prodMk measurable_fst)

theorem ownerAt_of_unique {m n : ℕ} (default : Agent n) (V : Fin m → Agent n × Interval)
    (a : Point) (j : Fin m) (hL : (V j).2.1 ≤ a) (hR : a < (V j).2.2.1)
    (hUnique : ∀ k, (V k).2.1 ≤ a → a < (V k).2.2.1 → k = j) :
    ownerAt default V a = (V j).1 := by
  have hj : j ∈ activeAt V a := Finset.mem_filter.2 ⟨Finset.mem_univ _, hL, hR⟩
  have hn : (activeAt V a).Nonempty := ⟨j, hj⟩
  simp only [ownerAt, ownerFrom, dite_eq_left hn]
  have hk := (Finset.mem_filter.1 ((activeAt V a).min'_mem hn)).2
  rw [hUnique _ hk.1 hk.2]

private theorem ownerAt_eq {n : ℕ} {D : Division n} {a : Point}
    (default : Agent n) (hD : DisjointSlots D)
    (j : Fin D.1) (hL : (D.2 j).2.1 ≤ a) (hR : a < (D.2 j).2.2.1) :
    ownerAt default D.2 a = (D.2 j).1 := by
  apply ownerAt_of_unique default D.2 a j hL hR
  intro k hkL hkR
  rcases lt_trichotomy k j with ht | ht | ht
  · exact ((hkR.trans_le ((hD k).2 j ht).1).not_ge hL).elim
  · exact ht
  · exact ((hR.trans_le ((hD j).2 k ht).1).not_ge hkL).elim

private def renderCell (I : Interval) (virtual : Division 2) : Division 2 :=
  CanonicalCuts.render I (candidate I virtual.2) (ownerAt 0 virtual.2)

private theorem measurable_cell {m : ℕ} :
    Measurable (fun z : Interval × (Fin m → Agent 2 × Interval) => renderCell z.1 ⟨m, z.2⟩) :=
  (CanonicalCuts.measurable_render (fun z : (Fin m → Agent 2 × Interval) × Point =>
    ownerAt 0 z.1 z.2) (measurable_ownerAt 0)).comp
      (measurable_fst.prodMk (measurable_candidate.prodMk measurable_snd))

private def render (z : Division 2 × Division 2) : Division 2 :=
  join ⟨z.1.1, fun j => renderCell (z.1.2 j).2 z.2⟩

private theorem measurable_render_fixed (o v : ℕ) :
    Measurable (fun z : (Fin o → Agent 2 × Interval) × (Fin v → Agent 2 × Interval) =>
      joinAt o fun j => renderCell (z.1 j).2 ⟨v, z.2⟩) := by
  induction o with
  | zero => exact measurable_const
  | succ o ih =>
    let X := (Fin (o + 1) → Agent 2 × Interval) × (Fin v → Agent 2 × Interval)
    have hI : Measurable (fun z : X => (z.1 0).2) :=
      ((measurable_pi_apply (X := fun _ : Fin (o + 1) => Agent 2 × Interval) 0).comp
        (measurable_fst : Measurable (Prod.fst : X → _))).snd
    have hheadArg : Measurable (fun z : X => ((z.1 0).2, z.2)) :=
      hI.prodMk measurable_snd
    have hhead := (@measurable_cell v).comp hheadArg
    have ht : Measurable (fun z : X => fun j : Fin o => z.1 j.succ) :=
      Measurable.of_eval fun j => (measurable_pi_apply j.succ).comp measurable_fst
    have htailArg : Measurable (fun z : X => (Fin.tail z.1, z.2)) :=
      ht.prodMk measurable_snd
    have htail := ih.comp htailArg
    change Measurable (fun z : X => append (renderCell (z.1 0).2 ⟨v, z.2⟩)
      (joinAt o fun j => renderCell (z.1 j.succ).2 ⟨v, z.2⟩))
    exact measurable_append.comp (hhead.prodMk htail)

private theorem measurable_render : Measurable render := by
  have h : Measurable (fun z : Division 2 × Division 2 => render (z.2, z.1)) := by
    refine Replay.measurable_prod_sigma (fun o => ?_)
    have h2 : Measurable (fun z : (Fin o → Agent 2 × Interval) × Division 2 =>
        render (⟨o, z.1⟩, z.2)) :=
      Replay.measurable_prod_sigma (fun v => measurable_render_fixed o v)
    have hs : Measurable (fun z : Division 2 × (Fin o → Agent 2 × Interval) => (z.2, z.1)) :=
      measurable_snd.prodMk measurable_fst
    have hc := h2.comp hs
    change Measurable (fun z : Division 2 × (Fin o → Agent 2 × Interval) =>
      render (⟨o, z.2⟩, z.1)) at hc ⊢
    exact hc
  have hs : Measurable (fun z : Division 2 × Division 2 => (z.2, z.1)) :=
    measurable_snd.prodMk measurable_fst
  convert h.comp hs using 1
  rfl

theorem sorted_owns {n : ℕ} {D : Division n} {I : Interval} (hI : I.1 < I.2.1)
    (c : Fin (D.1 + 1) → Point) (hc : StrictMono c) (hL : c 0 = I.1)
    (hR : c (Fin.last D.1) = I.2.1)
    (hslots : ∀ j : Fin D.1, (D.2 j).2.points =
      slot I (c j.castSucc) (c j.succ) (j.val + 1 = D.1)) :
    Owns D I.points := by
  constructor
  · ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      rw [hslots] at hj
      exact hj.1
    · intro hx
      obtain ⟨j, hj⟩ := sorted_cell I c hc hL hR hI hx
      exact mem_iUnion.2 ⟨j, hslots j ▸ hj⟩
  · intro x hx
    obtain ⟨j,hj⟩ := sorted_cell I c hc hL hR hI hx
    refine ⟨j, ?_, fun k hk => ?_⟩
    · change x ∈ (D.2 j).2.points
      rwa [hslots j]
    change x ∈ (D.2 k).2.points at hk
    rw [hslots k] at hk
    rcases lt_trichotomy k j with h | h | h
    · exact ((disjoint_left.1 (sorted_disjoint I c hc h)) hk hj).elim
    · exact h
    · exact ((disjoint_left.1 (sorted_disjoint I c hc h)) hj hk).elim

theorem sorted_disjoint_slots {n : ℕ} {D : Division n} {I : Interval}
    (c : Fin (D.1 + 1) → Point) (hc : StrictMono c)
    (hslots : ∀ j : Fin D.1, (D.2 j).2.points =
      slot I (c j.castSucc) (c j.succ) (j.val + 1 = D.1))
    (hraw : ∀ j : Fin D.1, (D.2 j).2.1 = c j.castSucc ∧ (D.2 j).2.2.1 = c j.succ) :
    DisjointSlots D := by
  intro j
  refine ⟨by rw [(hraw j).1, (hraw j).2]; exact hc j.castSucc_lt_succ, ?_⟩
  intro k hjk
  refine ⟨by rw [(hraw j).2, (hraw k).1]; exact hc.monotone hjk, ?_⟩
  rw [hslots, hslots]
  exact sorted_disjoint I c hc hjk

theorem mem_piece_iff_label {n : ℕ} {D : Division n} {x : Point} {i : Agent n} {j : Fin D.1}
    (hj : x ∈ (D.2 j).2.points)
    (hunique : ∀ k, x ∈ (D.2 k).2.points → k = j) :
    x ∈ D.piece i ↔ (D.2 j).1 = i := by
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    by_cases he : (D.2 k).1 = i
    · rw [ite_eq_left he] at hk
      rwa [← hunique k hk]
    · simp [he] at hk
  · intro he
    exact mem_iUnion.2 ⟨j, by simpa only [ite_eq_left he] using hj⟩

theorem no_intervening_cut {m : ℕ} {c : Fin (m + 1) → Point}
    (hc : StrictMono c) (j : Fin m) {x : Point} (hx : x ∈ range c)
    (hL : c j.castSucc < x) (hR : x < c j.succ) : False := by
  obtain ⟨k, rfl⟩ := hx
  have h₁ : j.castSucc < k := hc.lt_iff_lt.1 hL
  have h₂ : k < j.succ := hc.lt_iff_lt.1 hR
  change j.val < k.val at h₁
  change k.val < j.val + 1 at h₂
  omega

private structure CellFacts (I : Interval) (V : Division 2) : Prop where
  owns : Owns (renderCell I V) I.points
  ordered : DisjointSlots (renderCell I V)
  bounds : ∀ j : Fin (renderCell I V).1,
    I.1 ≤ ((renderCell I V).2 j).2.1 ∧ ((renderCell I V).2 j).2.2.1 ≤ I.2.1
  size : (renderCell I V).1 = 1 + (inner I V).card
  endpoints_subset : endpoints (renderCell I V) ⊆ insert I.1 (insert I.2.1 (inner I V))
  pointwise : ∀ x : Point, x ∉ endpoints V → ∀ i,
    x ∈ (renderCell I V).piece i ↔ x ∈ V.piece i ∩ I.points

private theorem cellFacts (I : Interval) (V : Division 2)
    (hI : I.1 < I.2.1) (hV : CanonicalOn whole V) : CellFacts I V := by
  obtain ⟨v, hv, hvL, hvR, hvslot⟩ := hV
  have hwhole : whole.1 < whole.2.1 := by change (0 : ℝ) < 1; norm_num
  have hvRaw := canonical_raw whole v hv hvL hvR hvslot
  have hvOwns := sorted_owns hwhole v hv hvL hvR hvslot
  have hvDis := sorted_disjoint_slots v hv hvslot hvRaw
  let p := candidate I V.2
  let A := CanonicalCuts.render I p (ownerAt 0 V.2)
  have hrange := candidate_range I V
  have hL : I.1 ∈ range p := by rw [hrange]; simp
  have hR : I.2.1 ∈ range p := by rw [hrange]; simp
  have hb (j : Fin (2 + (V.1 + V.1))) : p j ∈ Icc I.1 I.2.1 := by
    have hj : p j ∈ range p := mem_range_self j
    rw [hrange] at hj
    simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hj
    rcases hj with hj | hj | hj
    · rw [hj]
      exact ⟨le_rfl, hI.le⟩
    · rw [hj]
      exact ⟨hI.le, le_rfl⟩
    · have hinner := (Finset.mem_filter.1 hj).2
      exact ⟨hinner.1.le, hinner.2.le⟩
  obtain ⟨_, c, hc, hcL, hcR, hcRange, hcell⟩ :=
    CanonicalCuts.render_labels_spec I p (ownerAt 0 V.2) hb hL hR
  have hraw (j : Fin A.1) : (A.2 j).2.1 = c j.castSucc ∧ (A.2 j).2.2.1 = c j.succ :=
    (hcell j).2.2
  have hslot (j : Fin A.1) : (A.2 j).2.points =
      slot I (c j.castSucc) (c j.succ) (j.val + 1 = A.1) :=
    (hcell j).2.1
  have hOwn : Owns A I.points := sorted_owns hI c hc hcL hcR hslot
  have hBounds (j : Fin A.1) : I.1 ≤ (A.2 j).2.1 ∧ (A.2 j).2.2.1 ≤ I.2.1 := by
    rw [(hraw j).1, (hraw j).2, ← hcL, ← hcR]
    exact ⟨hc.monotone (Fin.zero_le _), hc.monotone (Fin.le_last _)⟩
  refine ⟨hOwn, sorted_disjoint_slots c hc hslot hraw, hBounds, ?_, ?_, ?_⟩
  · have he : Finset.univ.image c = insert I.1 (insert I.2.1 (inner I V)) := by
      ext x
      have hx : x ∈ range c ↔ x ∈ insert I.1 (insert I.2.1 (inner I V)) := by
        rw [hcRange, hrange]
        rfl
      simpa only [Finset.mem_image, Finset.mem_univ, true_and, mem_range] using hx
    have hcount : (Finset.univ.image c).card = A.1 + 1 := by
      rw [Finset.card_image_of_injective _ hc.injective]
      rw [Finset.card_univ]
      exact Fintype.card_fin _
    have hnL : I.1 ∉ insert I.2.1 (inner I V) := by
      simp only [Finset.mem_insert, inner, Finset.mem_filter, lt_irrefl, false_and, and_false,
        or_false]
      exact hI.ne
    have hnR : I.2.1 ∉ inner I V := by simp [inner]
    rw [he, Finset.card_insert_of_notMem hnL, Finset.card_insert_of_notMem hnR] at hcount
    exact (by omega : A.1 = 1 + (inner I V).card)
  · intro x hx
    change x ∈ endpoints A at hx
    have hx' : x ∈ range c := by
      obtain ⟨j, hj | hj⟩ := mem_endpoints.1 hx
      · exact ⟨j.castSucc, (hj.trans (hraw j).1).symm⟩
      · exact ⟨j.succ, (hj.trans (hraw j).2).symm⟩
    rwa [hcRange, hrange] at hx'
  · intro x hOff i
    change x ∈ A.piece i ↔ x ∈ V.piece i ∩ I.points
    by_cases hX : x ∈ I.points
    · obtain ⟨j, hj, hju⟩ := hOwn.2 x hX
      obtain ⟨k, hk, hku⟩ := hvOwns.2 x (by rw [whole_points]; trivial)
      have hj' := interval_le hj
      have hk' := interval_le hk
      have hkL : (V.2 k).2.1 < x :=
        lt_of_le_of_ne hk'.1 (fun he => hOff (mem_endpoints.2 ⟨k, Or.inl he.symm⟩))
      have hkR : x < (V.2 k).2.2.1 :=
        lt_of_le_of_ne hk'.2 (fun he => hOff (mem_endpoints.2 ⟨k, Or.inr he⟩))
      have hleft : (V.2 k).2.1 ≤ (A.2 j).2.1 := by
        by_contra! h
        have ht : (V.2 k).2.1 ∈ inner I V :=
          Finset.mem_filter.2 ⟨mem_endpoints.2 ⟨k, Or.inl rfl⟩,
            (hBounds j).1.trans_lt h, hkL.trans_le (hj'.2.trans (hBounds j).2)⟩
        have ht' : (V.2 k).2.1 ∈ range c := by
          rw [hcRange, hrange]
          simp [ht]
        rw [(hraw j).1] at h
        have hr : (V.2 k).2.1 < c j.succ :=
          (hkL.trans_le hj'.2).trans_eq (hraw j).2
        exact no_intervening_cut hc j ht' h hr
      have hright := hj'.1.trans_lt hkR
      have heLabel : (A.2 j).1 = (V.2 k).1 := (hcell j).1.trans
        ((congrArg (ownerAt 0 V.2) (hraw j).1).symm.trans (ownerAt_eq 0 hvDis k hleft hright))
      rw [mem_inter_iff, and_iff_left hX, mem_piece_iff_label hj hju,
        mem_piece_iff_label hk hku, heLabel]
    · have hnot : x ∉ A.piece i := fun hi =>
        hX (hOwn.1 ▸ piece_subset_covered A i hi)
      simp [hnot, hX]

theorem disjoint_join {m n : ℕ} (cells : Fin m → Division n)
    (hcell : ∀ j, DisjointSlots (cells j))
    (hcross : ∀ j k, j < k → ∀ (u : Fin (cells j).1) (v : Fin (cells k).1),
      ((cells j).2 u).2.2.1 ≤ ((cells k).2 v).2.1 ∧
        Disjoint ((cells j).2 u).2.points ((cells k).2 v).2.points) :
    DisjointSlots (joinAt m cells) := by
  induction m with
  | zero => intro j; exact j.elim0
  | succ m ih =>
    let tail := joinAt m (Fin.tail cells)
    have htail : DisjointSlots tail := ih (Fin.tail cells) (fun j => hcell j.succ)
      (fun j k h => hcross j.succ k.succ (Fin.succ_lt_succ_iff.mpr h))
    change DisjointSlots (append (cells 0) tail)
    intro j
    have hL (u : Fin (cells 0).1) :
        (append (cells 0) tail).2 (Fin.castAdd tail.1 u) = (cells 0).2 u :=
      Fin.append_left _ _ _
    have hR (v : Fin tail.1) :
        (append (cells 0) tail).2 (Fin.natAdd (cells 0).1 v) = tail.2 v :=
      Fin.append_right _ _ _
    induction j using Fin.addCases with
    | left u =>
      refine ⟨by rw [hL]; exact (hcell 0 u).1, ?_⟩
      intro k hk
      induction k using Fin.addCases with
      | left v =>
        rw [hL, hL]
        exact (hcell 0 u).2 v hk
      | right v =>
        rw [hL, hR]
        let p := origin m (Fin.tail cells) v
        have hp : tail.2 v = (cells p.1.succ).2 p.2 := joinAt_entry (Fin.tail cells) v
        rw [hp]
        exact hcross 0 p.1.succ (Fin.succ_pos _) u p.2
    | right u =>
      refine ⟨by rw [hR]; exact (htail u).1, ?_⟩
      intro k hk
      induction k using Fin.addCases with
      | left v =>
        have hv := v.isLt
        change (cells 0).1 + u.val < v.val at hk
        omega
      | right v =>
        rw [hR, hR]
        apply (htail u).2 v
        change (cells 0).1 + u.val < (cells 0).1 + v.val at hk
        exact Nat.lt_of_add_lt_add_left hk

private theorem mass_endpoints {V : Division 2} (hV : CanonicalOn whole V) :
    ((endpoints V) \ ({(0 : Point), 1} : Finset Point)).card + 1 = V.1 := by
  obtain ⟨c, hc, hcL, hcR, hcell⟩ := hV
  have hraw := canonical_raw whole c hc hcL hcR hcell
  have hz : (0 : Point) < 1 := by change (0 : ℝ) < 1; norm_num
  have hVpos : 0 < V.1 := by
    by_contra! h
    have hf : (0 : Fin (V.1 + 1)) = Fin.last V.1 := Fin.ext (by simp; omega)
    have he := congrArg c hf
    rw [hcL, hcR] at he
    exact hz.ne he
  have he : endpoints V = Finset.univ.image c := by
    ext x
    rw [mem_endpoints, Finset.mem_image]
    constructor
    · rintro ⟨j, h | h⟩
      · exact ⟨j.castSucc, Finset.mem_univ _, (h.trans (hraw j).1).symm⟩
      · exact ⟨j.succ, Finset.mem_univ _, (h.trans (hraw j).2).symm⟩
    · rintro ⟨j, _, rfl⟩
      refine Fin.lastCases ?_ (fun k => ?_) j
      · let k : Fin V.1 := ⟨V.1 - 1, by omega⟩
        have hk : k.succ = Fin.last V.1 := Fin.ext (by change V.1 - 1 + 1 = V.1; omega)
        exact ⟨k, Or.inr (hk ▸ (hraw k).2.symm)⟩
      · exact ⟨k, Or.inl (hraw k).1.symm⟩
  have hCount : (endpoints V).card = V.1 + 1 := by
    rw [he, Finset.card_image_of_injective _ hc.injective]
    simp
  have hpair : ({(0 : Point), 1} : Finset Point) ⊆ endpoints V := by
    rw [he]
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Finset.mem_image.2 ⟨0, Finset.mem_univ _, hcL⟩,
      Finset.mem_image.2 ⟨Fin.last _, Finset.mem_univ _, hcR⟩⟩
  have hPairCard : ({(0 : Point), 1} : Finset Point).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hz.ne]), Finset.card_singleton]
  rw [Finset.card_sdiff_of_subset hpair, hCount, hPairCard]
  omega

private theorem inner_union {old V : Division 2} (hOld : DisjointSlots old) :
    let U := Finset.univ.biUnion fun j : Fin old.1 => inner (old.2 j).2 V
    U.card = ∑ j : Fin old.1, (inner (old.2 j).2 V).card ∧
      U ⊆ endpoints V \ ({(0 : Point), 1} : Finset Point) := by
  dsimp only
  constructor
  · apply Finset.card_biUnion
    intro j _ k _ hne
    apply Finset.disjoint_left.2
    intro x hj hk
    have hJ := (Finset.mem_filter.1 hj).2
    have hK := (Finset.mem_filter.1 hk).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hJ.2.trans_le ((hOld j).2 k hlt).1).not_ge hK.1.le
    · exact (hK.2.trans_le ((hOld k).2 j hgt).1).not_ge hJ.1.le
  · intro x hx
    obtain ⟨j, _, hh⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨he, hL, hR⟩ := Finset.mem_filter.1 hh
    have hp : (0 : Point) < x := (show (0 : Point) ≤ (old.2 j).2.1
      from ((old.2 j).2.1).2.1).trans_lt hL
    have hq : x < (1 : Point) := hR.trans_le (show (old.2 j).2.2.1 ≤ (1 : Point)
      from ((old.2 j).2.2.1).2.2)
    exact Finset.mem_sdiff.2 ⟨he, by simp [hp.ne', hq.ne]⟩

/-- Refine each old slot with the distinct virtual boundaries strictly inside it. -/
theorem refineSlots :
    ∃ render : Division 2 × Division 2 → Division 2, Measurable render ∧
      ∀ (old virtual : Division 2), DisjointSlots old →
        CanonicalOn whole virtual →
        let A := render (old, virtual)
        DisjointSlots A ∧ Refines A old ∧ A.1 + 1 ≤ old.1 + virtual.1 ∧
        endpoints A \ endpoints old ⊆ endpoints virtual \ ({(0 : Point), 1} : Finset Point) ∧
        (endpoints A \ endpoints old).card + 1 ≤ virtual.1 ∧
        ∀ (μ : CakeMeasure) i, A.piece i =ᵐ[μ.measure] virtual.piece i ∩ covered old := by
  refine ⟨render, measurable_render, ?_⟩
  intro old V hOld hV
  let cells (j : Fin old.1) := renderCell (old.2 j).2 V
  let A := join ⟨old.1, cells⟩
  change DisjointSlots A ∧ Refines A old ∧ A.1 + 1 ≤ old.1 + V.1 ∧ _
  have hC (j : Fin old.1) := cellFacts (old.2 j).2 V (hOld j).1 hV
  have ho := fun j => (hC j).owns
  have hD : DisjointSlots A := by
    apply disjoint_join cells (fun j => (hC j).ordered)
    intro j k hjk u v
    have hsub (j : Fin old.1) (u : Fin (cells j).1) :
        ((cells j).2 u).2.points ⊆ (old.2 j).2.points :=
      (ho j).1 ▸ subset_iUnion (fun t => ((cells j).2 t).2.points) u
    exact ⟨((hC j).bounds u).2.trans (((hOld j).2 k hjk).1.trans ((hC k).bounds v).1),
      ((hOld j).2 k hjk).2.mono (hsub j u) (hsub k v)⟩
  let U := Finset.univ.biUnion fun j : Fin old.1 => inner (old.2 j).2 V
  obtain ⟨hU, hUV⟩ := inner_union (V := V) hOld
  have hUcount : U.card + 1 ≤ V.1 :=
    (Nat.succ_le_succ (Finset.card_le_card hUV)).trans_eq (mass_endpoints hV)
  have hCount : A.1 = old.1 + U.card := by
    change (joinAt old.1 cells).1 = _
    rw [joinAt_count, hU]
    simp only [show ∀ j, (cells j).1 = 1 + (inner (old.2 j).2 V).card from
      fun j => (hC j).size, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_one]
  have hnew : endpoints A \ endpoints old ⊆ U := by
    intro x hx
    obtain ⟨hA, hO⟩ := Finset.mem_sdiff.1 hx
    change x ∈ endpoints (joinAt old.1 cells) at hA
    rw [joinAt_endpoints] at hA
    obtain ⟨j, hj, hJ⟩ := Finset.mem_biUnion.1 hA
    have hh := (hC j).endpoints_subset hJ
    simp only [Finset.mem_insert] at hh
    rcases hh with h | h | h
    · exact (hO (mem_endpoints.2 ⟨j, Or.inl h⟩)).elim
    · exact (hO (mem_endpoints.2 ⟨j, Or.inr h⟩)).elim
    · exact Finset.mem_biUnion.2 ⟨j, hj,h⟩
  refine ⟨hD, join_refines old cells ho, by omega, hnew.trans hUV,
    (Nat.succ_le_succ (Finset.card_le_card hnew)).trans hUcount, ?_⟩
  intro μ i
  filter_upwards [((endpoints V).finite_toSet.countable.ae_notMem μ.measure)] with x hx
  change (x ∈ (joinAt old.1 cells).piece i) = (x ∈ V.piece i ∩ covered old)
  apply propext
  rw [joinAt_piece]
  simp only [mem_iUnion, mem_inter_iff, covered]
  constructor
  · rintro ⟨j, hj⟩
    have hj' := ((hC j).pointwise x hx i).1 hj
    exact ⟨hj'.1, ⟨j, hj'.2⟩⟩
  · rintro ⟨hVx, j, hj⟩
    exact ⟨j, ((hC j).pointwise x hx i).2 ⟨hVx,hj⟩⟩

end FairDivision.Cake.SlotRefinement
