import FairDivision.Cake.Geometry.FiniteSorting
import FairDivision.Cake.Geometry.DivisionGeometry
import FairDivision.Cake.Geometry.SlotRefinement

/-! # Replace a labelled union of slots and normalize final endpoint ownership -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

noncomputable section

namespace FairDivision.Cake.SlotReplacement

open MeasureTheory Set Concatenation SlotRefinement
open DivisionGeometry (endpoints)
open CanonicalCuts (slot CanonicalOn)
open scoped BigOperators

private abbrev Entries (n m : ℕ) := Fin m → Agent n × Interval

private theorem measurable_sigmaMk {ι : Type*} {X : ι → Type*}
    [m : ∀ j, MeasurableSpace (X j)] (j : ι) : Measurable (@Sigma.mk ι X j) :=
  Measurable.of_le_map (iInf_le (fun k => (m k).map (Sigma.mk k)) j)

private theorem mem_ite_empty {X : Type*} {x : X} {p : Prop} [Decidable p] {S : Set X} :
    x ∈ (if p then S else ∅) ↔ p ∧ x ∈ S := by
  by_cases h : p <;> simp [h]

private theorem mem_empty_ite {X : Type*} {x : X} {p : Prop} [Decidable p] {S : Set X} :
    x ∈ (if p then ∅ else S) ↔ ¬p ∧ x ∈ S := by
  by_cases h : p <;> simp [h]

private def selected {n m : ℕ} (keep : Bool) (V : Entries n m) (i : Agent n) : Finset (Fin m) :=
  Finset.univ.filter fun j => (V j).1 = i ↔ keep = true

private theorem measurable_selected {n m : ℕ} (keep : Bool) :
    Measurable (fun z : Entries n m × Agent n => selected keep z.1 z.2) := by
  apply measurable_finset_iff.2
  intro j
  apply measurableSet_setOfPred.1
  have h : Measurable (fun z : Entries n m × Agent n => (z.1 j).1) :=
    ((measurable_pi_apply j).comp measurable_fst).fst
  have hEq : MeasurableSet {z : Entries n m × Agent n | (z.1 j).1 = z.2} :=
    measurableSet_eq_fun h measurable_snd
  have hNe : MeasurableSet {z : Entries n m × Agent n | (z.1 j).1 ≠ z.2} := hEq.compl
  cases keep with
  | false =>
    simpa only [selected, Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true,
      iff_false] using hNe
  | true =>
    simpa only [selected, Finset.mem_filter, Finset.mem_univ, true_and, iff_true] using hEq

private def restrictWith {n k m : ℕ} (label : Agent n → Agent k)
    (V : Entries n m) (s : Finset (Fin m)) : Division k :=
  ⟨s.card, fun j =>
    let u := V (s.orderEmbOfFin rfl j)
    (label u.1, u.2)⟩

private def select {n k : ℕ} (keep : Bool) (label : Agent n → Agent k)
    (D : Division n) (i : Agent n) : Division k :=
  restrictWith label D.2 (selected keep D.2 i)

private theorem measurable_select {n k : ℕ} (keep : Bool) (label : Agent n → Agent k) :
    Measurable (fun z : Division n × Agent n => select keep label z.1 z.2) := by
  have hs : Measurable (fun z : Agent n × Division n => select keep label z.2 z.1) := by
    apply Replay.measurable_prod_sigma
    intro m
    have hf : Measurable (fun z : Finset (Fin m) × Entries n m =>
        restrictWith label z.2 z.1) := by
      apply measurable_from_prod_countable_right
      intro s
      apply (measurable_sigmaMk (X := fun l => Entries k l) s.card).comp
      refine Measurable.of_eval fun j => ?_
      have hj := measurable_pi_apply (X := fun _ : Fin m => Agent n × Interval)
        (s.orderEmbOfFin rfl j)
      exact ((measurable_of_countable label).comp hj.fst).prodMk hj.snd
    have hArg : Measurable (fun z : Agent n × Entries n m => (z.2,z.1)) :=
      measurable_snd.prodMk measurable_fst
    have hz := (measurable_selected keep).comp hArg
    exact hf.comp (hz.prodMk measurable_snd)
  have hArg : Measurable (fun z : Division n × Agent n => (z.2, z.1)) :=
    measurable_snd.prodMk measurable_fst
  exact hs.comp hArg

private def extract {n : ℕ} (z : Division n × Agent n) : Division 2 :=
  select true (fun _ => 0) z.1 z.2

private def other {n : ℕ} (D : Division n) (i : Agent n) : Division n := select false id D i

private def splitOwner {n : ℕ} (i k : Agent n) (j : Agent 2) : Agent n :=
  if j = 0 then i else k

private def translate {n : ℕ} (i k : Agent n) (A : Division 2) : Division n :=
  ⟨A.1, fun j => (splitOwner i k (A.2 j).1, (A.2 j).2)⟩

private theorem measurable_translate {n : ℕ} :
    Measurable (fun z : (Agent n × Agent n) × Division 2 => translate z.1.1 z.1.2 z.2) := by
  apply Replay.measurable_prod_sigma
  intro m
  apply (measurable_sigmaMk (X := fun r => Entries n r) m).comp
  refine Measurable.of_eval fun j => ?_
  let X := (Agent n × Agent n) × Entries 2 m
  have hj : Measurable (fun z : X => z.2 j) := (measurable_pi_apply j).comp measurable_snd
  have ho : Measurable (fun z : X => splitOwner z.1.1 z.1.2 (z.2 j).1) :=
    Measurable.ite (measurableSet_eq_fun hj.fst measurable_const)
      measurable_fst.fst measurable_fst.snd
  exact ho.prodMk hj.snd

private def starts {n m : ℕ} (V : Entries n m) : Fin m → ℝ := fun j => (V j).2.1.val

private def sortEntries {n : ℕ} (D : Division n) : Division n :=
  ⟨D.1, D.2 ∘ Tuple.sort (starts D.2)⟩

private theorem measurable_sortEntries {n : ℕ} : Measurable (@sortEntries n) := by
  have hh : Measurable (fun z : Unit × Division n => sortEntries z.2) := by
    apply Replay.measurable_prod_sigma
    intro m
    apply (measurable_sigmaMk (X := fun r => Entries n r) m).comp
    refine Measurable.of_eval fun j => ?_
    let X := Unit × Entries n m
    have hp : Measurable (fun z : X => starts z.2) := by
      refine Measurable.of_eval fun k => ?_
      have hk : Measurable (fun z : X => z.2 k) := (measurable_pi_apply k).comp measurable_snd
      exact (measurable_subtype_coe : Measurable (Subtype.val : Point → ℝ)).comp hk.snd.fst
    have hl : Measurable (fun z : Entries n m × Fin m => z.1 z.2) :=
      measurable_from_prod_countable_left fun k => measurable_pi_apply k
    exact hl.comp (measurable_snd.prodMk ((FiniteSorting.measurable_tupleSortSlot j).comp hp))
  exact hh.comp ((measurable_const (a := ())).prodMk measurable_id)

private def replace {n : ℕ} (z : Division n × Agent n × Agent n × Division 2) : Division n :=
  sortEntries (append (other z.1 z.2.1) (translate z.2.1 z.2.2.1 z.2.2.2))

private theorem measurable_replace {n : ℕ} : Measurable (@replace n) := by
  let X := Division n × Agent n × Agent n × Division 2
  have hL : Measurable (fun z : X => other z.1 z.2.1) :=
    (measurable_select false id).comp (measurable_fst.prodMk measurable_snd.fst)
  have hR : Measurable (fun z : X => translate z.2.1 z.2.2.1 z.2.2.2) :=
    measurable_translate.comp ((measurable_snd.fst.prodMk measurable_snd.snd.fst).prodMk
      measurable_snd.snd.snd)
  exact measurable_sortEntries.comp (measurable_append.comp (hL.prodMk hR))

private theorem selected_iff {n m : ℕ} {V : Entries n m} {i : Agent n} {j : Fin m}
    (keep : Bool) : j ∈ selected keep V i ↔ ((V j).1 = i ↔ keep = true) := by
  simp [selected]

private theorem select_covered {n k : ℕ} (keep : Bool) (label : Agent n → Agent k)
    (D : Division n) (i : Agent n) (x : Point) :
    x ∈ covered (select keep label D i) ↔
      ∃ j : Fin D.1, j ∈ selected keep D.2 i ∧ x ∈ (D.2 j).2.points := by
  simp only [covered, mem_iUnion]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨_, (selected keep D.2 i).orderEmbOfFin_mem rfl j, hj⟩
  · rintro ⟨j, hj, hx⟩
    have h := show j ∈ range ((selected keep D.2 i).orderEmbOfFin rfl) by
      rw [Finset.range_orderEmbOfFin]
      exact hj
    obtain ⟨idx, rfl⟩ := h
    exact ⟨idx, hx⟩

private theorem select_disjoint {n k : ℕ} (keep : Bool) (label : Agent n → Agent k)
    (D : Division n) (i : Agent n) (hD : DisjointSlots D) :
    DisjointSlots (select keep label D i) := by
  let f := (selected keep D.2 i).orderEmbOfFin rfl
  intro j
  exact ⟨(hD (f j)).1, fun k hjk => (hD (f j)).2 (f k) (f.strictMono hjk)⟩

private theorem extract_covered {n : ℕ} (D : Division n) (i : Agent n) :
    covered (extract (D,i)) = D.piece i := by
  ext x
  rw [show extract (D,i) = select true (fun _ => 0) D i from rfl, select_covered]
  simp only [selected_iff, iff_true, Division.piece, mem_iUnion, mem_ite_empty]

private theorem extract_endpoints {n : ℕ} (D : Division n) (i : Agent n) :
    endpoints (extract (D,i)) ⊆ endpoints D := by
  intro x hx
  obtain ⟨j,hj⟩ := mem_endpoints.1 hx
  exact mem_endpoints.2 ⟨(selected true D.2 i).orderEmbOfFin rfl j, hj⟩

private theorem extract_sum {n : ℕ} (D : Division n) :
    (∑ i : Agent n, (extract (D,i)).1) = D.1 := by
  have hh := (Finset.card_eq_sum_card_fiberwise (f := fun j : Fin D.1 => (D.2 j).1)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  simpa [extract, select, restrictWith, selected] using hh

private theorem other_count {n : ℕ} (D : Division n) (i : Agent n) :
    (other D i).1 + (extract (D,i)).1 = D.1 := by
  classical
  have hd : Disjoint (selected false D.2 i) (selected true D.2 i) := by
    apply Finset.disjoint_left.2
    intro j h hn
    exact (by simpa [selected_iff] using h : (D.2 j).1 ≠ i)
      (by simpa [selected_iff] using hn)
  have he : selected false D.2 i ∪ selected true D.2 i = Finset.univ := by
    ext j
    by_cases h : (D.2 j).1 = i <;> simp [selected_iff,h]
  change (selected false D.2 i).card + (selected true D.2 i).card = D.1
  rw [← Finset.card_union_of_disjoint hd, he]
  simp

private theorem raw_of_subset {I J : Interval} (hI : I.1 < I.2.1)
    (hsub : I.points ⊆ J.points) : J.1 ≤ I.1 ∧ I.2.1 ≤ J.2.1 := by
  have hclosed : closure (Ioo I.1 I.2.1) ⊆ Icc J.1 J.2.1 := by
    apply closure_minimal _ isClosed_Icc
    exact fun _ h => interval_le (hsub (interior_mem h.1 h.2))
  rw [closure_Ioo hI.ne] at hclosed
  exact ⟨(hclosed ⟨le_rfl, hI.le⟩).1, (hclosed ⟨hI.le, le_rfl⟩).2⟩

private def Separated (I J : Interval) : Prop :=
  (I.2.1 ≤ J.1 ∨ J.2.1 ≤ I.1) ∧ Disjoint I.points J.points

private theorem Separated.symm {I J : Interval} (h : Separated I J) : Separated J I :=
  ⟨h.1.symm, h.2.symm⟩

private theorem separated_of_disjointSlots {n : ℕ} {D : Division n} (hD : DisjointSlots D) :
    ∀ ⦃u v : Fin D.1⦄, u ≠ v → Separated (D.2 u).2 (D.2 v).2 := by
  intro u v hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨Or.inl ((hD u).2 v h).1, ((hD u).2 v h).2⟩
  · exact ⟨Or.inr ((hD v).2 u h).1, ((hD v).2 u h).2.symm⟩

private theorem sort_append_disjoint {n : ℕ} (L R : Division n)
    (hL : DisjointSlots L) (hR : DisjointSlots R)
    (hCross : ∀ (u : Fin L.1) (v : Fin R.1), Separated (L.2 u).2 (R.2 v).2) :
    DisjointSlots (sortEntries (append L R)) := by
  let D := append L R
  let s := Tuple.sort (starts D.2)
  have hpos (u : Fin D.1) : (D.2 u).2.1 < (D.2 u).2.2.1 := by
    induction u using Fin.addCases with
    | left j =>
      change (Fin.append L.2 R.2 (Fin.castAdd R.1 j)).2.1 <
        (Fin.append L.2 R.2 (Fin.castAdd R.1 j)).2.2.1
      rw [Fin.append_left]
      exact (hL j).1
    | right j =>
      change (Fin.append L.2 R.2 (Fin.natAdd L.1 j)).2.1 <
        (Fin.append L.2 R.2 (Fin.natAdd L.1 j)).2.2.1
      rw [Fin.append_right]
      exact (hR j).1
  have hs (u v : Fin D.1) (hne : u ≠ v) : Separated (D.2 u).2 (D.2 v).2 := by
    induction u using Fin.addCases <;> induction v using Fin.addCases
    · simp only [D, append, Fin.append_left]
      exact separated_of_disjointSlots hL (fun he => hne (congrArg (Fin.castAdd _) he))
    · simp only [D, append, Fin.append_left, Fin.append_right]
      exact hCross _ _
    · simp only [D, append, Fin.append_left, Fin.append_right]
      exact (hCross _ _).symm
    · simp only [D, append, Fin.append_right]
      exact separated_of_disjointSlots hR (fun he => hne (congrArg (Fin.natAdd _) he))
  intro u
  refine ⟨hpos (s u), ?_⟩
  intro v huv
  have hsep := hs (s u) (s v) (fun he => huv.ne (s.injective he))
  have hmono : (D.2 (s u)).2.1 ≤ (D.2 (s v)).2.1 :=
    Tuple.monotone_sort (starts D.2) huv.le
  refine ⟨?_, hsep.2⟩
  rcases hsep.1 with he | he
  · exact he
  · exact ((hpos (s v)).trans_le (he.trans hmono)).false.elim

private theorem replacement_cross {n : ℕ} (D : Division n) (i k : Agent n) (A : Division 2)
    (hD : DisjointSlots D) (hA : DisjointSlots A) (hRef : Refines A (extract (D,i))) :
    ∀ (u : Fin (other D i).1) (v : Fin (translate i k A).1),
      Separated ((other D i).2 u).2 ((translate i k A).2 v).2 := by
  intro u v
  let j := (selected false D.2 i).orderEmbOfFin rfl u
  obtain ⟨w, hw⟩ := hRef.2 v
  let l := (selected true D.2 i).orderEmbOfFin rfl w
  have hj : (D.2 j).1 ≠ i := by
    simpa only [selected_iff, Bool.false_eq_true, iff_false] using
      (selected false D.2 i).orderEmbOfFin_mem rfl u
  have hl : (D.2 l).1 = i := by
    simpa only [selected_iff, iff_true] using (selected true D.2 i).orderEmbOfFin_mem rfl w
  have hne : j ≠ l := fun he => hj (he ▸ hl)
  have h := separated_of_disjointSlots hD hne
  have hsub : (A.2 v).2.points ⊆ (D.2 l).2.points := hw
  have hb := raw_of_subset (hA v).1 hsub
  change Separated (D.2 j).2 (A.2 v).2
  refine ⟨h.1.imp (fun he => he.trans hb.1) (fun he => hb.2.trans he),
    h.2.mono_right hsub⟩

private theorem range_sort {n : ℕ} (D : Division n) :
    range (sortEntries D).2 = range D.2 :=
  (Tuple.sort (starts D.2)).surjective.range_comp D.2

private theorem range_append {n : ℕ} (D E : Division n) :
    range (append D E).2 = range D.2 ∪ range E.2 := by
  ext a
  constructor
  · rintro ⟨j,rfl⟩
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · exact Or.inl ⟨k, (Fin.append_left D.2 E.2 k).symm⟩
    · exact Or.inr ⟨k, (Fin.append_right D.2 E.2 k).symm⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd E.1 j, Fin.append_left D.2 E.2 j⟩
    · exact ⟨Fin.natAdd D.1 j, Fin.append_right D.2 E.2 j⟩

private theorem other_range {n : ℕ} (D : Division n) (i : Agent n) (e : Agent n × Interval) :
    e ∈ range (other D i).2 ↔ e ∈ range D.2 ∧ e.1 ≠ i := by
  constructor
  · rintro ⟨u,rfl⟩
    let j := (selected false D.2 i).orderEmbOfFin rfl u
    refine ⟨⟨j,rfl⟩, ?_⟩
    change (D.2 j).1 ≠ i
    simpa only [selected_iff, Bool.false_eq_true, iff_false] using
      (selected false D.2 i).orderEmbOfFin_mem rfl u
  · rintro ⟨⟨j,rfl⟩,hn⟩
    have hj : j ∈ range ((selected false D.2 i).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin, Finset.mem_coe]
      simpa only [selected_iff, Bool.false_eq_true, iff_false] using hn
    obtain ⟨u,rfl⟩ := hj
    exact ⟨u,rfl⟩

private theorem piece_iff_range {n : ℕ} (D : Division n) (i : Agent n) (x : Point) :
    x ∈ D.piece i ↔ ∃ J : Interval, (i,J) ∈ range D.2 ∧ x ∈ J.points := by
  simp only [Division.piece, mem_iUnion, mem_ite_empty, mem_range]
  constructor
  · rintro ⟨j,hj,hx⟩
    exact ⟨_, ⟨j,Prod.ext hj rfl⟩,hx⟩
  · rintro ⟨J,⟨j,hj⟩,hx⟩
    exact ⟨j,congrArg Prod.fst hj, (congrArg Prod.snd hj).symm ▸ hx⟩

private theorem covered_iff_range {n : ℕ} (D : Division n) (x : Point) :
    x ∈ covered D ↔ ∃ e : Agent n × Interval, e ∈ range D.2 ∧ x ∈ e.2.points := by
  simp only [covered, mem_iUnion, mem_range]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨_, ⟨j,rfl⟩, hj⟩
  · rintro ⟨_,⟨j,rfl⟩,hj⟩
    exact ⟨j,hj⟩

private theorem splitOwner_zero {n : ℕ} (i k : Agent n) : splitOwner i k 0 = i := by
  simp [splitOwner]

private theorem splitOwner_one {n : ℕ} (i k : Agent n) : splitOwner i k 1 = k := by
  simp [splitOwner]

private theorem replacement_range {n : ℕ} (D : Division n) (i k : Agent n)
    (A : Division 2) (e : Agent n × Interval) :
    e ∈ range (replace (D,i,k,A)).2 ↔ (e ∈ range D.2 ∧ e.1 ≠ i) ∨
      (∃ j : Fin A.1, (splitOwner i k (A.2 j).1, (A.2 j).2) = e) := by
  change e ∈ range (sortEntries (append (other D i) (translate i k A))).2 ↔ _
  rw [range_sort, range_append, mem_union, other_range]
  rfl

private theorem covered_replace {n : ℕ} (D : Division n) (i k : Agent n)
    (A : Division 2) (hRef : Refines A (extract (D,i))) :
    covered (replace (D,i,k,A)) = covered D := by
  ext x
  rw [covered_iff_range, covered_iff_range]
  constructor
  · rintro ⟨e,he,hx⟩
    rcases (replacement_range D i k A e).1 he with ⟨h, _⟩ | ⟨j,rfl⟩
    · exact ⟨e,h,hx⟩
    · obtain ⟨l,hl⟩ := hRef.2 j
      let q := (selected true D.2 i).orderEmbOfFin rfl l
      exact ⟨D.2 q, ⟨q,rfl⟩, hl hx⟩
  · rintro ⟨e,he,hx⟩
    by_cases h : e.1=i
    · have hp : x ∈ D.piece i :=
        (piece_iff_range D i x).2 ⟨e.2, by simpa [h.symm] using he, hx⟩
      rw [← extract_covered D i, ← hRef.1, covered_iff_range] at hp
      obtain ⟨_,⟨j,rfl⟩,hj⟩ := hp
      exact ⟨(splitOwner i k (A.2 j).1, (A.2 j).2),
        (replacement_range D i k A _).2 (Or.inr ⟨j,rfl⟩),hj⟩
    · exact ⟨e,(replacement_range D i k A e).2 (Or.inl ⟨he,h⟩),hx⟩

private theorem replacement_refines {n : ℕ} (D : Division n) (i k : Agent n)
    (A : Division 2) (hRef : Refines A (extract (D,i))) :
    Refines (replace (D,i,k,A)) D := by
  refine ⟨covered_replace D i k A hRef, ?_⟩
  intro j
  rcases (replacement_range D i k A _).1 (mem_range_self j) with ⟨⟨q,hq⟩,_⟩ | ⟨q,hq⟩
  · exact ⟨q, hq ▸ subset_rfl⟩
  · obtain ⟨u,hu⟩ := hRef.2 q
    refine ⟨(selected true D.2 i).orderEmbOfFin rfl u, ?_⟩
    rw [← hq]
    exact hu

private theorem replacement_endpoints {n : ℕ} (D : Division n) (i k : Agent n)
    (A : Division 2) : endpoints (replace (D,i,k,A)) ⊆ endpoints D ∪ endpoints A := by
  intro x hx
  obtain ⟨j,hj⟩ := mem_endpoints.1 hx
  rcases (replacement_range D i k A _).1 (mem_range_self j) with ⟨⟨u,hu⟩,_⟩ | ⟨u,hu⟩
  · exact Finset.mem_union_left _ (mem_endpoints.2 ⟨u, by rwa [hu]⟩)
  · exact Finset.mem_union_right _ (mem_endpoints.2 ⟨u, by simpa [← hu] using hj⟩)

private theorem replacement_piece {n : ℕ} (D : Division n) (i k : Agent n)
    (A : Division 2) (j : Agent n) :
    (replace (D,i,k,A)).piece j =
      (if j=i then ∅ else D.piece j) ∪
        (if j=i then A.piece 0 else ∅) ∪ (if j=k then A.piece 1 else ∅) := by
  ext x
  rw [piece_iff_range]
  simp only [replacement_range, mem_union, mem_ite_empty, mem_empty_ite]
  have hD := piece_iff_range D j x
  have h₀ := piece_iff_range A 0 x
  have h₁ := piece_iff_range A 1 x
  constructor
  · rintro ⟨J, (⟨h,hn⟩ | ⟨u,hu⟩), hx⟩
    · exact Or.inl (Or.inl ⟨hn,hD.2 ⟨J,h,hx⟩⟩)
    · have hJ : (A.2 u).2 = J := congrArg Prod.snd hu
      have hOwner : splitOwner i k (A.2 u).1 = j := congrArg Prod.fst hu
      have hm : x ∈ (A.2 u).2.points := hJ ▸ hx
      obtain he | he : (A.2 u).1 = 0 ∨ (A.2 u).1 = 1 := by
        have hlt := (A.2 u).1.isLt
        by_cases hz : (A.2 u).1.val = 0
        · exact Or.inl (Fin.ext hz)
        · exact Or.inr (Fin.ext (by change (A.2 u).1.val = 1; omega))
      · rw [he, splitOwner_zero] at hOwner
        exact Or.inl (Or.inr ⟨hOwner.symm, h₀.2 ⟨_,⟨u,Prod.ext he rfl⟩,hm⟩⟩)
      · rw [he, splitOwner_one] at hOwner
        exact Or.inr ⟨hOwner.symm, h₁.2 ⟨_,⟨u,Prod.ext he rfl⟩,hm⟩⟩
  · rintro ((⟨hn,h⟩ | ⟨he,h⟩) | ⟨he,h⟩)
    · obtain ⟨J,hJ,hx⟩ := hD.1 h
      exact ⟨J,Or.inl ⟨hJ,hn⟩,hx⟩
    · subst j
      obtain ⟨J,⟨u,hu⟩,hx⟩ := h₀.1 h
      have hO := congrArg Prod.fst hu
      have hJ : (A.2 u).2 = J := congrArg Prod.snd hu
      exact ⟨J, Or.inr ⟨u, Prod.ext (by rw [hO, splitOwner_zero]) hJ⟩, hx⟩
    · subst j
      obtain ⟨J,⟨u,hu⟩,hx⟩ := h₁.1 h
      have hO := congrArg Prod.fst hu
      have hJ : (A.2 u).2 = J := congrArg Prod.snd hu
      exact ⟨J, Or.inr ⟨u, Prod.ext (by rw [hO, splitOwner_one]) hJ⟩, hx⟩

private theorem entry_injective {n : ℕ} {D : Division n} (hD : DisjointSlots D) :
    Function.Injective D.2 := by
  intro u v h
  rcases lt_trichotomy u v with hlt | he | hgt
  · exact ((hD u).1.trans_le (h ▸ ((hD u).2 v hlt).1)).false.elim
  · exact he
  · exact ((hD v).1.trans_le (h ▸ ((hD v).2 u hgt).1)).false.elim

private theorem replacement_old_count {n : ℕ} (D : Division n) (i k : Agent n)
    (A : Division 2) (hD : DisjointSlots D) (hB : DisjointSlots (replace (D,i,k,A)))
    (j : Agent n) (hi : j ≠ i) (hk : j ≠ k) :
    (extract (replace (D,i,k,A),j)).1 = (extract (D,j)).1 := by
  let B := replace (D,i,k,A)
  have hset : (selected true B.2 j).image B.2 = (selected true D.2 j).image D.2 := by
    ext e
    have hchar (U : Division n) :
        e ∈ (selected true U.2 j).image U.2 ↔ e ∈ range U.2 ∧ e.1 = j := by
      simp only [Finset.mem_image, selected_iff, iff_true, mem_range]
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact ⟨⟨u,rfl⟩,hu⟩
      · rintro ⟨⟨u,rfl⟩,hu⟩
        exact ⟨u,hu,rfl⟩
    rw [hchar, hchar]
    constructor
    · rintro ⟨he,hj⟩
      rcases (replacement_range D i k A e).1 he with ⟨h,_⟩ | ⟨u,hu⟩
      · exact ⟨h,hj⟩
      · have h := (congrArg Prod.fst hu).trans hj
        by_cases h0 : (A.2 u).1 = 0
        · exact (hi (by simpa [splitOwner,h0] using h.symm)).elim
        · exact (hk (by simpa [splitOwner,h0] using h.symm)).elim
    · rintro ⟨he,hj⟩
      exact ⟨(replacement_range D i k A e).2 (Or.inl ⟨he,fun h => hi (hj.symm.trans h)⟩),hj⟩
  have hc := congrArg Finset.card hset
  rw [Finset.card_image_of_injective _ (entry_injective hB),
    Finset.card_image_of_injective _ (entry_injective hD)] at hc
  exact hc

theorem ownerReplacement (n : ℕ) :
    ∃ extract : Division n × Agent n → Division 2,
      ∃ replace : Division n × Agent n × Agent n × Division 2 → Division n,
      Measurable extract ∧ Measurable replace ∧
      (∀ (D : Division n) i, DisjointSlots D →
        DisjointSlots (extract (D,i)) ∧ covered (extract (D,i)) = D.piece i ∧
          endpoints (extract (D,i)) ⊆ endpoints D) ∧
      (∀ D : Division n, (∑ i : Agent n, (extract (D,i)).1) = D.1) ∧
      ∀ (D : Division n) (i k : Agent n) (A : Division 2),
        i ≠ k → DisjointSlots D → DisjointSlots A → Refines A (extract (D,i)) →
        let B := replace (D,i,k,A)
        DisjointSlots B ∧ Refines B D ∧
          B.1 + (extract (D,i)).1 = D.1 + A.1 ∧
          endpoints B ⊆ endpoints D ∪ endpoints A ∧
          B.piece i = A.piece 0 ∧ B.piece k = D.piece k ∪ A.piece 1 ∧
          Disjoint (D.piece k) (A.piece 1) ∧
          ∀ j, j ≠ i → j ≠ k → B.piece j = D.piece j ∧ (extract (B,j)).1 = (extract (D,j)).1 := by
  refine ⟨extract, replace, measurable_select true (fun _ => 0), measurable_replace,
    fun D i hD => ⟨select_disjoint true (fun _ => 0) D i hD, extract_covered D i,
      extract_endpoints D i⟩, extract_sum, ?_⟩
  intro D i k A hne hD hA hRef
  have hB : DisjointSlots (replace (D,i,k,A)) :=
    sort_append_disjoint (other D i) (translate i k A)
      (select_disjoint false id D i hD) hA (replacement_cross D i k A hD hA hRef)
  refine ⟨hB, replacement_refines D i k A hRef, ?_, replacement_endpoints D i k A,
    by simp [replacement_piece, hne], by simp [replacement_piece, hne.symm], ?_,
    fun j hi hk => ⟨by simp [replacement_piece D i k A j,hi,hk],
      replacement_old_count D i k A hD hB j hi hk⟩⟩
  · have hcount := other_count D i
    change ((other D i).1 + A.1) + (extract (D,i)).1 = D.1 + A.1
    omega
  · apply disjoint_left.2
    intro x hx hxa
    have hxi : x ∈ D.piece i := by
      rw [← extract_covered D i, ← hRef.1]
      exact piece_subset_covered A 1 hxa
    obtain ⟨j,hj,hxj⟩ := (by simpa only [Division.piece, mem_iUnion, mem_ite_empty] using hxi :
      ∃ j : Fin D.1, (D.2 j).1 = i ∧ x ∈ (D.2 j).2.points)
    obtain ⟨l,hl,hxl⟩ := (by simpa only [Division.piece, mem_iUnion, mem_ite_empty] using hx :
      ∃ l : Fin D.1, (D.2 l).1 = k ∧ x ∈ (D.2 l).2.points)
    have hneq : j ≠ l := fun he => hne (hj.symm.trans (he ▸ hl))
    exact disjoint_left.1 (pairwiseDisjoint_slots hD hneq) hxj hxl

private abbrev normalize {n : ℕ} (I : Interval) (D : Division n) : Division n :=
  ⟨D.1, fun j => ((D.2 j).1, (D.2 j).2.1, (D.2 j).2.2.1,
    if j.val = 0 then I.2.2.1 else true, if j.val + 1 = D.1 then I.2.2.2 else false)⟩

private theorem measurable_normalize {n : ℕ} :
    Measurable (fun z : Interval × Division n => normalize z.1 z.2) := by
  apply Replay.measurable_prod_sigma
  intro m
  apply (measurable_sigmaMk (X := fun l => Entries n l) m).comp
  refine Measurable.of_eval fun j => ?_
  let X := Interval × Entries n m
  have h := (measurable_pi_apply (X := fun _ : Fin m => Agent n × Interval) j).comp
    (measurable_snd : Measurable (Prod.snd : X → _))
  have hL : Measurable (fun z : X => if j.val = 0 then z.1.2.2.1 else true) := by
    split_ifs
    · exact measurable_fst.snd.snd.fst
    · exact measurable_const
  have hR : Measurable (fun z : X => if j.val + 1 = m then z.1.2.2.2 else false) := by
    split_ifs
    · exact measurable_fst.snd.snd.snd
    · exact measurable_const
  exact h.fst.prodMk (h.snd.fst.prodMk (h.snd.snd.fst.prodMk (hL.prodMk hR)))

private theorem raw_within {n : ℕ} {I : Interval} {D : Division n}
    (hD : DisjointSlots D) (hC : covered D = I.points) (j : Fin D.1) :
    I.1 ≤ (D.2 j).2.1 ∧ (D.2 j).2.2.1 ≤ I.2.1 := by
  apply raw_of_subset (hD j).1
  intro x hx
  rw [← hC]
  exact mem_iUnion.2 ⟨j, hx⟩

private theorem slots_start_mono {n : ℕ} {D : Division n} (hD : DisjointSlots D) :
    StrictMono (fun j : Fin D.1 => (D.2 j).2.1) :=
  fun j k h => (hD j).1.trans_le ((hD j).2 k h).1

private theorem slots_end_mono {n : ℕ} {D : Division n} (hD : DisjointSlots D) :
    StrictMono (fun j : Fin D.1 => (D.2 j).2.2.1) :=
  fun j k h => ((hD j).2 k h).1.trans_lt (hD k).1

private def chainCuts {n : ℕ} (I : Interval) (D : Division n)
    (j : Fin (D.1 + 1)) : Point :=
  if h : j.val < D.1 then (D.2 ⟨j.val,h⟩).2.1 else I.2.1

private theorem ordered_chain {n : ℕ} {I : Interval} {D : Division n}
    (hI : I.1 < I.2.1) (hD : DisjointSlots D) (hC : covered D = I.points) :
    let c := chainCuts I D
    StrictMono c ∧ c 0 = I.1 ∧ c (Fin.last D.1) = I.2.1 ∧
    ∀ j : Fin D.1, (D.2 j).2.1 = c j.castSucc ∧ (D.2 j).2.2.1 = c j.succ := by
  let c := chainCuts I D
  have hp : 0 < D.1 := by
    obtain ⟨x, hxL, hxR⟩ := exists_between hI
    have hx : x ∈ covered D := hC.symm ▸ interior_mem hxL hxR
    obtain ⟨j, _⟩ := mem_iUnion.1 hx
    exact Nat.zero_lt_of_lt j.isLt
  have hleft (j : Fin D.1) : c j.castSucc = (D.2 j).2.1 := by
    simp [c, chainCuts, j.isLt]
  have hlast : c (Fin.last D.1) = I.2.1 := by simp [c, chainCuts]
  have hnext (j : Fin D.1) (hj : j.val + 1 < D.1) :
      (D.2 j).2.2.1 = (D.2 ⟨j.val+1,hj⟩).2.1 := by
    let k : Fin D.1 := ⟨j.val+1,hj⟩
    have hlt : j < k := Nat.lt_succ_self _
    apply le_antisymm ((hD j).2 k hlt).1
    by_contra! hFail
    obtain ⟨x, hxL, hxR⟩ := exists_between hFail
    have hx : x ∈ covered D := by
      rw [hC]
      apply interior_mem
      · exact ((raw_within hD hC j).1.trans (hD j).1.le).trans_lt hxL
      · exact hxR.trans_le ((hD k).1.le.trans (raw_within hD hC k).2)
    obtain ⟨u, hu⟩ := mem_iUnion.1 hx
    have hb := interval_le hu
    rcases le_or_gt u j with h | h
    · exact hxL.not_ge (hb.2.trans ((slots_end_mono hD).monotone h))
    · have hk : k ≤ u := Nat.succ_le_of_lt h
      exact hxR.not_ge (((slots_start_mono hD).monotone hk).trans hb.1)
  have hright (j : Fin D.1) : (D.2 j).2.2.1 = c j.succ := by
    by_cases hj : j.val + 1 < D.1
    · exact (hnext j hj).trans (by simp [c, chainCuts, hj])
    · have hjlast : j.val + 1 = D.1 := by have := j.isLt; omega
      have he : j.succ = Fin.last D.1 := Fin.ext hjlast
      rw [he, hlast]
      apply le_antisymm (raw_within hD hC j).2
      by_contra! hFail
      obtain ⟨x, hxL, hxR⟩ := exists_between hFail
      have hx : x ∈ covered D := by
        rw [hC]
        exact interior_mem (((raw_within hD hC j).1.trans (hD j).1.le).trans_lt hxL) hxR
      obtain ⟨u, hu⟩ := mem_iUnion.1 hx
      have hle : u ≤ j := by
        have := u.isLt
        change u.val ≤ j.val
        omega
      exact hxL.not_ge ((interval_le hu).2.trans ((slots_end_mono hD).monotone hle))
  have hzero : c 0 = I.1 := by
    let j : Fin D.1 := ⟨0,hp⟩
    have he : (0 : Fin (D.1+1)) = j.castSucc := Fin.ext rfl
    rw [he, hleft]
    apply le_antisymm _ (raw_within hD hC j).1
    by_contra! hFail
    obtain ⟨x, hxL, hxR⟩ := exists_between hFail
    have hx : x ∈ covered D := by
      rw [hC]
      exact interior_mem hxL (hxR.trans_le ((hD j).1.le.trans (raw_within hD hC j).2))
    obtain ⟨u, hu⟩ := mem_iUnion.1 hx
    have hle : j ≤ u := Nat.zero_le _
    exact hxR.not_ge (((slots_start_mono hD).monotone hle).trans (interval_le hu).1)
  refine ⟨?_, hzero, hlast, fun j => ⟨(hleft j).symm, hright j⟩⟩
  intro u v huv
  have hu : u.val < D.1 := v.isLt |> fun hv => by omega
  by_cases hv : v.val < D.1
  · simp only [chainCuts, dite_eq_left hu, dite_eq_left hv]
    exact slots_start_mono hD huv
  · simp only [chainCuts, dite_eq_left hu, dite_eq_right hv]
    exact (hD ⟨u.val,hu⟩).1.trans_le (raw_within hD hC ⟨u.val,hu⟩).2

private theorem normalize_canonical {n : ℕ} {I : Interval} {D : Division n}
    (hI : I.1 < I.2.1) (hD : DisjointSlots D) (hC : covered D = I.points) :
    CanonicalOn I (normalize I D) := by
  obtain ⟨hc, hz, hl, hcols⟩ := ordered_chain hI hD hC
  let c := chainCuts I D
  change StrictMono c at hc
  change c 0 = I.1 at hz
  change c (Fin.last D.1) = I.2.1 at hl
  change ∀ j : Fin D.1, (D.2 j).2.1 = c j.castSucc ∧ (D.2 j).2.2.1 = c j.succ at hcols
  refine ⟨c, hc, hz, hl, fun j => ?_⟩
  change Fin D.1 at j
  let a := (D.2 j).2.1
  let b := (D.2 j).2.2.1
  have ha := (raw_within hD hC j).1
  have hb := (raw_within hD hC j).2
  have hab := (hD j).1
  have hL : j.val = 0 ↔ a = I.1 := by
    rw [show a = c j.castSucc from (hcols j).1, ← hz, hc.injective.eq_iff, Fin.ext_iff]
    rfl
  have hR : j.val + 1 = D.1 ↔ b = I.2.1 := by
    rw [show b = c j.succ from (hcols j).2, ← hl, hc.injective.eq_iff, Fin.ext_iff]
    rfl
  change Interval.points (a,b, if j.val=0 then I.2.2.1 else true,
    if j.val+1=D.1 then I.2.2.2 else false) =
      slot I (c j.castSucc) (c j.succ) (j.val+1=D.1)
  rw [← (hcols j).1, ← (hcols j).2]
  ext x
  by_cases h0 : j.val=0 <;> by_cases h1 : j.val+1=D.1
  all_goals
    cases hLeft : I.2.2.1 <;> cases hRight : I.2.2.2 <;>
      simp [Interval.points, slot, h0, h1, hLeft, hRight] <;> grind

private theorem normalize_piece_ae {n : ℕ} (I : Interval) (D : Division n) (μ : CakeMeasure)
    (i : Agent n) : (normalize I D).piece i =ᵐ[μ.measure] D.piece i := by
  filter_upwards [(endpoints D).finite_toSet.countable.ae_notMem μ.measure] with x hx
  apply propext
  have hpoints (j : Fin D.1) : x ∈ ((normalize I D).2 j).2.points ↔
      x ∈ (D.2 j).2.points := by
    have ha : x ≠ (D.2 j).2.1 := fun h => hx (mem_endpoints.2 ⟨j, Or.inl h⟩)
    have hb : x ≠ (D.2 j).2.2.1 := fun h => hx (mem_endpoints.2 ⟨j, Or.inr h⟩)
    constructor
    · intro h
      have hraw := interval_le h
      exact interior_mem (lt_of_le_of_ne hraw.1 ha.symm) (lt_of_le_of_ne hraw.2 hb)
    · intro h
      have hraw := interval_le h
      exact interior_mem (lt_of_le_of_ne hraw.1 ha.symm) (lt_of_le_of_ne hraw.2 hb)
  simp only [Division.piece, mem_iUnion, mem_ite_empty]
  exact exists_congr (fun j => and_congr_right (fun _ => hpoints j))

private theorem normalize_empty {n : ℕ} (I : Interval) (D : Division n) (hD : DisjointSlots D)
    (i : Agent n) (h : D.piece i = ∅) : (normalize I D).piece i = ∅ := by
  apply eq_empty_iff_forall_notMem.2
  intro x hx
  obtain ⟨j,hLabel,_⟩ := (show ∃ j : Fin D.1, (D.2 j).1 = i ∧
    x ∈ ((normalize I D).2 j).2.points by simpa only [Division.piece, mem_iUnion, mem_ite_empty]
      using hx)
  obtain ⟨y, hyL, hyR⟩ := exists_between (hD j).1
  have hy : y ∈ D.piece i := by
    simp only [Division.piece, mem_iUnion, mem_ite_empty]
    exact ⟨j, hLabel, interior_mem hyL hyR⟩
  rw [h] at hy
  exact hy

theorem normalizeFlags (n : ℕ) :
    ∃ render : Interval × Division n → Division n, Measurable render ∧
      ∀ (I : Interval) (D : Division n), I.1 < I.2.1 → DisjointSlots D → covered D = I.points →
        let R := render (I,D)
        CanonicalOn I R ∧ R.1 = D.1 ∧ endpoints R = endpoints D ∧
        (∀ (μ : CakeMeasure) i, R.piece i =ᵐ[μ.measure] D.piece i) ∧
        (∀ i, D.piece i = ∅ → R.piece i = ∅) := by
  refine ⟨fun z => normalize z.1 z.2, measurable_normalize, ?_⟩
  intro I D hI hD hC
  refine ⟨normalize_canonical hI hD hC, rfl, ?_, normalize_piece_ae I D,
    normalize_empty I D hD⟩
  ext x
  rw [mem_endpoints, mem_endpoints]


end FairDivision.Cake.SlotReplacement
