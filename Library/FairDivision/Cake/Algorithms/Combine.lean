import FairDivision.Cake.Algorithms.WeightedTwo
import FairDivision.Cake.Geometry.DivisionGeometry
import FairDivision.Cake.Algorithms.ZeroTotals
import FairDivision.Cake.Geometry.SlotRefinement
import FairDivision.Cake.Geometry.SlotReplacement
import FairDivision.Cake.Protocol.FiniteCalls

/-! # Weighted combinations of two interval divisions -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

noncomputable section

namespace FairDivision.Cake

open MeasureTheory Set

structure ProtocolFamily (k : ℕ) (Input : Type*) [MeasurableSpace Input] where
  protocol : Input → Protocol k
  measurable_next : Calls.MeasurableFamily protocol

def InteriorBoundary {k : ℕ} (D : Division k) (x : Point) : Prop :=
  (0 : ℝ) < x.val ∧ x.val < 1 ∧ ∃ i, x ∈ frontier (D.piece i)

def Mixes {n : ℕ} (kind : Kind) (P Q : Division n) (lam : ℝ)
    (profile : Profile n) (A : Division n) : Prop :=
  ∀ i, WeightedTwo.ShareAllowed kind ((profile i).measure.real (A.piece i))
    (lam * (profile i).measure.real (P.piece i) + (1 - lam) * (profile i).measure.real (Q.piece i))

structure MixFamily (kind : Kind) (ζ Cq : ℝ) where
  call : ∀ k, ProtocolFamily k (Division k × Division k × ℝ)
  spec : ∀ k (P Q : Division k) (ratio : ℝ) (μ : Profile k),
    P.Complete → Q.Complete → Normalized μ → 0 < ratio → ratio < 1 → ζ ≤ ratio → ratio ≤ 1 - ζ →
    CallSpec ((call k).protocol (P, Q, ratio)) μ (ENNReal.ofReal (Cq * (P.1 + Q.1))) fun h D =>
      D.1 ≤ 7 * (P.1 + Q.1) ∧ Mixes kind P Q ratio μ D ∧
      ∀ x, InteriorBoundary D x → InteriorBoundary P x ∨ InteriorBoundary Q x ∨ h.HasCut x

namespace Combine

open WeightedTwo (FreshCuts)
open FairDivision.Cake.DivisionGeometry (endpoints)

private theorem interval_frontier_mem {I : Interval} {x : Point} (hx : x ∈ frontier I.points) :
    x = I.1 ∨ x = I.2.1 := by
  have hClose : closure I.points ⊆ Icc I.1 I.2.1 := by
    apply closure_minimal _ isClosed_Icc
    intro y hy
    cases hL : I.2.2.1 <;> cases hR : I.2.2.2 <;>
      simp [Interval.points, hL, hR] at hy
    all_goals exact ⟨by first | exact hy.1 | exact hy.1.le,
      by first | exact hy.2 | exact hy.2.le⟩
  have hInt : Ioo I.1 I.2.1 ⊆ interior I.points := by
    apply interior_maximal _ isOpen_Ioo
    intro y hy
    cases hL : I.2.2.1 <;> cases hR : I.2.2.2 <;>
      simp [Interval.points, hL, hR, hy.1, hy.2, hy.1.le, hy.2.le]
  obtain ⟨hC, hI⟩ := hx
  have hLe := hClose hC
  by_contra! hn
  exact hI (hInt ⟨lt_of_le_of_ne hLe.1 hn.1.symm, lt_of_le_of_ne hLe.2 hn.2⟩)

theorem frontier_piece_mem_endpoints {n : ℕ} (D : Division n) (i : Agent n) {x : Point}
    (hx : x ∈ frontier (D.piece i)) : x ∈ endpoints D := by
  let S (j : Fin D.1) := if (D.2 j).1 = i then (D.2 j).2.points else ∅
  have hD : D.piece i = ⋃ j ∈ Finset.univ, S j := by
    simp [Division.piece, S]
  rw [hD] at hx
  obtain ⟨j, hj⟩ := mem_iUnion.1 (Finset.frontier_biUnion_subset Finset.univ S hx)
  obtain ⟨_, hy⟩ := mem_iUnion.1 hj
  by_cases he : (D.2 j).1 = i
  · have ho : x ∈ frontier ((D.2 j).2.points) := by simpa [S, he] using hy
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, by simpa using interval_frontier_mem ho⟩
  · simp [S, he] at hy

open CanonicalCuts (CanonicalOn slot)
open Concatenation (DisjointSlots Owns covered)
open scoped BigOperators ENNReal

private abbrev Entries (n m : ℕ) := Fin m → Agent n × Interval

private def rawEnds {n m : ℕ} (V : Entries n m) : Fin (m + m) → Point :=
  Fin.append (fun j => (V j).2.1) (fun j => (V j).2.2.1)

private theorem rawEnds_range {n : ℕ} (D : Division n) :
    range (rawEnds D.2) = (↑(endpoints D) : Set Point) := by
  ext x
  simp only [mem_range, Finset.mem_coe, endpoints, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact ⟨j, Or.inl (Fin.append_left _ _ _)⟩
    · exact ⟨j, Or.inr (Fin.append_right _ _ _)⟩
  · rintro ⟨j, hj | hj⟩
    · exact ⟨Fin.castAdd D.1 j, (Fin.append_left _ _ _).trans hj.symm⟩
    · exact ⟨Fin.natAdd D.1 j, (Fin.append_right _ _ _).trans hj.symm⟩

private theorem measurable_rawEnds {n m : ℕ} : Measurable (@rawEnds n m) := by
  refine Measurable.of_eval (Fin.addCases (fun j => ?_) (fun j => ?_))
  · simpa only [rawEnds, Fin.append_left] using
      ((measurable_pi_apply (X := fun _ : Fin m => Agent n × Interval) j).snd.fst)
  · simpa only [rawEnds, Fin.append_right] using
      ((measurable_pi_apply (X := fun _ : Fin m => Agent n × Interval) j).snd.snd.fst)

private def allEnds {n p q : ℕ} (P : Entries n p) (Q : Entries n q) :
    Fin ((p+p)+(q+q)) → Point :=
  Fin.append (rawEnds P) (rawEnds Q)

private theorem allEnds_range {n : ℕ} (P Q : Division n) :
    range (allEnds P.2 Q.2) = (↑(endpoints P ∪ endpoints Q) : Set Point) := by
  have h : range (allEnds P.2 Q.2) = range (rawEnds P.2) ∪ range (rawEnds Q.2) := by
    ext x
    simp only [mem_range, mem_union]
    constructor
    · rintro ⟨j, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · exact Or.inl ⟨i, (Fin.append_left _ _ _).symm⟩
      · exact Or.inr ⟨i, (Fin.append_right _ _ _).symm⟩
    · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
      · exact ⟨Fin.castAdd _ j, (Fin.append_left _ _ _).trans hj⟩
      · exact ⟨Fin.natAdd _ j, (Fin.append_right _ _ _).trans hj⟩
  rw [h, rawEnds_range, rawEnds_range, Finset.coe_union]

private theorem measurable_allEnds {n p q : ℕ} :
    Measurable (fun z : Entries n p × Entries n q => allEnds z.1 z.2) := by
  have hp : Measurable (fun z : Entries n p × Entries n q => rawEnds z.1) :=
    measurable_rawEnds.comp measurable_fst
  have hq : Measurable (fun z : Entries n p × Entries n q => rawEnds z.2) :=
    measurable_rawEnds.comp measurable_snd
  refine Measurable.of_eval (Fin.addCases (fun i => ?_) (fun j => ?_))
  · simpa only [allEnds, Fin.append_left, Function.comp_def] using
      (measurable_pi_apply (X := fun _ : Fin (p+p) => Point) i).comp hp
  · simpa only [allEnds, Fin.append_right, Function.comp_def] using
      (measurable_pi_apply (X := fun _ : Fin (q+q) => Point) j).comp hq

private def refine {n : ℕ} (default : Agent n) (I : Interval) (P Q : Division n) : Division n :=
  CanonicalCuts.render I (allEnds P.2 Q.2) (fun _ => default)

private theorem measurable_refine_fixed {n p q : ℕ} (default : Agent n) :
    Measurable (fun z : Interval × (Entries n p × Entries n q) => refine default z.1
      ⟨p,z.2.1⟩ ⟨q,z.2.2⟩) := by
  have hb : Measurable (fun _ : Unit × Point => default) := measurable_const
  have hs : Measurable (fun z : Interval × (Entries n p × Entries n q) =>
      (z.1, allEnds z.2.1 z.2.2, ())) :=
    measurable_fst.prodMk ((measurable_allEnds.comp measurable_snd).prodMk measurable_const)
  exact (CanonicalCuts.measurable_render (d := ((p+p)+(q+q)))
    (fun _ : Unit × Point => default) hb).comp hs

private theorem measurable_refine {n : ℕ} (default : Agent n) :
    Measurable (fun z : Interval × Division n × Division n => refine default z.1 z.2.1 z.2.2) := by
  have h : Measurable (fun z : (Interval × Division n) × Division n =>
      refine default z.1.1 z.2 z.1.2) := by
    apply Replay.measurable_prod_sigma
    intro p
    have h₂ : Measurable (fun z : (Interval × Entries n p) × Division n =>
        refine default z.1.1 ⟨p,z.1.2⟩ z.2) := by
      apply Replay.measurable_prod_sigma
      intro q
      have hp : Measurable (fun z : (Interval × Entries n p) × Entries n q =>
          (z.1.1, z.1.2, z.2)) :=
        measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
      have h := (measurable_refine_fixed (p := p) (q := q) default).comp hp
      change Measurable (fun z : (Interval × Entries n p) × Entries n q =>
        refine default z.1.1 ⟨p,z.1.2⟩ ⟨q,z.2⟩) at h ⊢
      exact h
    have hp : Measurable (fun z : (Interval × Division n) × Entries n p =>
        ((z.1.1, z.2), z.1.2)) :=
      (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
    have h₃ := h₂.comp hp
    change Measurable (fun z : (Interval × Division n) × Entries n p =>
      refine default z.1.1 ⟨p,z.2⟩ z.1.2) at h₃ ⊢
    exact h₃
  have hs : Measurable (fun z : Interval × Division n × Division n => ((z.1,z.2.2), z.2.1)) :=
    (measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst
  exact h.comp hs

open SlotRefinement

private theorem canonical_count_pos {n : ℕ} {I : Interval} {D : Division n}
    (hI : I.1 < I.2.1) (c : Fin (D.1+1) → Point) (hL : c 0 = I.1)
    (hR : c (Fin.last D.1) = I.2.1) : 0 < D.1 := by
  by_contra! he
  have hf : (0 : Fin (D.1+1)) = Fin.last D.1 := Fin.ext (by simp; omega)
  exact hI.ne (hL.symm.trans ((congrArg c hf).trans hR))

private theorem endpoint_image {n : ℕ} {D : Division n} (hp : 0 < D.1)
    (c : Fin (D.1+1) → Point)
    (hraw : ∀ j : Fin D.1, (D.2 j).2.1 = c j.castSucc ∧ (D.2 j).2.2.1 = c j.succ) :
    endpoints D = Finset.univ.image c := by
  ext x
  rw [mem_endpoints, Finset.mem_image]
  constructor
  · rintro ⟨j,h|h⟩
    · exact ⟨j.castSucc, Finset.mem_univ _, (h.trans (hraw j).1).symm⟩
    · exact ⟨j.succ, Finset.mem_univ _, (h.trans (hraw j).2).symm⟩
  · rintro ⟨j,_,rfl⟩
    refine Fin.lastCases ?_ (fun k => ⟨k, Or.inl (hraw k).1.symm⟩) j
    let k : Fin D.1 := ⟨D.1-1, by omega⟩
    have hk : k.succ = Fin.last D.1 := Fin.ext (by change D.1-1+1=D.1; omega)
    exact ⟨k, Or.inr (hk ▸ (hraw k).2.symm)⟩

private theorem endpoint_count_of_image {n : ℕ} {D : Division n}
    (c : Fin (D.1+1) → Point) (hc : StrictMono c) (he : endpoints D = Finset.univ.image c) :
    (endpoints D).card = D.1 + 1 := by
  rw [he, Finset.card_image_of_injective _ hc.injective]
  simp

private theorem localPatches {n : ℕ} {I : Interval} {D R : Division n}
    (hI : I.1 < I.2.1)
    (d : Fin (D.1+1) → Point) (hd : StrictMono d) (hdL : d 0 = I.1)
    (hdR : d (Fin.last D.1) = I.2.1)
    (hdSlot : ∀ j : Fin D.1, (D.2 j).2.points =
      slot I (d j.castSucc) (d j.succ) (j.val+1=D.1))
    (r : Fin (R.1+1) → Point) (hr : StrictMono r) (hrL : r 0 = I.1)
    (hrR : r (Fin.last R.1) = I.2.1)
    (hrSlot : ∀ j : Fin R.1, (R.2 j).2.points =
      slot I (r j.castSucc) (r j.succ) (j.val+1=R.1))
    (hCuts : range d ⊆ range r) (j : Fin R.1) :
    ∃ k : Fin D.1, (R.2 j).2.points ⊆ (D.2 k).2.points ∧
      d k.castSucc ≤ r j.castSucc ∧ r j.succ ≤ d k.succ := by
  let a := r j.castSucc
  let b := r j.succ
  have ha : I.1 ≤ a := hrL ▸ hr.monotone (Fin.zero_le _)
  have hb : b ≤ I.2.1 := hrR ▸ hr.monotone (Fin.le_last _)
  obtain ⟨x,hax,hxb⟩ := exists_between (hr j.castSucc_lt_succ)
  have hx : x ∈ I.points := interior_mem (ha.trans_lt hax) (hxb.trans_le hb)
  obtain ⟨k,hk⟩ := sorted_cell I d hd hdL hdR hI hx
  have hkLe := in_slot_le _ hk (hd k.castSucc_lt_succ).le
  have hkL : d k.castSucc ≤ a := by
    by_contra! h
    exact no_intervening_cut hr j (hCuts (mem_range_self _)) h (hkLe.1.trans_lt hxb)
  have hkR : b ≤ d k.succ := by
    by_contra! h
    exact no_intervening_cut hr j (hCuts (mem_range_self _)) (hax.trans_le hkLe.2) h
  refine ⟨k, ?_,hkL,hkR⟩
  rw [hrSlot, hdSlot]
  intro y hy
  refine ⟨hy.1, ?_⟩
  by_cases he : j.val+1=R.1
  · rcases (show y ∈ Ico a b ∨ y = b from by simpa [he, or_comm] using hy.2) with hy'|hy'
    · exact Or.inl ⟨hkL.trans hy'.1, hy'.2.trans_le hkR⟩
    · have hLast : j.succ = Fin.last R.1 := Fin.ext he
      have hB : b = I.2.1 := by change r j.succ = _; rw [hLast, hrR]
      have hdUp : d k.succ ≤ I.2.1 := hdR ▸ hd.monotone (Fin.le_last _)
      have heq : d k.succ = b := hdUp.trans_eq hB.symm |>.antisymm hkR
      have hkLast : k.succ = Fin.last D.1 := hd.injective (heq.trans (hB.trans hdR.symm))
      have hlast : k.val+1=D.1 := congrArg Fin.val hkLast
      exact Or.inr (by simpa [hlast, heq] using hy')
  · have hy' : y ∈ Ico a b := by simpa [he] using hy.2
    exact Or.inl ⟨hkL.trans hy'.1, hy'.2.trans_le hkR⟩

private theorem owner_between {n : ℕ} (default : Agent n) {D : Division n} (hD : DisjointSlots D)
    (j : Fin D.1) {x : Point} (ha : (D.2 j).2.1 ≤ x) (hb : x < (D.2 j).2.2.1) :
    ownerAt default D.2 x = (D.2 j).1 := by
  refine ownerAt_of_unique default D.2 x j ha hb (fun k hkL hkR => ?_)
  rcases lt_trichotomy k j with h | h | h
  · exact ((hkR.trans_le ((hD k).2 j h).1).not_ge ha).elim
  · exact h
  · exact ((hb.trans_le ((hD j).2 k h).1).not_ge hkL).elim

private theorem refine_spec {n : ℕ} (default : Agent n) (I : Interval) (P Q : Division n)
    (hI : I.1 < I.2.1) (hP : CanonicalOn I P) (hQ : CanonicalOn I Q) :
    let R := refine default I P Q
    ∃ (left : Fin R.1 → Fin P.1) (right : Fin R.1 → Fin Q.1),
      CanonicalOn I R ∧ R.1 ≤ P.1 + Q.1 - 1 ∧ endpoints R = endpoints P ∪ endpoints Q ∧
      ∀ j, (R.2 j).2.points ⊆ (P.2 (left j)).2.points ∧
        (R.2 j).2.points ⊆ (Q.2 (right j)).2.points ∧
        ownerAt default P.2 (R.2 j).2.1 = (P.2 (left j)).1 ∧
        ownerAt default Q.2 (R.2 j).2.1 = (Q.2 (right j)).1 := by
  obtain ⟨p,hp,hpL,hpR,hpS⟩ := hP
  obtain ⟨q,hq,hqL,hqR,hqS⟩ := hQ
  have hpRaw := canonical_raw I p hp hpL hpR hpS
  have hqRaw := canonical_raw I q hq hqL hqR hqS
  have hpPos := canonical_count_pos hI p hpL hpR
  have hqPos := canonical_count_pos hI q hqL hqR
  have hpE := endpoint_image hpPos p hpRaw
  have hqE := endpoint_image hqPos q hqRaw
  let z := allEnds P.2 Q.2
  have hz : range z = (↑(endpoints P ∪ endpoints Q) : Set Point) := allEnds_range P Q
  have hBound (i : Fin ((P.1+P.1)+(Q.1+Q.1))) : z i ∈ Icc I.1 I.2.1 := by
    have hMem : z i ∈ range z := mem_range_self i
    rw [hz, Finset.mem_coe, Finset.mem_union, hpE, hqE] at hMem
    rcases hMem with h|h
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.1 h
      rw [← hj]
      exact ⟨hpL ▸ hp.monotone (Fin.zero_le _), hpR ▸ hp.monotone (Fin.le_last _)⟩
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.1 h
      rw [← hj]
      exact ⟨hqL ▸ hq.monotone (Fin.zero_le _), hqR ▸ hq.monotone (Fin.le_last _)⟩
  have hL : I.1 ∈ range z := by
    rw [hz, Finset.mem_coe, Finset.mem_union, hpE]
    exact Or.inl (Finset.mem_image.2 ⟨0, Finset.mem_univ _, hpL⟩)
  have hR : I.2.1 ∈ range z := by
    rw [hz, Finset.mem_coe, Finset.mem_union, hpE]
    exact Or.inl (Finset.mem_image.2 ⟨Fin.last _, Finset.mem_univ _, hpR⟩)
  let R := CanonicalCuts.render I z (fun _ => default)
  obtain ⟨_,r,hr,hrL,hrR,hrange,hRender⟩ :=
    CanonicalCuts.render_labels_spec I z (fun _ => default) hBound hL hR
  have hrS (j : Fin R.1) : (R.2 j).2.points =
      slot I (r j.castSucc) (r j.succ) (j.val+1=R.1) := (hRender j).2.1
  have hrRaw (j : Fin R.1) : (R.2 j).2.1 = r j.castSucc ∧ (R.2 j).2.2.1 = r j.succ :=
    (hRender j).2.2
  have hrE := endpoint_image (canonical_count_pos hI r hrL hrR) r hrRaw
  have hEq : endpoints R = endpoints P ∪ endpoints Q := by
    ext x
    rw [hrE]
    have hre : x ∈ range r ↔ x ∈ endpoints P ∪ endpoints Q := by rw [hrange,hz]; rfl
    simpa only [Finset.mem_image, Finset.mem_univ, true_and, mem_range] using hre
  have hpSubset : range p ⊆ range r := by
    rintro _ ⟨j,rfl⟩
    rw [hrange,hz,Finset.mem_coe,Finset.mem_union,hpE]
    exact Or.inl (Finset.mem_image.2 ⟨j,Finset.mem_univ _,rfl⟩)
  have hqSubset : range q ⊆ range r := by
    rintro _ ⟨j,rfl⟩
    rw [hrange,hz,Finset.mem_coe,Finset.mem_union,hqE]
    exact Or.inr (Finset.mem_image.2 ⟨j,Finset.mem_univ _,rfl⟩)
  choose left hpS' hpL' hpR' using
    localPatches hI p hp hpL hpR hpS r hr hrL hrR hrS hpSubset
  choose right hqS' hqL' hqR' using
    localPatches hI q hq hqL hqR hqS r hr hrL hrR hrS hqSubset
  refine ⟨left, right, ⟨r,hr,hrL,hrR,hrS⟩, ?_,hEq,fun j => ⟨hpS' j,hqS' j,?_,?_⟩⟩
  · have hcount := Finset.card_union_add_card_inter (endpoints P) (endpoints Q)
    rw [← hEq, endpoint_count_of_image _ hp hpE, endpoint_count_of_image _ hq hqE,
      endpoint_count_of_image _ hr hrE] at hcount
    have hSub : ({I.1,I.2.1} : Finset Point) ⊆ endpoints P ∩ endpoints Q := by
      rw [hpE,hqE]
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_inter]
      exact ⟨⟨Finset.mem_image.2 ⟨0, Finset.mem_univ _, hpL⟩,
          Finset.mem_image.2 ⟨0, Finset.mem_univ _, hqL⟩⟩,
        ⟨Finset.mem_image.2 ⟨Fin.last _,Finset.mem_univ _,hpR⟩,
          Finset.mem_image.2 ⟨Fin.last _,Finset.mem_univ _,hqR⟩⟩⟩
    have hTwo : 2 ≤ (endpoints P ∩ endpoints Q).card := by
      have h := Finset.card_le_card hSub
      simpa [hI.ne] using h
    change R.1 + 1 + (endpoints P ∩ endpoints Q).card = (P.1+1) + (Q.1+1) at hcount
    change R.1 ≤ P.1 + Q.1 - 1
    omega
  · apply owner_between default (sorted_disjoint_slots p hp hpS hpRaw) (left j)
    · exact (hpRaw (left j)).1.trans_le ((hpL' j).trans_eq (hrRaw j).1.symm)
    · exact (hrRaw j).1.trans_lt
        ((hr j.castSucc_lt_succ).trans_le ((hpR' j).trans_eq (hpRaw (left j)).2.symm))
  · apply owner_between default (sorted_disjoint_slots q hq hqS hqRaw) (right j)
    · exact (hqRaw (right j)).1.trans_le ((hqL' j).trans_eq (hrRaw j).1.symm)
    · exact (hrRaw j).1.trans_lt
        ((hr j.castSucc_lt_succ).trans_le ((hqR' j).trans_eq (hqRaw (right j)).2.symm))

theorem commonRefinement {n : ℕ} (I : Interval) (P Q : Division n)
    (hI : I.1 < I.2.1) (hP : CanonicalOn I P) (hQ : CanonicalOn I Q) :
    ∃ R : Division n, ∃ left : Fin R.1 → Fin P.1, ∃ right : Fin R.1 → Fin Q.1,
      CanonicalOn I R ∧ R.1 ≤ P.1 + Q.1 - 1 ∧ endpoints R ⊆ endpoints P ∪ endpoints Q ∧
        ∀ j, (R.2 j).2.points ⊆ (P.2 (left j)).2.points ∧
          (R.2 j).2.points ⊆ (Q.2 (right j)).2.points := by
  have hPos : 0 < P.1 := by
    obtain ⟨c,_,hl,hr,_⟩ := hP
    exact canonical_count_pos hI c hl hr
  let default := (P.2 ⟨0,hPos⟩).1
  obtain ⟨left,right,hCan,hCount,hEnd,hMap⟩ := refine_spec default I P Q hI hP hQ
  exact ⟨_,left,right,hCan,hCount,hEnd.le,fun j => ⟨(hMap j).1,(hMap j).2.1⟩⟩

private def positives {n m : ℕ} (V : Entries n m) : Finset (Fin m) :=
  Finset.univ.filter fun j => (V j).2.1 < (V j).2.2.1

private theorem pos_mem {n m : ℕ} {V : Entries n m} {j : Fin m} :
    j ∈ positives V ↔ (V j).2.1 < (V j).2.2.1 := by simp [positives]

private theorem measurable_positives {n m : ℕ} : Measurable (@positives n m) := by
  apply measurable_finset_iff.2
  intro j
  apply measurableSet_setOfPred.1
  simp only [pos_mem]
  have hI : Measurable (fun V : Entries n m => (V j).2) :=
    (measurable_pi_apply (X := fun _ : Fin m => Agent n × Interval) j).snd
  have hv := (measurable_subtype_coe : Measurable (Subtype.val : Point → ℝ))
  change MeasurableSet {V : Entries n m | (V j).2.1.val < (V j).2.2.1.val}
  exact measurableSet_lt (hv.comp hI.fst) (hv.comp hI.snd.fst)

private def lefts {n m : ℕ} (s : Finset (Fin m)) (V : Entries n m) :
    Fin s.card → Point :=
  fun j => (V (s.orderEmbOfFin rfl j)).2.1

private def sortedLefts {n m : ℕ} (s : Finset (Fin m)) (V : Entries n m) :
    Fin s.card → Point :=
  lefts s V ∘ Tuple.sort (lefts s V)

private theorem measurable_sortedLefts {n m : ℕ} (s : Finset (Fin m)) :
    Measurable (sortedLefts (n := n) s) := by
  have hs : Measurable (lefts (n := n) s) :=
    Measurable.of_eval fun j =>
      (measurable_pi_apply (X := fun _ : Fin m => Agent n × Interval)
        (s.orderEmbOfFin rfl j)).snd.fst
  exact GridCells.measurable_sortedTuple.comp hs

private theorem exists_away {n : ℕ} (D : Division n) {a b : Point} (h : a < b) :
    ∃ x ∈ Ioo a b, x ∉ endpoints D :=
  (Set.Ioo_infinite h).exists_notMem_finset _

private theorem complete_away {n : ℕ} {D : Division n} (hD : D.Complete)
    {x : Point} (hx : x ∉ endpoints D) :
    ∃ j : Fin D.1, (D.2 j).2.1 < x ∧ x < (D.2 j).2.2.1 := by
  obtain ⟨j,hj,_⟩ := hD x
  have hb := interval_le hj
  exact ⟨j, lt_of_le_of_ne hb.1
    (fun he => hx (mem_endpoints.2 ⟨j, Or.inl he.symm⟩)), lt_of_le_of_ne hb.2
      (fun he => hx (mem_endpoints.2 ⟨j, Or.inr he⟩))⟩

private theorem distinct_slots {n : ℕ} {D : Division n} (hD : D.Complete) {x : Point}
    {j k : Fin D.1} (hj : x ∈ (D.2 j).2.points) (hk : x ∈ (D.2 k).2.points) : j = k := by
  obtain ⟨l,_,hu⟩ := hD x
  exact (hu j hj).trans (hu k hk).symm

private def posIndex {n m : ℕ} (s : Finset (Fin m)) (V : Entries n m) :
    Fin s.card ↪ Fin m :=
  (Tuple.sort (lefts s V)).toEmbedding.trans (s.orderEmbOfFin rfl).toEmbedding

private theorem posIndex_range {n m : ℕ} (s : Finset (Fin m)) (V : Entries n m) :
    range (posIndex s V) = (↑s : Set (Fin m)) := by
  change range ((s.orderEmbOfFin rfl) ∘ (Tuple.sort (lefts s V))) = _
  rw [(Tuple.sort _).surjective.range_comp, Finset.range_orderEmbOfFin]

private def posRight {n m : ℕ} (s : Finset (Fin m)) (V : Entries n m)
    (j : Fin s.card) : Point :=
  (V (posIndex s V j)).2.2.1

private structure PositiveChain {n : ℕ} (D : Division n) : Prop where
  count_pos : 0 < (positives D.2).card
  ordered : StrictMono (sortedLefts (positives D.2) D.2)
  positive : ∀ j, sortedLefts (positives D.2) D.2 j < posRight (positives D.2) D.2 j
  first_zero : sortedLefts (positives D.2) D.2 ⟨0,count_pos⟩ = 0
  last_one : posRight (positives D.2) D.2
    ⟨(positives D.2).card-1, Nat.sub_lt count_pos (by decide)⟩ = 1
  adjacent : ∀ (j : Fin (positives D.2).card) (h : j.val+1<(positives D.2).card),
    posRight (positives D.2) D.2 j = sortedLefts (positives D.2) D.2 ⟨j.val+1,h⟩

private theorem complete_positive_chain {n : ℕ} {D : Division n} (hD : D.Complete) :
    PositiveChain D := by
  let s := positives D.2
  let l := sortedLefts s D.2
  let r := posRight s D.2
  let orig := posIndex s D.2
  have hpos (j : Fin s.card) : l j < r j :=
    pos_mem.1 ((s.orderEmbOfFin_mem rfl (Tuple.sort (lefts s D.2) j)))
  have hUnique : Function.Injective l := by
    intro j k he
    by_contra hne
    have hr : l j < min (r j) (r k) := lt_min (hpos j) (he ▸ hpos k)
    obtain ⟨x,hL,hR⟩ := exists_between hr
    have h₁ : x ∈ (D.2 (orig j)).2.points := interior_mem hL (hR.trans_le (min_le_left _ _))
    have hLk : l k < x := he ▸ hL
    have h₂ : x ∈ (D.2 (orig k)).2.points :=
      interior_mem hLk (hR.trans_le (min_le_right _ _))
    exact hne (orig.injective (distinct_slots hD h₁ h₂))
  have hl : StrictMono l :=
    (Tuple.monotone_sort (lefts s D.2)).strictMono_of_injective hUnique
  have hsep (j k : Fin s.card) (hj : j<k) : r j ≤ l k := by
    by_contra! h
    obtain ⟨x,hL,hR⟩ := exists_between (lt_min h (hpos k))
    have h₁ : x ∈ (D.2 (orig j)).2.points :=
      interior_mem ((hl hj).trans hL) (hR.trans_le (min_le_left _ _))
    have h₂ : x ∈ (D.2 (orig k)).2.points :=
      interior_mem hL (hR.trans_le (min_le_right _ _))
    exact hj.ne (orig.injective (distinct_slots hD h₁ h₂))
  have hr : StrictMono r := fun j k h => (hsep j k h).trans_lt (hpos k)
  have hcover (x : Point) (hx : x ∉ endpoints D) : ∃ j : Fin s.card, l j < x ∧ x < r j := by
    obtain ⟨j,hj,hk⟩ := complete_away hD hx
    have hm : j ∈ range orig := by
      rw [posIndex_range]
      exact pos_mem.2 (hj.trans hk)
    obtain ⟨u,rfl⟩ := hm
    exact ⟨u,hj,hk⟩
  have hn : 0 < s.card := by
    have h01 : (0 : Point) < 1 := by change (0:ℝ)<1; norm_num
    obtain ⟨x,_,hx⟩ := exists_away D h01
    obtain ⟨j,_,_⟩ := hcover x hx
    exact Nat.zero_lt_of_lt j.isLt
  let j₀ : Fin s.card := ⟨0,hn⟩
  let j₁ : Fin s.card := ⟨s.card-1,Nat.sub_lt hn (by decide)⟩
  have hfirst : l j₀ = 0 := by
    apply le_antisymm _ (show (0 : Point) ≤ l j₀ from (l j₀).2.1)
    by_contra! hFail
    obtain ⟨x,hx,hOff⟩ := exists_away D hFail
    obtain ⟨k,hL,_⟩ := hcover x hOff
    have ho : j₀ ≤ k := Nat.zero_le _
    exact hx.2.not_ge ((hl.monotone ho).trans hL.le)
  have hlast : r j₁ = 1 := by
    apply le_antisymm (show r j₁ ≤ (1 : Point) from (r j₁).2.2)
    by_contra! hFail
    obtain ⟨x,hx,hOff⟩ := exists_away D hFail
    obtain ⟨k,_,hR⟩ := hcover x hOff
    have ho : k ≤ j₁ := by change k.val ≤ s.card-1; have := k.isLt; omega
    exact hx.1.not_ge (hR.le.trans (hr.monotone ho))
  refine ⟨hn,hl,hpos,hfirst,hlast,fun j hj => ?_⟩
  let k : Fin s.card := ⟨j.val+1,hj⟩
  apply le_antisymm (hsep j k (Nat.lt_succ_self _))
  by_contra! hFail
  obtain ⟨x,hx,hOff⟩ := exists_away D hFail
  obtain ⟨u,hL,hR⟩ := hcover x hOff
  rcases le_or_gt u j with hu | hu
  · exact hx.1.not_ge (hR.le.trans (hr.monotone hu))
  · have huk : k ≤ u := Nat.succ_le_of_lt hu
    exact hx.2.not_ge ((hl.monotone huk).trans hL.le)

private theorem owner_pos_left {n : ℕ} {D : Division n} (hD : D.Complete)
    (default : Agent n) (j : Fin (positives D.2).card) :
    ownerAt default D.2 (sortedLefts (positives D.2) D.2 j) =
      (D.2 (posIndex (positives D.2) D.2 j)).1 := by
  let s := positives D.2
  let a := sortedLefts s D.2 j
  let k := posIndex s D.2 j
  have hp : a < (D.2 k).2.2.1 := (complete_positive_chain hD).positive j
  apply ownerAt_of_unique default D.2 a k le_rfl hp
  intro u hL hR
  obtain ⟨x,ha,hx⟩ := exists_between (lt_min hR hp)
  have hu : x ∈ (D.2 u).2.points := interior_mem (hL.trans_lt ha) (hx.trans_le (min_le_left _ _))
  have hk : x ∈ (D.2 k).2.points := interior_mem ha (hx.trans_le (min_le_right _ _))
  exact distinct_slots hD hu hk

private def predecessor {m : ℕ} (j : Fin m) : Fin m :=
  ⟨j.val - 1, (Nat.sub_le j.val 1).trans_lt j.isLt⟩

private def breakAt {n m : ℕ} (default : Agent n) (s : Finset (Fin m))
    (V : Entries n m) (j : Fin s.card) : Point :=
  let cut := sortedLefts s V
  if j.val = 0 then cut j
  else if ownerAt default V (cut (predecessor j)) = ownerAt default V (cut j)
    then 0 else cut j

private def breakCuts {n m : ℕ} (default : Agent n) (s : Finset (Fin m)) (V : Entries n m) :
    Fin (s.card+1) → Point :=
  Fin.lastCases 1 (breakAt default s V)

private theorem measurable_breakCuts {n m : ℕ} (default : Agent n) (s : Finset (Fin m)) :
    Measurable (fun V : Entries n m => breakCuts default s V) := by
  refine Measurable.of_eval (Fin.lastCases ?_ (fun j => ?_))
  · simpa only [breakCuts, Fin.lastCases_last] using
      (measurable_const : Measurable (fun _ : Entries n m => (1 : Point)))
  · simp only [breakCuts, Fin.lastCases_castSucc, breakAt]
    have hCut (k : Fin s.card) : Measurable (fun V : Entries n m => sortedLefts s V k) :=
      (measurable_pi_apply k).comp (measurable_sortedLefts s)
    have hOwner (k : Fin s.card) :
        Measurable (fun V : Entries n m => ownerAt default V (sortedLefts s V k)) := by
      have hArgs : Measurable (fun V : Entries n m => (V,sortedLefts s V k)) :=
        measurable_id.prodMk (hCut k)
      change Measurable ((fun z : Entries n m × Point => ownerAt default z.1 z.2) ∘
        (fun V : Entries n m => (V,sortedLefts s V k)))
      exact (measurable_ownerAt (m := m) default).comp hArgs
    by_cases h : j.val = 0
    · simpa only [ite_eq_left h] using hCut j
    · simp only [ite_eq_right h]
      exact Measurable.ite (measurableSet_eq_fun (hOwner (predecessor j)) (hOwner j))
        measurable_const (hCut j)

private def canonicalizeWith {n m : ℕ} (default : Agent n) (s : Finset (Fin m))
    (V : Entries n m) : Division n :=
  CanonicalCuts.render whole (breakCuts default s V) (ownerAt default V)

private theorem measurable_canonicalizeWith {n m : ℕ} (default : Agent n) (s : Finset (Fin m)) :
    Measurable (canonicalizeWith default s) := by
  let X := Entries n m
  have hArgs : Measurable (fun V : X => (whole, breakCuts default s V, V)) :=
    measurable_const.prodMk ((measurable_breakCuts default s).prodMk measurable_id)
  let g (z : Interval × (Fin (s.card+1) → Point) × X) : Division n :=
    CanonicalCuts.render z.1 z.2.1 (fun x => ownerAt default z.2.2 x)
  have hg : Measurable g :=
    CanonicalCuts.measurable_render (fun z : X × Point => ownerAt default z.1 z.2)
      (measurable_ownerAt (m := m) default)
  change Measurable (g ∘ (fun V : X => (whole, breakCuts default s V, V)))
  exact hg.comp hArgs

private def canonicalize {n : ℕ} (default : Agent n) (D : Division n) : Division n :=
  canonicalizeWith default (positives D.2) D.2

private theorem measurable_canonicalize {n : ℕ} (default : Agent n) :
    Measurable (canonicalize default) := by
  apply Measurable.of_comap_le
  apply le_iInf
  intro m
  apply MeasurableSpace.comap_le_iff_le_map.2
  have hS : Measurable (fun z : Finset (Fin m) × Entries n m =>
      canonicalizeWith default z.1 z.2) :=
    measurable_from_prod_countable_right (measurable_canonicalizeWith default)
  have hArg : Measurable (fun V : Entries n m => (positives V,V)) :=
    measurable_positives.prodMk measurable_id
  change Measurable ((fun z : Finset (Fin m) × Entries n m =>
    canonicalizeWith default z.1 z.2) ∘ (fun V : Entries n m => (positives V,V)))
  exact hS.comp hArg

private theorem no_change_between {m : ℕ} {L : Type*} (label : Fin m → L)
    (i j : Fin m) (hij : i ≤ j)
    (h : ∀ k : Fin m, i < k → k ≤ j → label (predecessor k) = label k) :
    label i = label j := by
  suffices ∀ t (k : Fin m), k.val = t → i ≤ k → k ≤ j → label i = label k from
    this j.val j rfl hij le_rfl
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro k hval hik hkj
    rcases eq_or_lt_of_le hik with hEq | hLt
    · rw [hEq]
    · have hprev₀ : (predecessor k).val < t := by
        change k.val-1<t
        have hlt : i.val < k.val := hLt
        omega
      have hprev₁ : i ≤ predecessor k := Nat.le_sub_one_of_lt hLt
      have hprev₂ : predecessor k ≤ j :=
        (show predecessor k ≤ k from Nat.sub_le _ _).trans hkj
      exact (ih _ hprev₀ _ rfl hprev₁ hprev₂).trans (h k hLt hkj)

def MinimalCanonicalizer (n : ℕ) (canon : Division n → Division n) : Prop :=
  Measurable canon ∧ ∀ D : Division n, D.Complete →
    CanonicalOn whole (canon D) ∧ (canon D).1 ≤ D.1 ∧
    (∀ (μ : Profile n) i, (μ i).measure.real ((canon D).piece i) =
      (μ i).measure.real (D.piece i)) ∧
    ∀ x ∈ endpoints (canon D), (0 : ℝ) < x.val → x.val < 1 → InteriorBoundary D x

private theorem whole_bounds : (0 : Point) < 1 := by
  change (0:ℝ)<1
  norm_num

private theorem whole_contains (x : Point) : x ∈ whole.points := x.2

private theorem positive_source {n : ℕ} {D : Division n} (hD : D.Complete)
    (default : Agent n) :
    let s := positives D.2
    let p := breakCuts default s D.2
    (0 : Point) ∈ range p ∧ (1 : Point) ∈ range p ∧
      range p ⊆ (↑(endpoints D) : Set Point) ∧
      ∀ x ∈ range p, (0 : Point) < x → x < 1 →
        ∃ j : Fin s.card, j.val ≠ 0 ∧ x = sortedLefts s D.2 j ∧
          ownerAt default D.2 (sortedLefts s D.2 (predecessor j)) ≠
            ownerAt default D.2 (sortedLefts s D.2 j) := by
  let s := positives D.2
  let p := breakCuts default s D.2
  let l := sortedLefts s D.2
  let r := posRight s D.2
  let orig := posIndex s D.2
  have hC := complete_positive_chain hD
  let z : Fin s.card := ⟨0,hC.count_pos⟩
  let w : Fin s.card := ⟨s.card-1,Nat.sub_lt hC.count_pos (by decide)⟩
  have hzero : (0 : Point) ∈ endpoints D := mem_endpoints.2 ⟨orig z, Or.inl hC.first_zero.symm⟩
  have hone : (1 : Point) ∈ endpoints D := mem_endpoints.2 ⟨orig w, Or.inr hC.last_one.symm⟩
  refine ⟨⟨z.castSucc,?_⟩,⟨Fin.last s.card,?_⟩,?_,?_⟩
  · change breakCuts default s D.2 z.castSucc = 0
    rw [breakCuts, Fin.lastCases_castSucc]
    simp only [breakAt, show z.val = 0 from rfl, ite_eq_left]
    exact hC.first_zero
  · exact Fin.lastCases_last ..
  · rintro _ ⟨j,rfl⟩
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa [p,breakCuts] using hone
    · simp only [breakCuts, Fin.lastCases_castSucc, breakAt]
      have hk : l k ∈ endpoints D := mem_endpoints.2 ⟨orig k, Or.inl rfl⟩
      split_ifs <;> assumption
  · intro x hx hxL hxR
    obtain ⟨j,rfl⟩ := hx
    change (0 : Point) < p j at hxL
    change p j < (1 : Point) at hxR
    revert hxL hxR
    refine Fin.lastCases ?_ (fun k => ?_) j
    · intro _ hxR
      change p (Fin.last s.card) < (1 : Point) at hxR
      have he : p (Fin.last s.card) = (1 : Point) := Fin.lastCases_last ..
      rw [he] at hxR
      exact (lt_irrefl _ hxR).elim
    · simp only [p,breakCuts,Fin.lastCases_castSucc]
      intro hxL _
      by_cases h0 : k.val = 0
      · have he : k=z := Fin.ext h0
        subst k
        have hf : breakAt default s D.2 z = 0 := by
          rw [breakAt, ite_eq_left (show z.val = 0 from rfl)]
          exact hC.first_zero
        exact (hxL.ne hf.symm).elim
      · by_cases he : ownerAt default D.2 (l (predecessor k)) = ownerAt default D.2 (l k)
        · have hf : breakAt default s D.2 k = 0 := by simp [breakAt,h0,he,l]
          exact (hxL.ne hf.symm).elim
        · have hf : breakAt default s D.2 k = l k := by simp [breakAt,h0,he,l]
          exact ⟨k,h0,hf,he⟩

private theorem adjacent_predecessor {n : ℕ} {D : Division n} (hC : PositiveChain D)
    (j : Fin (positives D.2).card) (hj : j.val ≠ 0) :
    posRight (positives D.2) D.2 (predecessor j) = sortedLefts (positives D.2) D.2 j := by
  have h : (predecessor j).val + 1 = j.val := by change j.val-1+1=j.val; omega
  have ho : (predecessor j).val + 1 < (positives D.2).card := h ▸ j.isLt
  exact (hC.adjacent (predecessor j) ho).trans (congrArg (sortedLefts _ D.2) (Fin.ext h))

private theorem positive_chain_sep {n : ℕ} {D : Division n} (hC : PositiveChain D)
    {j k : Fin (positives D.2).card} (hjk : j < k) :
    posRight (positives D.2) D.2 j ≤ sortedLefts (positives D.2) D.2 k := by
  have hl : j.val+1 < (positives D.2).card := (Nat.succ_le_of_lt hjk).trans_lt k.isLt
  exact (hC.adjacent j hl).trans_le (hC.ordered.monotone (Nat.succ_le_of_lt hjk))

private theorem actual_break {n : ℕ} {D : Division n} (hD : D.Complete)
    (default : Agent n) {x : Point}
    (hx : x ∈ range (breakCuts default (positives D.2) D.2))
    (hL : (0 : Point) < x) (hR : x < (1 : Point)) : InteriorBoundary D x := by
  let s := positives D.2
  let l := sortedLefts s D.2
  let r := posRight s D.2
  let orig := posIndex s D.2
  have hC := complete_positive_chain hD
  obtain ⟨j,hj,hxj,hChange⟩ := (positive_source hD default).2.2.2 x hx hL hR
  let k := predecessor j
  have he : r k = x := (adjacent_predecessor hC j hj).trans hxj.symm
  have hbefore : l k < x := (hC.positive k).trans_eq he
  have hafter : x < r j := hxj.trans_lt (hC.positive j)
  let i := (D.2 (orig k)).1
  have hNe : (D.2 (orig j)).1 ≠ i := by
    intro heq
    apply hChange
    exact (owner_pos_left hD default k).trans (heq.symm.trans (owner_pos_left hD default j).symm)
  refine ⟨hL,hR,i,?_⟩
  rw [frontier_eq_closure_inter_closure]
  constructor
  · have hSub : Ioo (l k) x ⊆ D.piece i := by
      intro y hy
      have hy' : y ∈ (D.2 (orig k)).2.points := interior_mem hy.1 (hy.2.trans_eq he.symm)
      exact (mem_piece_iff_label hy' (fun _ h => distinct_slots hD h hy')).2 rfl
    have hmem : x ∈ closure (Ioo (l k) x) := by
      rw [closure_Ioo hbefore.ne]
      exact ⟨hbefore.le,le_rfl⟩
    exact closure_mono hSub hmem
  · have hSub : Ioo x (r j) ⊆ (D.piece i)ᶜ := by
      intro y hy
      have hy' : y ∈ (D.2 (orig j)).2.points :=
        interior_mem (hxj.symm.trans_lt hy.1) hy.2
      intro hy''
      exact hNe ((mem_piece_iff_label hy' (fun _ h => distinct_slots hD h hy')).1 hy'')
    have hmem : x ∈ closure (Ioo x (r j)) := by
      rw [closure_Ioo hafter.ne]
      exact ⟨le_rfl,hafter.le⟩
    exact closure_mono hSub hmem

private theorem canonicalize_spec {n : ℕ} (default : Agent n) {D : Division n}
    (hD : D.Complete) :
    let A := canonicalize default D
    CanonicalOn whole A ∧ A.1 ≤ D.1 ∧
      (∀ (μ : Profile n) i, (μ i).measure.real (A.piece i) = (μ i).measure.real (D.piece i)) ∧
      ∀ x ∈ endpoints A, (0 : ℝ) < x.val → x.val < 1 → InteriorBoundary D x := by
  let s := positives D.2
  let l := sortedLefts s D.2
  let r := posRight s D.2
  let orig := posIndex s D.2
  let labels : Fin s.card → Agent n := fun j => ownerAt default D.2 (l j)
  let p := breakCuts default s D.2
  let A := CanonicalCuts.render whole p (ownerAt default D.2)
  have hC := complete_positive_chain hD
  obtain ⟨hL,hR,hInside,hOrigin⟩ := positive_source hD default
  have hB (j : Fin (s.card+1)) : p j ∈ Icc whole.1 whole.2.1 := (p j).2
  obtain ⟨hCount,c,hc,hcL,hcR,hRange,hCell⟩ :=
    CanonicalCuts.render_labels_spec whole p (ownerAt default D.2) hB hL hR
  have hSlot (j : Fin A.1) : (A.2 j).2.points =
      slot whole (c j.castSucc) (c j.succ) (j.val+1=A.1) := (hCell j).2.1
  have hRaw (j : Fin A.1) : (A.2 j).2.1 = c j.castSucc ∧ (A.2 j).2.2.1 = c j.succ :=
    (hCell j).2.2
  have hOwn : Owns A whole.points := sorted_owns whole_bounds c hc hcL hcR hSlot
  refine ⟨⟨c,hc,hcL,hcR,hSlot⟩, ?_, ?_, ?_⟩
  · have he : A.1 ≤ s.card := by simpa only [Nat.add_sub_cancel] using hCount
    exact he.trans (by simpa using Finset.card_le_univ s)
  · intro μ i
    apply measureReal_congr
    filter_upwards [(endpoints D).finite_toSet.countable.ae_notMem (μ i).measure] with x hx
    apply propext
    obtain ⟨jA,hA,hUnique⟩ := hOwn.2 x (whole_contains x)
    obtain ⟨jD,hDL,hDR⟩ := complete_away hD hx
    have ha : jD ∈ range orig := by
      rw [posIndex_range, Finset.mem_coe]
      exact pos_mem.2 (hDL.trans hDR)
    obtain ⟨k,rfl⟩ := ha
    let a := c jA.castSucc
    let b := c jA.succ
    have hAB : a < b := hc jA.castSucc_lt_succ
    have hA₁ : a ≤ x := (hRaw jA).1.symm.trans_le (interval_le hA).1
    have hA₂ : x ≤ b := (interval_le hA).2.trans_eq (hRaw jA).2
    have hpa : a ∈ range p := hRange ▸ mem_range_self _
    have hFind : ∃ z : Fin s.card, a = l z := by
      by_cases hzero : a = 0
      · exact ⟨⟨0,hC.count_pos⟩,hzero.trans hC.first_zero.symm⟩
      · have hnonneg : (0 : Point) ≤ a := a.2.1
        have hpos : (0 : Point) < a := lt_of_le_of_ne hnonneg (Ne.symm hzero)
        have hb : b ≤ (1 : Point) := b.2.2
        obtain ⟨z,_,he,_⟩ := hOrigin a hpa hpos (hAB.trans_le hb)
        exact ⟨z,he⟩
    obtain ⟨z,hz⟩ := hFind
    have hzK : z ≤ k := by
      by_contra! h
      have hs := positive_chain_sep hC h
      exact hDR.not_ge (hs.trans (hz.symm.trans_le hA₁))
    have hLabels : labels z = labels k :=
      no_change_between labels z k hzK (fun j hL' hR' => by
        by_contra hN
        have hNotZero : j.val ≠ 0 := by have hh : z.val < j.val := hL'; omega
        have hP : p j.castSucc = l j := by
          simp only [p,breakCuts,Fin.lastCases_castSucc,breakAt,ite_eq_right hNotZero]
          exact ite_eq_right hN
        have hRP : l j ∈ range c := hRange.symm ▸ (hP ▸ mem_range_self _)
        have hAJ : a < l j := hz ▸ hC.ordered hL'
        have hJB : l j < b := ((hC.ordered.monotone hR').trans_lt hDL).trans_le hA₂
        exact no_intervening_cut hc jA hRP hAJ hJB)
    have hDmem : x ∈ (D.2 (orig k)).2.points := interior_mem hDL hDR
    have hAOwner : (A.2 jA).1 = labels z := (hCell jA).1.trans (congrArg (ownerAt default D.2) hz)
    have hDOwner : labels k = (D.2 (orig k)).1 := owner_pos_left hD default k
    change x ∈ A.piece i ↔ x ∈ D.piece i
    rw [mem_piece_iff_label hA hUnique, mem_piece_iff_label hDmem
      (fun _ hp => distinct_slots hD hp hDmem), hAOwner, hLabels, hDOwner]
  · intro x hx hL' hR'
    change x ∈ endpoints A at hx
    have hMem : x ∈ range c := by
      obtain ⟨j,hj | hj⟩ := mem_endpoints.1 hx
      · exact ⟨j.castSucc,(hj.trans (hRaw j).1).symm⟩
      · exact ⟨j.succ,(hj.trans (hRaw j).2).symm⟩
    exact actual_break hD default (hRange ▸ hMem) hL' hR'

theorem minimalCanonicalizer (n : ℕ) :
    ∃ canon : Division n → Division n, MinimalCanonicalizer n canon := by
  cases n with
  | zero =>
    refine ⟨fun _ => ⟨0,Fin.elim0⟩, measurable_const, ?_⟩
    intro D hD
    obtain ⟨j,_,_⟩ := hD 0
    exact (D.2 j).1.elim0
  | succ n =>
    exact ⟨canonicalize 0, measurable_canonicalize 0, fun _ hD => canonicalize_spec 0 hD⟩

private abbrev MixInput (n : ℕ) := Interval × Division n × Division n × ℝ

private abbrev Work (n : ℕ) := Σ m : ℕ, Entries n m × (Fin m → Division n)

private abbrev State (n : ℕ) := MixInput n × ℕ × Work n

private abbrev Cell (n : ℕ) := Interval × Agent n × Agent n

private theorem measurable_sigmaMk {ι : Type*} {X : ι → Type*}
    [m : ∀ j, MeasurableSpace (X j)] (j : ι) : Measurable (@Sigma.mk ι X j) :=
  Measurable.of_le_map (iInf_le (fun k => (m k).map (Sigma.mk k)) j)

private def workInit {n : ℕ} (D : Division n) : Work n :=
  ⟨D.1, D.2, fun _ => ⟨0,Fin.elim0⟩⟩

private theorem measurable_workInit {n : ℕ} : Measurable (@workInit n) := by
  have h : Measurable (fun z : Unit × Division n => workInit z.2) := by
    apply Replay.measurable_prod_sigma
    intro m
    exact (measurable_sigmaMk (X := fun l => Entries n l × (Fin l → Division n)) m).comp
      (measurable_snd.prodMk (measurable_const (a := fun _ : Fin m =>
        (⟨0,Fin.elim0⟩ : Division n))))
  exact h.comp ((measurable_const (a := ())).prodMk measurable_id)

private theorem measurable_workSize {n : ℕ} : Measurable (fun w : Work n => w.1) := by
  have h : Measurable (fun z : Unit × Work n => z.2.1) :=
    Replay.measurable_prod_sigma (fun _ => measurable_const)
  exact h.comp ((measurable_const (a := ())).prodMk measurable_id)

private def workSpan {n : ℕ} (fallback : Interval) (i : ℕ) (work : Work n) : Interval :=
  if hi : i < work.1 then (work.2.1 ⟨i,hi⟩).2 else fallback

private theorem measurable_workSpan {n : ℕ} :
    Measurable (fun z : (Interval × ℕ) × Work n => workSpan z.1.1 z.1.2 z.2) := by
  apply Replay.measurable_prod_sigma
  intro m
  have h : Measurable (fun z : ℕ × (Interval × Entries n m) =>
      if hi : z.1 < m then (z.2.2 ⟨z.1,hi⟩).2 else z.2.1) := by
    apply measurable_from_prod_countable_right
    intro i
    by_cases hi : i < m
    · simp only [dite_eq_left hi]
      exact ((measurable_pi_apply (X := fun _ : Fin m => Agent n × Interval) ⟨i,hi⟩).comp
        measurable_snd).snd
    · simp only [dite_eq_right hi]
      exact measurable_fst
  let X := (Interval × ℕ) × (Entries n m × (Fin m → Division n))
  have hArg : Measurable (fun z : X => (z.1.2,z.1.1,z.2.1)) :=
    measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd.fst)
  exact h.comp hArg

private theorem measurable_ownerIn {n : ℕ} (default : Agent n) :
    Measurable (fun z : Division n × Point => ownerAt default z.1.2 z.2) := by
  have h : Measurable (fun z : Point × Division n => ownerAt default z.2.2 z.1) := by
    apply Replay.measurable_prod_sigma
    intro m
    have hArg : Measurable (fun z : Point × Entries n m => (z.2,z.1)) :=
      measurable_snd.prodMk measurable_fst
    have hh := (measurable_ownerAt (m := m) default).comp hArg
    exact hh
  have hArg : Measurable (fun z : Division n × Point => (z.2,z.1)) :=
    measurable_snd.prodMk measurable_fst
  exact h.comp hArg

private def cellAt {n : ℕ} (default : Agent n) (s : State n) : Cell n :=
  let J := workSpan s.1.1 s.2.1 s.2.2
  (J, ownerAt default s.1.2.1.2 J.1, ownerAt default s.1.2.2.1.2 J.1)

private theorem measurable_cellAt {n : ℕ} (default : Agent n) :
    Measurable (cellAt default) := by
  have hSpan : Measurable (fun s : State n => workSpan s.1.1 s.2.1 s.2.2) :=
    measurable_workSpan.comp ((measurable_fst.fst.prodMk measurable_snd.fst).prodMk
      measurable_snd.snd)
  have hL : Measurable (fun s : State n => (s.1.2.1, (workSpan s.1.1 s.2.1 s.2.2).1)) :=
    measurable_fst.snd.fst.prodMk hSpan.fst
  have hR : Measurable (fun s : State n => (s.1.2.2.1, (workSpan s.1.1 s.2.1 s.2.2).1)) :=
    measurable_fst.snd.snd.fst.prodMk hSpan.fst
  exact hSpan.prodMk (((measurable_ownerIn default).comp hL).prodMk
    ((measurable_ownerIn default).comp hR))

private def joined {n : ℕ} (work : Work n) : Division n :=
  Concatenation.join ⟨work.1,work.2.2⟩

private theorem measurable_joined {n : ℕ} : Measurable (@joined n) := by
  have h : Measurable (fun z : Unit × Work n => joined z.2) := by
    apply Replay.measurable_prod_sigma
    intro m
    exact (Concatenation.measurable_join n).comp
      ((measurable_sigmaMk (X := fun l => Fin l → Division n) m).comp measurable_snd.snd)
  exact h.comp ((measurable_const (a := ())).prodMk measurable_id)

private def writeWork {n : ℕ} (i : ℕ) (D : Division n) (work : Work n) : Work n :=
  ⟨work.1,work.2.1,if hi : i < work.1 then Function.update work.2.2 ⟨i,hi⟩ D else work.2.2⟩

private theorem measurable_writeWork {n : ℕ} :
    Measurable (fun z : (ℕ × Division n) × Work n => writeWork z.1.1 z.1.2 z.2) := by
  apply Replay.measurable_prod_sigma
  intro m
  let X := (ℕ × Division n) × (Entries n m × (Fin m → Division n))
  have h : Measurable (fun z : ℕ × (Division n × (Fin m → Division n)) =>
      if hi : z.1<m then Function.update z.2.2 ⟨z.1,hi⟩ z.2.1 else z.2.2) := by
    apply measurable_from_prod_countable_right
    intro i
    by_cases hi : i < m
    · simp only [dite_eq_left hi]
      apply Measurable.of_eval
      intro j
      by_cases hj : j = (⟨i,hi⟩ : Fin m)
      · subst j
        simpa only [Function.update_self] using
          (measurable_fst : Measurable (Prod.fst : Division n × (Fin m → Division n) → _))
      · simpa only [Function.update_of_ne hj, Function.comp_def] using
          (measurable_pi_apply (X := fun _ : Fin m => Division n) j).comp
            (measurable_snd : Measurable (Prod.snd : Division n × (Fin m → Division n) → _))
    · simp only [dite_eq_right hi]
      exact measurable_snd
  have hArg : Measurable (fun z : X => (z.1.1,z.1.2,z.2.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.snd)
  have hFinal : Measurable (fun z : X =>
      (⟨m,z.2.1,(if hi : z.1.1 < m then Function.update z.2.2 ⟨z.1.1,hi⟩ z.1.2 else z.2.2)⟩ :
        Work n)) :=
    (measurable_sigmaMk (X := fun l => Entries n l × (Fin l → Division n)) m).comp
      (measurable_snd.fst.prodMk (h.comp hArg))
  exact hFinal

private def handoff {n : ℕ} (z : State n × History n × Division n) : State n :=
  (z.1.1,z.1.2.1+1,writeWork z.1.2.1 z.2.2 z.1.2.2)

private theorem measurable_handoff {n : ℕ} : Measurable (@handoff n) := by
  have hSucc : Measurable (fun t : ℕ => t+1) := measurable_of_countable _
  exact measurable_fst.fst.prodMk ((hSucc.comp measurable_fst.snd.fst).prodMk
    (measurable_writeWork.comp ((measurable_fst.snd.fst.prodMk measurable_snd.snd).prodMk
      measurable_fst.snd.snd)))

private def done {n : ℕ} (normalize : Interval × Division n → Division n) (s : State n) :
    Unit ⊕ Division n :=
  if s.2.1 < s.2.2.1 then .inl () else .inr (normalize (s.1.1,joined s.2.2))

private theorem measurable_done {n : ℕ} (normalize : Interval × Division n → Division n)
    (hnormalize : Measurable normalize) : Measurable (done normalize) := by
  have hx : Measurable (fun s : State n => s.2.1) := measurable_snd.fst
  have hy : Measurable (fun s : State n => s.2.2.1) :=
    measurable_workSize.comp measurable_snd.snd
  exact Measurable.ite (measurableSet_lt hx hy) measurable_const
    (measurable_inr.comp (hnormalize.comp (measurable_fst.fst.prodMk
      (measurable_joined.comp measurable_snd.snd))))

private def ownerTwo {n : ℕ} (i k : Agent n) : Agent 2 → Agent n :=
  fun j => if j = 0 then i else k

private def onlySlot {n : ℕ} (I : Interval) (i : Agent n) : Division n :=
  ⟨1,fun _ => (i,I)⟩

/-- Return an already observed division without a query. -/
def immediate {n : ℕ} (D : Division n) : Protocol n :=
  ⟨fun _ => .inr (.inr D),measurable_const⟩

private def child {n : ℕ} (default : Agent n)
    (route : Calls.RouteInput (Interval × ℝ) 2 n → Protocol n)
    (z : State n × History n) : Protocol n :=
  let cell := cellAt default z.1
  if cell.2.1 = cell.2.2 then immediate (onlySlot cell.1 cell.2.1)
  else route ((cell.1,z.1.1.2.2.2),ownerTwo cell.2.1 cell.2.2,(fun _ => 1),z.2)

private theorem measurable_child {n : ℕ} (default : Agent n)
    (route : Calls.RouteInput (Interval × ℝ) 2 n → Protocol n)
    (hRoute : Calls.MeasurableFamily route) :
    Calls.MeasurableFamily (child default route) := by
  let X := (State n × History n) × History n
  have hCell : Measurable (fun z : X => cellAt default z.1.1) :=
    (measurable_cellAt default).comp measurable_fst.fst
  have hOwner : Measurable (fun z : X =>
      ownerTwo (cellAt default z.1.1).2.1 (cellAt default z.1.1).2.2) := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i = 0
    · simpa only [ownerTwo,ite_eq_left hi] using hCell.snd.fst
    · simpa only [ownerTwo,ite_eq_right hi] using hCell.snd.snd
  have hOne : Measurable (fun z : X =>
      onlySlot (cellAt default z.1.1).1 (cellAt default z.1.1).2.1) :=
    (measurable_sigmaMk (X := fun l => Entries n l) 1).comp
      (Measurable.of_eval fun _ => hCell.snd.fst.prodMk hCell.fst)
  have hArgs : Measurable (fun z : X =>
      (((cellAt default z.1.1).1,z.1.1.1.2.2.2),
        ownerTwo (cellAt default z.1.1).2.1 (cellAt default z.1.1).2.2,
        (fun _ : Agent n => (1 : ℝ)),z.1.2)) :=
    (hCell.fst.prodMk measurable_fst.fst.fst.snd.snd.snd).prodMk
      (hOwner.prodMk ((measurable_const (a := fun _ : Agent n => (1 : ℝ))).prodMk
        measurable_fst.snd))
  let action (z : X) : Step n :=
    if (cellAt default z.1.1).2.1 = (cellAt default z.1.1).2.2
    then .inr (.inr (onlySlot (cellAt default z.1.1).1 (cellAt default z.1.1).2.1))
    else (route (((cellAt default z.1.1).1,z.1.1.1.2.2.2),
      ownerTwo (cellAt default z.1.1).2.1 (cellAt default z.1.1).2.2,
      (fun _ : Agent n => (1 : ℝ)),z.1.2)).next z.2
  have ha : Measurable action := Measurable.ite (measurableSet_eq_fun hCell.snd.fst hCell.snd.snd)
    (measurable_inr.comp (measurable_inr.comp hOne)) (hRoute.comp (hArgs.prodMk measurable_snd))
  unfold Calls.MeasurableFamily
  convert ha using 1
  funext z
  by_cases he : (cellAt default z.1.1).2.1 = (cellAt default z.1.1).2.2
  · simp [child,action,immediate,he]
  · simp [child,action,he]

private def program {n : ℕ} (default : Agent n)
    (route : Calls.RouteInput (Interval × ℝ) 2 n → Protocol n)
    (hRoute : Calls.MeasurableFamily route) (normalize : Interval × Division n → Division n)
    (hNorm : Measurable normalize) : FiniteCalls.Program (State n) n :=
  ⟨child default route,measurable_child default route hRoute,
    done normalize,measurable_done normalize hNorm,handoff,measurable_handoff,default⟩

open WeightedTwo (ShareAllowed splitFactor)

private def localTarget {n : ℕ} (μ : Profile n) (cell : Cell n) (lam : ℝ) (i : Agent n) : ℝ :=
  ((if cell.2.1 = i then lam else 0) + (if cell.2.2 = i then 1-lam else 0)) *
    (μ i).measure.real cell.1.points

private def CellGood {n : ℕ} (kind : Kind) (μ : Profile n) (cell : Cell n) (lam : ℝ)
    (h : History n) (D : Division n) : Prop :=
  CanonicalOn cell.1 D ∧
    (∀ i, ShareAllowed kind ((μ i).measure.real (D.piece i)) (localTarget μ cell lam i)) ∧
    D.1 ≤ 7 ∧ FreshCuts {cell.1.1,cell.1.2.1} h D

private theorem onlySlot_canonical {n : ℕ} (I : Interval) (i : Agent n) (hI : I.1 < I.2.1) :
    CanonicalOn I (onlySlot I i) := by
  let c : Fin 2 → Point := Fin.cons I.1 (Fin.cons I.2.1 Fin.elim0)
  have hc : StrictMono c := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp [c] at huv ⊢
    exact hI
  refine ⟨c,hc,rfl,rfl,?_⟩
  intro j
  change Fin 1 at j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  change I.points = slot I I.1 I.2.1 (1=1)
  symm
  apply Set.inter_eq_left.2
  intro x hx
  have h := interval_le hx
  rcases lt_or_eq_of_le h.2 with ht | he
  · exact Or.inl ⟨h.1,ht⟩
  · exact Or.inr (by simpa using he)

private theorem onlySlot_piece {n : ℕ} (I : Interval) (i j : Agent n) :
    (onlySlot I i).piece j = if i=j then I.points else ∅ := by
  change (⋃ _ : Fin 1, if i=j then I.points else ∅) = _
  rw [iUnion_const]

private theorem equalOwner_cellGood {n : ℕ} (kind : Kind) (μ : Profile n) (I : Interval)
    (i : Agent n) (lam : ℝ) (hI : I.1<I.2.1) (H : History n) :
    CellGood kind μ (I,i,i) lam H (onlySlot I i) := by
  refine ⟨onlySlot_canonical I i hI, ?_, by change 1 ≤ 7; decide, ?_⟩
  · intro j
    by_cases hij : i=j
    · rw [onlySlot_piece, ite_eq_left hij, localTarget]
      simp only [ite_eq_left hij]
      rw [show lam + (1-lam) = 1 by ring, one_mul]
      cases kind <;> exact le_rfl
    · rw [onlySlot_piece, ite_eq_right hij, localTarget]
      simp only [ite_eq_right hij, measureReal_empty, zero_add, zero_mul]
      cases kind <;> exact le_rfl
  · intro x hx
    obtain ⟨hEnd,hne⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨j,hj⟩ := mem_endpoints.1 hEnd
    change x = I.1 ∨ x = I.2.1 at hj
    exact (hne (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hj)).elim

private theorem relabel_canonical {n m : ℕ} (owner : Agent m → Agent n)
    (I : Interval) {D : Division m} (h : CanonicalOn I D) :
    CanonicalOn I (Calls.relabel owner D) :=
  h

private theorem relabel_endpoints {n m : ℕ} (owner : Agent m → Agent n) (D : Division m) :
    endpoints (Calls.relabel owner D) = endpoints D := by
  ext x
  simp only [mem_endpoints]
  rfl

private theorem ownerTwo_injective {n : ℕ} {i k : Agent n} (hne : i ≠ k) :
    Function.Injective (ownerTwo i k) := by
  intro j l hj
  fin_cases j <;> fin_cases l <;> simp_all [ownerTwo]

private theorem relabel_piece_owner {n m : ℕ} (owner : Agent m → Agent n)
    (h : Function.Injective owner) (D : Division m) (i : Agent m) :
    (Calls.relabel owner D).piece (owner i) = D.piece i := by
  ext x
  simp [Division.piece, Calls.relabel, h.eq_iff]

private theorem relabel_piece_missing {n m : ℕ} (owner : Agent m → Agent n)
    (D : Division m) (i : Agent n) (h : i ∉ range owner) :
    (Calls.relabel owner D).piece i = ∅ := by
  have hn (k : Fin D.1) : owner (D.2 k).1 ≠ i := fun he => h ⟨_,he⟩
  simp [Division.piece, Calls.relabel, hn]

private theorem lift_two_cell {n : ℕ} (kind : Kind) (μ : Profile n) (I : Interval)
    (i k : Agent n) (hne : i ≠ k) (lam : ℝ) (h : History n) (localHistory : History 2)
    (D : Division 2)
    (hCan : CanonicalOn I D)
    (hMass : WeightedTwo.MeetsOn kind I.points (WeightedTwo.twoWeights lam)
      (μ ∘ ownerTwo i k) D)
    (hCount : D.1 ≤ 7) (hCuts : FreshCuts {I.1,I.2.1} localHistory D) :
    CellGood kind μ (I,i,k) lam (Calls.liftHistory (fun _ => 1) (ownerTwo i k) h localHistory)
      (Calls.relabel (ownerTwo i k) D) := by
  refine ⟨relabel_canonical _ I hCan, ?_, hCount, ?_⟩
  · intro j
    have hInj := ownerTwo_injective hne
    by_cases hj : j = i
    · subst j
      have he : ownerTwo i k 0 = i := by simp [ownerTwo]
      have hEq := relabel_piece_owner (ownerTwo i k) hInj D 0
      rw [he] at hEq
      rw [hEq, localTarget]
      simpa [WeightedTwo.MeetsOn, WeightedTwo.twoWeights,ownerTwo,hne.symm] using hMass 0
    · by_cases hj' : j = k
      · subst j
        have he : ownerTwo i k 1 = k := by simp [ownerTwo]
        have hEq := relabel_piece_owner (ownerTwo i k) hInj D 1
        rw [he] at hEq
        rw [hEq,localTarget]
        simpa [WeightedTwo.MeetsOn, WeightedTwo.twoWeights,ownerTwo,hne] using hMass 1
      · have hMissing : j ∉ range (ownerTwo i k) := by
          rintro ⟨u,hu⟩
          fin_cases u
          · exact hj (by simpa [ownerTwo] using hu.symm)
          · exact hj' (by simpa [ownerTwo] using hu.symm)
        rw [relabel_piece_missing _ _ _ hMissing,localTarget]
        simp only [ite_eq_right (Ne.symm hj),ite_eq_right (Ne.symm hj'),
          measureReal_empty,zero_add,zero_mul]
        cases kind <;> exact le_rfl
  · intro x hx
    have hloc : x ∈ endpoints D \ ({I.1,I.2.1} : Finset Point) := by
      simpa only [relabel_endpoints] using hx
    exact FiniteCalls.lifted_cuts _ _ _ _ _ (Or.inr (hCuts x hloc))

private theorem onePullback {n : ℕ} (μ : Profile n) (owner : Agent 2 → Agent n) :
    Calls.ScaledPullback μ (μ ∘ owner) owner (fun _ => 1) := by
  intro j
  exact ⟨by norm_num, fun S => by simp⟩

private theorem cut_push {n : ℕ} (H : History n) (e : Event n) (x : Point) :
    H.HasCut x → (H.push e).HasCut x := by
  rintro ⟨j,q,hj⟩
  exact ⟨j.succ,q, by simpa only [History.push,Fin.cons_succ] using hj⟩

/-- A fixed division is returned at the supplied physical entry with zero charge. -/
theorem immediate_certified {n : ℕ} (μ : Profile n) (policy : CutPolicy n)
    (entry : History n) (tr : QueryHistory n) (D : Division n) (B : ℝ≥0∞) :
    FiniteCalls.Certified (immediate D) μ policy entry tr B
      (fun H A => H=entry ∧ A=D) := by
  have hr (seed : Seed) : (immediate D).runFrom μ policy seed (.running entry tr 0) 1 =
      .returned entry D tr.1 := rfl
  have habs (seed : Seed) (t : ℕ) (ht : 1≤t) :
      (immediate D).runFrom μ policy seed (.running entry tr 0) t =
        .returned entry D tr.1 :=
    Replay.runFrom_return_absorbing _ _ _ _ _ (hr seed) ht
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro seed t H T d h
    trivial
  · intro seed t H A q ho
    have ht : 1 ≤ t := by
      by_contra! hf
      have he : t = 0 := by omega
      subst t
      cases ho
    rw [habs seed t ht] at ho
    cases ho
    exact ⟨rfl,rfl⟩
  · exact Filter.Eventually.of_forall fun seed => ⟨1,entry,D,tr.1,hr seed⟩
  · have hCost (seed : Seed) (t : ℕ) : Calls.PrefixCharge (immediate D) μ policy seed
        (.running entry tr 0) t = 0 := by
      cases t with
      | zero => simp [Calls.PrefixCharge,Protocol.runFrom,RunState.queryCount]
      | succ t =>
        simp only [Calls.PrefixCharge,habs seed (t+1) (Nat.succ_le_succ (Nat.zero_le t)),
          RunState.queryCount,Nat.sub_self,Nat.cast_zero]
    simp only [FiniteCalls.MeanCharge,hCost,iSup_const,lintegral_zero]
    exact zero_le
  · intro seed t H T d ho
    have ht : t=0 := by
      by_contra he
      rw [habs seed t (by omega)] at ho
      cases ho
    subst t
    exact ⟨1,by decide,Or.inr ⟨entry,D,tr.1,hr seed⟩⟩

private theorem certified_mono {n : ℕ} {p : Protocol n} {μ : Profile n} {policy : CutPolicy n}
    {entry : History n} {tr : QueryHistory n} {B : ℝ≥0∞} {P Q : History n → Division n → Prop}
    (hp : FiniteCalls.Certified p μ policy entry tr B P) (h : ∀ H D, P H D → Q H D) :
    FiniteCalls.Certified p μ policy entry tr B Q :=
  ⟨hp.1,fun seed t H D q ht => h H D (hp.2.1 seed t H D q ht),hp.2.2⟩

private theorem localSplits_certified (fam : Interval × ℝ → Protocol 2) (kind : Kind)
    (C : ℝ) (I : Interval) (lam : ℝ) (μ : Profile 2)
    (hs : WeightedTwo.SplitterSpec (fam (I,lam)) (C*splitFactor lam) fun prof h D =>
      CanonicalOn I D ∧ WeightedTwo.MeetsOn kind I.points (WeightedTwo.twoWeights lam) prof D ∧
        D.1≤7 ∧ FreshCuts {I.1,I.2.1} h D) :
    ∀ localPolicy : CutPolicy 2, localPolicy.Legal μ →
      FiniteCalls.Certified (fam (I,lam)) μ localPolicy History.empty QueryHistory.empty
        (ENNReal.ofReal (C*splitFactor lam)) fun h D =>
          CanonicalOn I D ∧ WeightedTwo.MeetsOn kind I.points (WeightedTwo.twoWeights lam) μ D ∧
            D.1≤7 ∧ FreshCuts {I.1,I.2.1} h D := by
  intro policy hP
  obtain ⟨hLeg,hReturn,hTerm,hCost,hGap⟩ := hs μ policy hP
  refine ⟨hLeg,hReturn,hTerm,?_,hGap policy hP⟩
  simpa only [FiniteCalls.MeanCharge,Calls.PrefixCharge,RunState.queryCount,
    QueryHistory.empty,Nat.sub_zero,Protocol.run,Protocol.queryCost,Protocol.expectedQueries]
    using hCost

private theorem canonical_geometry {n : ℕ} (I : Interval) (D : Division n)
    (hI : I.1 < I.2.1) (h : CanonicalOn I D) :
    DisjointSlots D ∧ Owns D I.points ∧
      ∀ j : Fin D.1, I.1 ≤ (D.2 j).2.1 ∧ (D.2 j).2.2.1 ≤ I.2.1 := by
  obtain ⟨c,hc,hL,hR,hSlots⟩ := h
  have hRaw := canonical_raw I c hc hL hR hSlots
  refine ⟨sorted_disjoint_slots c hc hSlots hRaw, sorted_owns hI c hc hL hR hSlots,
    fun j => ?_⟩
  rw [(hRaw j).1,(hRaw j).2,← hL,← hR]
  exact ⟨hc.monotone (Fin.zero_le _),hc.monotone (Fin.le_last _)⟩

private def savedCell {n : ℕ} (default : Agent n) (P Q R : Division n) (j : Fin R.1) : Cell n :=
  let I := (R.2 j).2
  (I,ownerAt default P.2 I.1,ownerAt default Q.2 I.1)

private theorem fixed_cellAt {n : ℕ} (default : Agent n) (I : Interval) (P Q R : Division n)
    (lam : ℝ) (t : ℕ) (data : Fin R.1 → Division n) (ht : t < R.1) :
    cellAt default ((I,P,Q,lam),t,⟨R.1,R.2,data⟩) =
      savedCell default P Q R ⟨t,ht⟩ := by
  simp [cellAt, savedCell, workSpan, ht]

private theorem cellGood_push {n : ℕ} {kind : Kind} {μ : Profile n} {cell : Cell n}
    {lam : ℝ} {h H : History n} {A : Division n}
    (hf : ∀ x, h.HasCut x → H.HasCut x) (ha : CellGood kind μ cell lam h A) :
    CellGood kind μ cell lam H A :=
  ⟨ha.1,ha.2.1,ha.2.2.1,fun x hx => hf x (ha.2.2.2 x hx)⟩

private theorem source_mass {n : ℕ} (I : Interval) (P R : Division n) (μ : CakeMeasure)
    (i : Agent n) (hP : Owns P I.points) (hR : Owns R I.points)
    (hd : DisjointSlots R) (pick : Fin R.1 → Fin P.1)
    (hMap : ∀ j, (R.2 j).2.points ⊆ (P.2 (pick j)).2.points) :
    μ.measure.real (P.piece i) =
      ∑ j : Fin R.1, if (P.2 (pick j)).1 = i then μ.measure.real (R.2 j).2.points else 0 := by
  let S (j : Fin R.1) := if (P.2 (pick j)).1=i then (R.2 j).2.points else ∅
  have he : P.piece i = ⋃ j, S j := by
    ext x
    constructor
    · intro hx
      have hX : x ∈ I.points := hP.1 ▸ (Concatenation.piece_subset_covered P i hx)
      obtain ⟨j,hJ,_⟩ := hR.2 x hX
      have hS := hMap j hJ
      obtain ⟨k,hK,hUnique⟩ := hP.2 x hX
      have hEq : pick j = k := hUnique _ hS
      have hLabel : (P.2 (pick j)).1=i := by
        rw [hEq]
        exact (mem_piece_iff_label hK hUnique).1 hx
      exact mem_iUnion.2 ⟨j,by simpa only [S,ite_eq_left hLabel] using hJ⟩
    · intro hx
      obtain ⟨j,hJ⟩ := mem_iUnion.1 hx
      by_cases h : (P.2 (pick j)).1 = i
      · have hp := hMap j (by simpa only [S,ite_eq_left h] using hJ)
        exact mem_iUnion.2 ⟨pick j,by simpa only [ite_eq_left h] using hp⟩
      · simp [S,h] at hJ
  have hsub (j : Fin R.1) : S j ⊆ (R.2 j).2.points := by
    by_cases h : (P.2 (pick j)).1 = i <;> simp [S,h]
  have hMeasSlot (J : Interval) : MeasurableSet J.points := by
    cases hL : J.2.2.1 <;> cases hR : J.2.2.2 <;>
      simp only [Interval.points,hL,hR,Bool.false_eq_true,ite_false,ite_true,
        Set.ofPred_and] <;>
      first
      | exact measurableSet_Ioi.inter measurableSet_Iio
      | exact measurableSet_Ioi.inter measurableSet_Iic
      | exact measurableSet_Ici.inter measurableSet_Iio
      | exact measurableSet_Ici.inter measurableSet_Iic
  have hMeas (j : Fin R.1) : MeasurableSet (S j) := by
    by_cases he : (P.2 (pick j)).1=i
    · simpa only [S,ite_eq_left he] using hMeasSlot (R.2 j).2
    · simp [S,he]
  rw [he,measureReal_iUnion_fintype
    (fun j k hne => (Concatenation.pairwiseDisjoint_slots hd hne).mono (hsub j) (hsub k)) hMeas]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (P.2 (pick j)).1=i <;> simp [S,h]

/-- Adding disjoint cell divisions sums the resulting piece masses. -/
theorem joined_mass {n : ℕ} (R : Division n) (cells : Fin R.1 → Division n)
    (hR : DisjointSlots R) (hOwn : ∀ j, Owns (cells j) (R.2 j).2.points)
    (μ : CakeMeasure) (i : Agent n) :
    μ.measure.real ((Concatenation.joinAt R.1 cells).piece i) =
      ∑ j, μ.measure.real ((cells j).piece i) := by
  have hsub (j : Fin R.1) : (cells j).piece i ⊆ (R.2 j).2.points :=
    (hOwn j).1 ▸ Concatenation.piece_subset_covered (cells j) i
  rw [Concatenation.joinAt_piece, measureReal_iUnion_fintype
    (fun j k he => (Concatenation.pairwiseDisjoint_slots hR he).mono (hsub j) (hsub k))
    (fun j => Concatenation.measurableSet_piece _ _) ]

private def FinalGood {n : ℕ} (kind : Kind) (μ : Profile n) (inputs : MixInput n)
    (h : History n) (A : Division n) : Prop :=
  CanonicalOn inputs.1 A ∧ Mixes kind inputs.2.1 inputs.2.2.1 inputs.2.2.2 μ A ∧
    A.1 ≤ 7 * (inputs.2.1.1 + inputs.2.2.1.1 - 1) ∧
      FreshCuts (endpoints inputs.2.1 ∪ endpoints inputs.2.2.1) h A

private theorem finish_mix {n : ℕ} (kind : Kind) (μ : Profile n) (default : Agent n)
    (I : Interval) (P Q R : Division n) (lam : ℝ) (hI : I.1 < I.2.1)
    (hP : CanonicalOn I P) (hQ : CanonicalOn I Q) (hR : CanonicalOn I R)
    (hRcount : R.1 ≤ P.1 + Q.1 - 1) (hRends : endpoints R ⊆ endpoints P ∪ endpoints Q)
    (p : Fin R.1 → Fin P.1) (q : Fin R.1 → Fin Q.1)
    (hMap : ∀ j, (R.2 j).2.points ⊆ (P.2 (p j)).2.points ∧
      (R.2 j).2.points ⊆ (Q.2 (q j)).2.points ∧
      ownerAt default P.2 (R.2 j).2.1 = (P.2 (p j)).1 ∧
      ownerAt default Q.2 (R.2 j).2.1 = (Q.2 (q j)).1)
    (render : Interval × Division n → Division n)
    (hRender : ∀ (J : Interval) (D : Division n), J.1<J.2.1 → DisjointSlots D →
      covered D = J.points →
      let A := render (J,D)
      CanonicalOn J A ∧ A.1 = D.1 ∧ endpoints A = endpoints D ∧
        (∀ (μ : CakeMeasure) i, A.piece i =ᵐ[μ.measure] D.piece i) ∧
        (∀ i, D.piece i = ∅ → A.piece i = ∅))
    (h : History n) (cells : Fin R.1 → Division n)
    (hCells : ∀ j, CellGood kind μ (savedCell default P Q R j) lam h (cells j)) :
    FinalGood kind μ (I,P,Q,lam) h (render (I,Concatenation.joinAt R.1 cells)) := by
  obtain ⟨hRdis,hRown,hRbounds⟩ := canonical_geometry I R hI hR
  have hGeo (j : Fin R.1) := canonical_geometry (R.2 j).2 (cells j) (hRdis j).1 (hCells j).1
  let D := Concatenation.joinAt R.1 cells
  have hOwn (j : Fin R.1) : Owns (cells j) (R.2 j).2.points := (hGeo j).2.1
  have hDis : DisjointSlots D := by
    apply disjoint_join cells (fun j => (hGeo j).1)
    intro j k hjk u v
    have hSub (j : Fin R.1) (l : Fin (cells j).1) :
        ((cells j).2 l).2.points ⊆ (R.2 j).2.points :=
      (hOwn j).1 ▸ subset_iUnion (fun l => ((cells j).2 l).2.points) l
    exact ⟨((hGeo j).2.2 u).2.trans (((hRdis j).2 k hjk).1.trans ((hGeo k).2.2 v).1),
      ((hRdis j).2 k hjk).2.mono (hSub j u) (hSub k v)⟩
  have hCover : covered D = I.points :=
    (Concatenation.join_covers R cells hOwn).trans hRown.1
  obtain ⟨hCan,hCount,hEnds,hAE,_⟩ := hRender I D hI hDis hCover
  refine ⟨hCan, ?_, ?_, ?_⟩
  · intro i
    have hPmass := source_mass I P R (μ i) i (canonical_geometry I P hI hP).2.1 hRown
      hRdis p (fun j => (hMap j).1)
    have hQmass := source_mass I Q R (μ i) i (canonical_geometry I Q hI hQ).2.1 hRown
      hRdis q (fun j => (hMap j).2.1)
    have hSame := measureReal_congr (hAE (μ i) i)
    have hSumTargets :
        lam * (μ i).measure.real (P.piece i) + (1-lam) * (μ i).measure.real (Q.piece i) =
          ∑ j, localTarget μ (savedCell default P Q R j) lam i := by
      rw [hPmass,hQmass,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have h₁ := (hMap j).2.2.1
      have h₂ := (hMap j).2.2.2
      unfold localTarget savedCell
      dsimp only
      simp only [h₁,h₂]
      split_ifs <;> ring
    change ShareAllowed kind ((μ i).measure.real ((render (I,D)).piece i))
      (lam * (μ i).measure.real (P.piece i) + (1-lam) * (μ i).measure.real (Q.piece i))
    rw [hSame, joined_mass R cells hRdis hOwn, hSumTargets]
    cases kind with
    | cake => exact Finset.sum_le_sum fun j _ => (hCells j).2.1 i
    | burntCake => exact Finset.sum_le_sum fun j _ => (hCells j).2.1 i
  · change (render (I,D)).1 ≤ 7 * (P.1+Q.1-1)
    rw [hCount,show D.1 = ∑ j, (cells j).1 from Concatenation.joinAt_count cells]
    have hBound : (∑ j : Fin R.1,(cells j).1) ≤ ∑ _j : Fin R.1, (7:ℕ) :=
      Finset.sum_le_sum fun j _ => (hCells j).2.2.1
    exact (by simpa [Nat.mul_comm] using hBound : (∑ j,(cells j).1) ≤ 7*R.1).trans
      (Nat.mul_le_mul_left 7 hRcount)
  · intro x hx
    obtain ⟨he,hNot⟩ := Finset.mem_sdiff.1 hx
    change x ∈ endpoints (render (I,D)) at he
    rw [hEnds,show endpoints D = _ from Concatenation.joinAt_endpoints cells] at he
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.1 he
    have hn : x ∉ ({(R.2 j).2.1,(R.2 j).2.2.1} : Finset Point) := by
      intro hx
      apply hNot
      apply hRends
      by_cases he : x=(R.2 j).2.1
      · exact mem_endpoints.2 ⟨j,Or.inl he⟩
      · exact mem_endpoints.2 ⟨j,Or.inr (by simpa [he] using hx)⟩
    exact (hCells j).2.2.2 x (Finset.mem_sdiff.2 ⟨hj,hn⟩)

private def entryState {n : ℕ} (default : Agent n) (x : MixInput n) :
    (ℕ × State n) × History n :=
  let R := refine default x.1 x.2.1 x.2.2.1
  ((R.1,x,0,workInit R),History.empty)

set_option maxHeartbeats 5000000 in
private theorem measurable_entryState {n : ℕ} (default : Agent n) :
    Measurable (entryState default) := by
  have hin : Measurable (fun x : MixInput n => (x.1,x.2.1,x.2.2.1)) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)
  have hR : Measurable (fun x : MixInput n => refine default x.1 x.2.1 x.2.2.1) :=
    (measurable_refine default).comp hin
  have hw : Measurable (fun x : MixInput n => workInit (refine default x.1 x.2.1 x.2.2.1)) :=
    measurable_workInit.comp hR
  have hs : Measurable (fun x : MixInput n => (refine default x.1 x.2.1 x.2.2.1).1) :=
    measurable_workSize.comp hw
  exact (hs.prodMk (measurable_id.prodMk (measurable_const.prodMk hw))).prodMk measurable_const

private theorem splitFactor_ge_one {lam : ℝ} (hL : 0<lam) (hR : lam<1) :
    1 ≤ splitFactor lam := by
  have hm : 0 < min lam (1-lam) := lt_min hL (sub_pos.mpr hR)
  have hle : min lam (1-lam) ≤ 1 := (min_le_left _ _).trans hR.le
  have hratio : (1:ℝ) ≤ 1 / min lam (1-lam) :=
    (le_div_iff₀ hm).2 (by simpa using hle)
  unfold splitFactor
  linarith [Real.log_nonneg hratio]

private theorem cost_cells {C lam : ℝ} {P Q R : ℕ} (hC : 0<C)
    (hF : 1 ≤ splitFactor lam) (hR : R ≤ P+Q) :
    (R : ℝ≥0∞) * (ENNReal.ofReal (C * splitFactor lam) + 1) ≤
      ENNReal.ofReal ((C+1) * ((P : ℝ)+Q) * splitFactor lam) := by
  have hnonneg : 0 ≤ splitFactor lam := zero_le_one.trans hF
  have hK : 0 ≤ C * splitFactor lam := mul_nonneg hC.le hnonneg
  have hc : C * splitFactor lam + 1 ≤ (C+1)*splitFactor lam := by linarith
  have hc' : ENNReal.ofReal (C * splitFactor lam) + 1 ≤
      ENNReal.ofReal ((C+1)*splitFactor lam) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hK zero_le_one]
    exact ENNReal.ofReal_le_ofReal hc
  calc
    _ ≤ (((P+Q : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((C+1)*splitFactor lam)) :=
      mul_le_mul' (by exact_mod_cast hR) hc'
    _ = _ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg (P+Q))]
      push_cast
      congr 1
      ring

private theorem canonicalFamily (kind : Kind) (C : ℝ) (hC : 0<C)
    (two : Interval × ℝ → Protocol 2) (hTwo : Calls.MeasurableFamily two)
    (hSpec : ∀ (I : Interval) (lam : ℝ), I.1<I.2.1 → 0<lam → lam<1 →
      WeightedTwo.SplitterSpec (two (I,lam)) (C*splitFactor lam) fun prof h D =>
        CanonicalOn I D ∧ WeightedTwo.MeetsOn kind I.points (WeightedTwo.twoWeights lam) prof D ∧
          D.1≤7 ∧ FreshCuts {I.1,I.2.1} h D)
    (n : ℕ) :
    ∃ family : MixInput n → Protocol n,
      Calls.MeasurableFamily family ∧ ∀ (I : Interval) (P Q : Division n) (lam : ℝ),
        I.1<I.2.1 → CanonicalOn I P → CanonicalOn I Q → 0<lam → lam<1 →
        WeightedTwo.SplitterSpec (family (I,P,Q,lam)) ((C+1)*((P.1:ℝ)+Q.1)*splitFactor lam)
          fun prof h D => FinalGood kind prof (I,P,Q,lam) h D := by
  by_cases hn : n=0
  · subst n
    let D : Division 0 := ⟨0,Fin.elim0⟩
    refine ⟨fun _ => immediate D,measurable_const,?_⟩
    intro I P Q lam hI hP _ _ _
    obtain ⟨c,_,hL,hR,_⟩ := hP
    have hPos := canonical_count_pos hI c hL hR
    exact (P.2 ⟨0,hPos⟩).1.elim0
  let default : Agent n := ⟨0,Nat.pos_of_ne_zero hn⟩
  obtain ⟨route,hRoute,hRouteSpec⟩ := FiniteCalls.routedCertified (n := n) two hTwo
  obtain ⟨norm,hNorm,hNormSpec⟩ := SlotReplacement.normalizeFlags n
  let prog := program default route hRoute norm hNorm
  obtain ⟨compiled,hCompiled,hEngine⟩ := FiniteCalls.compile prog
  let family (x : MixInput n) := compiled (entryState default x)
  have hf : Calls.MeasurableFamily family :=
    hCompiled.comp (((measurable_entryState default).comp measurable_fst).prodMk measurable_snd)
  refine ⟨family,hf,?_⟩
  intro I P Q lam hI hP hQ hLam₀ hLam₁ μ
  let x : MixInput n := (I,P,Q,lam)
  let R := refine default I P Q
  let start : State n := (x,0,workInit R)
  obtain ⟨left,right,hR,hCount,hEnds,hMap⟩ := refine_spec default I P Q hI hP hQ
  have hOrdered := (canonical_geometry I R hI hR).1
  let B : ℝ≥0∞ := ENNReal.ofReal (C*splitFactor lam)
  let rank (s : State n) := s.2.2.1-s.2.1
  let credit (s : State n) := (rank s : ℝ≥0∞) * (B+1)
  let inv (s : State n) (h : History n) :=
    ∃ (t : ℕ) (cells : Fin R.1 → Division n), t≤R.1 ∧
      s=(x,t,⟨R.1,R.2,cells⟩) ∧
      ∀ j : Fin R.1, j.val<t → CellGood kind μ (savedCell default P Q R j) lam h (cells j)
  have hFinish : ∀ s h D, inv s h → prog.done s = .inr D → FinalGood kind μ x h D := by
    intro s h D hs hterm
    rcases hs with ⟨t,cells,ht,rfl,hCells⟩
    have hn : ¬t<R.1 := by
      intro hlt
      simp [prog,program,done,hlt] at hterm
    have htEq : t=R.1 := ht.antisymm (Nat.le_of_not_gt hn)
    have he : norm (I,Concatenation.joinAt R.1 cells) = D := by
      simpa [prog,program,done,joined,Concatenation.join,x,hn] using hterm
    subst D
    exact finish_mix kind μ default I P Q R lam hI hP hQ hR hCount hEnds.le left right hMap
      norm hNormSpec h cells (fun j => hCells j (htEq ▸ j.isLt))
  have hReady (policy : CutPolicy n) (hPol : policy.Legal μ) :
      FiniteCalls.Certified (family x) μ policy History.empty QueryHistory.empty
        (credit start) (FinalGood kind μ x) := by
    have hStep : ∀ s h tr, inv s h → prog.done s = .inl () →
        0<rank s ∧ B+1≤credit s ∧
        FiniteCalls.Certified (prog.child (s,h)) μ policy h tr B fun H A =>
          let s' := prog.handoff (s,H,A)
          inv s' (H.push (.inl (FiniteCalls.padding prog.handoffAgent))) ∧
            rank s'<rank s ∧ B+1+credit s'≤credit s := by
      intro s h tr hs hgo
      rcases hs with ⟨t,cells,hle,rfl,hCells⟩
      let s : State n := (x,t,⟨R.1,R.2,cells⟩)
      have ht : t<R.1 := by
        by_contra! hnt
        simp [prog,program,done,not_lt_of_ge hnt] at hgo
      let j : Fin R.1 := ⟨t,ht⟩
      let cell := savedCell default P Q R j
      have hc : cellAt default s = cell := fixed_cellAt default I P Q R lam t cells ht
      have hp : 0<rank s := Nat.sub_pos_of_lt ht
      have hCredit : B+1≤credit s := by
        calc
          B+1 = 1*(B+1) := by rw [one_mul]
          _ ≤ credit s := mul_le_mul' (by exact_mod_cast hp) le_rfl
      refine ⟨hp,hCredit,?_⟩
      have hCellBound : cell.1.1 < cell.1.2.1 := (hOrdered j).1
      have hChild : FiniteCalls.Certified (prog.child (s,h)) μ policy h tr B fun H A =>
          CellGood kind μ cell lam H A ∧ ∀ z, h.HasCut z → H.HasCut z := by
        by_cases he : cell.2.1 = cell.2.2
        · have hEq : prog.child (s,h) = immediate (onlySlot cell.1 cell.2.1) := by
            change child default route (s,h) = _
            simp [child,hc,he]
          rw [hEq]
          apply certified_mono (immediate_certified μ policy h tr _ B)
          intro H A ha
          rcases ha with ⟨rfl,rfl⟩
          have hSame : cell = (cell.1,cell.2.1,cell.2.1) := Prod.ext rfl (Prod.ext rfl he.symm)
          refine ⟨?_, fun _ hz => hz⟩
          have hGood := equalOwner_cellGood kind μ cell.1 cell.2.1 lam hCellBound H
          exact hSame.symm ▸ hGood
        · have hEq : prog.child (s,h) = route ((cell.1,lam),
              ownerTwo cell.2.1 cell.2.2,(fun _ => 1),h) := by
            change child default route (s,h) = _
            simp [child,hc,he,s,x]
          rw [hEq]
          let owner := ownerTwo cell.2.1 cell.2.2
          have hr := hRouteSpec (cell.1,lam) owner (fun _ => 1) h μ (μ ∘ owner) policy tr B
            (fun H A => CanonicalOn cell.1 A ∧
              WeightedTwo.MeetsOn kind cell.1.points (WeightedTwo.twoWeights lam) (μ ∘ owner) A ∧
              A.1≤7 ∧ FreshCuts {cell.1.1,cell.1.2.1} H A)
            (onePullback μ owner) hPol
            (localSplits_certified two kind C cell.1 lam (μ ∘ owner)
              (hSpec cell.1 lam hCellBound hLam₀ hLam₁))
          refine certified_mono hr (fun H A hg => ?_)
          rcases hg with ⟨Hlocal,Alocal,rfl,rfl,hCan,hMass,hNum,hCuts⟩
          exact ⟨lift_two_cell kind μ cell.1 cell.2.1 cell.2.2 he lam h Hlocal Alocal
            hCan hMass hNum hCuts, fun z hz => FiniteCalls.lifted_cuts _ _ _ _ _ (Or.inl hz)⟩
      apply certified_mono hChild
      intro H A ha
      let cells' := Function.update cells j A
      have hEq : prog.handoff (s,H,A) = (x,t+1,⟨R.1,R.2,cells'⟩) := by
        change handoff (s,H,A) = _
        simp [handoff,writeWork,s,j,ht,cells']
      have hPast z (hz : h.HasCut z) : (H.push (.inl (FiniteCalls.padding default))).HasCut z :=
        cut_push H _ z (ha.2 z hz)
      rw [hEq]
      refine ⟨⟨t+1,cells',Nat.succ_le_of_lt ht,rfl,fun k hk => ?_⟩, ?_, ?_⟩
      · by_cases he : k=j
        · subst k
          have hg := cellGood_push (fun y => cut_push H (.inl (FiniteCalls.padding default)) y) ha.1
          simpa [cells',prog,program,Function.update_self] using hg
        · have hk' : k.val<t := by
            have hne : k.val≠t := fun hv => he (Fin.ext hv)
            omega
          have hg := cellGood_push hPast (hCells k hk')
          simpa [cells',prog,program,Function.update_of_ne he] using hg
      · change R.1-(t+1) < R.1-t
        omega
      · change B+1+((R.1-(t+1) : ℕ) : ℝ≥0∞)*(B+1) ≤
          ((R.1-t : ℕ) : ℝ≥0∞)*(B+1)
        have he : R.1-t=(R.1-(t+1))+1 := by omega
        rw [he,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    have hInv : inv start History.empty :=
      ⟨0,(workInit R).2.2,Nat.zero_le _,rfl,fun j hj => (Nat.not_lt_zero _ hj).elim⟩
    exact hEngine μ policy hPol inv (FinalGood kind μ x) rank credit (fun _ => B)
      hFinish hStep R.1 start History.empty QueryHistory.empty hInv (by simp [start,rank,workInit])
  intro policy hPol
  have h := hReady policy hPol
  refine ⟨h.1,h.2.1,h.2.2.1,?_,fun policy hPolicy => (hReady policy hPolicy).2.2.2.2⟩
  have hBudget : credit start ≤ ENNReal.ofReal ((C+1)*((P.1:ℝ)+Q.1)*splitFactor lam) := by
    have hc : R.1≤P.1+Q.1 := hCount.trans (Nat.sub_le _ _)
    simpa [credit,rank,start,workInit,B] using cost_cells hC (splitFactor_ge_one hLam₀ hLam₁) hc
  have heq : FiniteCalls.MeanCharge (family x) μ policy History.empty QueryHistory.empty =
      (family x).expectedQueries μ policy := by
    simp [FiniteCalls.MeanCharge,Calls.PrefixCharge,Protocol.expectedQueries,
      Protocol.queryCost,Protocol.run,RunState.queryCount,QueryHistory.empty]
  exact (heq ▸ h.2.2.2.1).trans hBudget

private theorem bounded_splitFactor {ζ lam : ℝ} (hζ : 0<ζ) (hL : ζ≤lam)
    (hR : lam≤1-ζ) : splitFactor lam ≤ 1+Real.log (1/ζ) := by
  have hm : ζ ≤ min lam (1-lam) := le_min hL (by linarith)
  have hn : 0 < min lam (1-lam) := hζ.trans_le hm
  unfold splitFactor
  exact add_le_add le_rfl (Real.log_le_log (by positivity) (one_div_le_one_div_of_le hζ hm))

/-- Combine the canonical common-refinement cells. The family with arbitrary
complete inputs preserves only their genuine interior boundaries. -/
theorem combine (kind : Kind) :
    ∃ C : ℝ, 0 < C ∧
      (∀ n, ∃ family : Interval × Division n × Division n × ℝ → Protocol n,
        Calls.MeasurableFamily family ∧ ∀ (I : Interval) (P Q : Division n) (lam : ℝ),
          I.1 < I.2.1 → CanonicalOn I P → CanonicalOn I Q → 0 < lam → lam < 1 →
          WeightedTwo.SplitterSpec (family (I, P, Q, lam))
            (C * ((P.1 : ℝ) + Q.1) * splitFactor lam)
            fun profile h A => CanonicalOn I A ∧ Mixes kind P Q lam profile A ∧
              A.1 ≤ 7 * (P.1 + Q.1 - 1) ∧ FreshCuts (endpoints P ∪ endpoints Q) h A) ∧
      ∀ ζ : ℝ, 0 < ζ →
        ∃ family : MixFamily kind ζ (C * (1 + Real.log (1 / ζ))),
          ∀ k (P Q : Division k) (lam : ℝ) (profile : Profile k),
            P.Complete → Q.Complete → 0 < lam → lam < 1 → ζ ≤ lam → lam ≤ 1 - ζ →
            PaidAt ((family.call k).protocol (P, Q, lam)) profile 4 := by
  obtain ⟨C,hC,hTwo⟩ := WeightedTwo.weightedTwo
  obtain ⟨two,hm,hSpec⟩ := hTwo kind
  choose fam hf hs using canonicalFamily kind C hC two hm hSpec
  refine ⟨C+1,by positivity,fun n => ⟨fam n,hf n,hs n⟩,?_⟩
  intro ζ hζ
  choose canon hc using minimalCanonicalizer
  let family (k : ℕ) : ProtocolFamily k (Division k × Division k × ℝ) :=
    ⟨fun z => fam k (whole,canon k z.1,canon k z.2.1,z.2.2), by
      have hh : Measurable (fun z : (Division k × Division k × ℝ) × History k =>
          (whole,canon k z.1.1,canon k z.1.2.1,z.1.2.2)) :=
        measurable_const.prodMk (((hc k).1.comp measurable_fst.fst).prodMk
          (((hc k).1.comp measurable_fst.snd.fst).prodMk measurable_fst.snd.snd))
      exact (hf k).comp (hh.prodMk measurable_snd)⟩
  let F : MixFamily kind ζ ((C+1)*(1+Real.log (1/ζ))) := ⟨family, ?_⟩
  · refine ⟨F,?_⟩
    intro k P Q lam μ hP hQ hL hR _ _ policy hPol
    have hp := (hc k).2 P hP
    have hq := (hc k).2 Q hQ
    exact (hs k whole (canon k P) (canon k Q) lam whole_bounds hp.1 hq.1 hL hR
      μ policy hPol).2.2.2.2 policy hPol
  · intro k P Q lam μ hP hQ _ hL hR hζL hζR policy hPol
    obtain ⟨hPCan,hPcount,hPmass,hPEnd⟩ := (hc k).2 P hP
    obtain ⟨hQCan,hQcount,hQmass,hQEnd⟩ := (hc k).2 Q hQ
    obtain ⟨hLeg,hSound,hTerm,hCost,_⟩ :=
      hs k whole (canon k P) (canon k Q) lam whole_bounds hPCan hQCan hL hR μ policy hPol
    refine ⟨hLeg,hTerm,?_,?_⟩
    · apply hCost.trans
      apply ENNReal.ofReal_le_ofReal
      have hsum : ((canon k P).1 : ℝ) + (canon k Q).1 ≤ (P.1 : ℝ) + Q.1 := by
        exact_mod_cast (Nat.add_le_add hPcount hQcount)
      have hFactor := bounded_splitFactor hζ hζL hζR
      have hPos : 0≤splitFactor lam := zero_le_one.trans (splitFactor_ge_one hL hR)
      calc
        _ ≤ (C+1)*((P.1 : ℝ)+Q.1)*splitFactor lam :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity)) hPos
        _ ≤ (C+1)*((P.1 : ℝ)+Q.1)*(1+Real.log (1/ζ)) :=
          mul_le_mul_of_nonneg_left hFactor (by positivity)
        _ = _ := by ring
    · intro seed t h A q hRet
      obtain ⟨hCan,hMix,hInt,hNew⟩ := hSound seed t h A q hRet
      refine ⟨fun x => (canonical_geometry whole A whole_bounds hCan).2.1.2 x (whole_contains x),
        hInt.trans (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.add_le_add hPcount hQcount))),
        ?_,?_⟩
      · intro i
        have he := hMix i
        change ShareAllowed kind ((μ i).measure.real (A.piece i))
          (lam * (μ i).measure.real ((canon k P).piece i) +
            (1-lam) * (μ i).measure.real ((canon k Q).piece i)) at he
        rw [hPmass μ i,hQmass μ i] at he
        exact he
      · intro x hx
        obtain ⟨hxl,hxr,i,hFront⟩ := hx
        have hEnd := frontier_piece_mem_endpoints A i hFront
        by_cases he : x ∈ endpoints (canon k P) ∪ endpoints (canon k Q)
        · rcases Finset.mem_union.1 he with hp | hq
          · exact Or.inl (hPEnd x hp hxl hxr)
          · exact Or.inr (Or.inl (hQEnd x hq hxl hxr))
        · exact Or.inr (Or.inr (hNew x (Finset.mem_sdiff.2 ⟨hEnd,he⟩)))


end Combine
end FairDivision.Cake
