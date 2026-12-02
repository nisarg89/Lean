import FairDivision.Cake.Geometry.DivisionGeometry
import FairDivision.Cake.Allocation.Weights
import FairDivision.Cake.Allocation.InsertionWeights
import FairDivision.Cake.Algorithms.WeightedTwoOnSlots
import FairDivision.Cake.Geometry.SlotReplacement
import FairDivision.Cake.Protocol.FiniteCalls

/-! # Successive weighted insertion of the positive roster -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024

noncomputable section

namespace FairDivision.Cake.WeightedMany

open MeasureTheory Set
open scoped BigOperators ENNReal Function
open WeightedTwo (MeasurableFamily MeetsOn ShareAllowed FreshCuts splitFactor)
open FairDivision.Cake.DivisionGeometry (endpoints)
open Concatenation (covered DisjointSlots Refines)
open InsertionWeights (Roster WeightSumOK positiveSupport bundle ratio splitCount)
open Rounding (prefixSum)

private abbrev Input (n : ℕ) := Interval × (Agent n → ℝ)
private abbrev State (n : ℕ) := Interval × Roster n × (ℕ × ℕ) × Division n × Division n

private abbrev span {n : ℕ} (s : State n) := s.1
private abbrev roster {n : ℕ} (s : State n) := s.2.1
private abbrev newcomer {n : ℕ} (s : State n) := s.2.2.1.1
private abbrev donor {n : ℕ} (s : State n) := s.2.2.1.2
private abbrev old {n : ℕ} (s : State n) := s.2.2.2.1
private abbrev current {n : ℕ} (s : State n) := s.2.2.2.2

private def agentAt {n : ℕ} (fallback : Agent n) (r : Roster n) (k : ℕ) : Agent n :=
  if hk : k < r.1 then r.2.1 ⟨k,hk⟩ else fallback

private def ratioAt {n : ℕ} (r : Roster n) (k : ℕ) : ℝ :=
  if hk : k < r.1 then ratio r.2.2 ⟨k,hk⟩ else 1/2

private theorem measurable_roster_slices {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} (f : Roster n × X → Y)
    (h : ∀ m, Measurable (fun z : ((Fin m → Agent n) × (Fin m → ℝ)) × X => f (⟨m,z.1⟩,z.2))) :
    Measurable f := by
  have hs : Measurable (fun z : X × Roster n => f (z.2,z.1)) := by
    apply Replay.measurable_prod_sigma
    intro m
    exact (h m).comp measurable_swap
  exact hs.comp measurable_swap

private theorem measurable_agentAt {n : ℕ} (fallback : Agent n) :
    Measurable (fun z : Roster n × ℕ => agentAt fallback z.1 z.2) := by
  apply measurable_roster_slices
  intro m
  apply measurable_from_prod_countable_left
  intro k
  by_cases h : k < m
  · simp only [agentAt,dite_eq_left h]
    exact (measurable_pi_apply (X := fun _ : Fin m => Agent n) ⟨k,h⟩).comp measurable_fst
  · simp [agentAt,h]

private theorem measurable_ratioAt {n : ℕ} :
    Measurable (fun z : Roster n × ℕ => ratioAt z.1 z.2) := by
  apply measurable_roster_slices
  intro m
  apply measurable_from_prod_countable_left
  intro k
  by_cases h : k < m
  · simp only [ratioAt,dite_eq_left h]
    exact (InsertionWeights.measurable_ratio m).comp (measurable_snd.prodMk
      (measurable_const (a := (⟨k,h⟩ : Fin m))))
  · simp [ratioAt,h]

private theorem measurable_roster_count {n : ℕ} : Measurable (fun z : Roster n => z.1) :=
  Measurable.of_comap_le (le_iInf fun m => MeasurableSpace.comap_le_iff_le_map.2
    (show Measurable (fun _ : (Fin m → Agent n) × (Fin m → ℝ) => m) from measurable_const))

private def singleton {n : ℕ} (I : Interval) (i : Agent n) : Division n := ⟨1,fun _ => (i,I)⟩

private theorem measurable_singleton {n : ℕ} : Measurable (fun z : Interval × Agent n => singleton z.1 z.2) := by
  let F (m : ℕ) := Fin m → Agent n × Interval
  have h : Measurable (@Sigma.mk ℕ F 1) :=
    Measurable.of_le_map (iInf_le (fun k => (inferInstance : MeasurableSpace (F k)).map (@Sigma.mk ℕ F k)) 1)
  exact h.comp (Measurable.of_eval fun _ => measurable_snd.prodMk measurable_fst)

private def initial {n : ℕ} (fallback : Agent n) (z : Input n) : State n :=
  let r := bundle z.2
  let D := singleton z.1 (agentAt fallback r 0)
  (z.1,r,(1,0),D,D)

private theorem measurable_initial {n : ℕ} (fallback : Agent n) : Measurable (initial fallback) := by
  have hr : Measurable (fun z : Input n => bundle z.2) := (InsertionWeights.measurable_bundle n).comp measurable_snd
  have ha : Measurable (fun z : Input n => agentAt fallback (bundle z.2) 0) :=
    (measurable_agentAt fallback).comp (hr.prodMk (measurable_const (a := (0 : ℕ))))
  have hd := measurable_singleton.comp (measurable_fst.prodMk ha)
  exact measurable_fst.prodMk (hr.prodMk (measurable_const.prodMk (hd.prodMk hd)))

private def routeOwners {n : ℕ} (i k : Agent n) (j : Agent 2) : Agent n :=
  if j = 0 then i else k

private theorem measurable_routeOwners {n : ℕ} : Measurable (fun z : Agent n × Agent n => routeOwners z.1 z.2) :=
  measurable_of_countable _

private def unroute {n : ℕ} (i : Agent n) (D : Division n) : Division 2 :=
  Calls.relabel (fun j => if j=i then 0 else 1) D

private theorem measurable_unroute {n : ℕ} : Measurable (fun z : Agent n × Division n => unroute z.1 z.2) := by
  apply Replay.measurable_prod_sigma
  intro m
  let F k := Fin k → Agent 2 × Interval
  have h : Measurable (@Sigma.mk ℕ F m) :=
    Measurable.of_le_map (iInf_le (fun k => (inferInstance : MeasurableSpace (F k)).map (@Sigma.mk ℕ F k)) m)
  apply h.comp
  apply Measurable.of_eval
  intro j
  have hentry := (measurable_pi_apply (X := fun _ : Fin m => Agent n × Interval) j).comp
    (measurable_snd : Measurable (Prod.snd : Agent n × (Fin m → Agent n × Interval) → _))
  have hlabel : Measurable (fun a : Agent n × Agent n => if a.2 = a.1 then (0 : Agent 2) else 1) :=
    measurable_of_countable _
  exact (hlabel.comp (measurable_fst.prodMk hentry.fst)).prodMk hentry.snd

private theorem unroute_relabel {n : ℕ} {i k : Agent n} (hne : i ≠ k) (A : Division 2) :
    unroute i (Calls.relabel (routeOwners i k) A) = A := by
  cases A with
  | mk m entries =>
    refine congrArg (Sigma.mk m) ?_
    funext j
    change ((if routeOwners i k (entries j).1 = i then 0 else 1),(entries j).2) = entries j
    rcases entries j with ⟨a,I⟩
    fin_cases a <;> simp [routeOwners,hne.symm]

private def childInput {n : ℕ} (fallback : Agent n) (extract : Division n × Agent n → Division 2)
    (s : State n) : (Division 2 × ℝ) × (Agent 2 → Agent n) :=
  let i := agentAt fallback (roster s) (donor s)
  let k := agentAt fallback (roster s) (newcomer s)
  ((extract (current s,i),ratioAt (roster s) (newcomer s)), routeOwners i k)

private theorem measurable_childInput {n : ℕ} (fallback : Agent n) (extract : Division n × Agent n → Division 2)
    (he : Measurable extract) : Measurable (childInput fallback extract) := by
  have hi := (measurable_agentAt fallback).comp
    ((measurable_snd.fst : Measurable (roster (n := n))).prodMk measurable_snd.snd.fst.snd)
  have hp := ((measurable_snd.fst : Measurable (roster (n := n))).prodMk measurable_snd.snd.fst.fst)
  have hk := (measurable_agentAt fallback).comp hp
  exact ((he.comp (measurable_snd.snd.snd.snd.prodMk hi)).prodMk
    (measurable_ratioAt.comp hp)).prodMk (measurable_routeOwners.comp (hi.prodMk hk))

private def done {n : ℕ} (render : Interval × Division n → Division n) (s : State n) : Unit ⊕ Division n :=
  if newcomer s < (roster s).1 then .inl () else .inr (render (span s,current s))

private theorem measurable_done {n : ℕ} (render : Interval × Division n → Division n)
    (hm : Measurable render) : Measurable (done render) := by
  have hs : Measurable (newcomer (n := n)) := measurable_snd.snd.fst.fst
  have hn : Measurable (fun s : State n => (roster s).1) :=
    (measurable_roster_count (n := n)).comp measurable_snd.fst
  exact Measurable.ite (measurableSet_lt hs hn) measurable_const
    (measurable_inr.comp (hm.comp (measurable_fst.prodMk measurable_snd.snd.snd.snd)))

private def update {n : ℕ} (fallback : Agent n)
    (replace : Division n × Agent n × Agent n × Division 2 → Division n)
    (s : State n) (A : Division n) : State n :=
  let i := agentAt fallback (roster s) (donor s)
  let k := agentAt fallback (roster s) (newcomer s)
  let D := replace (current s,i,k,unroute i A)
  if donor s+1 < newcomer s then (span s,roster s,(newcomer s,donor s+1),old s,D)
  else (span s,roster s,(newcomer s+1,0),D,D)

private theorem measurable_update {n : ℕ} (fallback : Agent n)
    (replace : Division n × Agent n × Agent n × Division 2 → Division n) (hm : Measurable replace) :
    Measurable (fun z : State n × Division n => update fallback replace z.1 z.2) := by
  let Z := State n × Division n
  have hR : Measurable (fun z : Z => roster z.1) := measurable_fst.snd.fst
  have hj : Measurable (fun z : Z => newcomer z.1) := measurable_fst.snd.snd.fst.fst
  have hl : Measurable (fun z : Z => donor z.1+1) := measurable_fst.snd.snd.fst.snd.add_const 1
  have hi := (measurable_agentAt fallback).comp (hR.prodMk measurable_fst.snd.snd.fst.snd)
  have hk := (measurable_agentAt fallback).comp (hR.prodMk hj)
  have hD := hm.comp (measurable_fst.snd.snd.snd.snd.prodMk (hi.prodMk (hk.prodMk
    (measurable_unroute.comp (hi.prodMk measurable_snd)))))
  apply Measurable.ite (measurableSet_lt hl hj)
  · exact measurable_fst.fst.prodMk (hR.prodMk ((hj.prodMk hl).prodMk
      (measurable_fst.snd.snd.snd.fst.prodMk hD)))
  · exact measurable_fst.fst.prodMk (hR.prodMk (((hj.add_const 1).prodMk measurable_const).prodMk (hD.prodMk hD)))

private def beforeLabel {n : ℕ} (r : Roster n) (j : ℕ) (i : Agent n) : Prop :=
  ∃ k : Fin r.1, k.val < j ∧ r.2.1 k = i

private def area {n : ℕ} (D : Division n) (r : Roster n) (j : ℕ) : Set Point :=
  ⋃ i : Fin r.1, if i.val < j then D.piece (r.2.1 i) else ∅

private theorem area_measurable {n : ℕ} (D : Division n) (r : Roster n) (j : ℕ) :
    MeasurableSet (area D r j) := by
  apply MeasurableSet.iUnion
  intro i
  split
  · exact Concatenation.measurableSet_piece _ _
  · exact MeasurableSet.empty

private theorem area_zero {n : ℕ} (D : Division n) (r : Roster n) : area D r 0 = ∅ := by
  simp [area]

private theorem area_step {n : ℕ} (D : Division n) (r : Roster n) (j : Fin r.1) :
    area D r (j.val+1) = area D r j.val ∪ D.piece (r.2.1 j) := by
  ext x
  simp only [area,mem_iUnion,mem_union]
  constructor
  · rintro ⟨i,hi⟩
    split at hi
    next h =>
      by_cases he : i = j
      · exact Or.inr (he ▸ hi)
      · have hv : i.val ≠ j.val := fun e => he (Fin.ext e)
        exact Or.inl ⟨i,ite_eq_left (show i.val < j.val by omega) ▸ hi⟩
    · exact hi.elim
  · rintro (⟨i,hi⟩ | hj)
    · split at hi
      next h => exact ⟨i,ite_eq_left (Nat.lt_succ_of_lt h) ▸ hi⟩
      · exact hi.elim
    · exact ⟨j,ite_eq_left (Nat.lt_succ_self _) ▸ hj⟩

private theorem pieces_disjoint {n : ℕ} {D : Division n} (hD : DisjointSlots D) :
    Pairwise (Disjoint on D.piece) := by
  intro i k hn
  apply disjoint_left.2
  intro x hi hk
  obtain ⟨j,hj⟩ := mem_iUnion.1 (Concatenation.piece_subset_covered D i hi)
  have huniq (l : Fin D.1) (hl : x ∈ (D.2 l).2.points) : l = j := by
    by_contra hne
    exact (disjoint_left.1 (Concatenation.pairwiseDisjoint_slots hD hne)) hl hj
  exact hn (((SlotRefinement.mem_piece_iff_label hj huniq).1 hi).symm.trans
    ((SlotRefinement.mem_piece_iff_label hj huniq).1 hk))

private theorem area_disjoint_next {n : ℕ} {D : Division n} (hD : DisjointSlots D)
    (r : Roster n) (hr : Function.Injective r.2.1) (j : Fin r.1) :
    Disjoint (area D r j.val) (D.piece (r.2.1 j)) := by
  apply disjoint_left.2
  intro x hx hy
  obtain ⟨i,hi⟩ := mem_iUnion.1 hx
  split at hi
  next h => exact disjoint_left.1 (pieces_disjoint hD (fun he => ne_of_lt h (congrArg Fin.val (hr he)))) hi hy
  · exact hi.elim

private theorem cover_of_active {n : ℕ} {D : Division n} (r : Roster n) (j : ℕ)
    (hs : DisjointSlots D) (hlabels : ∀ i, ¬beforeLabel r j i → D.piece i = ∅) :
    area D r j = covered D := by
  apply le_antisymm
  · intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.1 hx
    split at hk
    · exact Concatenation.piece_subset_covered D _ hk
    · exact hk.elim
  · intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.1 hx
    let i := (D.2 k).1
    have huniq (l : Fin D.1) (hl : x ∈ (D.2 l).2.points) : l = k := by
      by_contra hne
      exact disjoint_left.1 (Concatenation.pairwiseDisjoint_slots hs hne) hl hk
    have hi : x ∈ D.piece i := (SlotRefinement.mem_piece_iff_label hk huniq).2 rfl
    have he : beforeLabel r j i := by
      by_contra hn
      rw [hlabels i hn] at hi
      exact hi.elim
    obtain ⟨l,hl,hel⟩ := he
    exact mem_iUnion.2 ⟨l,ite_eq_left hl ▸ (hel.symm ▸ hi)⟩

private theorem share_chain (kind : Kind) {a b c factor : ℝ} (hf : 0 ≤ factor)
    (h : ShareAllowed kind a (factor*b)) (h' : ShareAllowed kind b c) :
    ShareAllowed kind a (factor*c) := by
  cases kind
  · exact (mul_le_mul_of_nonneg_left h' hf).trans h
  · exact h.trans (mul_le_mul_of_nonneg_left h' hf)

private theorem share_add (kind : Kind) {a b c d factor : ℝ}
    (ha : ShareAllowed kind a (factor*b)) (hc : ShareAllowed kind c (factor*d)) :
    ShareAllowed kind (a+c) (factor*(b+d)) := by
  rw [mul_add]
  cases kind <;> exact add_le_add ha hc

private theorem share_zero (kind : Kind) : ShareAllowed kind 0 0 := by cases kind <;> exact le_rfl

private theorem fresh_push {n : ℕ} {D : Division n} {old : Finset Point} {h : History n}
    (hf : FreshCuts old h D) (e : Event n) : FreshCuts old (h.push e) D := by
  intro x hx
  obtain ⟨j,q,hq⟩ := hf x hx
  exact ⟨j.succ,q,hq⟩


private def mass {n : ℕ} (profile : Profile n) (i : Agent n) (s : Set Point) : ℝ :=
  (profile i).measure.real s

private def share {n : ℕ} (r : Roster n) (t : ℕ) (i : Fin r.1) : ℝ :=
  r.2.2 i / prefixSum r.2.2 t

private abbrev Extract (n : ℕ) := Division n × Agent n → Division 2

private structure Before {n : ℕ} (kind : Kind) (profile : Profile n) (I : Interval)
    (r : Roster n) (j : ℕ) (D : Division n) : Prop where
  slots : DisjointSlots D
  cover : covered D = I.points
  count : D.1 ≤ 1+6*splitCount j
  support : ∀ i, ¬beforeLabel r j i → D.piece i = ∅
  shares : ∀ i : Fin r.1, i.val < j →
    ShareAllowed kind (mass profile (r.2.1 i) (D.piece (r.2.1 i)))
      (share r j i * mass profile (r.2.1 i) I.points)

private structure During {n : ℕ} (kind : Kind) (profile : Profile n) (I : Interval)
    (extract : Extract n) (r : Roster n) (j l : ℕ) (P D : Division n) (h : History n) : Prop where
  slots : DisjointSlots D
  cover : covered D = I.points
  count : D.1 ≤ 1+6*splitCount j+6*l
  support : ∀ i, ¬beforeLabel r (j+1) i → D.piece i = ∅
  untouched : ∀ i : Fin r.1, l ≤ i.val → i.val < j →
    D.piece (r.2.1 i) = P.piece (r.2.1 i) ∧ (extract (D,r.2.1 i)).1 = (extract (P,r.2.1 i)).1
  oldShares : ∀ i : Fin r.1, i.val < l →
    ShareAllowed kind (mass profile (r.2.1 i) (D.piece (r.2.1 i)))
      (share r (j+1) i * mass profile (r.2.1 i) I.points)
  newShare : ∀ i : Fin r.1, i.val = j →
    ShareAllowed kind (mass profile (r.2.1 i) (D.piece (r.2.1 i)))
      (share r (j+1) i * mass profile (r.2.1 i) (area P r l))
  cuts : FreshCuts {I.1,I.2.1} h D

private theorem during_start {n : ℕ} {kind : Kind} {profile : Profile n} {I : Interval}
    {extract : Extract n} {r : Roster n} {j : ℕ} {D : Division n} {h : History n}
    (hr : Function.Injective r.2.1) (hb : Before kind profile I r j D)
    (hf : FreshCuts {I.1,I.2.1} h D) : During kind profile I extract r j 0 D D h := by
  refine ⟨hb.slots,hb.cover,by simpa using hb.count,?_,?_,?_,?_,hf⟩
  · intro i hn
    apply hb.support i
    rintro ⟨k,hk,he⟩
    exact hn ⟨k,Nat.lt_succ_of_lt hk,he⟩
  · exact fun _ _ _ => ⟨rfl,rfl⟩
  · intro i hi
    omega
  · intro i hi
    have hn : ¬beforeLabel r j (r.2.1 i) := by
      rintro ⟨k,hk,hke⟩
      obtain rfl := hr hke
      omega
    rw [hb.support _ hn,area_zero]
    simpa [mass,Measure.real] using share_zero kind

private theorem finish_insertion {n : ℕ} {kind : Kind} {profile : Profile n} {I : Interval}
    {extract : Extract n} {r : Roster n} {j : ℕ} {P D : Division n} {h : History n}
    (hb : Before kind profile I r j P) (hd : During kind profile I extract r j j P D h) :
    Before kind profile I r (j+1) D := by
  refine ⟨hd.slots,hd.cover,?_,hd.support,?_⟩
  · rw [InsertionWeights.splitCount_succ]
    have h := hd.count
    omega
  · intro i hi
    by_cases hlt : i.val < j
    · exact hd.oldShares i hlt
    · have he : i.val = j := by omega
      have hv := hd.newShare i he
      rw [cover_of_active r j hb.slots hb.support,hb.cover] at hv
      exact hv

private theorem before_singleton {n : ℕ} {kind : Kind} {profile : Profile n} {I : Interval}
    {r : Roster n} (hI : I.1 < I.2.1) (hpos : 0 < r.1)
    (hweight : ∀ i, 0 < r.2.2 i) :
    Before kind profile I r 1 (singleton I (r.2.1 ⟨0,hpos⟩)) := by
  let b : Fin r.1 := ⟨0,hpos⟩
  let D := singleton I (r.2.1 b)
  have hcover : covered D = I.points := by
    ext x
    simp [D,singleton,covered]
  have hp (i : Agent n) : D.piece i = if r.2.1 b = i then I.points else ∅ := by
    ext x
    by_cases hi : r.2.1 b = i <;> simp [D,singleton,Division.piece,hi]
  refine ⟨?_,hcover,?_,?_,?_⟩
  · intro z
    refine ⟨hI,?_⟩
    intro k h
    change Fin 1 at z k
    exact ((ne_of_lt h) (Subsingleton.elim z k)).elim
  · change 1 ≤ 1+6*splitCount 1
    omega
  · intro i hi
    rw [hp,ite_eq_right (fun he => hi ⟨b,show (0 : ℕ) < 1 from Nat.zero_lt_one,he⟩)]
  · intro i hi
    have he : i = b := Fin.ext (by change i.val = 0; omega)
    subst i
    have hw : prefixSum r.2.2 1 = r.2.2 b := by
      rw [Rounding.prefixSum_succ r.2.2 hpos,Rounding.prefixSum_zero,zero_add]
    rw [hp,ite_eq_left rfl]
    change ShareAllowed kind _ (r.2.2 b/prefixSum r.2.2 1 * _)
    rw [hw,div_self (hweight b).ne',one_mul]
    cases kind <;> exact le_rfl

private theorem provision {n : ℕ} {kind : Kind} {profile : Profile n} {I : Interval}
    {extract : Extract n} {r : Roster n} {P D : Division n} {h : History n}
    (hr : Function.Injective r.2.1) (j l : Fin r.1) (hl : l.val < j.val)
    (hb : Before kind profile I r j.val P)
    (hd : During kind profile I extract r j.val l.val P D h)
    (V : Division n) (A : Division 2) (H : History n) (lam : ℝ)
    (hlam : 0 ≤ lam) (hOwner : ∀ i, lam*share r j.val i = share r (j.val+1) i)
    (hNew : 1-lam = share r (j.val+1) j)
    (hSlots : DisjointSlots V) (hRef : Refines V D) (hCount : V.1 ≤ D.1+6)
    (hOld : V.piece (r.2.1 l) = A.piece 0)
    (hNewPiece : V.piece (r.2.1 j) = D.piece (r.2.1 j) ∪ A.piece 1)
    (hDis : Disjoint (D.piece (r.2.1 j)) (A.piece 1))
    (hOther : ∀ i, i ≠ r.2.1 l → i ≠ r.2.1 j →
      V.piece i = D.piece i ∧ (extract (V,i)).1 = (extract (D,i)).1)
    (hFresh : FreshCuts {I.1,I.2.1} H V)
    (hShare : MeetsOn kind (D.piece (r.2.1 l)) (WeightedTwo.twoWeights lam)
      (fun k => profile (routeOwners (r.2.1 l) (r.2.1 j) k)) A) :
    During kind profile I extract r j.val (l.val+1) P V H := by
  have hsame : D.piece (r.2.1 l) = P.piece (r.2.1 l) := (hd.untouched l le_rfl hl).1
  have hc := hd.count
  refine ⟨hSlots,hRef.1.trans hd.cover,by omega,?_,?_,?_,?_,hFresh⟩
  · intro i hi
    have ha : i ≠ r.2.1 l := fun he => hi ⟨l,by omega,he.symm⟩
    have hb' : i ≠ r.2.1 j := fun he => hi ⟨j,Nat.lt_succ_self _,he.symm⟩
    rw [(hOther i ha hb').1,hd.support i hi]
  · intro i hi hj
    have hi' : i ≠ l := fun he => by subst i; omega
    have hi'' : i ≠ j := ne_of_lt hj
    have old := hd.untouched i (by omega) hj
    have keep := hOther (r.2.1 i) (fun he => hi' (hr he)) (fun he => hi'' (hr he))
    exact ⟨keep.1.trans old.1,keep.2.trans old.2⟩
  · intro i hi
    by_cases hi' : i = l
    · subst i
      have hh : ShareAllowed kind (mass profile (r.2.1 l) (V.piece (r.2.1 l)))
          (lam * mass profile (r.2.1 l) (P.piece (r.2.1 l))) := by
        rw [hOld,← hsame]
        simpa [MeetsOn,WeightedTwo.twoWeights,routeOwners,mass] using hShare (0 : Agent 2)
      have hh' := share_chain kind hlam hh (hb.shares l hl)
      rw [← mul_assoc,hOwner] at hh'
      exact hh'
    · have hi0 : i.val < l.val := by
        have hn : i.val ≠ l.val := fun he => hi' (Fin.ext he)
        omega
      rw [(hOther _ (fun he => hi' (hr he)) (fun he => (ne_of_lt (hi0.trans hl)) (congrArg Fin.val (hr he)))).1]
      exact hd.oldShares i hi0
  · intro i hi
    have he : i = j := Fin.ext hi
    subst i
    let μ := (profile (r.2.1 j)).measure
    have hA : ShareAllowed kind (mass profile (r.2.1 j) (A.piece 1))
        ((1-lam)*mass profile (r.2.1 j) (P.piece (r.2.1 l))) := by
      rw [← hsame]
      simpa [WeightedTwo.twoWeights,routeOwners,mass] using hShare (1 : Agent 2)
    have hPast := hd.newShare j rfl
    have hPlus : μ.real (V.piece (r.2.1 j)) =
        μ.real (D.piece (r.2.1 j)) + μ.real (A.piece 1) := by
      rw [hNewPiece,measureReal_union hDis (Concatenation.measurableSet_piece A 1)]
    have hArea : μ.real (area P r (l.val+1)) =
        μ.real (area P r l.val) + μ.real (P.piece (r.2.1 l)) := by
      rw [area_step,measureReal_union (area_disjoint_next hb.slots r hr l)
        (Concatenation.measurableSet_piece P _)]
    have hh : ShareAllowed kind (μ.real (V.piece (r.2.1 j)))
        (share r (j.val+1) j * μ.real (area P r (l.val+1))) := by
      rw [hPlus,hArea]
      exact share_add kind hPast (hNew ▸ hA)
    exact hh

private def allowance (C M : ℝ) (j : ℕ) : ℝ :=
  2*(1+6*(splitCount j : ℝ)) + (j : ℝ)*(C*M+1)

private theorem allowance_nonneg (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) (j : ℕ) :
    0 ≤ allowance C M j := by unfold allowance; positivity

private def later (C M : ℝ) (m j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, if j < k then allowance C M k else 0

private theorem later_nonneg (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) (m j : ℕ) :
    0 ≤ later C M m j := by
  apply Finset.sum_nonneg
  intro k _
  split
  · exact allowance_nonneg C M hC hM k
  · exact le_rfl

private theorem later_succ (C M : ℝ) (m j : ℕ) (hj : j+1 < m) :
    later C M m j = allowance C M (j+1) + later C M m (j+1) := by
  unfold later
  let a := fun k : ℕ => if k = j+1 then allowance C M (j+1) else 0
  have ha : (∑ k ∈ Finset.range m,a k) = allowance C M (j+1) := by
    classical
    rw [Finset.sum_eq_single (j+1)]
    · simp [a]
    · intro k _ hk
      simp [a,hk]
    · exact (False.elim <| · (Finset.mem_range.2 hj))
  rw [← ha,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases he : k = j+1
  · subst k
    simp [a]
  · have he' : j < k ↔ j+1 < k := by omega
    simp [a,he,he']

private def remainingSlots {n : ℕ} (extract : Extract n) (r : Roster n) (P : Division n)
    (j l : ℕ) : ℕ :=
  ∑ i : Fin r.1, if l ≤ i.val ∧ i.val < j then (extract (P,r.2.1 i)).1 else 0

private theorem slots_step {n : ℕ} (extract : Extract n) (r : Roster n) (P : Division n)
    (j : ℕ) (l : Fin r.1) (hl : l.val < j) :
    remainingSlots extract r P j l.val = (extract (P,r.2.1 l)).1 + remainingSlots extract r P j (l.val+1) := by
  unfold remainingSlots
  let a := fun k : Fin r.1 => if k = l then (extract (P,r.2.1 l)).1 else 0
  have ha : (∑ k,a k) = (extract (P,r.2.1 l)).1 := by simp [a]
  rw [← ha,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases he : k = l
  · subst k
    simp [a,hl]
  · have hn : k.val ≠ l.val := fun heq => he (Fin.ext heq)
    have hs : l.val ≤ k.val ↔ l.val+1 ≤ k.val := by omega
    simp [a,he,hs]

private theorem slots_end {n : ℕ} (extract : Extract n) (r : Roster n) (P : Division n) (j : ℕ) :
    remainingSlots extract r P j j = 0 := by
  unfold remainingSlots
  apply Finset.sum_eq_zero
  intro i _
  exact ite_eq_right (fun h => h.2.not_ge h.1)

private theorem slots_total_le {n : ℕ} (extract : Extract n)
    (hE : ∀ D : Division n, (∑ i : Agent n, (extract (D,i)).1) = D.1)
    (r : Roster n) (hr : Function.Injective r.2.1) (P : Division n) (j l : ℕ) :
    remainingSlots extract r P j l ≤ P.1 := by
  let J := Finset.univ.filter fun i : Fin r.1 => l ≤ i.val ∧ i.val < j
  let f (i : Agent n) := (extract (P,i)).1
  calc
    remainingSlots extract r P j l = ∑ i ∈ J, f (r.2.1 i) := (Finset.sum_filter _ _).symm
    _ = ∑ i ∈ J.image r.2.1, f i := (Finset.sum_image fun i _ j _ he => hr he).symm
    _ ≤ ∑ i : Agent n, f i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = P.1 := hE P

private def currentCredit {n : ℕ} (C M : ℝ) (extract : Extract n) (r : Roster n)
    (P : Division n) (j l : ℕ) : ℝ :=
  2*(remainingSlots extract r P j l : ℝ) + ((j-l : ℕ) : ℝ)*(C*M+1)

private theorem currentCredit_nonneg {n : ℕ} (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (extract : Extract n) (r : Roster n) (P : Division n) (j l : ℕ) :
    0 ≤ currentCredit C M extract r P j l := by unfold currentCredit; positivity

private theorem currentCredit_succ {n : ℕ} (C M : ℝ) (extract : Extract n) (r : Roster n)
    (P : Division n) (j : ℕ) (l : Fin r.1) (hl : l.val < j) :
    currentCredit C M extract r P j l.val =
      (2*((extract (P,r.2.1 l)).1 : ℝ)+C*M+1) + currentCredit C M extract r P j (l.val+1) := by
  have hsub : j-l.val = j-(l.val+1)+1 := by omega
  unfold currentCredit
  rw [slots_step extract r P j l hl,hsub]
  push_cast
  ring

private theorem currentCredit_end {n : ℕ} (C M : ℝ) (extract : Extract n) (r : Roster n)
    (P : Division n) (j : ℕ) : currentCredit C M extract r P j j = 0 := by
  simp [currentCredit,slots_end]

private theorem currentCredit_start_le {n : ℕ} (C M : ℝ) (extract : Extract n)
    (hE : ∀ D : Division n, (∑ i : Agent n, (extract (D,i)).1) = D.1)
    (r : Roster n) (hr : Function.Injective r.2.1) (P : Division n) (j : ℕ)
    (hcount : P.1 ≤ 1+6*splitCount j) : currentCredit C M extract r P j 0 ≤ allowance C M j := by
  have h := (slots_total_le extract hE r hr P j 0).trans hcount
  have hc : (remainingSlots extract r P j 0 : ℝ) ≤ 1+6*(splitCount j : ℝ) := by exact_mod_cast h
  unfold currentCredit allowance
  rw [Nat.sub_zero]
  linarith

private def remainingCredit {n : ℕ} (C M : ℝ) (extract : Extract n) (s : State n) : ℝ :=
  let r := roster s
  let j := newcomer s
  if j < r.1 then currentCredit C M extract r (old s) j (donor s) + later C M r.1 j else 0

private theorem remainingCredit_nonneg {n : ℕ} (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (extract : Extract n) (s : State n) : 0 ≤ remainingCredit C M extract s := by
  dsimp only [remainingCredit]
  split
  · exact add_nonneg (currentCredit_nonneg C M hC hM _ _ _ _ _) (later_nonneg C M hC hM _ _)
  · exact le_rfl

private def remainingPairs {n : ℕ} (s : State n) : ℕ :=
  (roster s).1 * ((roster s).1-newcomer s) + (newcomer s-donor s)

private def afterPair {n : ℕ} (s : State n) (D : Division n) : State n :=
  if donor s+1 < newcomer s then (span s,roster s,(newcomer s,donor s+1),old s,D)
  else (span s,roster s,(newcomer s+1,0),D,D)

private structure Valid {n : ℕ} (kind : Kind) (profile : Profile n) (I : Interval) (r : Roster n)
    (extract : Extract n) (s : State n) (h : History n) : Prop where
  span_eq : span s = I
  roster_eq : roster s = r
  stage_pos : 0 < newcomer s
  stage_le : newcomer s ≤ (roster s).1
  donor_lt : donor s < newcomer s
  before : Before kind profile I (roster s) (newcomer s) (old s)
  during : During kind profile I extract (roster s) (newcomer s) (donor s) (old s) (current s) h
  terminal_same : newcomer s = (roster s).1 → current s = old s

private theorem valid_afterPair {n : ℕ} {kind : Kind} {profile : Profile n} {I : Interval} {r : Roster n}
    {extract : Extract n} {s : State n} {h H : History n} {D : Division n}
    (hv : Valid kind profile I r extract s h) (hr : Function.Injective (roster s).2.1)
    (hactive : newcomer s < (roster s).1)
    (hnew : During kind profile I extract (roster s) (newcomer s) (donor s+1) (old s) D H) :
    Valid kind profile I r extract (afterPair s D) H := by
  by_cases hkeep : donor s+1 < newcomer s
  · rw [afterPair,ite_eq_left hkeep]
    exact ⟨hv.span_eq,hv.roster_eq,hv.stage_pos,hv.stage_le,hkeep,hv.before,hnew,
      fun he => (hactive.ne he).elim⟩
  · have hl : donor s+1 = newcomer s := by have := hv.donor_lt; omega
    have hf : During kind profile I extract (roster s) (newcomer s) (newcomer s) (old s) D H := by
      simpa only [hl] using hnew
    have hb := finish_insertion hv.before hf
    rw [afterPair,ite_eq_right hkeep]
    exact ⟨hv.span_eq,hv.roster_eq,Nat.zero_lt_succ _,Nat.succ_le_of_lt hactive,Nat.zero_lt_succ _,
      hb,during_start hr hb hf.cuts,fun _ => rfl⟩

private theorem rank_afterPair {n : ℕ} (s : State n) (D : Division n)
    (hj : newcomer s < (roster s).1) (hl : donor s < newcomer s) :
    remainingPairs (afterPair s D) < remainingPairs s := by
  by_cases hk : donor s+1 < newcomer s
  · rw [afterPair,ite_eq_left hk]
    change (roster s).1*((roster s).1-newcomer s)+(newcomer s-(donor s+1)) <
      (roster s).1*((roster s).1-newcomer s)+(newcomer s-donor s)
    omega
  · rw [afterPair,ite_eq_right hk]
    have hEq : (roster s).1-newcomer s = ((roster s).1-(newcomer s+1))+1 := by omega
    have hre : newcomer s-donor s=1 := by omega
    change (roster s).1*((roster s).1-(newcomer s+1))+(newcomer s+1-0) <
      (roster s).1*((roster s).1-newcomer s)+(newcomer s-donor s)
    rw [hEq,hre,Nat.mul_add,Nat.mul_one,Nat.sub_zero]
    omega

private theorem rank_le_roster {n : ℕ} (s : State n) (hj : newcomer s ≤ (roster s).1)
    (hn : (roster s).1 ≤ n) : remainingPairs s ≤ n*n+n := by
  have hm : (roster s).1-newcomer s ≤ n := (Nat.sub_le _ _).trans hn
  have ht : newcomer s-donor s ≤ n := (Nat.sub_le _ _).trans (hj.trans hn)
  exact Nat.add_le_add (Nat.mul_le_mul hn hm) ht

private def price {n : ℕ} (C M : ℝ) (extract : Extract n) (s : State n) : ℝ :=
  if h : donor s < (roster s).1 then
    2*((extract (current s,(roster s).2.1 ⟨donor s,h⟩)).1 : ℝ)+C*M
  else 0

private theorem price_nonneg {n : ℕ} (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (extract : Extract n) (s : State n) : 0 ≤ price C M extract s := by
  unfold price
  split <;> positivity

private theorem budget_within {n : ℕ} {C M : ℝ} {extract : Extract n} {s : State n}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hj : newcomer s < (roster s).1) (hl : donor s < newcomer s)
    (ht : (extract (current s,(roster s).2.1 ⟨donor s,hl.trans hj⟩)).1 =
      (extract (old s,(roster s).2.1 ⟨donor s,hl.trans hj⟩)).1) :
    price C M extract s + 1 ≤ remainingCredit C M extract s := by
  let l : Fin (roster s).1 := ⟨donor s,hl.trans hj⟩
  rw [price,dite_eq_left (hl.trans hj),ht,remainingCredit,ite_eq_left hj,
    currentCredit_succ C M extract (roster s) (old s) (newcomer s) l hl]
  have hCur := currentCredit_nonneg C M hC hM extract (roster s) (old s) (newcomer s) (donor s+1)
  have hLater := later_nonneg C M hC hM (roster s).1 (newcomer s)
  linarith

private theorem budget_afterPair {n : ℕ} {C M : ℝ} {extract : Extract n} {s : State n} {D : Division n}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hj : newcomer s < (roster s).1) (hl : donor s < newcomer s)
    (hr : Function.Injective (roster s).2.1)
    (hE : ∀ F : Division n, (∑ i : Agent n, (extract (F,i)).1) = F.1)
    (ht : (extract (current s,(roster s).2.1 ⟨donor s,hl.trans hj⟩)).1 =
      (extract (old s,(roster s).2.1 ⟨donor s,hl.trans hj⟩)).1)
    (hcount : ¬ donor s+1 < newcomer s → D.1 ≤ 1+6*splitCount (newcomer s+1)) :
    price C M extract s + 1 + remainingCredit C M extract (afterPair s D) ≤
      remainingCredit C M extract s := by
  let l : Fin (roster s).1 := ⟨donor s,hl.trans hj⟩
  rw [price,dite_eq_left (hl.trans hj),ht]
  conv_rhs => rw [remainingCredit,ite_eq_left hj,currentCredit_succ C M extract (roster s) (old s) _ l hl]
  by_cases hk : donor s+1 < newcomer s
  · rw [afterPair,ite_eq_left hk,remainingCredit]
    simp only [hj,ite_true]
    change 2*((extract (old s,(roster s).2.1 l)).1 : ℝ)+C*M+1 +
        (currentCredit C M extract (roster s) (old s) (newcomer s) (donor s+1) +
          later C M (roster s).1 (newcomer s)) ≤ _
    have hEq : l.val+1 = donor s+1 := rfl
    rw [hEq]
    ring_nf
    exact le_rfl
  · rw [afterPair,ite_eq_right hk,remainingCredit]
    have hEq : donor s+1 = newcomer s := by omega
    change _ + (if newcomer s+1 < (roster s).1 then _ else 0) ≤ _
    by_cases hn : newcomer s+1 < (roster s).1
    · rw [ite_eq_left hn]
      have hcur := currentCredit_start_le C M extract hE (roster s) hr D _ (hcount hk)
      rw [later_succ C M (roster s).1 (newcomer s) hn]
      have hnon := currentCredit_nonneg C M hC hM extract (roster s) (old s) (newcomer s) (donor s+1)
      linarith
    · rw [ite_eq_right hn]
      have hCur := currentCredit_nonneg C M hC hM extract (roster s) (old s) (newcomer s) (donor s+1)
      have hLater := later_nonneg C M hC hM (roster s).1 (newcomer s)
      linarith

private theorem budget_initial_le {n : ℕ} (fallback : Agent n) (C M : ℝ)
    (hC : 0 ≤ C) (hM : 1 ≤ M) (extract : Extract n)
    (hE : ∀ F : Division n, (∑ i : Agent n, (extract (F,i)).1) = F.1)
    (z : Input n) (hm : ((bundle z.2).1 : ℝ) ≤ M) (hn : ∀ i, 0 ≤ z.2 i) :
    remainingCredit C M extract (initial fallback z) ≤ (15+C)*M^3 := by
  let r := bundle z.2
  let D := singleton z.1 (agentAt fallback r 0)
  have hr := (InsertionWeights.bundle_spec z.2 hn).1.injective
  have hcount : D.1 ≤ 1+6*splitCount 1 := by change 1 ≤ 1+_ ; omega
  by_cases h : 1 < r.1
  · change (if 1 < r.1 then currentCredit C M extract r D 1 0 + later C M r.1 1 else 0) ≤ _
    rw [ite_eq_left h]
    have hc := currentCredit_start_le C M extract hE r hr D 1 hcount
    have hf : allowance C M 1 + later C M r.1 1 ≤ ∑ k ∈ Finset.range r.1, allowance C M k := by
      unfold later
      let a := fun k : ℕ => if k = 1 then allowance C M 1 else 0
      have ha : (∑ k ∈ Finset.range r.1,a k) = allowance C M 1 := by
        classical
        rw [Finset.sum_eq_single 1]
        · simp [a]
        · intro k _ hk
          simp [a,hk]
        · exact (False.elim <| · (Finset.mem_range.2 h))
      rw [← ha,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k _
      rcases lt_trichotomy k 1 with hlt | rfl | hgt
      · simp [a,hlt.ne,hlt.not_gt,allowance_nonneg C M hC (zero_le_one.trans hM)]
      · simp [a]
      · simp [a,ne_of_gt hgt,hgt]
    exact (add_le_add_left hc _).trans (hf.trans (InsertionWeights.insertion_budget C hC r.1 M hM hm))
  · change (if 1 < r.1 then _ else 0) ≤ _
    rw [ite_eq_right h]
    positivity

private def program {n : ℕ} (fallback : Agent n) (extract : Extract n) (he : Measurable extract)
    (replace : Division n × Agent n × Agent n × Division 2 → Division n) (hr : Measurable replace)
    (render : Interval × Division n → Division n) (hn : Measurable render)
    (route : Calls.RouteInput (Division 2 × ℝ) 2 n → Protocol n) (hc : Calls.MeasurableFamily route) :
    FiniteCalls.Program (State n) n where
  child z :=
    let (input,owners) := childInput fallback extract z.1
    route (input,owners,fun _ => 1,z.2)
  child_measurable := by
    have hi := (measurable_childInput fallback extract he).comp
      (measurable_fst.fst : Measurable (fun z : (State n × History n) × History n => z.1.1))
    exact hc.comp ((hi.fst.prodMk (hi.snd.prodMk (measurable_const.prodMk measurable_fst.snd))).prodMk measurable_snd)
  done := done render
  done_measurable := measurable_done render hn
  handoff z := update fallback replace z.1 z.2.2
  handoff_measurable := (measurable_update fallback replace hr).comp (measurable_fst.prodMk measurable_snd.snd)
  handoffAgent := fallback

private def Result {n : ℕ} (kind : Kind) (profile : Profile n) (I : Interval) (f : Agent n → ℝ)
    (h : History n) (D : Division n) : Prop :=
  CanonicalCuts.CanonicalOn I D ∧ MeetsOn kind I.points f profile D ∧
    D.1 ≤ 1+6*splitCount (positiveSupport f).card ∧
    FreshCuts {I.1,I.2.1} h D ∧ ∀ i ∉ positiveSupport f, D.piece i = ∅

private theorem initial_valid {n : ℕ} {kind : Kind} {profile : Profile n} {I : Interval}
    {f : Agent n → ℝ} (extract : Extract n) (fallback : Agent n) (hI : I.1 < I.2.1)
    (hf : ∀ i, 0 ≤ f i) (hn : (positiveSupport f).Nonempty) :
    Valid kind profile I (bundle f) extract (initial fallback (I,f)) History.empty := by
  let r := bundle f
  have hpos : 0 < r.1 := Finset.card_pos.2 hn
  let i := r.2.1 ⟨0,hpos⟩
  have hr := InsertionWeights.bundle_spec f hf
  have hw (j : Fin r.1) : 0 < r.2.2 j := by
    have he : r.2.1 j ∈ positiveSupport f := by
      apply Finset.mem_coe.1
      rw [← hr.2.1]
      exact mem_range_self j
    exact hr.2.2.1 j ▸ (Finset.mem_filter.1 he).2
  have hp : Before kind profile I r 1 (singleton I i) := before_singleton hI hpos hw
  have hc : FreshCuts {I.1,I.2.1} (History.empty : History n) (singleton I i) := by
    intro x hx
    have he : x ∈ endpoints (singleton I i) := (Finset.mem_sdiff.1 hx).1
    have ht : x ∉ ({I.1,I.2.1} : Finset Point) := (Finset.mem_sdiff.1 hx).2
    obtain ⟨_,_,hm⟩ := Finset.mem_biUnion.1 he
    exact (ht hm).elim
  have he := during_start (extract := extract) hr.1.injective hp hc
  unfold initial
  change Valid kind profile I r extract (I,r,(1,0),singleton I (agentAt fallback r 0),
    singleton I (agentAt fallback r 0)) History.empty
  simp only [agentAt,dite_eq_left hpos]
  exact ⟨rfl,rfl,Nat.zero_lt_one,hpos,Nat.zero_lt_one,hp,he,fun _ => rfl⟩

private theorem terminal_valid {n : ℕ} {kind : Kind} {profile : Profile n} {I : Interval}
    {f : Agent n → ℝ} {extract : Extract n} {s : State n} {h : History n}
    (_hi : I.1 < I.2.1) (hf : ∀ i, 0 ≤ f i) (ht : WeightSumOK kind f)
    (hv : Valid kind profile I (bundle f) extract s h)
    (hs : ¬ newcomer s < (roster s).1)
    (D : Division n)
    (hCanonical : CanonicalCuts.CanonicalOn I D) (hCount : D.1 = (current s).1)
    (hEnds : endpoints D = endpoints (current s))
    (hMass : ∀ (μ : CakeMeasure) i, D.piece i =ᵐ[μ.measure] (current s).piece i)
    (hEmpty : ∀ i, (current s).piece i = ∅ → D.piece i = ∅) : Result kind profile I f h D := by
  have he : newcomer s = (roster s).1 := le_antisymm hv.stage_le (le_of_not_gt hs)
  have hD := hv.terminal_same he
  have hr : StrictMono (roster s).2.1 ∧ Set.range (roster s).2.1 = ↑(positiveSupport f) ∧
      (∀ j, (roster s).2.2 j = f ((roster s).2.1 j)) ∧ (∑ j, (roster s).2.2 j) = ∑ i, f i := by
    rw [hv.roster_eq]
    exact InsertionWeights.bundle_spec f hf
  have hBefore := hv.before
  have heq : prefixSum (roster s).2.2 (newcomer s) = ∑ i, f i :=
    (congrArg (prefixSum (roster s).2.2) he).trans ((Rounding.prefixSum_total _).trans hr.2.2.2)
  have htotal : 0 < ∑ i, f i := by
    let j : Fin (roster s).1 := ⟨0,hv.stage_pos.trans_le hv.stage_le⟩
    have hj : (roster s).2.1 j ∈ positiveSupport f := by
      apply Finset.mem_coe.1
      rw [← hr.2.1]
      exact mem_range_self j
    exact (Finset.mem_filter.1 hj).2.trans_le (Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ _))
  have hNoOwner (i : Agent n) (hnot : i ∉ positiveSupport f) : D.piece i = ∅ := by
    apply hEmpty
    rw [hD]
    apply hBefore.support i
    rintro ⟨j,_,h⟩
    apply hnot
    apply Finset.mem_coe.1
    rw [← hr.2.1,← h]
    exact mem_range_self _
  refine ⟨hCanonical,?_,?_,?_ ,hNoOwner⟩
  · intro i
    change ShareAllowed kind (mass profile i (D.piece i)) (f i * mass profile i I.points)
    by_cases hp : i ∈ positiveSupport f
    · obtain ⟨j,hj⟩ : i ∈ range (roster s).2.1 := by
        rw [hr.2.1]
        exact hp
      have hm : mass profile i (D.piece i) = mass profile i ((old s).piece i) := by
        unfold mass
        rw [← hD]
        exact measureReal_congr (hMass (profile i) i)
      have hdata := hBefore.shares j (he.symm ▸ j.isLt)
      have hnum : share (roster s) (newcomer s) j = f i/(∑ k, f k) := by
        rw [share,heq,hr.2.2.1 j,hj]
      rw [hnum,hj] at hdata
      rw [hm]
      cases kind with
      | cake =>
        have hS : (∑ k, f k) ≤ 1 := ht
        have hf' : f i ≤ f i/(∑ k, f k) :=
          (le_div_iff₀ htotal).2 (mul_le_of_le_one_right (hf i) hS)
        exact (mul_le_mul_of_nonneg_right hf' measureReal_nonneg).trans hdata
      | burntCake =>
        have hS : (∑ k, f k) = 1 := ht
        simpa only [hS,div_one] using hdata
    · have hz : f i = 0 := by
        apply le_antisymm _ (hf i)
        exact le_of_not_gt fun hpos => hp (Finset.mem_filter.2 ⟨Finset.mem_univ _,hpos⟩)
      rw [hNoOwner i hp,hz,zero_mul]
      simpa [mass,Measure.real] using share_zero kind
  · have hr' : (roster s).1 = (positiveSupport f).card := congrArg Sigma.fst hv.roster_eq
    rw [hCount,hD,← hr',← he]
    exact hBefore.count
  · rw [FreshCuts,hEnds]
    exact hv.during.cuts

theorem certificate_of_splitter {n : ℕ} (p : Protocol n) (B : ℝ)
    (outcome : Profile n → History n → Division n → Prop)
    (h : WeightedTwo.SplitterSpec p B outcome) (profile : Profile n) (policy : CutPolicy n)
    (hp : policy.Legal profile) :
    FiniteCalls.Certified p profile policy History.empty QueryHistory.empty (ENNReal.ofReal B) (outcome profile) := by
  obtain ⟨hL,hR,hT,hC,hP⟩ := h profile policy hp
  refine ⟨hL,hR,hT,?_,hP policy hp⟩
  unfold FiniteCalls.MeanCharge Calls.PrefixCharge Protocol.expectedQueries Protocol.queryCost at *
  simpa only [RunState.queryCount,QueryHistory.empty,Nat.sub_zero,Protocol.run] using hC

private theorem bound_mono {n : ℕ} (p : Protocol n) (profile : Profile n) (policy : CutPolicy n)
    (h : History n) (tr : QueryHistory n) {B D : ℝ≥0∞} {out good : History n → Division n → Prop}
    (hs : FiniteCalls.Certified p profile policy h tr B out) (hB : B ≤ D)
    (hgood : ∀ H A, out H A → good H A) : FiniteCalls.Certified p profile policy h tr D good :=
  ⟨hs.1,fun seed t H A q ht => hgood H A (hs.2.1 seed t H A q ht),hs.2.2.1,
    hs.2.2.2.1.trans hB,hs.2.2.2.2⟩

private def PairResult (kind : Kind) (z : Division 2 × ℝ) (profile : Profile 2)
    (h : History 2) (A : Division 2) : Prop :=
  DisjointSlots A ∧ Refines A z.1 ∧ MeetsOn kind (covered z.1) (WeightedTwo.twoWeights z.2) profile A ∧
    A.1 ≤ z.1.1+6 ∧ (endpoints A \ endpoints z.1).card ≤ 6 ∧ FreshCuts (endpoints z.1) h A

private theorem step_cuts {n : ℕ} {I : Interval} {D V : Division n} {Dlocal A : Division 2}
    (owner : Agent 2 → Agent n) (fallback : Agent n) (h : History n) (L : History 2)
    (hE : endpoints V ⊆ endpoints D ∪ endpoints A) (hSub : endpoints Dlocal ⊆ endpoints D)
    (hD : FreshCuts {I.1,I.2.1} h D) (hA : FreshCuts (endpoints Dlocal) L A) :
    FreshCuts {I.1,I.2.1} ((Calls.liftHistory (fun _ => 1) owner h L).push
      (.inl (FiniteCalls.padding fallback))) V := by
  apply fresh_push
  intro z hz
  obtain ⟨he,hn⟩ := Finset.mem_sdiff.1 hz
  apply FiniteCalls.lifted_cuts
  by_cases ho : z ∈ endpoints D
  · exact Or.inl (hD _ (Finset.mem_sdiff.2 ⟨ho,hn⟩))
  · obtain hOld | hNew := Finset.mem_union.1 (hE he)
    · exact (ho hOld).elim
    · exact Or.inr (hA z (Finset.mem_sdiff.2 ⟨hNew,fun hend => ho (hSub hend)⟩))

set_option maxHeartbeats 2500000 in
/-- Successive insertion on the positive support, with cubic expected physical charge. -/
theorem weightedManySupported :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (kind : Kind), ∃ family : Interval × (Agent n → ℝ) → Protocol n,
      MeasurableFamily family ∧ ∀ (I : Interval) (f : Agent n → ℝ) (M : ℝ),
        I.1 < I.2.1 → 1 ≤ M → (∀ i, 0 ≤ f i) → (positiveSupport f).Nonempty →
        (∀ i ∈ positiveSupport f, 1/M ≤ f i) → WeightSumOK kind f →
        WeightedTwo.SplitterSpec (family (I,f)) (C*M^3) fun profile h D =>
          CanonicalCuts.CanonicalOn I D ∧ MeetsOn kind I.points f profile D ∧
          D.1 ≤ 1+6*splitCount (positiveSupport f).card ∧
          FreshCuts {I.1,I.2.1} h D ∧ ∀ i ∉ positiveSupport f, D.piece i = ∅ := by
  obtain ⟨C,hC,hTwo⟩ := Concatenation.weightedTwoOnSlots
  refine ⟨15+C,by positivity,?_⟩
  intro n kind
  cases n with
  | zero =>
    let P : Protocol 0 := ⟨fun _ => .inr (.inr ⟨0,Fin.elim0⟩),measurable_const⟩
    refine ⟨fun _ => P,measurable_const,?_⟩
    intro I f M hI hM hfn hnonempty
    obtain ⟨i,_⟩ := hnonempty
    exact Fin.elim0 i
  | succ n =>
    let fallback : Agent (n+1) := 0
    obtain ⟨split,hSplit,splitSpec⟩ := hTwo kind
    obtain ⟨extract,replace,hExtract,hReplace,exSpec,hAll,replaceSpec⟩ := SlotReplacement.ownerReplacement (n+1)
    obtain ⟨render,hRender,renderSpec⟩ := SlotReplacement.normalizeFlags (n+1)
    obtain ⟨route,hRoute,routeSpec⟩ := FiniteCalls.routedCertified (n := n+1) split hSplit
    let P := program fallback extract hExtract replace hReplace render hRender route hRoute
    obtain ⟨simulate,hSim,simSpec⟩ := FiniteCalls.compile P
    let depth := (n+1)*(n+1)+(n+1)
    let family (z : Input (n+1)) := simulate ((depth,initial fallback z),History.empty)
    have hFamily : MeasurableFamily family := hSim.comp (((measurable_const.prodMk
      ((measurable_initial fallback).comp measurable_fst)).prodMk measurable_const).prodMk measurable_snd)
    refine ⟨family,hFamily,?_⟩
    intro I f M hI hM hf hnonempty hmin hsum
    have hM₀ : 0 ≤ M := zero_le_one.trans hM
    have hm (r : Roster (n+1)) (hr : r = bundle f) :
        StrictMono r.2.1 ∧ (∀ i, 1/M ≤ r.2.2 i) ∧ (∑ i, r.2.2 i) ≤ 1 := by
      subst r
      have H := InsertionWeights.bundle_spec f hf
      refine ⟨H.1,?_,?_⟩
      · intro i
        rw [H.2.2.1 i]
        apply hmin
        apply Finset.mem_coe.1
        rw [← H.2.1]
        exact mem_range_self i
      · rw [H.2.2.2]
        cases kind
        · exact hsum
        · exact le_of_eq hsum
    have hCertified (profile : Profile (n+1)) (policy : CutPolicy (n+1)) (hpolicy : policy.Legal profile) :
        FiniteCalls.Certified (family (I,f)) profile policy History.empty QueryHistory.empty
          (ENNReal.ofReal ((15+C)*M^3)) (Result kind profile I f) := by
      let invariant := Valid kind profile I (bundle f) extract
      let final := Result kind profile I f
      let credit := fun s => ENNReal.ofReal (remainingCredit C M extract s)
      let bound := fun s => ENNReal.ofReal (price C M extract s)
      have hDone (s : State (n+1)) (h : History (n+1)) (D : Division (n+1))
          (hv : invariant s h) (hd : P.done s = .inr D) : final h D := by
        change done render s = Sum.inr D at hd
        unfold done at hd
        by_cases hj : newcomer s < (roster s).1
        · simp [hj] at hd
        · rw [ite_eq_right hj,hv.span_eq,Sum.inr.injEq] at hd
          rw [← hd]
          obtain ⟨hC,hN,hE,hMass,hEmpty⟩ := renderSpec I (current s) hI hv.during.slots hv.during.cover
          exact terminal_valid hI hf hsum hv hj _ hC hN hE hMass hEmpty
      have hStep (s : State (n+1)) (h : History (n+1)) (tr : QueryHistory (n+1))
          (hv : invariant s h) (hd : P.done s = .inl ()) :
          0 < remainingPairs s ∧ bound s+1 ≤ credit s ∧
            FiniteCalls.Certified (P.child (s,h)) profile policy h tr (bound s) (fun H V =>
              let next := P.handoff (s,H,V)
              invariant next (H.push (.inl (FiniteCalls.padding P.handoffAgent))) ∧
                remainingPairs next < remainingPairs s ∧ bound s+1+credit next ≤ credit s) := by
        change done render s = Sum.inl () at hd
        unfold done at hd
        have hj : newcomer s < (roster s).1 := by
          by_contra hno
          simp [hno] at hd
        let r := roster s
        let j : Fin r.1 := ⟨newcomer s,hj⟩
        let l : Fin r.1 := ⟨donor s,hv.donor_lt.trans hj⟩
        have hlj : l.val < j.val := hv.donor_lt
        have hne : l ≠ j := ne_of_lt hlj
        obtain ⟨hr,hw,hW⟩ := hm r hv.roster_eq
        let i := r.2.1 l
        let k := r.2.1 j
        have hik : i ≠ k := fun he => hne (hr.injective he)
        let owners := routeOwners i k
        let localProfile := fun a : Agent 2 => profile (owners a)
        let D := current s
        let O := extract (D,i)
        let lam := ratio r.2.2 j
        let z : Division 2 × ℝ := (O,lam)
        have hiOwner : agentAt fallback r (donor s) = i := dite_eq_left (hv.donor_lt.trans hj)
        have hiNew : agentAt fallback r (newcomer s) = k := dite_eq_left hj
        have hIn : childInput fallback extract s = (z,owners) := by
          unfold childInput
          rw [hiOwner,hiNew]
          change ((O,ratioAt r (newcomer s)),owners) = _
          rw [ratioAt,dite_eq_left hj]
        have hProtocol : P.child (s,h) = route (z,owners,fun _ => 1,h) := by
          change (let (z,owners) := childInput fallback extract s; route (z,owners,fun _ => 1,h)) = _
          rw [hIn]
        obtain ⟨hlam,hhi,_,_,hfactor,hNew,hKeep⟩ := InsertionWeights.ratios r.2.2 M hM hw hW j hv.stage_pos
        obtain ⟨hO,hCov,hEnd⟩ := exSpec D i hv.during.slots
        have hLocal : WeightedTwo.SplitterSpec (split z) (2*(O.1 : ℝ)+C*splitFactor lam)
            (PairResult kind z) := splitSpec O lam hO hlam hhi
        have hsame : O.1 = (extract (old s,i)).1 := (hv.during.untouched l le_rfl hlj).2
        have hPrice : price C M extract s = 2*(O.1 : ℝ)+C*M := by
          unfold price
          rw [dite_eq_left (hv.donor_lt.trans hj)]
        have hp : Calls.ScaledPullback profile localProfile owners (fun _ => 1) := by
          intro i
          simp [localProfile]
        have hBase := routeSpec z owners (fun _ => 1) h profile localProfile policy tr _
          (PairResult kind z localProfile) hp hpolicy fun pol hpol =>
            certificate_of_splitter _ _ _ hLocal localProfile pol hpol
        have hReal₀ := budget_within hC.le hM₀ hj hv.donor_lt hsame
        have hprice := price_nonneg C M hC.le hM₀ extract s
        refine ⟨?_,?_,?_⟩
        · unfold remainingPairs
          have hpos : 0 < newcomer s-donor s := Nat.sub_pos_of_lt hv.donor_lt
          omega
        · change ENNReal.ofReal (price C M extract s)+1 ≤ ENNReal.ofReal (remainingCredit C M extract s)
          rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add hprice zero_le_one]
          exact ENNReal.ofReal_le_ofReal hReal₀
        · rw [hProtocol]
          apply bound_mono _ _ _ _ _ hBase
          · change ENNReal.ofReal (2*(O.1 : ℝ)+C*splitFactor lam) ≤ ENNReal.ofReal (price C M extract s)
            rw [hPrice]
            exact ENNReal.ofReal_le_ofReal (add_le_add_right (mul_le_mul_of_nonneg_left hfactor hC.le) _)
          · intro H V hh
            obtain ⟨L,A,hH,hV,hA,hRef,hShare,hCount,_,hFresh⟩ := hh
            let B := replace (D,i,k,A)
            have hStep : P.handoff (s,H,V) = afterPair s B := by
              change update fallback replace s V = _
              have hUnroute : unroute i (Calls.relabel owners A) = A := unroute_relabel hik A
              unfold update
              rw [hiOwner,hiNew,hV]
              change afterPair s (replace (D,i,k,unroute i (Calls.relabel owners A))) = afterPair s B
              rw [hUnroute]
            rw [hStep,hH]
            obtain ⟨hB,hR,hBcount,hEnds,hPold,hPnew,hDis,hOther⟩ := replaceSpec D i k A hik hv.during.slots hA hRef
            have hN : B.1 ≤ D.1+6 := by
              change B.1+O.1 = D.1+A.1 at hBcount
              change A.1 ≤ O.1+6 at hCount
              omega
            have hCut := step_cuts owners fallback h L hEnds hEnd hv.during.cuts hFresh
            have hS : MeetsOn kind (D.piece i) (WeightedTwo.twoWeights lam) localProfile A := hCov ▸ hShare
            have hh : During kind profile I extract r j.val (l.val+1) (old s) B
                ((Calls.liftHistory (fun _ => 1) owners h L).push (.inl (FiniteCalls.padding fallback))) :=
              provision hr.injective j l hlj hv.before hv.during B A _ lam hlam.le hKeep hNew
                hB hR hN hPold hPnew hDis hOther hCut hS
            refine ⟨valid_afterPair hv hr.injective hj hh,rank_afterPair s B hj hv.donor_lt,?_⟩
            have hc : ¬ donor s+1 < newcomer s → B.1 ≤ 1+6*splitCount (newcomer s+1) := by
              intro hh₀
              have he : donor s+1 = newcomer s := by have := hv.donor_lt; omega
              have h : B.1 ≤ 1+6*splitCount (newcomer s)+6*(donor s+1) := hh.count
              rw [InsertionWeights.splitCount_succ]
              omega
            have hb := budget_afterPair hC.le hM₀ hj hv.donor_lt hr.injective hAll hsame hc
            have hNext := remainingCredit_nonneg C M hC.le hM₀ extract (afterPair s B)
            change ENNReal.ofReal (price C M extract s)+1+
              ENNReal.ofReal (remainingCredit C M extract (afterPair s B)) ≤ ENNReal.ofReal _
            rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add hprice zero_le_one,
              ← ENNReal.ofReal_add (add_nonneg hprice zero_le_one) hNext]
            exact ENNReal.ofReal_le_ofReal hb
      let start := initial fallback (I,f)
      have hv := initial_valid (profile := profile) (kind := kind) extract fallback hI hf hnonempty
      have hsize : (roster start).1 ≤ n+1 := by
        change (positiveSupport f).card ≤ n+1
        simpa using (Finset.card_le_univ (positiveSupport f))
      have hrank : remainingPairs start ≤ depth := rank_le_roster start hv.stage_le hsize
      have hInit := simSpec profile policy hpolicy invariant final remainingPairs credit bound hDone hStep
        depth start History.empty QueryHistory.empty hv hrank
      obtain ⟨_,hmin',hsum'⟩ := hm (bundle f) rfl
      have hsz := InsertionWeights.support_bound (bundle f).2.2 M hM hmin' hsum'
      apply bound_mono _ _ _ _ _ hInit
      · exact ENNReal.ofReal_le_ofReal (budget_initial_le fallback C M hC.le hM extract hAll (I,f) hsz hf)
      · exact fun _ _ h => h
    intro profile policy hPol
    obtain ⟨hL,hR,hT,hC,hP⟩ := hCertified profile policy hPol
    refine ⟨hL,hR,hT,?_,fun pol hl => (hCertified profile pol hl).2.2.2.2⟩
    unfold FiniteCalls.MeanCharge Calls.PrefixCharge Protocol.expectedQueries Protocol.queryCost at *
    simpa only [RunState.queryCount,QueryHistory.empty,Nat.sub_zero,Protocol.run] using hC

private theorem interval_frontier {I : Interval} {x : Point} (hx : x ∈ frontier I.points) :
    x = I.1 ∨ x = I.2.1 := by
  have hc : closure I.points ⊆ Icc I.1 I.2.1 :=
    closure_minimal (fun _ hx => SlotRefinement.interval_le hx) isClosed_Icc
  have ho : Ioo I.1 I.2.1 ⊆ interior I.points :=
    interior_maximal (fun _ hx => SlotRefinement.interior_mem hx.1 hx.2) isOpen_Ioo
  obtain ⟨hL,hR⟩ := hc hx.1
  rcases eq_or_lt_of_le hL with h | h
  · exact Or.inl h.symm
  rcases eq_or_lt_of_le hR with e | e
  · exact Or.inr e
  exact (hx.2 (ho ⟨h,e⟩)).elim

/-- Each piece frontier is among the finitely many reported interval endpoints. -/
theorem endpoint_of_frontier {n : ℕ} (D : Division n) (i : Agent n) (x : Point) :
    x ∈ frontier (D.piece i) → x ∈ endpoints D := by
  intro hx
  let f (j : Fin D.1) : Set Point := if (D.2 j).1=i then (D.2 j).2.points else ∅
  have h : x ∈ ⋃ j ∈ (Finset.univ : Finset (Fin D.1)), frontier (f j) :=
    (Finset.frontier_biUnion_subset _ _) (by simpa [f,Division.piece] using hx)
  obtain ⟨j,hj⟩ := mem_iUnion.1 h
  obtain ⟨_,hF⟩ := mem_iUnion.1 hj
  by_cases he : (D.2 j).1 = i
  · have hI : x ∈ frontier (D.2 j).2.points := by simpa [f,he] using hF
    apply Finset.mem_biUnion.2
    exact ⟨j,Finset.mem_univ _,by simpa using interval_frontier hI⟩
  · simp [f,he] at hF

/-- Fresh cuts for reported endpoints imply the manuscript's piece-boundary property. -/
theorem boundaries_from_fresh {n : ℕ} (D : Division n) (h : History n) :
    FreshCuts {(0 : Point),1} h D → D.BoundariesFromCuts h := by
  intro hf i x hac hcb hx
  have h0 : x ≠ 0 := by
    intro h
    subst x
    exact (lt_irrefl (0 : ℝ)) hac
  have h1 : x ≠ 1 := by
    intro h
    subst x
    exact (lt_irrefl (1 : ℝ)) hcb
  exact hf x (Finset.mem_sdiff.2 ⟨endpoint_of_frontier D i x hx,by simp [h0,h1]⟩)

structure ManyFamilyCertified (kind : Kind) (C : ℝ) where
  protocol : ∀ n, (Agent n → ℝ) → Protocol n
  measurable_next : ∀ n, MeasurableFamily (protocol n)
  spec : ∀ (n : ℕ) (w : Agent n → ℝ) a (profile : Profile n),
    Balanced w a → (∀ i, (profile i).total = 1) → ∀ policy, policy.Legal profile →
    FiniteCalls.Certified (protocol n w) profile policy History.empty QueryHistory.empty
      (ENNReal.ofReal (C*(2*(n : ℝ))^3)) (fun h D => D.Complete ∧
        (D.1 : ℝ) ≤ (2*(n : ℝ))^2 ∧ MeetsOn kind Set.univ w profile D ∧ D.BoundariesFromCuts h)
/-- The balanced recursion uses the positive-support splitter on all agents. -/
theorem manyFamilyCertified (kind : Kind) : ∃ C : ℝ, 0 < C ∧ Nonempty (ManyFamilyCertified kind C) := by
  obtain ⟨C,hC,hFamilies⟩ := weightedManySupported
  choose families hMeas hSpec using fun n => hFamilies n kind
  let I := SlotRefinement.whole
  let protocol (n : ℕ) (w : Agent n → ℝ) := families n (I,w)
  have hm (n : ℕ) : MeasurableFamily (protocol n) :=
    (hMeas n).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  refine ⟨C,hC,⟨⟨protocol,hm,?_⟩⟩⟩
  intro n w a profile hb hNorm policy hp
  have hwpos (i : Agent n) : 0 < w i := hb.2.1.trans_le (hb.2.2.2.2 i).1
  have hsupport : positiveSupport w = Finset.univ := by
    ext i
    simp [positiveSupport, hwpos i]
  have hn : 0 < n := hb.1
  let M := 2*(n : ℝ)
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hmin (i : Agent n) : 1/M ≤ w i := by
    have hsum : (∑ i, w i) ≤ ∑ _ : Agent n, 2*a :=
      Finset.sum_le_sum fun i _ => (hb.2.2.2.2 i).2
    rw [hb.2.2.2.1] at hsum
    have hS : 1 ≤ a*M := by
      simpa [M,Finset.sum_const,nsmul_eq_mul,mul_assoc,mul_comm,mul_left_comm] using hsum
    exact ((div_le_iff₀ (zero_lt_one.trans_le hM)).2 hS).trans (hb.2.2.2.2 i).1
  have hsum : WeightSumOK kind w := by
    cases kind
    · exact le_of_eq hb.2.2.2.1
    · exact hb.2.2.2.1
  have hnon : (positiveSupport w).Nonempty := by
    rw [hsupport]
    exact ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  have hI : I.1 < I.2.1 := zero_lt_one
  have hh := hSpec n I w M hI hM (fun i => (hwpos i).le) hnon (fun i _ => hmin i) hsum
  have hcert := certificate_of_splitter _ _ _ hh profile policy hp
  refine bound_mono _ _ _ _ _ hcert le_rfl ?_
  intro h D hD
  obtain ⟨hCan,hShares,hSize,hCuts,_⟩ := hD
  have hIwhole : I.points = univ := by
    ext x
    exact ⟨fun _ => mem_univ _,fun _ => ⟨bot_le,le_top⟩⟩
  have hComplete : D.Complete := by
    obtain ⟨c,hc,hL,hR,hslots⟩ := hCan
    intro x
    apply (SlotRefinement.sorted_owns hI c hc hL hR hslots).2
    rw [hIwhole]
    exact mem_univ _
  refine ⟨hComplete,?_,hIwhole ▸ hShares,boundaries_from_fresh D h hCuts⟩
  have he : (positiveSupport w).card = n := by simp [hsupport]
  rw [he] at hSize
  have hN : 2*splitCount n ≤ n*n := by
    rw [splitCount,mul_comm 2]
    exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hR : (2 : ℝ)*(splitCount n : ℝ) ≤ (n : ℝ)^2 := by
    exact_mod_cast (show 2*splitCount n ≤ n^2 by simpa only [pow_two] using hN)
  have hs : (D.1 : ℝ) ≤ 1+6*(splitCount n : ℝ) := by exact_mod_cast hSize
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by positivity) (sub_nonneg.2 hnr)]

end FairDivision.Cake.WeightedMany
