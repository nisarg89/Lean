import FairDivision.Cake.Geometry.DivisionGeometry
import RandomizedProportionalCake.Upper.RoundPlans
import FairDivision.Cake.Algorithms.Combine
import FairDivision.Cake.Algorithms.WeightedMany
import RandomizedProportionalCake.Upper.TrialReplay

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000
noncomputable section

namespace RandomizedProportionalCake.Upper.RoundRealization

open FairDivision.Cake

open Set MeasureTheory
open scoped ENNReal BigOperators

open Parameters (RoundParameters)
open Rounding (Amounts partials)
open TrialReplay (Grid)
open TrialTest
open Concatenation (Owns DisjointSlots covered)
open CanonicalCuts (CanonicalOn)
open WeightedTwo (FreshCuts ShareAllowed)
open FairDivision.Cake.DivisionGeometry (endpoints)
open InsertionWeights (WeightSumOK positiveSupport splitCount)
open RoundAcceptance (TestValid readRoster)
open RoundPlans (candidates)
open WeightedTwo (MeetsOn)

abbrev Input (k b : ℕ) := RoundPlans.Input k b × Grid b

def FromCuts {k b : ℕ} (G : Grid b) (h : History k) : Prop :=
  ∀ t, G t ≠ 0 → G t ≠ 1 → h.HasCut (G t)

def Truth {k b : ℕ} (x : Input k b) (profile : Profile k) : Prop :=
  ∀ i j v, (readRoster x.1.2.2.1).read i = some (j,v) →
    v = (profile i).measure.real (x.2.cell j).points

structure Family (k b : ℕ) where
  protocol : Input k b × History k → Protocol k
  amounts : Input k b → Amounts k
  measurable_next : Calls.MeasurableFamily protocol
  measurable_amounts : Measurable amounts

def Provisional {k b : ℕ} (p : RoundParameters) (kind : Kind) (x : Input k b)
    (y : Amounts k) (profile : Profile k) (intervalCoef : ℕ) (h : History k) (D : Division k) :
    Prop :=
  D.Complete ∧ D.1 ≤ b + intervalCoef*32^2*p.C₀*k ∧ (∑ i, y i) = p.γ ∧
  (∀ i, 0 ≤ y i ∧ y i ≤ x.1.2.1 i) ∧
  (partials x.1.2.1 y).card ≤ 6*(b+1) ∧
  (∀ i ∈ partials x.1.2.1 y, y i ≤ 5*x.1.2.1 i/8) ∧ D.BoundariesFromCuts h ∧
  (∀ i, match kind with
    | .cake => y i ≤ p.γ * (profile i).measure.real (D.piece i)
    | .burntCake => p.γ * (profile i).measure.real (D.piece i) ≤ y i) ∧
  ∀ g : Option (Fin b),
    (∑ i : {i : Agent k // TrialTest.group (candidates kind x.1) i = g}, y i.1) =
      ∑ i : {i : Agent k // TrialTest.group (candidates kind x.1) i = g}, x.1.2.2.2.2 i.1


private def gridDivision {k b : ℕ} (i : Agent k) (G : Grid b) : Division k := ⟨b,fun j => (i,G.cell j)⟩

private theorem whole_points : SlotRefinement.whole.points = univ := by
  ext x
  change (0 : Point) ≤ x ∧ x ≤ (1 : Point) ↔ True
  exact iff_true_intro ⟨x.2.1,x.2.2⟩

private theorem grid_cell_points {b : ℕ} (G : Grid b) (hG : G.Valid) (j : Fin b) :
    (G.cell j).points =
      CanonicalCuts.slot SlotRefinement.whole (G j.castSucc) (G j.succ) (j.val+1=b) := by
  rw [CanonicalCuts.slot,whole_points,univ_inter]
  ext x
  have hs : G j.castSucc < G j.succ := hG.2.2 j.castSucc_lt_succ
  by_cases h : j.val+1=b
  · simp only [TrialReplay.Grid.cell,Interval.points,h,decide_true,ite_true,mem_ofPred_eq,
      mem_union,mem_Ico,mem_singleton_iff]
    constructor
    · rintro ⟨hL,hR⟩
      obtain hlt | heq := hR.lt_or_eq
      · exact Or.inl ⟨hL,hlt⟩
      · exact Or.inr heq
    · rintro (⟨hL,hR⟩ | he)
      · exact ⟨hL,hR.le⟩
      · subst x
        exact ⟨hs.le,le_rfl⟩
  · simp [TrialReplay.Grid.cell,Interval.points,h]

private theorem grid_geometry {k b : ℕ} (i : Agent k) (G : Grid b) (hG : G.Valid) :
    DisjointSlots (gridDivision i G) ∧ Owns (gridDivision i G) univ := by
  refine ⟨SlotRefinement.sorted_disjoint_slots G hG.2.2 (grid_cell_points G hG) (fun _ => ⟨rfl,rfl⟩),?_⟩
  rw [← whole_points]
  exact SlotRefinement.sorted_owns (show SlotRefinement.whole.1 < SlotRefinement.whole.2.1 from
    zero_lt_one) G hG.2.2 hG.1 hG.2.1 (grid_cell_points G hG)


private theorem observed_cell_coefficients {k b : ℕ} (G : Grid b) (o : Observed k b) (R : Caps b)
    (profile : Profile k)
    (h : ∀ i j v, o.read i = some (j,v) → v = (profile i).measure.real (G.cell j).points)
    (j : Fin b) (i : Agent k) :
    (i ∈ members (goodsCandidates o R) j →
      coeff (goodsCandidates o R) i ≤ (profile i).measure.real (G.cell j).points) ∧
    (i ∈ members (burntCandidates o R) j →
      coeff (burntCandidates o R) i = (profile i).measure.real (G.cell j).points) := by
  constructor
  · intro hi
    obtain ⟨⟨l,e⟩,he,hl⟩ := Option.map_eq_some_iff.mp (mem_members.mp hi)
    change l = j at hl
    subst l
    obtain ⟨v,hv,_,hme⟩ := (goods_candidate_iff o R i j e).mp he
    simp only [coeff,he,Option.map_some,Option.getD_some,hme]
    exact (min_le_left _ _).trans_eq (h i j v hv)
  · intro hi
    obtain ⟨⟨l,c⟩,hc,hl⟩ := Option.map_eq_some_iff.mp (mem_members.mp hi)
    change l = j at hl
    subst l
    obtain ⟨hc',_⟩ := (burnt_candidate_iff o R i j c).mp hc
    simpa only [coeff,hc,Option.map_some,Option.getD_some] using h i j c hc'

private def capScale (R : ℕ) : ℕ := 32*(1+R)

private theorem capScale_pos (R : ℕ) : 0 < capScale R := by unfold capScale; positivity

private theorem cell_fraction_bound {k R : ℕ} (kind : Kind) (f : Amounts k)
    (hf : LocalPlan.SplitOK R f) (hw : WeightSumOK kind f) :
    let M := capScale R
    (positiveSupport f).Nonempty ∧ (positiveSupport f).card ≤ M ∧
      1 + 6 * splitCount (positiveSupport f).card ≤ 1 + 6 * M^2 := by
  let S := positiveSupport f
  let M := capScale R
  have hs : 2 ≤ S.card := hf.2.1
  have hnon : S.Nonempty := Finset.card_pos.1 (by omega)
  have hsum : ∑ i, f i ≤ 1 := by cases kind <;> first | exact hw | exact hw.le
  have hsmall : ∑ i ∈ S, f i ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => hf.1 i)).trans hsum
  have hmin (i : Agent k) (hi : i ∈ S) : (1 : ℝ)/(M : ℝ) ≤ f i := by
    have h := hf.2.2 i ((Finset.mem_filter.1 hi).2)
    simpa [LocalPlan.minFraction,M,capScale] using h
  have hc : (S.card : ℝ)/(M : ℝ) ≤ 1 := by
    have he : (S.card : ℝ)/(M : ℝ) = ∑ _i ∈ S, (1 : ℝ)/(M : ℝ) := by
      simp [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]
    rw [he]
    exact (Finset.sum_le_sum hmin).trans hsmall
  have hMc : (0 : ℝ) < M := by exact_mod_cast capScale_pos R
  have hcard : S.card ≤ M := by
    exact_mod_cast ((div_le_iff₀ hMc).1 hc).trans_eq (one_mul _)
  have hsz : splitCount S.card ≤ M^2 := by
    calc
      _ ≤ S.card*(S.card-1) := Nat.div_le_self _ _
      _ ≤ M*M := Nat.mul_le_mul hcard ((Nat.sub_le _ _).trans hcard)
      _ = _ := by ring
  exact ⟨hnon,hcard,Nat.add_le_add_left (Nat.mul_le_mul_left _ hsz) _⟩

private def oneSlot {k : ℕ} (i : Agent k) (I : Interval) : Division k :=
  ⟨1,fun _ => (i,I)⟩

private theorem oneSlot_owns {k : ℕ} (i : Agent k) (I : Interval) :
    Owns (oneSlot i I) I.points := by
  constructor
  · ext x
    simp [Concatenation.covered,oneSlot]
  · intro x hx
    change ∃! _ : Fin 1, x ∈ I.points
    exact ⟨0,hx,fun j _ => Subsingleton.elim _ _⟩

private theorem oneSlot_piece {k : ℕ} (i j : Agent k) (I : Interval) :
    (oneSlot i I).piece j = if i=j then I.points else ∅ := by
  ext x
  by_cases h : i = j <;> simp [Division.piece,oneSlot,h]

private theorem measurable_oneSlot {k : ℕ} :
    Measurable (fun z : Agent k × Interval => oneSlot z.1 z.2) := by
  have h : Measurable (@Sigma.mk ℕ (fun m => Fin m → Agent k × Interval) 1) :=
    Measurable.of_le_map (iInf_le (fun m => (inferInstance :
      MeasurableSpace (Fin m → Agent k × Interval)).map (Sigma.mk m)) 1)
  exact h.comp (Measurable.of_eval fun _ => measurable_id)

private theorem cut_push {n : ℕ} (H : History n) (e : Event n) (x : Point) :
    H.HasCut x → (H.push e).HasCut x := by
  rintro ⟨j,q,hj⟩
  exact ⟨j.succ,q, by simpa only [History.push,Fin.cons_succ] using hj⟩


private abbrev SplitInput (k : ℕ) := Interval × Amounts k
private abbrev Route (k : ℕ) := Calls.RouteInput (SplitInput k) k k → Protocol k
private abbrev ChildInput (k : ℕ) := Interval × LocalPlan.PlanCode k × History k

private def cellChild {k : ℕ} (default : Agent k) (route : Route k)
    (z : ChildInput k) : Protocol k :=
  match z.2.1 with
  | .inl _ => Combine.immediate (oneSlot default z.1)
  | .inr (.inl i) => Combine.immediate (oneSlot i z.1)
  | .inr (.inr f) => route ((z.1,f),id,fun _ => 1,z.2.2)

private theorem measurable_cellChild {k : ℕ} (default : Agent k) (route : Route k)
    (hr : Calls.MeasurableFamily route) : Calls.MeasurableFamily (cellChild default route) := by
  let step : (Interval × History k × History k) × LocalPlan.PlanCode k → Step k :=
    fun z => (cellChild default route (z.1.1,z.2,z.1.2.1)).next z.1.2.2
  have hm : Measurable step := by
    apply Replay.measurable_prod_sum
    · exact measurable_inr.comp (measurable_inr.comp (measurable_oneSlot.comp
        (measurable_const.prodMk measurable_fst.fst)))
    · apply Replay.measurable_prod_sum
      · exact measurable_inr.comp (measurable_inr.comp (measurable_oneSlot.comp
          (measurable_snd.prodMk measurable_fst.fst)))
      · exact hr.comp (((measurable_fst.fst.prodMk measurable_snd).prodMk
          (measurable_const.prodMk (measurable_const.prodMk measurable_fst.snd.fst))).prodMk
          measurable_fst.snd.snd)
  exact hm.comp ((measurable_fst.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd)).prodMk
    measurable_fst.snd.fst)

private def Allocates {k : ℕ} (kind : Kind) (default : Agent k) (I : Interval)
    (profile : Profile k) (A : Division k) : LocalPlan.Plan k → Prop
  | .spare => A = oneSlot default I
  | .give i => A = oneSlot i I
  | .split f => MeetsOn kind I.points f profile A ∧
      ∀ i ∉ positiveSupport f, A.piece i = ∅

private def Requirements {k : ℕ} (kind : Kind) (R : ℕ) : LocalPlan.Plan k → Prop
  | .spare | .give _ => True
  | .split f => LocalPlan.SplitOK R f ∧ WeightSumOK kind f

private def CellGood {k : ℕ} (kind : Kind) (default : Agent k) (I : Interval)
    (profile : Profile k) (R : ℕ) (plan : LocalPlan.Plan k)
    (entry h : History k) (D : Division k) : Prop :=
  Owns D I.points ∧ D.1 ≤ 1 + 6 * (capScale R)^2 ∧ Allocates kind default I profile D plan ∧
    FreshCuts {I.1,I.2.1} h D ∧ (∀ x, entry.HasCut x → h.HasCut x)

private theorem physical_cell_family (kind : Kind) :
    ∃ C : ℝ, 0 < C ∧ ∀ k (default : Agent k), ∃ child : ChildInput k → Protocol k, Calls.MeasurableFamily child ∧
      ∀ (I : Interval) (plan : LocalPlan.PlanCode k) (R : ℕ) (profile : Profile k)
        (policy : CutPolicy k) (h : History k) (qh : QueryHistory k),
        I.1 < I.2.1 → policy.Legal profile →
        Requirements kind R (LocalPlan.decode plan) →
        FiniteCalls.Certified (child (I,plan,h)) profile policy h qh
          (ENNReal.ofReal (C*(capScale R : ℝ)^3))
          (CellGood kind default I profile R (LocalPlan.decode plan) h) := by
  obtain ⟨C,hC,hAll⟩ := WeightedMany.weightedManySupported
  refine ⟨C,hC,?_⟩
  intro k default
  obtain ⟨family,hMeas,hW⟩ := hAll k kind
  obtain ⟨route,hRoute,hR⟩ := FiniteCalls.routedCertified (n := k) family hMeas
  refine ⟨cellChild default route,measurable_cellChild default route hRoute,?_⟩
  intro I plan R profile policy h qh hI hp hReq
  let B := ENNReal.ofReal (C*(capScale R : ℝ)^3)
  have immediate_cert {i : Agent k} {P : LocalPlan.Plan k}
      (hP : Allocates kind default I profile (oneSlot i I) P) :
      FiniteCalls.Certified (Combine.immediate (oneSlot i I)) profile policy h qh B
        (CellGood kind default I profile R P h) := by
    obtain ⟨hL,hO,hT,hB,hG⟩ := Combine.immediate_certified profile policy h qh (oneSlot i I) B
    refine ⟨hL,?_,hT,hB,hG⟩
    intro seed t H A q he
    obtain ⟨hH,hA⟩ := hO seed t H A q he
    subst H
    subst A
    have hF : FreshCuts {I.1,I.2.1} h (oneSlot i I) := by
      intro x hx
      obtain ⟨j,he⟩ := SlotRefinement.mem_endpoints.1 (Finset.mem_sdiff.1 hx).1
      exact ((Finset.mem_sdiff.1 hx).2 (by simpa [oneSlot,Finset.mem_insert] using he)).elim
    exact ⟨oneSlot_owns i I,by change 1 ≤ _; omega,hP,hF,fun _ => id⟩
  rcases plan with u | (i | f)
  · exact immediate_cert (P := .spare) rfl
  · exact immediate_cert (P := .give i) rfl
  · have hf : LocalPlan.SplitOK R f := hReq.1
    have hsum : WeightSumOK kind f := hReq.2
    let M := capScale R
    have hM : (1 : ℝ) ≤ M := by exact_mod_cast capScale_pos R
    have hmin : ∀ i ∈ positiveSupport f, (1 : ℝ)/(M : ℝ) ≤ f i := by
      intro i hi
      simpa [LocalPlan.minFraction,M,capScale] using hf.2.2 i ((Finset.mem_filter.1 hi).2)
    obtain ⟨hnon,_,hsize⟩ := cell_fraction_bound kind f hf hsum
    have hSp := hW I f M hI hM hf.1 hnon hmin hsum
    have hid : Calls.ScaledPullback profile profile id (fun _ => 1) := by
      intro i
      exact ⟨by norm_num,fun S => by simp⟩
    obtain ⟨hL,hO,hT,hB,hG⟩ :=
      hR (I,f) id (fun _ => 1) h profile profile policy qh B _ hid hp
        (fun P hP => WeightedMany.certificate_of_splitter _ _ _ hSp profile P hP)
    refine ⟨hL,?_,hT,hB,hG⟩
    intro seed t H A q he
    obtain ⟨localHistory,V,rfl,rfl,hV,hshare,hCount,hcuts,hzero⟩ := hO seed t H A q he
    have hRelabel : Calls.relabel id V = V := by
      cases V with
      | mk sz g =>
        rfl
    rw [hRelabel]
    obtain ⟨cuts,hStrict,hStart,hEnd,hSlots⟩ := hV
    exact ⟨SlotRefinement.sorted_owns hI cuts hStrict hStart hEnd hSlots,
      hCount.trans hsize,⟨hshare,hzero⟩,
      fun x hx => FiniteCalls.lifted_cuts id (fun _ => 1) h localHistory x (Or.inr (hcuts x hx)),
      fun x hx => FiniteCalls.lifted_cuts id (fun _ => 1) h localHistory x (Or.inl hx)⟩

private theorem requirements {k b : ℕ} (p : RoundParameters) (kind : Kind) (x : RoundPlans.Input k b)
    (z : RoundPlans.Result k b) (j : Fin b) (hc : RoundPlans.CellOK p kind x z j) :
    Requirements kind (x.2.2.2.1 j) (LocalPlan.decode (z.1 j)) := by
  cases kind <;>
    dsimp only [RoundPlans.CellOK] at hc <;>
    generalize hp : LocalPlan.decode (z.1 j) = plan at hc ⊢ <;>
    cases plan
  all_goals first | trivial | exact ⟨hc.2.1,hc.2.2.1⟩

private def Settles {k b : ℕ} (p : RoundParameters) (kind : Kind) (x : Input k b)
    (y : Amounts k) (profile : Profile k) (j : Fin b) (A : Division k) : Prop :=
  ∀ i, ShareAllowed kind (p.γ * (profile i).measure.real (A.piece i))
    (TrialTest.restrict (candidates kind x.1) y j i)

private theorem cell_settlement {k b : ℕ} (p : RoundParameters) (hp : p.Valid)
    (kind : Kind) (default : Agent k) (x : Input k b) (z : RoundPlans.Result k b)
    (profile : Profile k) (j : Fin b) (A : Division k) (hTruth : Truth x profile)
    (hz : ∀ i, 0 ≤ z.2 i) (hc : RoundPlans.CellOK p kind x.1 z j)
    (hAlloc : Allocates kind default (x.2.cell j) profile A (LocalPlan.decode (z.1 j))) :
    Settles p kind x z.2 profile j A := by
  intro i
  let I := x.2.cell j
  let r := candidates kind x.1
  let y := TrialTest.restrict r z.2 j
  change ShareAllowed kind (p.γ * (profile i).measure.real (A.piece i)) (y i)
  have hy : 0 ≤ y i := by
    unfold y TrialTest.restrict
    split
    · exact hz i
    · exact le_rfl
  have hnonneg (J : Set Point) : 0 ≤ p.γ * (profile i).measure.real J :=
    mul_nonneg hp.gamma_pos.le measureReal_nonneg
  have hcoeff := observed_cell_coefficients x.2 (readRoster x.1.2.2.1) x.1.2.2.2.1 profile hTruth j i
  cases kind with
  | cake =>
    have hm : i ∈ members r j → coeff r i ≤ (profile i).measure.real I.points := hcoeff.1
    have hP : RoundPlans.PlanSupported r j (LocalPlan.decode (z.1 j)) ∧
        LocalPlan.GoodsOK p.γ (x.1.2.2.2.1 j) (coeff r) y (LocalPlan.decode (z.1 j)) := hc
    generalize hQ : LocalPlan.decode (z.1 j) = P at hP hAlloc
    cases P with
    | spare => rw [hP.2 i]; exact hnonneg _
    | give l =>
      by_cases he : i=l
      · subst l
        have hA : A = oneSlot i I := hAlloc
        have his : i ∈ members r j := hP.1
        change y i ≤ p.γ * (profile i).measure.real (A.piece i)
        rw [hA,oneSlot_piece,ite_eq_left rfl]
        exact (hP.2.1).trans (mul_le_mul_of_nonneg_left (hm his) hp.gamma_pos.le)
      · rw [hP.2.2 i he]
        exact hnonneg _
    | split f =>
      by_cases hi : i ∈ members r j
      · have hf : 0 ≤ f i := hP.2.1.1 i
        have hF : f i * (profile i).measure.real I.points ≤ (profile i).measure.real (A.piece i) :=
          hAlloc.1 i
        change y i ≤ p.γ * (profile i).measure.real (A.piece i)
        calc
          _ ≤ p.γ * coeff r i * f i := hP.2.2.2 i
          _ ≤ p.γ * (f i * (profile i).measure.real I.points) := by
            calc
              _ = p.γ * (coeff r i * f i) := by ring
              _ ≤ p.γ * ((profile i).measure.real I.points * f i) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hm hi) hf) hp.gamma_pos.le
              _ = _ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hF hp.gamma_pos.le
      · have he : y i = 0 := by simp [y,TrialTest.restrict,hi]
        rw [he]
        exact hnonneg _
  | burntCake =>
    have hm : i ∈ members r j → coeff r i = (profile i).measure.real I.points := hcoeff.2
    have hP : RoundPlans.PlanSupported r j (LocalPlan.decode (z.1 j)) ∧
        LocalPlan.BurntOK p.γ (x.1.2.2.2.1 j) (coeff r) y (LocalPlan.decode (z.1 j)) := hc
    generalize hQ : LocalPlan.decode (z.1 j) = P at hP hAlloc
    cases P with
    | spare => exact hP.2.elim
    | give l =>
      have hA : A = oneSlot l I := hAlloc
      change p.γ * (profile i).measure.real (A.piece i) ≤ y i
      rw [hA,oneSlot_piece]
      by_cases he : l=i
      · subst l
        have his : i ∈ members r j := hP.1
        rw [ite_eq_left rfl,← hm his]
        exact hP.2
      · simpa [he] using hy
    | split f =>
      by_cases hi : i ∈ members r j
      · have hc := hAlloc.1 i
        change (profile i).measure.real (A.piece i) ≤
          f i * (profile i).measure.real I.points at hc
        change p.γ * (profile i).measure.real (A.piece i) ≤ y i
        calc
          _ ≤ p.γ * (f i * (profile i).measure.real I.points) :=
            mul_le_mul_of_nonneg_left hc hp.gamma_pos.le
          _ = p.γ * coeff r i * f i := by rw [hm hi]; ring
          _ ≤ _ := hP.2.2.2 i
      · have notPositive : i ∉ positiveSupport f :=
          fun h => hi (hP.1 i ((Finset.mem_filter.1 h).2))
        change p.γ * (profile i).measure.real (A.piece i) ≤ y i
        rw [hAlloc.2 i notPositive]
        simpa using hy

private def shareAt {k b : ℕ} (p : RoundParameters) (kind : Kind) (x : Input k b)
    (z : RoundPlans.Result k b) (profile : Profile k) (j : Fin b) (h : History k)
    (A : Division k) : Prop :=
  Owns A (x.2.cell j).points ∧ A.1 ≤ 1+6*(capScale (x.1.2.2.2.1 j))^2 ∧
    Settles p kind x z.2 profile j A ∧ FreshCuts {0,1} h A

private theorem inherited_endpoints {k b : ℕ} (p : RoundParameters) (hp : p.Valid)
    (kind : Kind) (default : Agent k) (x : Input k b) (z : RoundPlans.Result k b)
    (profile : Profile k) (j : Fin b) (h H : History k) (A : Division k)
    (hc : FromCuts x.2 h) (hTruth : Truth x profile) (hz : RoundPlans.Valid p kind x.1 z)
    (hA : CellGood kind default (x.2.cell j) profile (x.1.2.2.2.1 j)
      (LocalPlan.decode (z.1 j)) h H A) : shareAt p kind x z profile j H A := by
  have hl := cell_settlement p hp kind default x z profile j A hTruth (fun i => (hz.2.2.1 i).1)
    (hz.2.2.2.2.2.2.2 j) hA.2.2.1
  refine ⟨hA.1,hA.2.1,hl,?_⟩
  intro v hv
  obtain ⟨hm,hv01⟩ := Finset.mem_sdiff.1 hv
  have h0 : v ≠ 0 := fun he => hv01 (by simp [he])
  have h1 : v ≠ 1 := fun he => hv01 (by simp [he])
  by_cases he : v ∈ ({(x.2.cell j).1,(x.2.cell j).2.1} : Finset Point)
  · rcases (show v = x.2 j.castSucc ∨ v = x.2 j.succ by simpa [TrialReplay.Grid.cell] using he) with rfl | rfl
    · exact hA.2.2.2.2 _ (hc j.castSucc h0 h1)
    · exact hA.2.2.2.2 _ (hc j.succ h0 h1)
  · exact hA.2.2.2.1 _ (Finset.mem_sdiff.2 ⟨hm,he⟩)

private theorem restrict_sum {k b : ℕ} (r : Roster k b) (y : Amounts k) (i : Agent k) :
    (∑ j, TrialTest.restrict r y j i) =
      match group r i with | none => 0 | some _ => y i := by
  cases he : group r i with
  | none => simp [TrialTest.restrict,he]
  | some j =>
    rw [Finset.sum_eq_single j]
    · simp [TrialTest.restrict,he]
    · intro j' _ h
      simp [TrialTest.restrict,he,Ne.symm h]
    · simp

private theorem finish_round {k b : ℕ} (p : RoundParameters) (kind : Kind) (default : Agent k)
    (x : Input k b) (z : RoundPlans.Result k b) (profile : Profile k) (H : History k)
    (cells : Fin b → Division k) (hG : x.2.Valid) (hz : RoundPlans.Valid p kind x.1 z)
    (hc : ∀ j, shareAt p kind x z profile j H (cells j)) :
    Provisional p kind x z.2 profile 6 H (Concatenation.joinAt b cells) := by
  let original := gridDivision default x.2
  have ⟨hDis,hOwn⟩ := grid_geometry default x.2 hG
  have hOwnCell (j : Fin b) : Owns (cells j) (original.2 j).2.points := (hc j).1
  have hJo := Concatenation.join_owns original cells hDis hOwnCell
  have hComplete : (Concatenation.joinAt b cells).Complete := by
    intro x
    exact hJo.2 x (hOwn.1 ▸ mem_univ x)
  have hSize : (Concatenation.joinAt b cells).1 ≤ b + 6*32^2*p.C₀*k := by
    rw [Concatenation.joinAt_count]
    calc
      _ ≤ ∑ j, (1+6*(capScale (x.1.2.2.2.1 j))^2) := Finset.sum_le_sum fun j _ => (hc j).2.1
      _ = b + ∑ j, 6*(32*(1+x.1.2.2.2.1 j))^2 := by simp [Finset.sum_add_distrib,capScale]
      _ ≤ _ := (LocalPlan.realization_budget p _ hz.1 0 6).2
  have hCuts : FreshCuts {0,1} H (Concatenation.joinAt b cells) := by
    intro v hv
    obtain ⟨hv',h01⟩ := Finset.mem_sdiff.1 hv
    rw [Concatenation.joinAt_endpoints] at hv'
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.1 hv'
    exact (hc j).2.2.2 _ (Finset.mem_sdiff.2 ⟨hj,h01⟩)
  refine ⟨hComplete,hSize,hz.2.1,hz.2.2.1,hz.2.2.2.1,hz.2.2.2.2.1,
    WeightedMany.boundaries_from_fresh _ _ hCuts,?_,hz.2.2.2.2.2.1⟩
  intro i
  let r := candidates kind x.1
  have hmu : (profile i).measure.real ((Concatenation.joinAt b cells).piece i) =
      ∑ j, (profile i).measure.real ((cells j).piece i) :=
    Combine.joined_mass original cells hDis hOwnCell (profile i) i
  have hsum : (∑ j, TrialTest.restrict r z.2 j i) =
      match group r i with | none => 0 | some _ => z.2 i := restrict_sum r z.2 i
  cases kind with
  | cake =>
    have hSum' : (∑ j, TrialTest.restrict r z.2 j i) = z.2 i := by
      cases he : group r i with
      | none =>
        simp only [he] at hsum
        exact hsum.trans ((hz.2.2.2.2.2.2.1 rfl i he).symm)
      | some j => simpa only [he] using hsum
    change z.2 i ≤ p.γ * (profile i).measure.real ((Concatenation.joinAt b cells).piece i)
    rw [← hSum',hmu,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (hc j).2.2.1 i
  | burntCake =>
    have hUpper : (∑ j, TrialTest.restrict r z.2 j i) ≤ z.2 i := by
      cases he : group r i with
      | none => simpa only [hsum,he] using (hz.2.2.1 i).1
      | some j => simp only [hsum,he,le_refl]
    change p.γ * (profile i).measure.real ((Concatenation.joinAt b cells).piece i) ≤ z.2 i
    rw [hmu,Finset.mul_sum]
    exact (Finset.sum_le_sum fun j _ => (hc j).2.2.1 i).trans hUpper

private abbrev Work (k b : ℕ) :=
  Input k b × RoundPlans.Result k b × ℕ × (Fin b → Division k)

private def cursor {k b : ℕ} (s : Work k b) : ℕ := s.2.2.1

private def saved {k b : ℕ} (s : Work k b) : Fin b → Division k := s.2.2.2

private def emptyDivision (k : ℕ) : Division k := ⟨0,Fin.elim0⟩

private def initial {k b : ℕ} (x : Input k b) (z : RoundPlans.Result k b) : Work k b :=
  (x,z,0,fun _ => emptyDivision k)

private def selectCell {k b : ℕ} (s : Work k b) : Interval × LocalPlan.PlanCode k :=
  if h : cursor s < b then
    let j : Fin b := ⟨cursor s,h⟩
    (s.1.2.cell j,s.2.1.1 j)
  else (SlotRefinement.whole,.inl ())

private theorem measurable_gridCell {b : ℕ} (j : Fin b) :
    Measurable (fun G : Grid b => G.cell j) :=
  (measurable_pi_apply j.castSucc).prodMk
    ((measurable_pi_apply j.succ).prodMk measurable_const)

private theorem measurable_selectCell {k b : ℕ} : Measurable (@selectCell k b) := by
  let f : ℕ × (Input k b × RoundPlans.Result k b) → Interval × LocalPlan.PlanCode k :=
    fun z => if h : z.1 < b then (z.2.1.2.cell ⟨z.1,h⟩, z.2.2.1 ⟨z.1,h⟩)
      else (SlotRefinement.whole,.inl ())
  have hf : Measurable f := by
    apply measurable_from_prod_countable_right
    intro n
    by_cases h : n < b
    · simp only [f,dite_eq_left h]
      let j : Fin b := ⟨n,h⟩
      exact ((measurable_gridCell (b := b) j).comp measurable_fst.snd).prodMk
        ((measurable_pi_apply j).comp measurable_snd.fst)
    · simpa only [f,dite_eq_right h] using measurable_const
  exact hf.comp (measurable_snd.snd.fst.prodMk
    (measurable_fst.prodMk measurable_snd.fst))

private def finished {k b : ℕ} (s : Work k b) : Unit ⊕ Division k :=
  if cursor s < b then .inl () else .inr (Concatenation.joinAt b (saved s))

private theorem measurable_finished {k b : ℕ} : Measurable (@finished k b) := by
  have hCur : Measurable (@cursor k b) := measurable_snd.snd.fst
  have hJoin : Measurable (fun s : Work k b => Concatenation.joinAt b (saved s)) := by
    have hs : Measurable (fun v : Fin b → Division k =>
        (⟨b,v⟩ : Concatenation.CellDivisions k)) :=
      Measurable.of_le_map (iInf_le (fun j => (inferInstance :
        MeasurableSpace (Fin j → Division k)).map (Sigma.mk j)) b)
    exact (Concatenation.measurable_join k).comp (hs.comp measurable_snd.snd.snd)
  exact Measurable.ite (measurableSet_lt hCur measurable_const)
    measurable_const (measurable_inr.comp hJoin)

private def update {k b : ℕ} (z : Work k b × History k × Division k) : Work k b :=
  (z.1.1,z.1.2.1,cursor z.1+1,fun j => if j.val=cursor z.1 then z.2.2 else saved z.1 j)

private theorem measurable_update {k b : ℕ} : Measurable (@update k b) := by
  refine measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
    (((measurable_of_countable fun n : ℕ => n+1).comp measurable_fst.snd.snd.fst).prodMk ?_))
  apply Measurable.of_eval
  intro j
  exact Measurable.ite (measurableSet_eq_fun measurable_const measurable_fst.snd.snd.fst)
    measurable_snd.snd ((measurable_pi_apply j).comp measurable_fst.snd.snd.snd)

private def program {k b : ℕ} (default : Agent k) (child : ChildInput k → Protocol k)
    (hm : Calls.MeasurableFamily child) : FiniteCalls.Program (Work k b) k where
  child z := child ((selectCell z.1).1,(selectCell z.1).2,z.2)
  child_measurable := hm.comp
    ((((measurable_selectCell.comp measurable_fst.fst).fst).prodMk
      (((measurable_selectCell.comp measurable_fst.fst).snd).prodMk measurable_fst.snd)).prodMk
      measurable_snd)
  done := finished
  done_measurable := measurable_finished
  handoff := update
  handoff_measurable := measurable_update
  handoffAgent := default

private def budget {b : ℕ} (A : ℕ) (R : Caps b) (j : Fin b) : ℕ :=
  A*(capScale (R j))^3

private def credit {b : ℕ} (A : ℕ) (R : Caps b) (pos : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin b => pos ≤ j.val), (budget A R j+1)

private theorem credit_step {b : ℕ} (A : ℕ) (R : Caps b) {pos : ℕ} (h : pos < b) :
    credit A R pos = budget A R ⟨pos,h⟩ + 1 + credit A R (pos+1) := by
  have hset : Finset.univ.filter (fun j : Fin b => pos ≤ j.val) =
      insert ⟨pos,h⟩ (Finset.univ.filter (fun j : Fin b => pos+1 ≤ j.val)) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  rw [credit,hset,Finset.sum_insert,credit]
  simp

private theorem initial_budget {k b : ℕ} (p : RoundParameters) (A : ℕ) (R : Caps b)
    (hR : CubicBudget p.C₀ k R) : credit A R 0 ≤ (A+1)*32^3*p.C₀*k := by
  have h := (LocalPlan.realization_budget p R hR (A+1) 6).1
  unfold credit
  rw [Finset.filter_true_of_mem (fun j _ => Nat.zero_le j.val)]
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) h
  have hM : 1 ≤ (capScale (R j))^3 := Nat.succ_le_of_lt (pow_pos (capScale_pos (R j)) 3)
  rw [← show capScale (R j) = 32*(1+R j) from rfl,add_mul,one_mul]
  exact Nat.add_le_add_left hM _

/-- Execute each measured cell plan at the full current physical history and concatenate the
owned answers. The one-query handoffs are charged in the cubic cap sum. -/
theorem realization_family (p : RoundParameters) (hp : p.Valid) (kind : Kind) :
    ∃ queryCoef intervalCoef : ℕ, ∀ k : ℕ, 2*p.g ≤ k →
      ∃ F : Family k (p.cells k), ∀ (x : Input k (p.cells k)),
        WeightsValid x.1.2.1 x.1.1 →
        TestValid p kind x.1.2.1 (readRoster x.1.2.2.1) ⟨x.1.2.2.2.1,x.1.2.2.2.2⟩ →
        ∀ (profile : Profile k) (policy : CutPolicy k), policy.Legal profile →
          ∀ h qh, x.2.Valid → FromCuts x.2 h → Truth x profile →
          FiniteCalls.Certified (F.protocol (x,h)) profile policy h qh
            ((queryCoef*32^3*p.C₀*k : ℕ) : ℝ≥0∞) (Provisional p kind x (F.amounts x) profile intervalCoef) := by
  obtain ⟨C,hC,hChildren⟩ := physical_cell_family kind
  obtain ⟨A,hA⟩ := exists_nat_ge C
  refine ⟨A+1,6,?_⟩
  intro k hk
  let b := p.cells k
  have hg : 0 < p.g := by
    have hgR := (one_div_pos.mpr hp.gamma_pos).trans_le hp.inv_gamma_le_g
    exact_mod_cast hgR
  have hk0 : 0 < k := by omega
  let default : Agent k := ⟨0,hk0⟩
  obtain ⟨choose,hM,hChoose⟩ := RoundPlans.accepted_plans p hp kind k b
  obtain ⟨child,hChild,hSpec⟩ := hChildren k default
  let prog := program (b := b) default child hChild
  obtain ⟨execute,hExecute,hCompose⟩ := FiniteCalls.compile prog
  let F : Family k b := {
    protocol z := execute ((b,initial z.1 (choose z.1.1)),z.2)
    amounts x := (choose x.1).2
    measurable_next := hExecute.comp
      ((measurable_const.prodMk (measurable_fst.fst.prodMk
        ((hM.comp measurable_fst.fst.fst).prodMk (measurable_const.prodMk measurable_const)))).prodMk
          measurable_fst.snd |>.prodMk measurable_snd)
    measurable_amounts := hM.snd.comp measurable_fst }
  refine ⟨F,?_⟩
  intro x hw hTest profile policy hpolicy h qh hG hFrom hTruth
  let z := choose x.1
  have hValid := hChoose x.1 hw hTest
  let rank (s : Work k b) := b-cursor s
  let restoredCredit (s : Work k b) : ℝ≥0∞ := credit A x.1.2.2.2.1 (cursor s)
  let bound (s : Work k b) : ℝ≥0∞ :=
    if hpos : cursor s < b then budget A x.1.2.2.2.1 ⟨cursor s,hpos⟩ else 0
  let inv (s : Work k b) (H : History k) : Prop :=
    s.1 = x ∧ s.2.1 = z ∧ cursor s ≤ b ∧ FromCuts x.2 H ∧
      ∀ j : Fin b, j.val < cursor s → shareAt p kind x z profile j H (saved s j)
  let final := Provisional p kind x z.2 profile 6
  have hdone (s : Work k b) (H : History k) (D : Division k)
      (hs : inv s H) (hd : prog.done s = .inr D) : final H D := by
    have hr : ¬cursor s < b := by
      intro hc
      simp [prog,program,finished,hc] at hd
    have he : D = Concatenation.joinAt b (saved s) := by
      simpa [prog,program,finished,hr,eq_comm] using hd
    subst D
    exact finish_round p kind default x z profile H (saved s) hG hValid
      (fun j => hs.2.2.2.2 j (j.isLt.trans_le (le_of_not_gt hr)))
  have hcall (s : Work k b) (H : History k) (tr : QueryHistory k) (hs : inv s H)
      (hd : prog.done s = .inl ()) :
      0 < rank s ∧ bound s + 1 ≤ restoredCredit s ∧
        FiniteCalls.Certified (prog.child (s,H)) profile policy H tr (bound s) (fun H' D =>
          let next := prog.handoff (s,H',D)
          inv next (H'.push (.inl (FiniteCalls.padding prog.handoffAgent))) ∧
            rank next < rank s ∧ bound s + 1 + restoredCredit next ≤ restoredCredit s) := by
    have hc : cursor s < b := by
      by_contra hn
      simp [prog,program,finished,hn] at hd
    let j : Fin b := ⟨cursor s,hc⟩
    have hBound : bound s = (budget A x.1.2.2.2.1 j : ℝ≥0∞) := by simp [bound,hc,j]
    have hCredit : restoredCredit s = bound s + 1 +
        (credit A x.1.2.2.2.1 (cursor s+1) : ℝ≥0∞) := by
      rw [hBound]
      change (credit A x.1.2.2.2.1 (cursor s) : ℝ≥0∞) = _
      exact_mod_cast credit_step A x.1.2.2.2.1 hc
    refine ⟨by dsimp [rank]; omega, hCredit ▸ le_add_right le_rfl,?_⟩
    have hNext : prog.child (s,H) = child (x.2.cell j,z.1 j,H) := by
      simp [prog,program,selectCell,hc,j,hs.1,hs.2.1]
    have hCell := hSpec (x.2.cell j) (z.1 j) (x.1.2.2.2.1 j) profile policy H tr
      (hG.2.2 j.castSucc_lt_succ) hpolicy
      (requirements p kind x.1 z j (hValid.2.2.2.2.2.2.2 j))
    have hCost : ENNReal.ofReal (C * (capScale (x.1.2.2.2.1 j) : ℝ)^3) ≤ bound s := by
      rw [hBound,← ENNReal.ofReal_natCast,ENNReal.ofReal_le_ofReal_iff (by positivity)]
      push_cast [budget]
      exact mul_le_mul_of_nonneg_right hA (by positivity)
    rw [hNext]
    refine ⟨hCell.1,?_,hCell.2.2.1,hCell.2.2.2.1.trans hCost,hCell.2.2.2.2⟩
    intro seed t H' D q ht
    have hD := hCell.2.1 seed t H' D q ht
    have hNew := inherited_endpoints p hp kind default x z profile j H H' D hs.2.2.2.1 hTruth hValid hD
    let H'' := H'.push (.inl (FiniteCalls.padding default))
    let nxt := prog.handoff (s,H',D)
    have hcursor : cursor nxt = cursor s+1 := rfl
    have hgood (l : Fin b) (hl : l.val < cursor nxt) :
        shareAt p kind x z profile l H'' (saved nxt l) := by
      have hprev x (hx : H.HasCut x) : H''.HasCut x :=
        cut_push H' _ x (hD.2.2.2.2 x hx)
      by_cases he : l.val = cursor s
      · have hlJ : l = j := Fin.ext he
        subst l
        change shareAt p kind x z profile j H''
          (if j.val=cursor s then D else saved s j)
        rw [ite_eq_left rfl]
        exact ⟨hNew.1,hNew.2.1,hNew.2.2.1,fun x hx => cut_push H' _ x (hNew.2.2.2 x hx)⟩
      · have hlt : l.val < cursor s := by rw [hcursor] at hl; omega
        have hpast := hs.2.2.2.2 l hlt
        change shareAt p kind x z profile l H''
          (if l.val=cursor s then D else saved s l)
        rw [ite_eq_right he]
        exact ⟨hpast.1,hpast.2.1,hpast.2.2.1,fun x hx => hprev x (hpast.2.2.2 x hx)⟩
    refine ⟨⟨hs.1,hs.2.1,by rw [hcursor]; omega,?_,hgood⟩,?_,?_⟩
    · exact fun l hL hR => cut_push H' _ _ (hD.2.2.2.2 _ (hs.2.2.2.1 l hL hR))
    · dsimp [rank]; rw [hcursor]; omega
    · exact hCredit.ge
  have hzero : inv (initial x z) h := ⟨rfl,rfl,Nat.zero_le _,hFrom,by simp [initial,cursor]⟩
  have hCertified := hCompose profile policy hpolicy inv final rank restoredCredit bound hdone hcall
    b (initial x z) h qh hzero (by simp [rank,initial,cursor])
  have hBudget : restoredCredit (initial x z) ≤ ((A+1)*32^3*p.C₀*k : ℕ) := by
    change (credit A x.1.2.2.2.1 0 : ℝ≥0∞) ≤ _
    exact_mod_cast initial_budget p A x.1.2.2.2.1 hValid.1
  exact ⟨hCertified.1,hCertified.2.1,hCertified.2.2.1,hCertified.2.2.2.1.trans hBudget,
    hCertified.2.2.2.2⟩

end RandomizedProportionalCake.Upper.RoundRealization
