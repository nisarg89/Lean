import RandomizedProportionalCake.Upper.CapWrapper
import RandomizedProportionalCake.Model
import RandomizedProportionalCake.Upper.SettlementLedger
import FairDivision.Cake.Algorithms.Combine
import FairDivision.Cake.Algorithms.WeightedMany
import Mathlib.MeasureTheory.Function.Floor

/-!
# Weighted recursion with observed round amounts

Compile the active-round ledger, its provisional mixtures, one smaller copy roster,
and the final mixture into a single observed physical protocol.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

noncomputable section

namespace RandomizedProportionalCake.Upper.WeightedRecursion

open FairDivision.Cake

open SettlementLedger MeasureTheory Set
open WeightedTwo (ShareAllowed)
open scoped ENNReal BigOperators

/-- The base branch needs no handoffs. At a recursive node the credit
covers every actual padding evaluation, including the last one. -/
theorem paddedNodeBudget (p : Parameters) (Rq Re Mq Me Cq : ℝ)
    (hcost : 0 ≤ Rq ∧ 0 ≤ Re ∧ 0 ≤ Mq ∧ 0 ≤ Me ∧ 0 ≤ Cq) :
    let C := solverQueries p (Rq + 3) Re Mq Me Cq
    let E := solverIntervals p Re Me
    let F := foldIntervals p Re
    0 ≤ C ∧ 0 ≤ E ∧ 0 ≤ F ∧
    (∀ k : ℕ, k ≤ p.cutoff → Mq * (2 * (k : ℝ))^3 ≤ C * k) ∧
    ∀ k : ℕ, 0 < k →
      (p.B : ℝ) * (Rq * k + 1) +
        ((p.B - 1 : ℕ) : ℝ) * (Cq * (F + Re) * k + 1) +
        (C * (α * k) + 1) + (Cq * (F + E * α) * k + 1) ≤ C * k := by
  rcases hcost with ⟨hRq,hRe,hMq,hMe,hCq⟩
  have hα : (0:ℝ) ≤ α := by norm_num [α,Upper.Parameters.η]
  have hDen : 0 < 1-α := by norm_num [α,Upper.Parameters.η]
  have hDenI : 0 < 1-7*α := (intervalBudget p Re Me hRe hMe).1
  let C := solverQueries p (Rq+3) Re Mq Me Cq
  let E := solverIntervals p Re Me
  let F := foldIntervals p Re
  let N := nodeQueries p (Rq+3) Re Mq Me Cq
  have hN : 0≤N := (by positivity : (0:ℝ)≤8*Mq*(p.cutoff : ℝ)^2).trans (le_max_left _ _)
  have hC : 0≤C := div_nonneg hN hDen.le
  have hE : 0≤E :=
    div_nonneg ((by positivity : (0:ℝ)≤4*Me*p.cutoff).trans (le_max_left _ _)) hDenI.le
  have hF : 0≤F := by dsimp [F,foldIntervals]; positivity
  have heq : C*(1-α)=N := div_mul_cancel₀ _ hDen.ne'
  have hBase : 8*Mq*(p.cutoff : ℝ)^2 ≤ N := le_max_left _ _
  have hLC : N≤C := by
    rw [← heq]
    exact mul_le_of_le_one_right hC (sub_le_self _ hα)
  refine ⟨hC,hE,hF,?_,?_⟩
  · intro k hk
    have hkr : (k : ℝ) ≤ p.cutoff := by exact_mod_cast hk
    have hp : (k : ℝ)^2 ≤ (p.cutoff : ℝ)^2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg k) hkr 2
    calc
      _ = (8*Mq*(k : ℝ)^2)*k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hp (by positivity)).trans (hBase.trans hLC))
        (Nat.cast_nonneg k)
  · intro k hk
    have hB : 0 < p.B := by
      by_contra! h₀
      have h := p.passes
      rw [show p.B=0 by omega] at h
      norm_num at h
    have hBprev : ((p.B-1:ℕ):ℝ) + 1 = p.B := by
      exact_mod_cast (show p.B - 1 + 1 = p.B by omega)
    have hBr : (1:ℝ) ≤ p.B := by exact_mod_cast hB
    have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hBprev_le : ((p.B-1:ℕ):ℝ) ≤ p.B := by linarith
    have hPad : (p.B:ℝ) + ((p.B-1:ℕ):ℝ)+2 ≤ 3*(p.B:ℝ)*(k:ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hkr (by positivity : 0≤3*(p.B:ℝ))
      linarith only [hm,hBprev,hBr]
    have hMix : ((p.B-1:ℕ):ℝ)*(Cq*(F+Re)*(k:ℝ)) ≤
        (p.B:ℝ)*(Cq*(F+Re)*(k:ℝ)) :=
      mul_le_mul_of_nonneg_right hBprev_le (by positivity)
    have hBig : (p.B:ℝ)*(Rq+3)+(p.B:ℝ)*Cq*(F+Re)+Cq*(F+E*α) ≤ N :=
      le_max_right _ _
    have hBigK := mul_le_mul_of_nonneg_right hBig (Nat.cast_nonneg (α:=ℝ) k)
    calc
      _ ≤ ((p.B:ℝ)*(Rq+3)+(p.B:ℝ)*Cq*(F+Re)+Cq*(F+E*α))*(k:ℝ)+C*(α*k) := by
        linarith only [hPad,hMix]
      _ ≤ N*k + C*(α*k) := add_le_add hBigK le_rfl
      _ = C*k := by rw [← heq]; ring


abbrev Roster (n : ℕ) := Σ m : ℕ, (Agent m → Agent n) × Weights m

private theorem measurable_sigmaMk {X : ℕ → Type*} [m : ∀ j, MeasurableSpace (X j)]
    (i : ℕ) : Measurable (Sigma.mk i : X i → Sigma X) :=
  Measurable.of_le_map (iInf_le (fun j => (m j).map (Sigma.mk j)) i)

private abbrev Counted {n : ℕ} (c : Agent n → ℕ) := Σ i : Agent n, Fin (c i)

private def pack {n : ℕ} (c : Agent n → ℕ) (each : Weights n) : Roster n :=
  let e := (Fintype.equivFin (Counted c)).symm
  ⟨Fintype.card (Counted c),fun j => (e j).1,fun j => each (e j).1⟩

private theorem measurable_pack {n : ℕ} :
    Measurable (fun z : (Agent n → ℕ) × Weights n => pack z.1 z.2) := by
  apply measurable_from_prod_countable_right
  intro c
  let e := (Fintype.equivFin (Counted c)).symm
  have he : Measurable (fun w : Weights n => fun j => w (e j).1) :=
    Measurable.of_eval fun j => measurable_pi_apply (e j).1
  exact (measurable_sigmaMk (X := fun m => (Agent m → Agent n) × Weights m) _).comp
    ((measurable_const (a := fun j => (e j).1)).prodMk he)

private def copyRoster {n : ℕ} (a : ℝ) (r : Weights n) : Roster n :=
  pack (fun i => copies a (r i)) (fun i => r i / ((∑ j, r j)*(copies a (r i):ℝ)))

private theorem measurable_copies {n : ℕ} (i : Agent n) :
    Measurable (fun z : ℝ × Weights n => copies z.1 (z.2 i)) := by
  have hr : Measurable (fun z : ℝ × Weights n => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hc : MeasurableSet {z : ℝ × Weights n | 0 < z.2 i} := measurableSet_lt measurable_const hr
  unfold copies
  exact Measurable.ite hc (Nat.measurable_floor.comp
    ((measurable_const.mul hr).div (measurable_const.mul measurable_fst))) measurable_const

/-- Reindex the dependent copy roster without asking for any additional query. -/
theorem measuredCopies {n : ℕ} :
    ∃ pack : ℝ × Weights n → Roster n, Measurable pack ∧
      ∀ (a : ℝ) (r : Weights n),
        ∃ e : Agent (pack (a,r)).1 ≃ Copy a r,
          (pack (a,r)).2.1 = (fun i => (e i).1) ∧ (pack (a,r)).2.2 = copyWeight a r ∘ e := by
  refine ⟨fun z => copyRoster z.1 z.2, ?_, fun a r => ⟨(Fintype.equivFin _).symm,rfl,rfl⟩⟩
  have he : Measurable (fun z : ℝ × Weights n =>
      (fun i => copies z.1 (z.2 i), fun i => z.2 i / ((∑ j, z.2 j)*(copies z.1 (z.2 i):ℝ)))) := by
    refine (Measurable.of_eval measurable_copies).prodMk ?_
    apply Measurable.of_eval fun i => ?_
    have hsum : Measurable (fun z : ℝ × Weights n => ∑ j, z.2 j) :=
      Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp measurable_snd
    exact ((measurable_pi_apply i).comp measurable_snd).div
      (hsum.mul ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_copies i)))
  exact measurable_pack.comp he

private def mass {n : ℕ} (profile : Profile n) (D : Division n) (i : Agent n) : ℝ :=
  (profile i).measure.real (D.piece i)

private theorem relabel_piece_union {m n : ℕ} (owner : Agent m → Agent n)
    (D : Division m) (i : Agent n) :
    (Calls.relabel owner D).piece i =
      ⋃ j ∈ Finset.univ.filter (fun j => owner j = i), D.piece j := by
  ext x
  simp only [Division.piece, mem_iUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, Calls.relabel]
  constructor
  · rintro ⟨j,hj⟩
    by_cases he : owner (D.2 j).1 = i
    · exact ⟨(D.2 j).1,he,j,by simpa only [he,ite_true] using hj⟩
    · simp [he] at hj
  · rintro ⟨k,hk,j,hj⟩
    by_cases he : (D.2 j).1 = k
    · exact ⟨j,by simpa only [he,hk,ite_true] using hj⟩
    · simp [he] at hj

private theorem pieces_disjoint {n : ℕ} {D : Division n} (hD : D.Complete)
    {i j : Agent n} (hne : i ≠ j) : Disjoint (D.piece i) (D.piece j) := by
  rw [Set.disjoint_left]
  intro x hx hy
  simp only [Division.piece, mem_iUnion] at hx hy
  obtain ⟨l,hl⟩ := hx
  obtain ⟨r,hr⟩ := hy
  have hl' : (D.2 l).1=i := by by_contra h; simp [h] at hl
  have hr' : (D.2 r).1=j := by by_contra h; simp [h] at hr
  simp only [hl',ite_true] at hl
  simp only [hr',ite_true] at hr
  obtain ⟨u,_,hu⟩ := hD x
  have he : l=r := (hu l hl).trans (hu r hr).symm
  exact hne (hl'.symm.trans (he ▸ hr'))

/-- Combining copies with a common owner adds the masses of their disjoint slots. -/
theorem relabelDivision {m n : ℕ} (owner : Agent m → Agent n)
    (D : Division m) (hD : D.Complete) (profile : Profile n) :
    (Calls.relabel owner D).Complete ∧
      (∀ i, mass profile (Calls.relabel owner D) i =
        ∑ j ∈ Finset.univ.filter (fun j => owner j = i), mass (profile ∘ owner) D j) ∧
      ∀ x, InteriorBoundary (Calls.relabel owner D) x → InteriorBoundary D x := by
  refine ⟨hD,?_,?_⟩
  · intro i
    unfold mass
    rw [relabel_piece_union]
    have hdis : Set.PairwiseDisjoint
        (↑(Finset.univ.filter (fun j => owner j = i)) : Set (Agent m)) D.piece :=
      fun _ _ _ _ h => pieces_disjoint hD h
    rw [measureReal_biUnion_finset hdis (fun j _ => Concatenation.measurableSet_piece D j)]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Function.comp_apply, (Finset.mem_filter.1 hj).2]
  · rintro x ⟨hl,hr,i,hi⟩
    rw [relabel_piece_union] at hi
    have hf := Finset.frontier_biUnion_subset (Finset.univ.filter (fun j => owner j = i))
      D.piece hi
    simp only [mem_iUnion] at hf
    obtain ⟨j,_,hj⟩ := hf
    exact ⟨hl,hr,j,hj⟩

private theorem inherited_boundaries {m n : ℕ} (owner : Agent m → Agent n)
    (scale : Agent n → ℝ) (profile : Profile n) (h : History n) (H : History m)
    (D : Division m) (hComp : D.Complete) (hD : D.BoundariesFromCuts H) :
    (Calls.relabel owner D).BoundariesFromCuts (Calls.liftHistory scale owner h H) := by
  intro i x hl hr hx
  obtain ⟨_,_,j,hj⟩ := (relabelDivision owner D hComp profile).2.2 x ⟨hl,hr,i,hx⟩
  exact FiniteCalls.lifted_cuts owner scale h H x (Or.inr (hD j x hl hr hj))

/-- Returned round amounts depend on the local observed history only. -/
structure RoundFamily (p : Parameters) (kind : Kind) (Rq Re : ℝ) where
  call : ∀ k, ProtocolFamily k (Weights k)
  amounts : ∀ k, Weights k × History k → Weights k
  measurable_amounts : ∀ k, Measurable (amounts k)
  spec : ∀ k (w : Weights k) (a : ℝ) (profile : Profile k),
    2 * p.g ≤ k → Balanced w a → Normalized profile →
    CallSpec ((call k).protocol w) profile (ENNReal.ofReal (Rq * k)) fun h D =>
      let x := amounts k (w,h)
      (D.1 : ℝ) ≤ Re * k ∧ D.BoundariesFromCuts h ∧
      (∀ i, 0 ≤ x i ∧ x i ≤ w i ∧ ShareAllowed kind (p.γ * mass profile D i) (x i)) ∧
      (∑ i, x i) = p.γ ∧ (partSettled Finset.univ w x).card ≤ 6 * (k / p.g + 1) ∧
      ∀ i ∈ partSettled Finset.univ w x, x i ≤ 5 * w i / 8

structure ManyFamily (kind : Kind) (Mq Me : ℝ) where
  call : ∀ k, ProtocolFamily k (Weights k)
  spec : ∀ k (w : Weights k) (a : ℝ) (profile : Profile k), Balanced w a → Normalized profile →
    CallSpec ((call k).protocol w) profile (ENNReal.ofReal (Mq * (2 * (k : ℝ)) ^ 3)) fun h D =>
      (D.1 : ℝ) ≤ Me * (2 * (k : ℝ)) ^ 2 ∧
      (∀ i, ShareAllowed kind (mass profile D i) (w i)) ∧ D.BoundariesFromCuts h

structure PaidComponents (p : Parameters) (kind : Kind) (Rq Re Mq Me Cq : ℝ)
    (round : RoundFamily p kind Rq Re) (many : ManyFamily kind Mq Me)
    (mix : MixFamily kind p.ζ Cq) where
  roundGap : ℕ → ℕ
  manyGap : ℕ → ℕ
  mixGap : ℕ → ℕ → ℕ
  round_paid : ∀ k (w : Weights k) (a : ℝ) (profile : Profile k),
    2 * p.g ≤ k → Balanced w a → Normalized profile →
      PaidAt ((round.call k).protocol w) profile (roundGap k)
  many_paid : ∀ k (w : Weights k) (a : ℝ) (profile : Profile k),
    Balanced w a → Normalized profile → PaidAt ((many.call k).protocol w) profile (manyGap k)
  mix_paid : ∀ k (P Q : Division k) (ratio : ℝ) (profile : Profile k), P.Complete → Q.Complete →
    0 < ratio → ratio < 1 → p.ζ ≤ ratio → ratio ≤ 1 - p.ζ →
      PaidAt ((mix.call k).protocol (P,Q,ratio)) profile (mixGap k (P.1 + Q.1))

private theorem charge_eq_expected {n : ℕ} (pr : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) :
    FiniteCalls.MeanCharge pr profile policy History.empty QueryHistory.empty =
      pr.expectedQueries profile policy := by
  simp [FiniteCalls.MeanCharge,Calls.PrefixCharge,Protocol.expectedQueries,
    Protocol.queryCost,Protocol.run,RunState.queryCount,QueryHistory.empty]

private theorem cert_from_call {n gap : ℕ} (pr : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (cost : ℝ≥0∞) (good : History n → Division n → Prop)
    (hp : policy.Legal profile) (hc : CallSpec pr profile cost good)
    (hg : PaidAt pr profile gap) :
    FiniteCalls.CertifiedAt gap pr profile policy History.empty QueryHistory.empty cost
      (fun h D => D.Complete ∧ good h D) := by
  obtain ⟨hL,hT,hC,hR⟩ := hc policy hp
  exact ⟨hL,hR,hT, (charge_eq_expected pr profile policy).trans_le hC,hg policy hp⟩

private theorem cert_mono {n gap gap' : ℕ} {pr : Protocol n} {profile : Profile n}
    {policy : CutPolicy n} {h : History n} {tr : QueryHistory n}
    {bound bound' : ℝ≥0∞} {good good' : History n → Division n → Prop}
    (hc : FiniteCalls.CertifiedAt gap pr profile policy h tr bound good)
    (hg : gap ≤ gap') (hb : bound ≤ bound') (hgood : ∀ H D, good H D → good' H D) :
    FiniteCalls.CertifiedAt gap' pr profile policy h tr bound' good' := by
  obtain ⟨hL,hR,hT,hC,hP⟩ := hc
  refine ⟨hL,fun seed t H D q he => hgood H D (hR seed t H D q he), hT,hC.trans hb,?_⟩
  intro seed t H T d hr
  obtain ⟨u,hu,hs⟩ := hP seed t H T d hr
  exact ⟨u,hu.trans (Nat.succ_le_succ hg),hs⟩

private theorem certificate_to_weighted {n gap : ℕ} (gam : Protocol n) (kind : Kind)
    (w : Weights n) (Q E : ℝ)
    (cert : ∀ (profile : Profile n) (policy : CutPolicy n), Normalized profile →
      policy.Legal profile →
      FiniteCalls.CertifiedAt gap gam profile policy History.empty QueryHistory.empty
        (ENNReal.ofReal Q) fun h D => D.Complete ∧
          (∀ i, ShareAllowed kind (mass profile D i) (w i)) ∧
          (D.1 : ℝ) ≤ E ∧ D.BoundariesFromCuts h) :
    WeightedSpec kind w Q E gam ∧ ∀ profile, Normalized profile → PaidAt gam profile gap := by
  constructor
  · intro profile hNorm policy hpol
    obtain ⟨hL,hR,hT,hC,_⟩ := cert profile policy hNorm hpol
    refine ⟨hL,hT,(charge_eq_expected gam profile policy).symm.trans_le hC,?_⟩
    intro seed t h D q he
    have hc := hR seed t h D q he
    cases kind <;> exact hc
  · intro profile hNorm policy hpol
    exact (cert profile policy hNorm hpol).2.2.2.2

private def activeWeights {n : ℕ} (U : Finset (Agent n)) (w : Weights n) : Weights U.card :=
  fun j => w (U.orderEmbOfFin rfl j) / activeWeight w U

private def activeRoster {n : ℕ} (U : Finset (Agent n)) (w : Weights n) : Roster n :=
  ⟨U.card,U.orderEmbOfFin rfl,activeWeights U w⟩

private theorem measurable_activeRoster {n : ℕ} :
    Measurable (fun z : Finset (Agent n) × Weights n => activeRoster z.1 z.2) := by
  apply measurable_from_prod_countable_right
  intro U
  have he : Measurable (fun w : Weights n => activeWeights U w) := by
    apply Measurable.of_eval
    intro j
    change Measurable (fun w : Weights n => w (U.orderEmbOfFin rfl j) / ∑ i ∈ U, w i)
    exact (measurable_pi_apply _).div (Finset.measurable_sum U fun i _ => measurable_pi_apply i)
  exact (measurable_sigmaMk (X := fun m => (Agent m → Agent n) × Weights m) U.card).comp
    ((measurable_const (a := fun j : Agent U.card => U.orderEmbOfFin rfl j)).prodMk he)

private theorem active_balanced {n : ℕ} {w : Weights n} {a : ℝ}
    (hw : Balanced w a) {U : Finset (Agent n)} (hU : U.Nonempty) :
    0 < activeWeight w U ∧ ∃ b, Balanced (activeWeights U w) b := by
  have hW : 0<activeWeight w U :=
    Finset.sum_pos (fun j _ => hw.2.1.trans_le (hw.2.2.2.2 j).1) hU
  let e := (U.orderIsoOfFin rfl).toEquiv
  refine ⟨hW, balanced_from_range _ (a / activeWeight w U) (div_pos hw.2.1 hW) ?_ ?_⟩
  · change (∑ j, w (e j).val / activeWeight w U) = 1
    calc
      (∑ j, w (e j).val / activeWeight w U) =
          ∑ i : {i : Agent n // i ∈ U}, w i.val / activeWeight w U :=
        e.sum_comp (fun i => w i.val / activeWeight w U)
      _ = ∑ i ∈ U, w i / activeWeight w U :=
        Finset.sum_coe_sort U (fun i => w i / activeWeight w U)
      _ = 1 := by rw [← Finset.sum_div,← activeWeight,div_self hW.ne']
  · intro j
    rcases hw.2.2.2.2 (e j).val with ⟨hl,hr⟩
    refine ⟨div_le_div_of_nonneg_right hl hW.le,?_⟩
    change w (e j).val / activeWeight w U ≤ 2 * (a / activeWeight w U)
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hr hW.le

private def minWeight {n : ℕ} (default : Agent n) (w : Weights n) : ℝ :=
  (Finset.univ : Finset (Agent n)).inf' ⟨default,Finset.mem_univ _⟩ w

private theorem measurable_minWeight {n : ℕ} (default : Agent n) :
    Measurable (minWeight default) := by
  have hm (s : Finset (Agent n)) (hs : s.Nonempty) :
      Measurable (fun w : Weights n => s.inf' hs w) := by
    induction s using Finset.induction_on with
    | empty => simp at hs
    | @insert i s hi ih =>
      by_cases he : s.Nonempty
      · convert (measurable_pi_apply i).min (ih he) using 1
        funext w
        simp [Finset.inf'_insert,he]
      · have heq := Finset.not_nonempty_iff_eq_empty.1 he
        subst s
        simpa using (measurable_pi_apply i : Measurable fun w : Weights n => w i)
  exact hm _ _

private theorem minWeight_eq {n : ℕ} (default : Agent n) {w : Weights n} {a : ℝ}
    (h : Balanced w a) : minWeight default w = a := by
  apply le_antisymm
  · obtain ⟨i,hi⟩ := h.2.2.1
    exact (Finset.inf'_le _ (Finset.mem_univ i)).trans_eq hi
  · exact Finset.le_inf' _ w (fun i _ => (h.2.2.2.2 i).1)

private def unitScale {n : ℕ} : Agent n → ℝ := fun _ => 1

private theorem unit_pullback {m n : ℕ} (profile : Profile n) (owner : Agent m → Agent n) :
    Calls.ScaledPullback profile (profile ∘ owner) owner unitScale :=
  fun _ => ⟨zero_lt_one,fun _ => by simp [unitScale]⟩

private def emptyDivision (n : ℕ) : Division n := ⟨0,Fin.elim0⟩

private abbrev Records (n : ℕ) :=
  ℕ × (ℕ → Finset (Agent n)) × (ℕ → Weights n) × (ℕ → Division n)

private def Records.ledger {n : ℕ} (r : Records n) : Ledger n :=
  ⟨r.1,r.2.1,fun t => r.2.2.1 t.val⟩

private def Records.current {n : ℕ} (r : Records n) : Finset (Agent n) := r.2.1 r.1

private def Records.record {n : ℕ} (r : Records n) (x : Weights n) (D : Division n) :
    Records n :=
  (r.1+1,Function.update r.2.1 (r.1+1) (r.current.filter (fun i => x i=0)),
    Function.update r.2.2.1 r.1 x, Function.update r.2.2.2 r.1 D)

private theorem measurable_update {A : Type*} [MeasurableSpace A] :
    Measurable (fun z : (ℕ → A) × ℕ × A => Function.update z.1 z.2.1 z.2.2) := by
  apply Measurable.of_eval fun j => ?_
  have hEq : MeasurableSet {z : (ℕ → A) × ℕ × A | j=z.2.1} :=
    measurable_snd.fst (measurableSet_singleton j) |>.congr (by ext; simp [eq_comm])
  have hOld := (measurable_pi_apply j : Measurable fun f : ℕ → A => f j).comp
    (measurable_fst : Measurable fun z : (ℕ → A) × ℕ × A => z.1)
  have h : Measurable (fun z : (ℕ → A) × ℕ × A => if j=z.2.1 then z.2.2 else z.1 j) :=
    Measurable.ite hEq measurable_snd.snd hOld
  simpa [Function.update_apply] using h

private theorem measurable_recordsCurrent {n : ℕ} : Measurable (@Records.current n) := by
  have h : Measurable (fun z : ℕ × (ℕ → Finset (Agent n)) => z.2 z.1) :=
    measurable_from_prod_countable_right fun t => measurable_pi_apply t
  exact h.comp (measurable_fst.prodMk measurable_snd.fst)

private theorem measurable_recordsRecord {n : ℕ} :
    Measurable (fun z : Records n × Weights n × Division n => z.1.record z.2.1 z.2.2) := by
  have hsucc : Measurable (fun z : Records n × Weights n × Division n => z.1.1+1) :=
    (measurable_of_countable (fun t : ℕ => t+1)).comp measurable_fst.fst
  have hFilter : Measurable (fun z : Records n × Weights n × Division n =>
      z.1.current.filter (fun i => z.2.1 i=0)) := by
    refine measurable_finset_iff.2 fun i => ?_
    simp only [Finset.mem_filter]
    have hApply : Measurable (fun z : Records n × Weights n × Division n => z.2.1 i) :=
      (measurable_pi_apply i).comp measurable_snd.fst
    exact ((measurable_finset_mem i).comp
      (measurable_recordsCurrent.comp measurable_fst)).and (Measurable.eq hApply measurable_const)
  exact hsucc.prodMk ((measurable_update.comp
      (measurable_fst.snd.fst.prodMk (hsucc.prodMk hFilter))).prodMk
    ((measurable_update.comp (measurable_fst.snd.snd.fst.prodMk
      (measurable_fst.fst.prodMk measurable_snd.fst))).prodMk
      (measurable_update.comp (measurable_fst.snd.snd.snd.prodMk
        (measurable_fst.fst.prodMk measurable_snd.snd)))))

private def initialRecords (n : ℕ) : Records n :=
  (0,fun _ => Finset.univ,fun _ _ => 0,fun _ => emptyDivision n)

private def keepRounds {n : ℕ} (p : Parameters) (r : Records n) : Prop :=
  r.1<p.B ∧ η*(n:ℝ) ≤ (r.current.card:ℝ)

private instance decidable_keepRounds {n : ℕ} (p : Parameters) (r : Records n) :
    Decidable (keepRounds p r) := by
  unfold keepRounds
  infer_instance

private theorem measurableSet_keepRounds {n : ℕ} (p : Parameters) :
    MeasurableSet {r : Records n | keepRounds p r} := by
  have ht : Measurable (fun r : Records n => r.1) := measurable_fst
  have hc : Measurable (fun r : Records n => (r.current.card : ℝ)) :=
    (measurable_of_countable (fun U : Finset (Agent n) => (U.card:ℝ))).comp
      measurable_recordsCurrent
  exact (ht (Set.to_countable (Set.Iio p.B)).measurableSet).inter
    (measurableSet_le measurable_const hc)

private def recordedSum {n : ℕ} (p : Parameters) (w : Weights n) (r : Records n) (j : ℕ) :=
  ∑ t ∈ Finset.range j, p.γ * activeWeight w (r.2.1 t)

private def settledSum {n : ℕ} (w : Weights n) (r : Records n) (j : ℕ) (i : Agent n) :=
  ∑ t ∈ Finset.range j, activeWeight w (r.2.1 t) * r.2.2.1 t i

private def residual {n : ℕ} (w : Weights n) (r : Records n) : Weights n :=
  fun i => w i - settledSum w r r.1 i

private theorem measurable_activeWeight {n : ℕ} :
    Measurable (fun z : Finset (Agent n) × Weights n => activeWeight z.2 z.1) := by
  apply measurable_from_prod_countable_right
  intro U
  exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i

private theorem measurable_recordedSum {n : ℕ} (p : Parameters) :
    Measurable (fun z : ℕ × (Weights n × Records n) => recordedSum p z.2.1 z.2.2 z.1) := by
  apply measurable_from_prod_countable_right
  intro j
  unfold recordedSum
  refine Finset.measurable_sum (Finset.range j) fun t _ => ?_
  have h : Measurable (fun z : Weights n × Records n => (z.2.2.1 t,z.1)) :=
    ((measurable_pi_apply t).comp measurable_snd.snd.fst).prodMk measurable_fst
  exact (measurable_const (a := p.γ)).mul (measurable_activeWeight.comp h)

private theorem measurable_residual {n : ℕ} :
    Measurable (fun z : Weights n × Records n => residual z.1 z.2) := by
  apply Measurable.of_eval fun i => ?_
  refine ((measurable_pi_apply i).comp measurable_fst).sub ?_
  have ht : Measurable (fun z : ℕ × Weights n × Records n =>
      settledSum z.2.1 z.2.2 z.1 i) := by
    apply measurable_from_prod_countable_right
    intro j
    unfold settledSum
    refine Finset.measurable_sum (Finset.range j) fun t _ => ?_
    have hi : Measurable (fun z : Weights n × Records n => (z.2.2.1 t,z.1)) :=
      ((measurable_pi_apply t).comp measurable_snd.snd.fst).prodMk measurable_fst
    have hw : Measurable (fun z : Weights n × Records n => activeWeight z.1 (z.2.2.1 t)) :=
      measurable_activeWeight.comp hi
    exact hw.mul ((measurable_pi_apply i).comp
      ((measurable_pi_apply t).comp measurable_snd.snd.snd.fst))
  exact ht.comp (measurable_snd.fst.prodMk measurable_id)

private theorem recordedSum_ledger {n : ℕ} (p : Parameters)
    (w : Weights n) (r : Records n) (j : ℕ) (hj : j ≤ r.1) :
    recordedSum p w r j =
      ∑ t : Fin r.1, if t.val<j then r.ledger.β p w t else 0 := by
  change (∑ t ∈ Finset.range j, p.γ * activeWeight w (r.2.1 t)) =
    ∑ t : Fin r.1, if t.val<j then p.γ * activeWeight w (r.2.1 t.val) else 0
  rw [Finset.sum_range,← Finset.sum_filter]
  apply Finset.sum_bij (fun t ht => Fin.castLE hj t)
  · intro t ht
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,t.isLt⟩
  · intro t _ u _ he
    exact Fin.ext (congrArg (fun j : Fin r.1 => j.val) he)
  · intro u hu
    have hu' := (Finset.mem_filter.1 hu).2
    exact ⟨⟨u.val,hu'⟩,Finset.mem_univ _,Fin.ext rfl⟩
  · intro t ht
    rfl

private theorem residual_ledger {n : ℕ} (w : Weights n) (r : Records n) :
    residual w r = r.ledger.residual w := by
  funext i
  simp only [residual,settledSum,Ledger.residual,Ledger.settled,Ledger.W,Records.ledger,
    Finset.sum_range]
  rfl

private abbrev Phase (n : ℕ) :=
  Unit ⊕ ((ℕ × Division n) ⊕ (Division n ⊕ ((Division n × Division n) ⊕ Division n)))

private abbrev State (n : ℕ) :=
  Weights n × Records n × History n × Phase n

private def roundPhase {n : ℕ} : Phase n := .inl ()
private def foldPhase {n : ℕ} (j : ℕ) (A : Division n) : Phase n := .inr (.inl (j,A))
private def residualPhase {n : ℕ} (A : Division n) : Phase n := .inr (.inr (.inl A))
private def lastPhase {n : ℕ} (A V : Division n) : Phase n := .inr (.inr (.inr (.inl (A,V))))
private def donePhase {n : ℕ} (A : Division n) : Phase n := .inr (.inr (.inr (.inr A)))

private def finishingPhase {n : ℕ} (r : Records n) (j : ℕ) (A : Division n) : Phase n :=
  if j+1 < r.1 then foldPhase j A else residualPhase A

private theorem measurable_finishingPhase {n : ℕ} :
    Measurable (fun z : (Records n × ℕ) × Division n => finishingPhase z.1.1 z.1.2 z.2) := by
  have hB : MeasurableSet {z : (Records n × ℕ) × Division n | z.1.2+1 < z.1.1.1} := by
    have h : Measurable (fun z : (Records n × ℕ) × Division n => (z.1.1.1,z.1.2)) :=
      measurable_fst.fst.fst.prodMk measurable_fst.snd
    exact h (Set.to_countable {u : ℕ × ℕ | u.2+1 < u.1}).measurableSet
  exact Measurable.ite hB
    (measurable_inr.comp (measurable_inl.comp (measurable_fst.snd.prodMk measurable_snd)))
    (measurable_inr.comp (measurable_inr.comp (measurable_inl.comp measurable_snd)))

private abbrev Routes (n : ℕ) :=
  ∀ m : ℕ, Calls.RouteInput (Weights m) m n → Protocol n

private abbrev Observers (n : ℕ) :=
  ∀ m : ℕ, Calls.RouteInput (Weights m) m n × History n → History m

private def chooseRoute {n : ℕ} (rx : Routes n) (code : Roster n) (h : History n) :
    Protocol n := rx code.1 (code.2.2,code.2.1,unitScale,h)

private theorem measurable_chooseRoute {n : ℕ} (rx : Routes n)
    (hm : ∀ m, Calls.MeasurableFamily (rx m)) :
    Calls.MeasurableFamily (fun z : Roster n × History n => chooseRoute rx z.1 z.2) := by
  have h : Measurable (fun z : (History n × History n) × Roster n =>
      (chooseRoute rx z.2 z.1.1).next z.1.2) := by
    apply Replay.measurable_prod_sigma
    intro m
    have ha : Measurable (fun z : (History n × History n) × ((Agent m → Agent n) × Weights m) =>
        (z.2.2,z.2.1,@unitScale n,z.1.1)) :=
      measurable_snd.snd.prodMk
        (measurable_snd.fst.prodMk (measurable_const.prodMk measurable_fst.fst))
    exact (hm m).comp (ha.prodMk measurable_fst.snd)
  exact h.comp ((measurable_fst.snd.prodMk measurable_snd).prodMk measurable_fst.fst)

private def extendAmounts {n : ℕ} (U : Finset (Agent n)) (x : Weights U.card) : Weights n :=
  fun i => if hi : i∈U then x ((U.orderIsoOfFin rfl).symm ⟨i,hi⟩) else 0

private theorem measurable_extendAmounts {n : ℕ} (U : Finset (Agent n)) :
    Measurable (extendAmounts U) := by
  apply Measurable.of_eval fun i => ?_
  by_cases hi : i∈U
  · simpa [extendAmounts,hi] using
      (measurable_pi_apply ((U.orderIsoOfFin rfl).symm ⟨i,hi⟩) :
        Measurable (fun x : Weights U.card => x ((U.orderIsoOfFin rfl).symm ⟨i,hi⟩)))
  · simp [extendAmounts,hi]

private def recoverAmounts {n : ℕ} {p : Parameters} {kind : Kind} {Rq Re : ℝ}
    (round : RoundFamily p kind Rq Re) (observe : Observers n)
    (U : Finset (Agent n)) (w : Weights n) (h H : History n) : Weights n :=
  let v := activeWeights U w
  let localH := observe U.card ((v,U.orderEmbOfFin rfl,unitScale,h),H)
  extendAmounts U (round.amounts U.card (v,localH))

private theorem measurable_recoverAmounts {n : ℕ} {p : Parameters} {kind : Kind} {Rq Re : ℝ}
    (round : RoundFamily p kind Rq Re) (observe : Observers n) (hm : ∀ m, Measurable (observe m)) :
    Measurable (fun z : Finset (Agent n) × Weights n × History n × History n =>
      recoverAmounts round observe z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  apply measurable_from_prod_countable_right
  intro U
  have hv : Measurable (fun z : Weights n × History n × History n =>
      activeWeights U z.1) := by
    apply Measurable.of_eval fun j => ?_
    have hf : Measurable (fun w : Weights n => w (U.orderEmbOfFin rfl j) / activeWeight w U) :=
      (measurable_pi_apply _).div (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
    exact hf.comp measurable_fst
  have he : Measurable (fun z : Weights n × History n × History n =>
      (activeWeights U z.1,(U.orderEmbOfFin rfl : Agent U.card → Agent n),@unitScale n,z.2.1)) :=
    hv.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_snd.fst))
  exact (measurable_extendAmounts U).comp ((round.measurable_amounts _).comp
    (hv.prodMk ((hm _).comp (he.prodMk measurable_snd.snd))))

private def foldInput {n : ℕ} (p : Parameters) (w : Weights n) (r : Records n) (j : ℕ)
    (A : Division n) : Division n × Division n × ℝ :=
  (A,r.2.2.2 (j+1),recordedSum p w r (j+1)/recordedSum p w r (j+2))

private def finalInput {n : ℕ} (w : Weights n) (r : Records n)
    (A V : Division n) : Division n × Division n × ℝ :=
  (A,V,1-∑ i,residual w r i)

private theorem measurable_foldInput {n : ℕ} (p : Parameters) :
    Measurable (fun z : (Weights n × Records n) × (ℕ × Division n) =>
      foldInput p z.1.1 z.1.2 z.2.1 z.2.2) := by
  let W := Weights n × Records n
  have h1 : Measurable (fun z : W × (ℕ × Division n) => z.2.1+1) :=
    (measurable_of_countable (fun j : ℕ => j+1)).comp measurable_snd.fst
  have h2 : Measurable (fun z : W × (ℕ × Division n) => z.2.1+2) :=
    (measurable_of_countable (fun j : ℕ => j+2)).comp measurable_snd.fst
  have hj : Measurable (fun z : ℕ × (ℕ → Division n) => z.2 z.1) :=
    measurable_from_prod_countable_right fun j => measurable_pi_apply j
  exact measurable_snd.snd.prodMk ((hj.comp
      (h1.prodMk measurable_fst.snd.snd.snd.snd)).prodMk
    (((measurable_recordedSum p).comp (h1.prodMk measurable_fst)).div
      ((measurable_recordedSum p).comp (h2.prodMk measurable_fst))))

private theorem measurable_finalInput {n : ℕ} :
    Measurable (fun z : (Weights n × Records n) × (Division n × Division n) =>
      finalInput z.1.1 z.1.2 z.2.1 z.2.2) :=
  measurable_snd.fst.prodMk (measurable_snd.snd.prodMk (measurable_const.sub
    (Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply i).comp (measurable_residual.comp measurable_fst))))

private def stopped {n : ℕ} : Phase n → Unit ⊕ Division n
  | .inr (.inr (.inr (.inr A))) => .inr A
  | _ => .inl ()

private theorem measurable_stopped {n : ℕ} : Measurable (@stopped n) :=
  measurable_const.sumElim (measurable_const.sumElim
    (measurable_const.sumElim (measurable_const.sumElim measurable_inr)))

private def chooseChild {n : ℕ} (p : Parameters) (default : Agent n)
    (packCopies : ℝ × Weights n → Roster n) (rounds children : Routes n)
    (combine : Calls.RouteInput (Division n × Division n × ℝ) n n → Protocol n)
    (base : (Weights n × Records n) × History n) (phase : Phase n) : Protocol n :=
  let w := base.1.1
  let r := base.1.2
  let h := base.2
  match phase with
  | .inl _ => chooseRoute rounds (activeRoster r.current w) h
  | .inr (.inl (j,A)) => combine (foldInput p w r j A,id,unitScale,h)
  | .inr (.inr (.inl _)) => chooseRoute children (packCopies (minWeight default w,residual w r)) h
  | .inr (.inr (.inr (.inl (A,V)))) => combine (finalInput w r A V,id,unitScale,h)
  | .inr (.inr (.inr (.inr A))) => Combine.immediate A

private theorem measurable_chooseChild {n : ℕ} (p : Parameters) (default : Agent n)
    (packCopies : ℝ × Weights n → Roster n) (hc : Measurable packCopies)
    (rounds children : Routes n) (hr : ∀ m, Calls.MeasurableFamily (rounds m))
    (hs : ∀ m, Calls.MeasurableFamily (children m))
    (combine : Calls.RouteInput (Division n × Division n × ℝ) n n → Protocol n)
    (hm : Calls.MeasurableFamily combine) :
    Calls.MeasurableFamily (fun z : (((Weights n × Records n) × History n) × Phase n) =>
      chooseChild p default packCopies rounds children combine z.1 z.2) := by
  let X := (Weights n × Records n) × History n
  have h : Measurable (fun z : (X × History n) × Phase n =>
      (chooseChild p default packCopies rounds children combine z.1.1 z.2).next z.1.2) := by
    apply Replay.measurable_prod_sum
    · have ha : Measurable (fun z : (X × History n) × Unit =>
          activeRoster z.1.1.1.2.current z.1.1.1.1) :=
        measurable_activeRoster.comp
          ((measurable_recordsCurrent.comp measurable_fst.fst.fst.snd).prodMk
            measurable_fst.fst.fst.fst)
      exact (measurable_chooseRoute rounds hr).comp
        ((ha.prodMk measurable_fst.fst.snd).prodMk measurable_fst.snd)
    · apply Replay.measurable_prod_sum
      · exact hm.comp ((((measurable_foldInput p).comp
          (measurable_fst.fst.fst.prodMk measurable_snd)).prodMk
          (measurable_const.prodMk (measurable_const.prodMk measurable_fst.fst.snd))).prodMk
            measurable_fst.snd)
      · apply Replay.measurable_prod_sum
        · have ha : Measurable (fun z : (X × History n) × Division n =>
              packCopies (minWeight default z.1.1.1.1,residual z.1.1.1.1 z.1.1.1.2)) :=
            hc.comp (((measurable_minWeight default).comp measurable_fst.fst.fst.fst).prodMk
              (measurable_residual.comp measurable_fst.fst.fst))
          exact (measurable_chooseRoute children hs).comp
            ((ha.prodMk measurable_fst.fst.snd).prodMk measurable_fst.snd)
        · apply Replay.measurable_prod_sum
          · exact hm.comp (((measurable_finalInput.comp
              (measurable_fst.fst.fst.prodMk measurable_snd)).prodMk
              (measurable_const.prodMk (measurable_const.prodMk measurable_fst.fst.snd))).prodMk
                measurable_fst.snd)
          · exact measurable_inr.comp (measurable_inr.comp measurable_snd)
  exact h.comp (((measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd)

private def updates {n : ℕ} (p : Parameters) (kind : Kind) {Rq Re : ℝ}
    (round : RoundFamily p kind Rq Re) (observe : Observers n)
    (z : ((Weights n × Records n) × (History n × History n) × Division n) × Phase n) :
    Records n × Phase n :=
  let w := z.1.1.1
  let r := z.1.1.2
  let received := z.1.2.2
  match z.2 with
  | .inl _ =>
    let x := recoverAmounts round observe r.current w z.1.2.1.1 z.1.2.1.2
    let r' := r.record x received
    (r',if keepRounds p r' then roundPhase else finishingPhase r' 0 (r'.2.2.2 0))
  | .inr (.inl (j,_)) => (r,finishingPhase r (j+1) received)
  | .inr (.inr (.inl A)) => (r,lastPhase A received)
  | .inr (.inr (.inr (.inl _))) => (r,donePhase received)
  | .inr (.inr (.inr (.inr A))) => (r,donePhase A)

set_option maxHeartbeats 4000000 in
private theorem measurable_updates {n : ℕ} (p : Parameters) (kind : Kind) {Rq Re : ℝ}
    (round : RoundFamily p kind Rq Re) (observe : Observers n) (hm : ∀ m, Measurable (observe m)) :
    Measurable (updates p kind round observe) := by
  apply Replay.measurable_prod_sum
  · have hX : Measurable (fun z : ((Weights n × Records n) × (History n × History n) × Division n)
          × Unit => recoverAmounts round observe z.1.1.2.current z.1.1.1 z.1.2.1.1 z.1.2.1.2) :=
      (measurable_recoverAmounts round observe hm).comp
        ((measurable_recordsCurrent.comp measurable_fst.fst.snd).prodMk
          (measurable_fst.fst.fst.prodMk measurable_fst.snd.fst))
    have hR := measurable_recordsRecord.comp
      (measurable_fst.fst.snd.prodMk (hX.prodMk measurable_fst.snd.snd))
    exact hR.prodMk (Measurable.ite (hR (measurableSet_keepRounds p))
      measurable_const (measurable_finishingPhase.comp
        ((hR.prodMk (measurable_const (a := 0))).prodMk
          ((measurable_pi_apply 0).comp hR.snd.snd.snd))))
  · apply Replay.measurable_prod_sum
    · exact measurable_fst.fst.snd.prodMk (measurable_finishingPhase.comp
        ((measurable_fst.fst.snd.prodMk
          ((measurable_of_countable (fun n : ℕ => n+1)).comp measurable_snd.fst)).prodMk
            measurable_fst.snd.snd))
    · apply Replay.measurable_prod_sum
      · exact measurable_fst.fst.snd.prodMk
          (measurable_inr.comp (measurable_inr.comp
            (measurable_inr.comp (measurable_inl.comp
              (measurable_snd.prodMk measurable_fst.snd.snd)))))
      · apply Replay.measurable_prod_sum
        · exact measurable_fst.fst.snd.prodMk (measurable_inr.comp (measurable_inr.comp
            (measurable_inr.comp (measurable_inr.comp measurable_fst.snd.snd))))
        · exact measurable_fst.fst.snd.prodMk (measurable_inr.comp (measurable_inr.comp
            (measurable_inr.comp (measurable_inr.comp measurable_snd))))

private def paddingHistory {n : ℕ} (default : Agent n) (H : History n) : History n :=
  H.push (.inl (FiniteCalls.padding default))

private theorem measurable_paddingHistory {n : ℕ} (default : Agent n) :
    Measurable (paddingHistory default) :=
  Replay.measurable_historyPush.comp (measurable_id.prodMk measurable_const)

set_option maxHeartbeats 4000000 in
private def program {n : ℕ} (p : Parameters) (kind : Kind) {Rq Re : ℝ}
    (default : Agent n) (round : RoundFamily p kind Rq Re)
    (mixRoute : Calls.RouteInput (Division n × Division n × ℝ) n n → Protocol n)
    (hmix : Calls.MeasurableFamily mixRoute)
    (packCopies : ℝ × Weights n → Roster n) (hc : Measurable packCopies)
    (rounds children : Routes n) (hr : ∀ m, Calls.MeasurableFamily (rounds m))
    (hs : ∀ m, Calls.MeasurableFamily (children m))
    (observers : Observers n) (hobs : ∀ m, Measurable (observers m)) :
    FiniteCalls.Program (State n) n where
  child z :=
    chooseChild p default packCopies rounds children mixRoute
      ((z.1.1,z.1.2.1),z.2) z.1.2.2.2
  child_measurable := (measurable_chooseChild p default packCopies hc rounds children hr hs
    mixRoute hmix).comp
      ((((measurable_fst.fst.fst.prodMk measurable_fst.fst.snd.fst).prodMk
        measurable_fst.snd).prodMk measurable_fst.fst.snd.snd.snd).prodMk measurable_snd)
  done s := stopped s.2.2.2
  done_measurable := measurable_stopped.comp measurable_snd.snd.snd
  handoff z :=
    let s := z.1
    let H := z.2.1
    let u := updates p kind round observers (((s.1,s.2.1),(s.2.2.1,H),z.2.2),s.2.2.2)
    (s.1,u.1,paddingHistory default H,u.2)
  handoff_measurable := by
    have hu := (measurable_updates p kind round observers hobs).comp
      ((((measurable_fst.fst.prodMk measurable_fst.snd.fst)).prodMk
        ((measurable_fst.snd.snd.fst.prodMk measurable_snd.fst).prodMk
          measurable_snd.snd)).prodMk measurable_fst.snd.snd.snd)
    exact measurable_fst.fst.prodMk (hu.fst.prodMk
      (((measurable_paddingHistory default).comp measurable_snd.fst).prodMk hu.snd))
  handoffAgent := default

private structure RoundRow {n : ℕ} (p : Parameters) (kind : Kind) (profile : Profile n)
    (w : Weights n) (U U' : Finset (Agent n)) (x : Weights n)
    (D : Division n) (h : History n) (Re : ℝ) : Prop where
  rosterSize : η*(n:ℝ) ≤ (U.card:ℝ)
  activeNext : U' = U.filter (fun i => x i=0)
  zeroOutside : ∀ i ∉ U, x i=0
  bounds : ∀ i ∈ U, 0≤x i ∧ x i ≤ w i/activeWeight w U
  total : ∑ i, x i = p.γ
  fewPartial : (partSettled U (fun i => w i/activeWeight w U) x).card ≤ 6*(U.card/p.g+1)
  boundedPartial : ∀ i ∈ partSettled U (fun i => w i/activeWeight w U) x,
    x i ≤ 5*(w i/activeWeight w U)/8
  complete : D.Complete
  intervals : (D.1:ℝ) ≤ Re*n
  cuts : D.BoundariesFromCuts h
  shares : ∀ i, ShareAllowed kind (p.γ*activeWeight w U*mass profile D i)
    (activeWeight w U*x i)

private theorem cuts_extend {n : ℕ} {h H : History n} {D : Division n}
    (he : ∀ x, h.HasCut x → H.HasCut x) (hcut : D.BoundariesFromCuts h) :
    D.BoundariesFromCuts H :=
  fun i x hx hx' hf => he x (hcut i x hx hx' hf)

private theorem cut_push {n : ℕ} {h : History n} {e : Event n} {x : Point} (hc : h.HasCut x) :
    (h.push e).HasCut x := by
  obtain ⟨j,q,hq⟩ := hc
  exact ⟨j.succ,q,hq⟩

private theorem RoundRow.extend {n : ℕ} {p : Parameters} {kind : Kind} {profile : Profile n}
    {w : Weights n} {U U' : Finset (Agent n)} {x : Weights n}
    {D : Division n} {h H : History n} {Re : ℝ}
    (hr : RoundRow p kind profile w U U' x D h Re)
    (he : ∀ x, h.HasCut x → H.HasCut x) : RoundRow p kind profile w U U' x D H Re :=
  {hr with cuts := cuts_extend he hr.cuts}

private def Rows {n : ℕ} (p : Parameters) (kind : Kind) (profile : Profile n) (w : Weights n)
    (r : Records n) (h : History n) (Re : ℝ) : Prop :=
  r.2.1 0 = Finset.univ ∧ r.1≤p.B ∧
    ∀ j < r.1, RoundRow p kind profile w (r.2.1 j) (r.2.1 (j+1))
      (r.2.2.1 j) (r.2.2.2 j) h Re

private theorem valid_ledger {n : ℕ} {p : Parameters} {kind : Kind} {profile : Profile n}
    {w : Weights n} {r : Records n} {h : History n} {Re : ℝ}
    (hr : Rows p kind profile w r h Re) (hStop : ¬keepRounds p r) : r.ledger.Valid p w := by
  have he : r.1=p.B ∨ ((r.current.card:ℝ)) < η*n := by
    by_cases h : r.1<p.B
    · exact Or.inr (lt_of_not_ge fun hu => hStop ⟨h,hu⟩)
    · exact Or.inl (hr.2.1.antisymm (Nat.le_of_not_gt h))
  refine ⟨hr.1,hr.2.1,he,?_⟩
  intro j
  obtain ⟨a,b,c,d,e,f,g,_,_,_,_⟩ := hr.2.2 j.val j.isLt
  exact ⟨a,b,c,d,e,f,g⟩

private theorem rows_start {n : ℕ} (p : Parameters) (kind : Kind) (profile : Profile n)
    (w : Weights n) (h : History n) (Re : ℝ) :
    Rows p kind profile w (initialRecords n) h Re :=
  ⟨rfl,Nat.zero_le _,fun j hj => (Nat.not_lt_zero j hj).elim⟩

private theorem rows_extend {n : ℕ} {p : Parameters} {kind : Kind} {profile : Profile n}
    {w : Weights n} {r : Records n} {h H : History n} {Re : ℝ}
    (hr : Rows p kind profile w r h Re)
    (he : ∀ x, h.HasCut x → H.HasCut x) : Rows p kind profile w r H Re :=
  ⟨hr.1,hr.2.1,fun j hj => (hr.2.2 j hj).extend he⟩

private theorem rows_record {n : ℕ} {p : Parameters} {kind : Kind} {profile : Profile n}
    {w : Weights n} {r : Records n} {h : History n} {Re : ℝ} {x : Weights n}
    {D : Division n} (hr : Rows p kind profile w r h Re) (hnt : r.1<p.B)
    (hrow : RoundRow p kind profile w r.current (r.current.filter (fun i => x i=0)) x D h Re) :
    Rows p kind profile w (r.record x D) h Re := by
  refine ⟨?_,Nat.succ_le_of_lt hnt,?_⟩
  · simpa [Records.record,Function.update_of_ne (Nat.succ_ne_zero _).symm] using hr.1
  · intro j hj
    change j < r.1+1 at hj
    by_cases h : j=r.1
    · subst j
      simpa [Records.record,Records.current,Function.update_of_ne (show r.1 ≠ r.1+1 by omega)]
        using hrow
    · have hlt : j<r.1 := by omega
      have hn' : j+1≠r.1+1 := by omega
      have hn : j≠r.1+1 := by omega
      simpa [Records.record,Function.update_of_ne h,Function.update_of_ne hn,
        Function.update_of_ne hn'] using hr.2.2 j hlt

private def Portion {n : ℕ} (kind : Kind) (profile : Profile n)
    (h : History n) (D : Division n) (factor : ℝ) (target : Weights n) : Prop :=
  D.Complete ∧ D.BoundariesFromCuts h ∧ ∀ i, ShareAllowed kind (factor*mass profile D i) (target i)

private theorem portion_extend {n : ℕ} {h H : History n} {kind : Kind} {profile : Profile n}
    {D : Division n} {factor : ℝ} {target : Weights n}
    (he : ∀ x, h.HasCut x → H.HasCut x) (hp : Portion kind profile h D factor target) :
    Portion kind profile H D factor target :=
  ⟨hp.1,cuts_extend he hp.2.1,hp.2.2⟩

private theorem share_scale (kind : Kind) {a b t : ℝ} (ht : 0≤t)
    (h : ShareAllowed kind a b) : ShareAllowed kind (t*a) (t*b) := by
  cases kind <;> exact mul_le_mul_of_nonneg_left h ht

private theorem share_sum (kind : Kind) {a b c d : ℝ}
    (h : ShareAllowed kind a b) (h' : ShareAllowed kind c d) :
    ShareAllowed kind (a+c) (b+d) := by
  cases kind <;> exact add_le_add h h'

private theorem share_trans (kind : Kind) {a b c : ℝ}
    (h : ShareAllowed kind a b) (h' : ShareAllowed kind b c) : ShareAllowed kind a c := by
  cases kind
  · exact le_trans h' h
  · exact le_trans h h'

private theorem share_sum_finset {ι : Type*} (kind : Kind) (s : Finset ι) (f g : ι → ℝ)
    (h : ∀ i ∈ s, ShareAllowed kind (f i) (g i)) :
    ShareAllowed kind (∑ i ∈ s,f i) (∑ i ∈ s,g i) := by
  cases kind <;> exact Finset.sum_le_sum h

private theorem mixed_shares {n : ℕ} (kind : Kind) (profile : Profile n) (P Q D : Division n)
    (u v : ℝ) (hp : 0<u+v)
    (x y : Weights n) (hP : ∀ i, ShareAllowed kind (u*mass profile P i) (x i))
    (hQ : ∀ i, ShareAllowed kind (v*mass profile Q i) (y i))
    (hMix : Mixes kind P Q (u/(u+v)) profile D) :
    ∀ i, ShareAllowed kind ((u+v)*mass profile D i) (x i+y i) := by
  intro i
  have h := share_scale kind hp.le (hMix i)
  change ShareAllowed kind ((u+v)*mass profile D i)
    ((u+v)*(u/(u+v)*mass profile P i+(1-u/(u+v))*mass profile Q i)) at h
  have he : (u+v)*(u/(u+v)*mass profile P i+(1-u/(u+v))*mass profile Q i) =
      u*mass profile P i+v*mass profile Q i := by field_simp [hp.ne']; ring
  rw [he] at h
  exact share_trans kind h (share_sum kind (hP i) (hQ i))

private def foldBound (Re : ℝ) (n j : ℕ) : ℝ := (7:ℝ)^j*(j+1)*Re*n

private theorem foldBound_step (Re : ℝ) (hRe : 0≤Re) (n j : ℕ) :
    7*(foldBound Re n j+Re*n) ≤ foldBound Re n (j+1) := by
  have hpow : (1:ℝ)≤7^j := one_le_pow₀ (by norm_num)
  have he := mul_le_mul_of_nonneg_right hpow (mul_nonneg hRe (Nat.cast_nonneg (α:=ℝ) n))
  simp only [one_mul] at he
  unfold foldBound
  rw [pow_succ,Nat.cast_succ]
  linarith only [he]

private theorem foldBound_limit (p : Parameters) (Re : ℝ) (hRe : 0≤Re) (n j : ℕ)
    (hj : j<p.B) : foldBound Re n j ≤ foldIntervals p Re*n := by
  have hpow : (7:ℝ)^j≤7^p.B := pow_le_pow_right₀ (by norm_num) hj.le
  have hcount : (j:ℝ)+1≤p.B := by exact_mod_cast (Nat.succ_le_of_lt hj)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul hpow hcount (by positivity) (by positivity)) hRe)
    (Nat.cast_nonneg n)

private theorem extendAmounts_at {n : ℕ} (U : Finset (Agent n)) (x : Weights U.card)
    (j : Agent U.card) :
    extendAmounts U x (U.orderEmbOfFin rfl j) = x j := by
  have hj := U.orderEmbOfFin_mem rfl j
  rw [extendAmounts,dite_eq_left hj]
  congr 1
  apply (U.orderIsoOfFin rfl).injective
  simp only [OrderIso.apply_symm_apply]
  exact Subtype.ext rfl

private theorem extendAmounts_sum {n : ℕ} (U : Finset (Agent n)) (x : Weights U.card) :
    ∑ i, extendAmounts U x i = ∑ j, x j := by
  calc
    _ = ∑ i ∈ U, extendAmounts U x i := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simp [extendAmounts,hi]
    _ = ∑ i : {j : Agent n // j ∈ U}, extendAmounts U x i.val :=
      (Finset.sum_coe_sort U _).symm
    _ = ∑ j : Agent U.card, extendAmounts U x (U.orderEmbOfFin rfl j) :=
      ((U.orderIsoOfFin rfl).toEquiv.sum_comp (fun i => extendAmounts U x i.val)).symm
    _ = ∑ j, x j := Finset.sum_congr rfl fun j _ => extendAmounts_at U x j

private theorem extendAmounts_partial {n : ℕ} (U : Finset (Agent n)) (w : Weights n)
    (x : Weights U.card) :
    partSettled U (fun i => w i/activeWeight w U) (extendAmounts U x) =
      (partSettled Finset.univ (activeWeights U w) x).map
        (U.orderEmbOfFin rfl).toEmbedding := by
  ext i
  constructor
  · intro hi
    obtain ⟨hU,hpos,hlt⟩ := Finset.mem_filter.1 hi
    let e := U.orderIsoOfFin rfl
    let j := e.symm ⟨i,hU⟩
    have he : U.orderEmbOfFin rfl j = i := congrArg Subtype.val (e.apply_symm_apply _)
    have ha : extendAmounts U x i = x j := he ▸ extendAmounts_at U x j
    refine Finset.mem_map.2 ⟨j,Finset.mem_filter.2 ⟨Finset.mem_univ _,?_⟩,he⟩
    change 0<x j ∧ x j<w (U.orderEmbOfFin rfl j)/activeWeight w U
    rw [he,← ha]
    exact ⟨hpos,hlt⟩
  · intro hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.1 hi
    refine Finset.mem_filter.2 ⟨U.orderEmbOfFin_mem rfl j,?_⟩
    change 0 < extendAmounts U x (U.orderEmbOfFin rfl j) ∧
      extendAmounts U x (U.orderEmbOfFin rfl j) < activeWeights U w j
    rw [extendAmounts_at]
    exact (Finset.mem_filter.1 hj).2

private theorem relabel_injective_mass {m n : ℕ} (owner : Agent m ↪ Agent n)
    (D : Division m) (hD : D.Complete) (profile : Profile n) (j : Agent m) :
    mass profile (Calls.relabel owner D) (owner j) = mass (profile ∘ owner) D j := by
  rw [(relabelDivision owner D hD profile).2.1]
  have he : Finset.univ.filter (fun t => owner t=owner j) = {j} := by
    ext i
    simp [owner.injective.eq_iff]
  rw [he,Finset.sum_singleton]

private theorem relabel_missing_mass {m n : ℕ} (owner : Agent m → Agent n)
    (D : Division m) (hD : D.Complete) (profile : Profile n) (i : Agent n)
    (hm : ∀ j, owner j ≠ i) :
    mass profile (Calls.relabel owner D) i = 0 := by
  rw [(relabelDivision owner D hD profile).2.1]
  simp [hm]

private theorem lifted_round_row {n : ℕ} (p : Parameters) (kind : Kind)
    (profile : Profile n) (w : Weights n) (U : Finset (Agent n)) (Re : ℝ)
    (hsize : η*(n:ℝ) ≤ (U.card:ℝ)) (hW : 0<activeWeight w U) (hRe : 0≤Re)
    (x : Weights U.card) (h : History n) (H : History U.card) (D : Division U.card)
    (hComp : D.Complete) (hInt : (D.1:ℝ)≤Re*U.card) (hCuts : D.BoundariesFromCuts H)
    (hShares : ∀ j, 0≤x j ∧ x j≤(activeWeights U w) j ∧
      ShareAllowed kind (p.γ*mass (profile ∘ U.orderEmbOfFin rfl) D j) (x j))
    (hTot : ∑ j,x j=p.γ)
    (hFew : (partSettled Finset.univ (activeWeights U w) x).card
      ≤ 6*(U.card/p.g+1))
    (hBound : ∀ j ∈ partSettled Finset.univ (activeWeights U w) x,
      x j ≤ 5*((activeWeights U w) j)/8) :
    let owner := U.orderEmbOfFin rfl
    let z := extendAmounts U x
    RoundRow p kind profile w U (U.filter (fun i => z i=0)) z (Calls.relabel owner D)
      (Calls.liftHistory unitScale owner h H) Re := by
  let owner := U.orderEmbOfFin rfl
  let z := extendAmounts U x
  have hCard : (U.card:ℝ)≤n := by
    exact_mod_cast (show U.card≤n by simpa using Finset.card_le_card (Finset.subset_univ U))
  have hPartial := extendAmounts_partial U w x
  have hhas (i : Agent n) (hi : i∈U) : ∃ j, owner j=i := by
    change i ∈ (↑U : Set (Agent n)) at hi
    rw [← U.range_orderEmbOfFin rfl] at hi
    exact hi
  have hmiss (i : Agent n) (hi : i∉U) : ∀ j, owner j≠i := by
    intro j he
    exact hi (he ▸ U.orderEmbOfFin_mem rfl j)
  refine ⟨hsize,rfl,fun i hi => dite_eq_right hi,?_, (extendAmounts_sum U x).trans hTot,
    ?_,?_,hComp,hInt.trans (mul_le_mul_of_nonneg_left hCard hRe),?_,?_⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := hhas i hi
    rw [extendAmounts_at]
    exact ⟨(hShares j).1,(hShares j).2.1⟩
  · rw [hPartial,Finset.card_map]
    exact hFew
  · intro i hi
    rw [hPartial] at hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.1 hi
    change extendAmounts U x (owner j) ≤ 5*activeWeights U w j/8
    rw [extendAmounts_at]
    exact hBound j hj
  · exact inherited_boundaries owner unitScale profile h H D hComp hCuts
  · intro i
    by_cases hi : i∈U
    · obtain ⟨j,rfl⟩ := hhas i hi
      have hMass : mass profile (Calls.relabel owner D) (owner j) =
          mass (profile ∘ owner) D j := relabel_injective_mass owner.toEmbedding D hComp profile j
      change ShareAllowed kind (p.γ*activeWeight w U*mass profile (Calls.relabel owner D) (owner j))
        (activeWeight w U * extendAmounts U x (owner j))
      rw [extendAmounts_at,hMass]
      have hh := share_scale kind hW.le (hShares j).2.2
      convert hh using 1 <;> ring
    · have hz : extendAmounts U x i = 0 := by simp [extendAmounts,hi]
      have hMass := relabel_missing_mass owner D hComp profile i (hmiss i hi)
      change ShareAllowed kind (p.γ*activeWeight w U*mass profile (Calls.relabel owner D) i)
        (activeWeight w U * extendAmounts U x i)
      rw [hz,hMass,mul_zero,mul_zero]
      cases kind <;> exact le_rfl

private theorem copy_fiber_sum {n m : ℕ} (a : ℝ) (r : Weights n)
    (e : Fin m ≃ Copy a r) (i : Agent n) :
    (∑ j ∈ Finset.univ.filter (fun j => (e j).1=i), copyWeight a r (e j)) =
      ∑ j : Fin (copies a (r i)), copyWeight a r ⟨i,j⟩ := by
  rw [Finset.sum_filter]
  calc
    _ = ∑ c : Copy a r, if c.1=i then copyWeight a r c else 0 :=
      e.sum_comp (fun c => if c.1=i then copyWeight a r c else 0)
    _ = _ := by
      rw [Fintype.sum_sigma,Finset.sum_eq_single i]
      · simp
      · intro j _ hne
        simp [hne]
      · simp

private theorem reindexed_residual {n m : ℕ} (kind : Kind) (profile : Profile n)
    (a : ℝ) (r : Weights n) (e : Fin m ≃ Copy a r) (hR : 0 < ∑ i,r i)
    (hOwners : ∀ i, (∑ j : Fin (copies a (r i)), copyWeight a r ⟨i,j⟩) = r i / (∑ i,r i))
    (h : History n) (H : History m) (D : Division m)
    (hComp : D.Complete) (hCut : D.BoundariesFromCuts H)
    (hFair : ∀ j, ShareAllowed kind (mass (profile ∘ (fun t => (e t).1)) D j)
        (copyWeight a r (e j))) :
    let own := fun j => (e j).1
    Portion kind profile (Calls.liftHistory unitScale own h H)
      (Calls.relabel own D) (∑ i,r i) r := by
  let own : Agent m → Agent n := fun j => (e j).1
  refine ⟨hComp,inherited_boundaries own unitScale profile h H D hComp hCut,?_⟩
  intro i
  have hg := share_sum_finset kind (Finset.univ.filter (fun j => own j=i))
    (mass (profile ∘ own) D) (fun j => copyWeight a r (e j)) (fun j _ => hFair j)
  rw [← (relabelDivision own D hComp profile).2.1 i] at hg
  rw [copy_fiber_sum a r e i,hOwners] at hg
  have he : (∑ i,r i)*(r i/(∑ i,r i))=r i := by field_simp
  simpa only [he] using share_scale kind hR.le hg

private def roundCharge (n : ℕ) (Rq : ℝ) : ℝ := Rq*n
private def foldCharge (p : Parameters) (n : ℕ) (Re Cq : ℝ) : ℝ :=
  Cq*(foldIntervals p Re+Re)*n
private def residualCharge (n : ℕ) (C : ℝ) : ℝ := C*(α*n)
private def finalCharge (p : Parameters) (n : ℕ) (Re Cq E : ℝ) : ℝ :=
  Cq*(foldIntervals p Re+E*α)*n

private def rank {n : ℕ} (p : Parameters) (s : State n) : ℕ :=
  match s.2.2.2 with
  | .inl _ => (p.B-s.2.1.1)+(p.B-1)+2
  | .inr (.inl (j,_)) => (p.B-1-j)+2
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl _))) => 1
  | .inr (.inr (.inr (.inr _))) => 0

private def amountsBudget (p : Parameters) (n : ℕ) (Rq Re Cq C E : ℝ) :
    ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ :=
  ⟨ENNReal.ofReal (roundCharge n Rq),ENNReal.ofReal (foldCharge p n Re Cq),
    ENNReal.ofReal (residualCharge n C),ENNReal.ofReal (finalCharge p n Re Cq E)⟩

private def bound {n : ℕ} (cost : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) (s : State n) : ℝ≥0∞ :=
  match s.2.2.2 with
  | .inl _ => cost.1
  | .inr (.inl _) => cost.2.1
  | .inr (.inr (.inl _)) => cost.2.2.1
  | .inr (.inr (.inr (.inl _))) => cost.2.2.2
  | .inr (.inr (.inr (.inr _))) => 0

private def credit {n : ℕ} (p : Parameters)
    (cost : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) (s : State n) : ℝ≥0∞ :=
  let a := cost.1
  let b := cost.2.1
  let c := cost.2.2.1
  let d := cost.2.2.2
  match s.2.2.2 with
  | .inl _ => ((p.B-s.2.1.1:ℕ):ℝ≥0∞)*(a+1)+((p.B-1:ℕ):ℝ≥0∞)*(b+1)+(c+1)+(d+1)
  | .inr (.inl (j,_)) => ((p.B-1-j:ℕ):ℝ≥0∞)*(b+1)+(c+1)+(d+1)
  | .inr (.inr (.inl _)) => (c+1)+(d+1)
  | .inr (.inr (.inr (.inl _))) => d+1
  | .inr (.inr (.inr (.inr _))) => 0

private theorem credit_finish {n : ℕ} (p : Parameters)
    (cost : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞)
    (w : Weights n) (r : Records n) (h : History n) (j : ℕ) (A : Division n) :
    credit p cost (w,r,h,finishingPhase r j A) ≤
      ((p.B-1-j:ℕ):ℝ≥0∞)*(cost.2.1+1)+(cost.2.2.1+1)+(cost.2.2.2+1) := by
  by_cases he : j+1<r.1
  · simp [finishingPhase,he,credit,foldPhase]
  · simp only [finishingPhase,he,if_false,credit,residualPhase]
    exact add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl

private theorem rank_finish {n : ℕ} (p : Parameters) (w : Weights n)
    (r : Records n) (h : History n) (j : ℕ) (A : Division n) :
    rank p (w,r,h,finishingPhase r j A) ≤ (p.B-1-j)+2 := by
  by_cases he : j+1<r.1
  · simp [finishingPhase,he,rank,foldPhase]
  · simp [finishingPhase,he,rank,residualPhase]

private theorem reserve_step (q : ℝ≥0∞) {t B : ℕ} (ht : t<B) :
    q+((B-(t+1):ℕ):ℝ≥0∞)*q=((B-t:ℕ):ℝ≥0∞)*q := by
  have he : B-t=1+(B-(t+1)) := by omega
  rw [he,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

private theorem node_credit {n : ℕ} (p : Parameters) (Rq Re Mq Me Cq : ℝ)
    (hcost : 0≤Rq ∧ 0≤Re ∧ 0≤Mq ∧ 0≤Me ∧ 0≤Cq) (hn : 0<n)
    (w : Weights n) :
    let C := solverQueries p (Rq+3) Re Mq Me Cq
    let E := solverIntervals p Re Me
    credit p (amountsBudget p n Rq Re Cq C E)
      (w,initialRecords n,History.empty,roundPhase) ≤ ENNReal.ofReal (C*n) := by
  let C := solverQueries p (Rq+3) Re Mq Me Cq
  let E := solverIntervals p Re Me
  have hBudget := paddedNodeBudget p Rq Re Mq Me Cq hcost
  have hC : 0≤C := hBudget.1
  have hE : 0≤E := hBudget.2.1
  have hF : 0≤foldIntervals p Re := hBudget.2.2.1
  have hα : 0≤α := by norm_num [α,Upper.Parameters.η]
  have h₁ : 0≤roundCharge n Rq := by unfold roundCharge; positivity [hcost.1]
  have h₂ : 0≤foldCharge p n Re Cq := by unfold foldCharge; positivity [hcost.2.1,hcost.2.2.2.2]
  have h₃ : 0≤residualCharge n C := by unfold residualCharge; positivity
  have h₄ : 0≤finalCharge p n Re Cq E := by unfold finalCharge; positivity [hcost.2.2.2.2]
  have hA : ∀ a : ℝ, 0≤a → ENNReal.ofReal a+1=ENNReal.ofReal (a+1) := by
    intro a ha
    rw [ENNReal.ofReal_add ha (by positivity),ENNReal.ofReal_one]
  have hM : ∀ (k : ℕ) (a : ℝ), (k:ℝ≥0∞)*ENNReal.ofReal a=ENNReal.ofReal ((k:ℝ)*a) :=
    fun k a => by rw [ENNReal.ofReal_mul (Nat.cast_nonneg k),ENNReal.ofReal_natCast]
  simp only [credit,roundPhase,initialRecords,Nat.sub_zero,amountsBudget]
  rw [hA _ h₁,hA _ h₂,hA _ h₃,hA _ h₄,hM,hM,← ENNReal.ofReal_add,← ENNReal.ofReal_add,
    ← ENNReal.ofReal_add]
  · exact ENNReal.ofReal_le_ofReal (hBudget.2.2.2.2 n hn)
  all_goals positivity

private def intervalCap (p : Parameters) (Re E : ℝ) (n : ℕ) : ℕ :=
  ⌈(foldIntervals p Re+Re)*n+(foldIntervals p Re+E*α)*n⌉₊

private def nodeGap (p : Parameters) (Re E : ℝ) (n : ℕ)
    (round kids : ℕ → ℕ) (mix : ℕ → ℕ → ℕ) : ℕ :=
  max ((Finset.range (n+1)).sup round) (max ((Finset.range n).sup kids)
    ((Finset.range (intervalCap p Re E n+1)).sup (mix n)))

private theorem roundGap_le (p : Parameters) (Re E : ℝ) (n : ℕ)
    (round kids : ℕ → ℕ) (mix : ℕ → ℕ → ℕ) {m : ℕ} (hm : m≤n) :
    round m ≤ nodeGap p Re E n round kids mix :=
  (Finset.le_sup (f := round) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))).trans (le_max_left _ _)

private theorem childGap_le (p : Parameters) (Re E : ℝ) (n : ℕ)
    (round kids : ℕ → ℕ) (mix : ℕ → ℕ → ℕ) {m : ℕ} (hm : m<n) :
    kids m ≤ nodeGap p Re E n round kids mix :=
  (Finset.le_sup (f := kids) (Finset.mem_range.2 hm)).trans
    ((le_max_left _ _).trans (le_max_right _ _))

private theorem mixGap_le (p : Parameters) (Re E : ℝ) (n : ℕ)
    (round kids : ℕ → ℕ) (mix : ℕ → ℕ → ℕ) {m : ℕ} (hm : m ≤ intervalCap p Re E n) :
    mix n m ≤ nodeGap p Re E n round kids mix :=
  (Finset.le_sup (f := mix n) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))).trans
    ((le_max_right _ _).trans (le_max_right _ _))

private theorem intervalCap_le {n : ℕ} (p : Parameters) (Re E : ℝ) (m : ℕ)
    (hRe : 0≤Re) (hE : 0≤E) (h :
      (m:ℝ) ≤ (foldIntervals p Re+Re)*n ∨ (m:ℝ) ≤ (foldIntervals p Re+E*α)*n) :
    m ≤ intervalCap p Re E n := by
  have hF : 0≤foldIntervals p Re := by unfold foldIntervals; positivity
  have hα : 0≤α := by norm_num [α,Upper.Parameters.η]
  have h₁ : 0≤(foldIntervals p Re+Re)*(n:ℝ) := by positivity
  have h₂ : 0≤(foldIntervals p Re+E*α)*(n:ℝ) := by positivity
  have hr : (m:ℝ) ≤ (intervalCap p Re E n : ℝ) :=
    (h.elim (fun he => he.trans (le_add_of_nonneg_right h₂))
      (fun he => he.trans (le_add_of_nonneg_left h₁))).trans (Nat.le_ceil _)
  exact_mod_cast hr

private theorem recordedSum_succ {n : ℕ} (p : Parameters) (w : Weights n)
    (r : Records n) (j : ℕ) :
    recordedSum p w r (j+1) = recordedSum p w r j + p.γ*activeWeight w (r.2.1 j) :=
  Finset.sum_range_succ _ _

private theorem settledSum_succ {n : ℕ} (w : Weights n) (r : Records n) (j : ℕ) (i : Agent n) :
    settledSum w r (j+1) i = settledSum w r j i + activeWeight w (r.2.1 j)*r.2.2.1 j i :=
  Finset.sum_range_succ _ _

private theorem total_recordedSum {n : ℕ} (p : Parameters) (w : Weights n) (r : Records n) :
    recordedSum p w r r.1 = ∑ t : Fin r.1, r.ledger.β p w t := by
  rw [recordedSum_ledger p w r r.1 le_rfl]
  exact Finset.sum_congr rfl fun j _ => ite_eq_left j.isLt

private theorem recordedSum_pos {n : ℕ} {p : Parameters} {w : Weights n} {a : ℝ}
    {r : Records n} (hLB : LedgerBounds r.ledger p w a) {j : ℕ} (hj : 0<j) (hj' : j≤r.1) :
    0<recordedSum p w r j := by
  have hβ (t : Fin r.1) : 0<r.ledger.β p w t :=
    (by positivity [p.gamma_pos,show 0<η by norm_num [Upper.Parameters.η]] :
      0<p.γ*η/2).trans_le (hLB.recorded_lower t)
  rw [recordedSum_ledger _ _ _ _ hj']
  have hz : (0:ℕ) < r.1 := hj.trans_le hj'
  refine Finset.sum_pos' (fun t _ => ?_) ⟨⟨0,hz⟩,Finset.mem_univ _,?_⟩
  · split
    · exact (hβ _).le
    · exact le_rfl
  · rw [ite_eq_left hj]
    exact hβ ⟨0,hz⟩

private theorem row_portion {n : ℕ} {p : Parameters} {kind : Kind} {profile : Profile n}
    {w : Weights n} {r : Records n} {h : History n} {Re : ℝ}
    (hr : Rows p kind profile w r h Re) {j : ℕ} (hj : j<r.1) :
    Portion kind profile h (r.2.2.2 j) (p.γ*activeWeight w (r.2.1 j))
      (fun i => activeWeight w (r.2.1 j)*r.2.2.1 j i) :=
  let row := hr.2.2 j hj
  ⟨row.complete,row.cuts,row.shares⟩

private theorem first_portion {n : ℕ} {p : Parameters} {kind : Kind} {profile : Profile n}
    {w : Weights n} {r : Records n} {h : History n} {Re : ℝ}
    (hr : Rows p kind profile w r h Re) (hj : 0<r.1) :
    Portion kind profile h (r.2.2.2 0) (recordedSum p w r 1) (settledSum w r 1) ∧
      ((r.2.2.2 0).1:ℝ) ≤ foldBound Re n 0 := by
  have he : settledSum w r 1 = fun i => activeWeight w (r.2.1 0)*r.2.2.1 0 i := by
    funext i
    simp [settledSum]
  rw [he]
  exact ⟨by simpa [recordedSum] using row_portion hr hj,
    by simpa [foldBound] using (hr.2.2 0 hj).intervals⟩

private theorem fold_ratios {n : ℕ} {p : Parameters} {w : Weights n} {a : ℝ}
    {r : Records n} (hw : Balanced w a) (hlarge : p.cutoff≤n) (hL : r.ledger.Valid p w)
    (j : ℕ) (hj : j+1<r.1) :
    0<recordedSum p w r (j+2) ∧
      p.ζ≤recordedSum p w r (j+1)/recordedSum p w r (j+2) ∧
      recordedSum p w r (j+1)/recordedSum p w r (j+2)≤1-p.ζ := by
  have hLB := ledgerBounds p w a r.ledger hw hlarge hL
  refine ⟨recordedSum_pos hLB (by omega) (by omega),?_⟩
  have hf := (mixRatios p w a r.ledger hw hlarge hL).2 ⟨j+1,hj⟩ (by simp)
  rw [recordedSum_succ p w r (j+1),recordedSum_ledger p w r (j+1) hj.le]
  exact hf

private theorem fold_shares {n : ℕ} {p : Parameters} {kind : Kind} {profile : Profile n}
    {w : Weights n} {r : Records n} {h : History n} {A D : Division n} {j : ℕ} {Re : ℝ}
    (hAcc : Portion kind profile h A (recordedSum p w r (j+1)) (settledSum w r (j+1)))
    (hr : Rows p kind profile w r h Re)
    (hj : j+1<r.1) (hPos : 0<recordedSum p w r (j+2))
    (hMix : Mixes kind A (r.2.2.2 (j+1))
      (recordedSum p w r (j+1)/recordedSum p w r (j+2)) profile D) :
    ∀ i, ShareAllowed kind (recordedSum p w r (j+2)*mass profile D i)
      (settledSum w r (j+2) i) := by
  have hRow := row_portion hr hj
  have heq := recordedSum_succ p w r (j+1)
  rw [heq] at hPos hMix
  intro i
  rw [heq,settledSum_succ w r (j+1) i]
  exact mixed_shares kind profile A _ D _ _ hPos _ _ hAcc.2.2 hRow.2.2 hMix i

private theorem final_shares {n : ℕ} {p : Parameters} {kind : Kind} {profile : Profile n}
    {w : Weights n} {a : ℝ} {r : Records n} {h : History n} {A V D : Division n}
    (hLB : LedgerBounds r.ledger p w a)
    (hAcc : Portion kind profile h A (recordedSum p w r r.1) (settledSum w r r.1))
    (hRes : Portion kind profile h V (∑ i,residual w r i) (residual w r))
    (hMix : Mixes kind A V (1-∑ i,residual w r i) profile D) :
    ∀ i, ShareAllowed kind (mass profile D i) (w i) := by
  let R := ∑ i,residual w r i
  let S := recordedSum p w r r.1
  have he : S+R=1 := by
    unfold S R
    have hRec : (∑ t : Fin r.1, r.ledger.β p w t) = 1-∑ i, r.ledger.residual w i :=
      hLB.recorded_total
    rw [total_recordedSum,residual_ledger,hRec,sub_add_cancel]
  have hs : S=1-R := (eq_sub_of_add_eq he)
  have hMix' : Mixes kind A V (S/(S+R)) profile D := by
    rwa [he,div_one,hs]
  have h := mixed_shares kind profile A V D S R (he.symm ▸ zero_lt_one) _ _
    hAcc.2.2 hRes.2.2 hMix'
  intro i
  have ht : settledSum w r r.1 i+residual w r i=w i := by unfold residual; ring
  simpa only [he,one_mul,ht] using h i

private def Routed {X : Type*} {m n : ℕ} (family : X → Protocol m) (gap : ℕ)
    (route : Calls.RouteInput X m n → Protocol n) : Prop :=
  ∀ (input : X) (owner : Agent m → Agent n) (h : History n)
    (profile : Profile n) (policy : CutPolicy n) (tr : QueryHistory n) (B : ℝ≥0∞)
    (good : History m → Division m → Prop),
    policy.Legal profile →
    (∀ localPolicy, localPolicy.Legal (profile ∘ owner) →
      FiniteCalls.CertifiedAt gap (family input) (profile ∘ owner) localPolicy
        History.empty QueryHistory.empty B good) →
    FiniteCalls.CertifiedAt gap (route (input,owner,unitScale,h)) profile policy h tr B
      (fun H A => ∃ L D, H=Calls.liftHistory unitScale owner h L ∧
        A=Calls.relabel owner D ∧ good L D)

private theorem routed {X : Type*} [MeasurableSpace X] {m n : ℕ}
    (family : X → Protocol m) (hm : Calls.MeasurableFamily family) (gap : ℕ) :
    ∃ route : Calls.RouteInput X m n → Protocol n,
      Calls.MeasurableFamily route ∧ Routed family gap route := by
  obtain ⟨route,hMeas,hSpec⟩ := FiniteCalls.routedCertifiedAt (n := n) gap family hm
  refine ⟨route,hMeas,?_⟩
  intro input owner h profile policy tr B good hp hChild
  exact hSpec input owner unitScale h profile (profile ∘ owner) policy tr B good
    (unit_pullback profile owner) hp hChild

private theorem relabel_id {n : ℕ} (D : Division n) : Calls.relabel id D = D := by
  rcases D with ⟨m,f⟩
  rfl

private theorem mixAt {n gap littleGap : ℕ} {kind : Kind} {ζ Cq : ℝ}
    (mix : MixFamily kind ζ Cq)
    (route : Calls.RouteInput (Division n × Division n × ℝ) n n → Protocol n)
    (hRoute : Routed (mix.call n).protocol gap route)
    (P Q : Division n) (ratio : ℝ) (profile : Profile n) (policy : CutPolicy n)
    (h : History n) (tr : QueryHistory n) (B : ℝ≥0∞)
    (hNorm : Normalized profile) (hPol : policy.Legal profile)
    (hP : P.Complete) (hQ : Q.Complete) (hPC : P.BoundariesFromCuts h)
    (hQC : Q.BoundariesFromCuts h)
    (h₁ : 0<ratio) (h₂ : ratio<1) (h₃ : ζ≤ratio) (h₄ : ratio≤1-ζ)
    (hPaid : PaidAt ((mix.call n).protocol (P,Q,ratio)) profile littleGap) (hg : littleGap≤gap)
    (hb : ENNReal.ofReal (Cq*(P.1+Q.1))≤B) :
    FiniteCalls.CertifiedAt gap (route ((P,Q,ratio),id,unitScale,h)) profile policy h tr B
      (fun H D => D.Complete ∧ D.1≤7*(P.1+Q.1) ∧
        Mixes kind P Q ratio profile D ∧ D.BoundariesFromCuts H ∧
        ∀ x, h.HasCut x → H.HasCut x) := by
  have hEq : profile ∘ id = profile := rfl
  let good (l : History n) (D : Division n) := D.Complete ∧ D.1≤7*(P.1+Q.1) ∧
    Mixes kind P Q ratio profile D ∧
    ∀ x, InteriorBoundary D x → InteriorBoundary P x ∨ InteriorBoundary Q x ∨ l.HasCut x
  have hChild (pol : CutPolicy n) (hp : pol.Legal (profile ∘ id)) :
      FiniteCalls.CertifiedAt gap ((mix.call n).protocol (P,Q,ratio))
        (profile ∘ id) pol History.empty QueryHistory.empty B good := by
    rw [hEq] at hp ⊢
    exact cert_mono (cert_from_call _ _ _ _ _ hp
      (mix.spec n P Q ratio profile hP hQ hNorm h₁ h₂ h₃ h₄) hPaid) hg hb
      (fun _ _ => id)
  have hc := hRoute (P,Q,ratio) id h profile policy tr B good hPol hChild
  apply cert_mono hc le_rfl le_rfl
  intro H A hRet
  obtain ⟨l,D,rfl,rfl,hd,hi,hm,hh⟩ := hRet
  rw [relabel_id]
  refine ⟨hd,hi,hm,?_,fun x hx => FiniteCalls.lifted_cuts id unitScale h l x (Or.inl hx)⟩
  intro i x hx hx' hf
  rcases hh x ⟨hx,hx',i,hf⟩ with ⟨_,_,j,hj⟩ | ⟨_,_,j,hj⟩ | hc
  · exact FiniteCalls.lifted_cuts id unitScale h l x (Or.inl (hPC j x hx hx' hj))
  · exact FiniteCalls.lifted_cuts id unitScale h l x (Or.inl (hQC j x hx hx' hj))
  · exact FiniteCalls.lifted_cuts id unitScale h l x (Or.inr hc)

private def Observes {n : ℕ} {p : Parameters} {kind : Kind} {Rq Re : ℝ}
    (round : RoundFamily p kind Rq Re) (observe : Observers n) : Prop :=
  ∀ m (input : Weights m) (owner : Agent m → Agent n) (h : History n)
    (profile : Profile m) (policy : CutPolicy m) (seed : Seed)
    (t : ℕ) (l : History m) (D : Division m) (q : ℕ),
    ((round.call m).protocol input).run profile policy seed t = .returned l D q →
    observe m ((input,owner,unitScale,h),Calls.liftHistory unitScale owner h l)=l

private theorem measured_observers {n : ℕ} {p : Parameters} {kind : Kind} {Rq Re : ℝ}
    (round : RoundFamily p kind Rq Re) :
    ∃ observe : Observers n, (∀ m, Measurable (observe m)) ∧ Observes round observe := by
  choose f hf hs using fun m => Calls.routedHistory (n := n)
    (round.call m).protocol (round.call m).measurable_next
  exact ⟨f,hf,fun m input owner h profile policy seed t l D q hr =>
    hs m input owner unitScale h profile policy seed t l D q (fun _ => zero_lt_one) hr⟩

private theorem roundAt {n gap littleGap : ℕ} {p : Parameters} {kind : Kind} {Rq Re : ℝ}
    (round : RoundFamily p kind Rq Re) (rounds : Routes n) (obs : Observers n)
    (hRoute : ∀ m, Routed (round.call m).protocol gap (rounds m)) (hObs : Observes round obs)
    (profile : Profile n) (policy : CutPolicy n) (h : History n) (tr : QueryHistory n)
    (w : Weights n) (a : ℝ) (U : Finset (Agent n))
    (hw : Balanced w a) (hNorm : Normalized profile) (hPol : policy.Legal profile)
    (hsize : η*n≤(U.card:ℝ)) (hgsize : 2*p.g≤U.card) (hU : U.Nonempty)
    (hRq : 0≤Rq) (hRe : 0≤Re) (hg : littleGap≤gap)
    (hPaid : ∀ b, Balanced (activeWeights U w) b →
      PaidAt ((round.call U.card).protocol (activeWeights U w))
        (profile ∘ U.orderEmbOfFin rfl) littleGap) :
    FiniteCalls.CertifiedAt gap (chooseRoute rounds (activeRoster U w) h) profile policy h tr
      (ENNReal.ofReal (roundCharge n Rq)) (fun H D =>
        let x := recoverAmounts round obs U w h H
        RoundRow p kind profile w U (U.filter fun i => x i=0) x D H Re ∧
          ∀ z, h.HasCut z → H.HasCut z) := by
  let m := U.card
  let owner := U.orderEmbOfFin rfl
  let v := activeWeights U w
  obtain ⟨hW,b,hBal⟩ := active_balanced hw hU
  let localProfile : Profile m := profile ∘ owner
  have hN : Normalized localProfile := fun i => hNorm (owner i)
  have hm : (m:ℝ)≤n := by exact_mod_cast (show U.card≤n by
    simpa using Finset.card_le_card (Finset.subset_univ U))
  let good (l : History m) (D : Division m) :=
    let x := round.amounts m (v,l)
    D.Complete ∧ ((D.1:ℝ)≤Re*m ∧ D.BoundariesFromCuts l ∧
      (∀ i, 0≤x i ∧ x i≤v i ∧ ShareAllowed kind (p.γ*mass localProfile D i) (x i)) ∧
      (∑ i,x i)=p.γ ∧ (partSettled Finset.univ v x).card≤6*(m/p.g+1) ∧
      ∀ i∈partSettled Finset.univ v x,x i≤5*v i/8) ∧
    obs m ((v,owner,unitScale,h),Calls.liftHistory unitScale owner h l)=l
  have hChild (pol : CutPolicy m) (hp : pol.Legal localProfile) :
      FiniteCalls.CertifiedAt gap ((round.call m).protocol v) localProfile pol
        History.empty QueryHistory.empty (ENNReal.ofReal (roundCharge n Rq)) good := by
    have he := cert_from_call _ _ _ _ _ hp
      (round.spec m v b localProfile hgsize hBal hN) (hPaid b hBal)
    refine cert_mono ?_ hg (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hm hRq))
      (fun _ _ => id)
    refine ⟨he.1,?_,he.2.2.1,he.2.2.2.1,he.2.2.2.2⟩
    intro seed t l D q hr
    obtain ⟨hc,hs⟩ := he.2.1 seed t l D q hr
    exact ⟨hc,hs,hObs m v owner h localProfile pol seed t l D q hr⟩
  have hc := hRoute m v owner h profile policy tr _ good hPol hChild
  apply cert_mono hc le_rfl le_rfl
  intro H A hRet
  obtain ⟨l,D,rfl,rfl,hd,⟨hI,hB,hS,hT,hFew,hBound⟩,hseen⟩ := hRet
  have hx : recoverAmounts round obs U w h (Calls.liftHistory unitScale owner h l) =
      extendAmounts U (round.amounts m (v,l)) := by
    unfold recoverAmounts
    change extendAmounts U
      (round.amounts m (v,obs m ((v,owner,unitScale,h),Calls.liftHistory unitScale owner h l))) = _
    rw [hseen]
  dsimp only
  rw [hx]
  exact ⟨lifted_round_row p kind profile w U Re hsize hW hRe _ h l D hd hI hB hS hT hFew hBound,
    fun x hx => FiniteCalls.lifted_cuts owner unitScale h l x (Or.inl hx)⟩

private def Answer {n : ℕ} (kind : Kind) (profile : Profile n) (w : Weights n) (E : ℝ)
    (h : History n) (D : Division n) : Prop :=
  D.Complete ∧ (∀ i, ShareAllowed kind (mass profile D i) (w i)) ∧
    (D.1:ℝ)≤E*n ∧ D.BoundariesFromCuts h

private def Ready {n : ℕ} (p : Parameters) (kind : Kind) (profile : Profile n)
    (w : Weights n) (Re E : ℝ) (s : State n) (h : History n) : Prop :=
  let r := s.2.1
  s.1=w ∧ s.2.2.1=h ∧
  match s.2.2.2 with
  | .inl _ => Rows p kind profile w r h Re ∧ keepRounds p r
  | .inr (.inl (j,A)) =>
    Rows p kind profile w r h Re ∧ ¬keepRounds p r ∧ j+1<r.1 ∧
    Portion kind profile h A (recordedSum p w r (j+1)) (settledSum w r (j+1)) ∧
      (A.1:ℝ)≤foldBound Re n j
  | .inr (.inr (.inl A)) =>
    Rows p kind profile w r h Re ∧ ¬keepRounds p r ∧
    Portion kind profile h A (recordedSum p w r r.1) (settledSum w r r.1) ∧
      (A.1:ℝ)≤foldIntervals p Re*n
  | .inr (.inr (.inr (.inl (A,V)))) =>
    Rows p kind profile w r h Re ∧ ¬keepRounds p r ∧
    Portion kind profile h A (recordedSum p w r r.1) (settledSum w r r.1) ∧
      (A.1:ℝ)≤foldIntervals p Re*n ∧
    Portion kind profile h V (∑ i,residual w r i) (residual w r) ∧
      (V.1:ℝ)≤E*(α*n)
  | .inr (.inr (.inr (.inr D))) => Answer kind profile w E h D

private theorem ready_finish {n : ℕ} {p : Parameters} {kind : Kind} {profile : Profile n}
    {w : Weights n} {r : Records n} {h : History n} {Re E : ℝ}
    (hr : Rows p kind profile w r h Re) (hStop : ¬keepRounds p r) (hRe : 0≤Re)
    {A : Division n} {j : ℕ} (hj : j+1≤r.1)
    (hPortion : Portion kind profile h A (recordedSum p w r (j+1)) (settledSum w r (j+1)))
    (hBound : (A.1:ℝ)≤foldBound Re n j) :
    Ready p kind profile w Re E (w,r,h,finishingPhase r j A) h := by
  by_cases hj' : j+1<r.1
  · exact ⟨rfl,rfl,by simpa [finishingPhase,hj',foldPhase] using
      (show Rows p kind profile w r h Re ∧ ¬keepRounds p r ∧ j+1<r.1 ∧
          Portion kind profile h A (recordedSum p w r (j+1)) (settledSum w r (j+1)) ∧
            (A.1:ℝ)≤foldBound Re n j from ⟨hr,hStop,hj',hPortion,hBound⟩)⟩
  · have he : j+1=r.1 := hj.antisymm (Nat.le_of_not_gt hj')
    rw [he] at hPortion
    have hn : j<p.B := by have := hr.2.1; omega
    exact ⟨rfl,rfl,by simpa [finishingPhase,hj',residualPhase] using
      (show Rows p kind profile w r h Re ∧ ¬keepRounds p r ∧
          Portion kind profile h A (recordedSum p w r r.1) (settledSum w r r.1) ∧
            (A.1:ℝ)≤foldIntervals p Re*n from
        ⟨hr,hStop,hPortion,hBound.trans (foldBound_limit p Re hRe n j hn)⟩)⟩

private theorem ζ_pos (p : Parameters) : 0<p.ζ := by
  have hη : 0<η := by norm_num [Upper.Parameters.η]
  apply lt_min
  · positivity [p.gamma_pos]
  · exact pow_pos (by linarith [p.gamma_le_half]) _

private theorem keep_round_size {n : ℕ} {p : Parameters} {r : Records n}
    (hlarge : p.cutoff≤n) (hKeep : keepRounds p r) :
    2*p.g≤r.current.card ∧ r.current.Nonempty := by
  have hη : 0<η := by norm_num [Upper.Parameters.η]
  have hB : 0<p.B := by
    by_contra! hn
    have he : p.B=0 := by omega
    have hp := p.passes
    rw [he] at hp
    norm_num at hp
  have hGr : 0 < p.g := by
    have h := p.groups
    by_contra! hn
    have he : p.g=0 := by omega
    rw [he] at h
    have hp : (0:ℝ)<p.B := by exact_mod_cast hB
    push_cast at h
    linarith
  have hcut := (div_le_iff₀ hη).mp (Nat.le_ceil (2*(p.g:ℝ)/η))
  have hcut' : 2*(p.g:ℝ) ≤ η*(p.cutoff:ℝ) := by simpa [Parameters.cutoff,mul_comm] using hcut
  have htrans := hcut'.trans (mul_le_mul_of_nonneg_left
    (show (p.cutoff:ℝ)≤n by exact_mod_cast hlarge) hη.le)
  have hs : 2*p.g≤r.current.card := by exact_mod_cast htrans.trans hKeep.2
  exact ⟨hs,Finset.card_pos.1 (by omega)⟩

private theorem keep_start {n : ℕ} (p : Parameters) :
    keepRounds p (initialRecords n) := by
  have hB : 0<p.B := by
    by_contra! hn
    have he : p.B=0 := by omega
    have hp := p.passes
    rw [he] at hp
    norm_num at hp
  refine ⟨hB,?_⟩
  have hη : η≤1 := by norm_num [Upper.Parameters.η]
  simpa [initialRecords,Records.current] using mul_le_mul_of_nonneg_right hη
    (Nat.cast_nonneg (α:=ℝ) n)

private theorem credit_round_handoff {n : ℕ} (p : Parameters)
    (cost : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞)
    (w : Weights n) (r : Records n) (h H : History n) (phase : Phase n)
    (r' : Records n) (ht : r.1<p.B) (he : r'.1=r.1+1)
    (hPhase : phase=roundPhase ∨ ∃ A, phase=finishingPhase r' 0 A) :
    rank p (w,r',H,phase)<rank p (w,r,h,roundPhase) ∧
      cost.1+1+credit p cost (w,r',H,phase)≤credit p cost (w,r,h,roundPhase) := by
  have hRank : rank p (w,r',H,phase) ≤ (p.B-r'.1)+(p.B-1)+2 := by
    rcases hPhase with rfl | ⟨A,rfl⟩
    · exact le_rfl
    · exact (rank_finish p w r' H 0 A).trans (by omega)
  have hCred : credit p cost (w,r',H,phase) ≤
      ((p.B-r'.1:ℕ):ℝ≥0∞)*(cost.1+1)+((p.B-1:ℕ):ℝ≥0∞)*(cost.2.1+1)+
        (cost.2.2.1+1)+(cost.2.2.2+1) := by
    rcases hPhase with rfl | ⟨A,rfl⟩
    · exact le_rfl
    · apply (credit_finish p cost w r' H 0 A).trans
      simp only [Nat.sub_zero]
      exact add_le_add (add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl) le_rfl
  constructor
  · change rank p (w,r',H,phase)<(p.B-r.1)+(p.B-1)+2
    omega
  · apply (add_le_add le_rfl hCred).trans
    change _ ≤ ((p.B-r.1:ℕ):ℝ≥0∞)*(cost.1+1)+((p.B-1:ℕ):ℝ≥0∞)*(cost.2.1+1)+
      (cost.2.2.1+1)+(cost.2.2.2+1)
    rw [← reserve_step (cost.1+1) ht,he]
    apply le_of_eq
    ac_rfl

private theorem credit_fold_handoff {n : ℕ} (p : Parameters)
    (cost : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞)
    (w : Weights n) (r : Records n) (h H : History n) (j : ℕ) (A D : Division n)
    (hj : j<p.B-1) :
    rank p (w,r,H,finishingPhase r (j+1) D)<rank p (w,r,h,foldPhase j A) ∧
      cost.2.1+1+credit p cost (w,r,H,finishingPhase r (j+1) D)≤
        credit p cost (w,r,h,foldPhase j A) := by
  constructor
  · have he := rank_finish p w r H (j+1) D
    change rank p (w,r,H,finishingPhase r (j+1) D)<p.B-1-j+2
    omega
  · apply (add_le_add le_rfl (credit_finish p cost w r H (j+1) D)).trans
    change _ ≤ ((p.B-1-j:ℕ):ℝ≥0∞)*(cost.2.1+1)+(cost.2.2.1+1)+(cost.2.2.2+1)
    rw [← reserve_step (cost.2.1+1) hj]
    apply le_of_eq
    ac_rfl

private def Solver {n : ℕ} (kind : Kind) (C E : ℝ)
    (family : ProtocolFamily n (Weights n)) (gap : ℕ) : Prop :=
  ∀ w a, Balanced w a → ∀ profile : Profile n, Normalized profile →
    ∀ policy, policy.Legal profile →
      FiniteCalls.CertifiedAt gap (family.protocol w) profile policy History.empty QueryHistory.empty
        (ENNReal.ofReal (C*n)) (Answer kind profile w E)

private theorem base_solver {n : ℕ} {kind : Kind} {Mq Me C E : ℝ}
    (many : ManyFamily kind Mq Me) (gap : ℕ)
    (hPaid : ∀ w a profile, Balanced w a → Normalized profile →
      PaidAt ((many.call n).protocol w) profile gap)
    (hQ : Mq*(2*(n:ℝ))^3≤C*n) (hE : Me*(2*(n:ℝ))^2≤E*n) :
    Solver kind C E (many.call n) gap := by
  intro w a hw profile hNorm policy hPol
  have ht := cert_from_call _ _ _ _ _ hPol
    (many.spec n w a profile hw hNorm) (hPaid w a profile hw hNorm)
  refine cert_mono ht le_rfl (ENNReal.ofReal_le_ofReal hQ) ?_
  intro h D hgood
  exact ⟨hgood.1,hgood.2.2.1,hgood.2.1.trans hE,hgood.2.2.2⟩

private theorem residual_positive {n : ℕ} {p : Parameters} {w : Weights n} {a : ℝ}
    {r : Records n} (hLB : LedgerBounds r.ledger p w a) :
    0<∑ i,residual w r i := by
  rw [residual_ledger]
  exact (pow_pos (by linarith [p.gamma_le_half] : 0<1-p.γ) _).trans_le hLB.residual_total

private theorem reindexed_balanced {n m : ℕ} (a : ℝ) (r : Weights n)
    (e : Fin m ≃ Copy a r) (ha : 0<a) (hR : 0<∑ i,r i)
    (hs : (∑ j : Copy a r, copyWeight a r j)=1)
    (hBounds : ∀ c : Copy a r, 3*a/(8*(∑ i,r i))≤copyWeight a r c ∧
      copyWeight a r c≤3*a/(4*(∑ i,r i))) :
    ∃ b, Balanced (copyWeight a r ∘ e) b := by
  refine balanced_from_range _ _ (show 0 < 3*a/(8*(∑ i,r i)) by positivity)
    ((e.sum_comp (copyWeight a r)).trans hs) (fun j => ⟨(hBounds (e j)).1,?_⟩)
  have hEq : 2*(3*a/(8*∑ i,r i))=3*a/(4*∑ i,r i) := by ring
  rw [hEq]
  exact (hBounds (e j)).2

private theorem residualAt {n gap : ℕ} {p : Parameters} {kind : Kind} {C E : ℝ}
    (families : ∀ m : ℕ, ProtocolFamily m (Weights m)) (kids : ℕ → ℕ) (children : Routes n)
    (hRoute : ∀ m, Routed (families m).protocol gap (children m))
    (hKids : ∀ m<n, Solver kind C E (families m) (kids m))
    (hGap : ∀ m<n, kids m≤gap) (hC : 0≤C) (hE : 0≤E)
    (μ : Profile n) (policy : CutPolicy n) (hNorm : Normalized μ) (hPol : policy.Legal μ)
    (w : Weights n) (a : ℝ) (r : Records n) (h : History n) (tr : QueryHistory n)
    (hw : Balanced w a) (hn : p.cutoff≤n) (hl : r.ledger.Valid p w)
    (code : Roster n) (e : Agent code.1 ≃ Copy a (residual w r))
    (hOwn : code.2.1=(fun j => (e j).1))
    (hW : code.2.2=copyWeight a (residual w r) ∘ e) :
    FiniteCalls.CertifiedAt gap (chooseRoute children code h) μ policy h tr
      (ENNReal.ofReal (residualCharge n C)) fun H D =>
      Portion kind μ H D (∑ i,residual w r i) (residual w r) ∧ (D.1:ℝ)≤E*(α*n) ∧
        ∀ x, h.HasCut x → H.HasCut x := by
  let m := code.1
  let v := code.2.2
  let own := code.2.1
  let rr := residual w r
  have hLB := ledgerBounds p w a r.ledger hw hn hl
  have hR : 0<∑ i,rr i := residual_positive hLB
  have hh := residualCopyBounds p w a r.ledger hw hn hl
  rw [← residual_ledger] at hh
  obtain ⟨_,hSum,hTotal,hBdd,_,hShrink,hSmall⟩ := hh
  have hCard : m=Fintype.card (Copy a rr) := by simpa [m] using Fintype.card_congr e
  have hm : m<n := hCard.trans_lt hSmall
  have hm' : (m:ℝ)≤α*n := by rw [hCard]; exact hShrink
  have hLoc : Normalized (μ ∘ own) := fun j => hNorm (own j)
  obtain ⟨b,hB⟩ := reindexed_balanced a rr e hw.2.1 hR hTotal hBdd
  have hBal : Balanced v b := by rw [show v=copyWeight a rr ∘ e from hW]; exact hB
  let good := Answer kind (μ ∘ own) v E
  have hcall : ∀ pol, pol.Legal (μ ∘ own) →
      FiniteCalls.CertifiedAt gap ((families m).protocol v) (μ ∘ own) pol
        History.empty QueryHistory.empty (ENNReal.ofReal (residualCharge n C)) good := by
    intro pol hlegal
    exact cert_mono (hKids m hm v b hBal _ hLoc pol hlegal) (hGap m hm)
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hm' hC)) (fun _ _ => id)
  have hc := hRoute m v own h μ policy tr _ good hPol hcall
  refine cert_mono hc le_rfl le_rfl ?_
  intro H A hOut
  obtain ⟨L,D,rfl,rfl,hComp,hFair,hNum,hCut⟩ := hOut
  have he : own = fun j => (e j).1 := hOwn
  refine ⟨?_,hNum.trans (mul_le_mul_of_nonneg_left hm' hE), ?_⟩
  · have hv : v = copyWeight a rr ∘ e := hW
    rw [he,hv] at hFair
    rw [he]
    exact reindexed_residual kind μ a rr e hR hSum h L D hComp hCut hFair
  · exact fun x hx => FiniteCalls.lifted_cuts own unitScale h L x (Or.inl hx)

private theorem node_solver {n : ℕ} (p : Parameters) (kind : Kind) (Rq Re Mq Me Cq : ℝ)
    (hCost : 0≤Rq ∧ 0≤Re ∧ 0≤Mq ∧ 0≤Me ∧ 0≤Cq)
    (round : RoundFamily p kind Rq Re) (many : ManyFamily kind Mq Me)
    (mix : MixFamily kind p.ζ Cq) (paid : PaidComponents p kind Rq Re Mq Me Cq round many mix)
    (hLarge : p.cutoff≤n) (hn : 0<n)
    (families : ∀ m, ProtocolFamily m (Weights m)) (kids : ℕ → ℕ)
    (hKids : let C := solverQueries p (Rq+3) Re Mq Me Cq
      let E := solverIntervals p Re Me
      ∀ m<n, Solver kind C E (families m) (kids m)) :
    let C := solverQueries p (Rq+3) Re Mq Me Cq
    let E := solverIntervals p Re Me
    ∃ (family : ProtocolFamily n (Weights n)),
      Solver kind C E family (nodeGap p Re E n paid.roundGap kids paid.mixGap) := by
  let C := solverQueries p (Rq+3) Re Mq Me Cq
  let E := solverIntervals p Re Me
  let gap := nodeGap p Re E n paid.roundGap kids paid.mixGap
  let default : Agent n := ⟨0,hn⟩
  obtain ⟨pCopy,hCM,hCopy⟩ := measuredCopies (n := n)
  choose rounds hRM hRound using
    fun m => routed (n := n) (round.call m).protocol (round.call m).measurable_next gap
  choose children hKM hChild using
    fun m => routed (n := n) (families m).protocol (families m).measurable_next gap
  obtain ⟨obs,hOM,hObs⟩ := measured_observers (n := n) round
  obtain ⟨mixRoute,hMM,hMix⟩ := routed (n := n) (mix.call n).protocol (mix.call n).measurable_next gap
  let prog := program p kind default round mixRoute hMM pCopy hCM rounds children hRM hKM obs hOM
  obtain ⟨run,hRun,hCompile⟩ := FiniteCalls.compileAt gap prog
  let fuel := p.B+(p.B-1)+2
  let start (w : Weights n) : State n := (w,initialRecords n,History.empty,roundPhase)
  let family : ProtocolFamily n (Weights n) :=
    ⟨fun w => run ((fuel,start w),History.empty),hRun.comp
      (((measurable_const.prodMk (measurable_fst.prodMk measurable_const)).prodMk
        measurable_const).prodMk measurable_snd)⟩
  refine ⟨family,?_⟩
  intro w a hw profile hNorm policy hPol
  have hFit := paddedNodeBudget p Rq Re Mq Me Cq hCost
  have hC : 0≤C := hFit.1
  have hE : 0≤E := hFit.2.1
  have hRq := hCost.1
  have hRe := hCost.2.1
  have hCq := hCost.2.2.2.2
  let pay := amountsBudget p n Rq Re Cq C E
  let inv := Ready p kind profile w Re E
  let fixed := Answer kind profile w E
  have doneGood : ∀ s h D, inv s h → prog.done s=.inr D → fixed h D := by
    rintro ⟨w',r,entry,phase⟩ h D hi hStop
    change w'=w ∧ entry=h ∧ _ at hi
    obtain ⟨heWeight,heEntry,hi⟩ := hi
    subst w'
    subst entry
    rcases phase with _ | _ | _ | _ | A <;>
      simp [prog,program,stopped] at hStop
    subst A
    exact hi
  have hInit : inv (start w) History.empty :=
    ⟨rfl,rfl,rows_start p kind profile w History.empty Re,keep_start p⟩
  have hStep : ∀ s h tr, inv s h → prog.done s=.inl () →
      0<rank p s ∧ bound pay s+1≤credit p pay s ∧
      FiniteCalls.CertifiedAt gap (prog.child (s,h)) profile policy h tr (bound pay s)
        (fun H D =>
          let next := prog.handoff (s,H,D)
          inv next (H.push (.inl (FiniteCalls.padding prog.handoffAgent))) ∧
            rank p next<rank p s ∧ bound pay s+1+credit p pay next≤credit p pay s) := by
    rintro ⟨w',r,entry,phase⟩ h tr hi hNext
    change w'=w ∧ entry=h ∧ _ at hi
    obtain ⟨heWeight,heEntry,hi⟩ := hi
    subst w'
    subst entry
    rcases phase with _ | ⟨j,A⟩ | A | ⟨A,V⟩ | Out
    · obtain ⟨hr,hKeep⟩ := hi
      have ht : r.1<p.B := hKeep.1
      let U := r.current
      obtain ⟨hRoundSize,hU⟩ := keep_round_size hLarge hKeep
      have hSize : U.card≤n := by simpa using Finset.card_le_card (Finset.subset_univ U)
      have hPaid := roundGap_le p Re E n paid.roundGap kids paid.mixGap hSize
      have hnode := roundAt round rounds obs hRound hObs profile policy h tr w a U hw hNorm hPol
        hKeep.2 hRoundSize hU hRq hRe hPaid
        (fun b hb => paid.round_paid _ _ b _ hRoundSize hb (fun i => hNorm (U.orderEmbOfFin rfl i)))
      have hPay0 := (credit_round_handoff p pay w r h h roundPhase (r.record w (emptyDivision n))
        ht rfl (Or.inl rfl)).2
      refine ⟨by simp [rank],(le_add_of_nonneg_right (by positivity)).trans hPay0,?_⟩
      refine cert_mono hnode le_rfl le_rfl ?_
      intro H D hRet
      let x := recoverAmounts round obs U w h H
      let r' := r.record x D
      let H' := paddingHistory default H
      have hOld : ∀ z, h.HasCut z → H'.HasCut z := fun z hz => cut_push (hRet.2 z hz)
      have hRow := hRet.1.extend (fun _ => cut_push (e := .inl (FiniteCalls.padding default)))
      have hRec := rows_record (rows_extend hr hOld) ht hRow
      let next : Phase n := if keepRounds p r' then roundPhase else finishingPhase r' 0 (r'.2.2.2 0)
      have he : prog.handoff ((w,r,h,roundPhase),H,D) = (w,r',H',next) := rfl
      change inv (prog.handoff ((w,r,h,roundPhase),H,D)) H' ∧ _
      rw [he]
      have hN : inv (w,r',H',next) H' := by
        by_cases hK : keepRounds p r'
        · exact ⟨rfl,rfl,by simpa [next,hK,roundPhase] using And.intro hRec hK⟩
        · have hPos : 0<r'.1 := Nat.succ_pos _
          obtain ⟨hP,hInt⟩ := first_portion hRec hPos
          simpa [next,hK] using (ready_finish (E := E) hRec hK hRe hPos hP hInt)
      refine ⟨hN,credit_round_handoff p pay w r h H' next r' ht rfl ?_⟩
      by_cases hK : keepRounds p r'
      · exact Or.inl (ite_eq_left hK)
      · exact Or.inr ⟨_,ite_eq_right hK⟩
    · obtain ⟨hr,hStop,hj,hPort,hInt⟩ := hi
      have hL := valid_ledger hr hStop
      let Q := r.2.2.2 (j+1)
      let ratio := recordedSum p w r (j+1)/recordedSum p w r (j+2)
      obtain ⟨hPos,hLo,hHi⟩ := fold_ratios hw hLarge hL j hj
      have hζ := ζ_pos p
      have hRatio : 0<ratio ∧ ratio<1 :=
        ⟨hζ.trans_le hLo,hHi.trans_lt (sub_lt_self _ hζ)⟩
      have hFin : j<p.B-1 := by have := hr.2.1; omega
      have hRow := hr.2.2 (j+1) hj
      have hSum : ((A.1+Q.1:ℕ):ℝ)≤(foldIntervals p Re+Re)*n := by
        have hB := hInt.trans (foldBound_limit p Re hRe n j (by omega))
        push_cast
        linarith only [hB,hRow.intervals]
      have hGap := mixGap_le p Re E n paid.roundGap kids paid.mixGap
        (intervalCap_le p Re E _ hRe hE (Or.inl hSum))
      have hQ : ENNReal.ofReal (Cq*(A.1+Q.1))≤pay.2.1 := by
        apply ENNReal.ofReal_le_ofReal
        unfold foldCharge
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_add] using hSum) hCq
      have hc := mixAt mix mixRoute hMix A Q ratio profile policy h tr _ hNorm hPol hPort.1
        hRow.complete hPort.2.1 hRow.cuts hRatio.1 hRatio.2 hLo hHi
        (paid.mix_paid n A Q ratio profile hPort.1 hRow.complete hRatio.1 hRatio.2 hLo hHi)
        hGap hQ
      have hPay0 := (credit_fold_handoff p pay w r h h j A (emptyDivision n) hFin).2
      refine ⟨by simp [rank],(le_add_of_nonneg_right (by positivity)).trans hPay0,?_⟩
      refine cert_mono hc le_rfl le_rfl ?_
      intro H D hOut
      let H' := paddingHistory default H
      have hOld : ∀ z, h.HasCut z → H'.HasCut z := fun z hz => cut_push (hOut.2.2.2.2 z hz)
      have hPort' : Portion kind profile H' D (recordedSum p w r (j+2)) (settledSum w r (j+2)) :=
        ⟨hOut.1,cuts_extend (fun _ => cut_push (e := .inl (FiniteCalls.padding default)))
          hOut.2.2.2.1,fold_shares hPort hr hj hPos hOut.2.2.1⟩
      have hRealD : (D.1:ℝ)≤7*((A.1:ℝ)+Q.1) := by exact_mod_cast hOut.2.1
      have hInt' : (D.1:ℝ)≤foldBound Re n (j+1) := hRealD.trans
        ((mul_le_mul_of_nonneg_left (add_le_add hInt hRow.intervals) (by norm_num)).trans
          (foldBound_step Re hRe n j))
      have hNext := ready_finish (E := E) (rows_extend hr hOld) hStop hRe (Nat.succ_le_of_lt (show j+1<r.1 from hj))
        hPort' hInt'
      exact ⟨hNext,credit_fold_handoff p pay w r h H' j A D hFin⟩
    · obtain ⟨hr,hStop,hPort,hInt⟩ := hi
      have hL := valid_ledger hr hStop
      let code := pCopy (minWeight default w,residual w r)
      have he : code = pCopy (a,residual w r) := by dsimp [code]; rw [minWeight_eq default hw]
      have hEq : ∃ e : Agent code.1 ≃ Copy a (residual w r),
          code.2.1=(fun j => (e j).1) ∧ code.2.2=copyWeight a (residual w r) ∘ e := by
        rw [he]
        exact hCopy a (residual w r)
      obtain ⟨e,hOwn,hW⟩ := hEq
      have hc := residualAt families kids children hChild hKids
        (fun _ => childGap_le p Re E n paid.roundGap kids paid.mixGap) hC hE
        profile policy hNorm hPol w a r h tr hw hLarge hL code e hOwn hW
      refine ⟨by simp [rank],le_add_of_nonneg_right (by positivity),?_⟩
      refine cert_mono hc le_rfl le_rfl ?_
      intro H D hOut
      let H' := paddingHistory default H
      have hOld : ∀ z, h.HasCut z → H'.HasCut z := fun z hz => cut_push (hOut.2.2 z hz)
      have hGood : inv (w,r,H',lastPhase A D) H' :=
        ⟨rfl,rfl,rows_extend hr hOld,hStop,portion_extend hOld hPort,hInt,
          portion_extend (fun _ => cut_push (e := .inl (FiniteCalls.padding default))) hOut.1,hOut.2.1⟩
      exact ⟨hGood, by change 1<2; decide,le_rfl⟩
    · obtain ⟨hr,hStop,hP,hIntP,hV,hIntV⟩ := hi
      have hL := valid_ledger hr hStop
      have hLB := ledgerBounds p w a r.ledger hw hLarge hL
      let ratio := 1-∑ i,residual w r i
      have hRat := (mixRatios p w a r.ledger hw hLarge hL).1
      have hRatio : p.ζ≤ratio ∧ ratio≤1-p.ζ := by unfold ratio; rw [residual_ledger]; exact hRat.2
      have hRatio' : 0<ratio ∧ ratio<1 :=
        ⟨hRat.1.trans_le hRatio.1,hRatio.2.trans_lt (sub_lt_self _ hRat.1)⟩
      have hSum : ((A.1+V.1:ℕ):ℝ)≤(foldIntervals p Re+E*α)*n := by
        push_cast
        linarith only [hIntP,hIntV]
      have hGap := mixGap_le p Re E n paid.roundGap kids paid.mixGap
        (intervalCap_le p Re E _ hRe hE (Or.inr hSum))
      have hQ : ENNReal.ofReal (Cq*(A.1+V.1))≤pay.2.2.2 := by
        apply ENNReal.ofReal_le_ofReal
        unfold finalCharge
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_add] using hSum) hCq
      have hc := mixAt mix mixRoute hMix A V ratio profile policy h tr _ hNorm hPol hP.1 hV.1
        hP.2.1 hV.2.1 hRatio'.1 hRatio'.2 hRatio.1 hRatio.2
        (paid.mix_paid n A V ratio profile hP.1 hV.1 hRatio'.1 hRatio'.2 hRatio.1 hRatio.2)
        hGap hQ
      refine ⟨by simp [rank],le_rfl,?_⟩
      refine cert_mono hc le_rfl le_rfl ?_
      intro H D hOut
      let H' := paddingHistory default H
      have hRealD : (D.1:ℝ)≤7*((A.1:ℝ)+V.1) := by exact_mod_cast hOut.2.1
      have hI := (intervalBudget p Re Me hRe hCost.2.2.2.1).2.2.2 n _ _ hIntP hIntV
      have hGood : inv (w,r,H',donePhase D) H' :=
        ⟨rfl,rfl,hOut.1,final_shares hLB hP hV hOut.2.2.1,hRealD.trans hI,
          cuts_extend (fun _ => cut_push (e := .inl (FiniteCalls.padding default))) hOut.2.2.2.1⟩
      refine ⟨hGood, by change 0<1; decide,?_⟩
      change pay.2.2.2+1+0≤pay.2.2.2+1
      simp
    · simp [prog,program,stopped] at hNext
  have hRun := hCompile profile policy hPol inv fixed (rank p) (credit p pay) (bound pay)
    doneGood hStep fuel (start w) History.empty QueryHistory.empty hInit (by simp [rank,start,roundPhase,initialRecords,fuel])
  exact cert_mono hRun le_rfl (node_credit p Rq Re Mq Me Cq hCost hn w) (fun _ _ => id)

private theorem all_solvers (p : Parameters) (kind : Kind) (Rq Re Mq Me Cq : ℝ)
    (hCost : 0≤Rq ∧ 0≤Re ∧ 0≤Mq ∧ 0≤Me ∧ 0≤Cq)
    (round : RoundFamily p kind Rq Re) (many : ManyFamily kind Mq Me)
    (mix : MixFamily kind p.ζ Cq) (paid : PaidComponents p kind Rq Re Mq Me Cq round many mix) :
    let C := solverQueries p (Rq+3) Re Mq Me Cq
    let E := solverIntervals p Re Me
    ∀ n, ∃ (family : ProtocolFamily n (Weights n)) (gap : ℕ), Solver kind C E family gap := by
  let C := solverQueries p (Rq+3) Re Mq Me Cq
  let E := solverIntervals p Re Me
  change ∀ n, ∃ (family : ProtocolFamily n (Weights n)) (gap : ℕ), Solver kind C E family gap
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n≤p.cutoff
    · have hQ := (paddedNodeBudget p Rq Re Mq Me Cq hCost).2.2.2.1 n hn
      have hE := (intervalBudget p Re Me hCost.2.1 hCost.2.2.2.1).2.1 n hn
      have hE' : Me*(2*(n:ℝ))^2≤E*n := by
        calc
          _ = 4*Me*(n:ℝ)^2 := by ring
          _ ≤ _ := hE
      exact ⟨many.call n,paid.manyGap n,base_solver many (paid.manyGap n) (paid.many_paid n) hQ hE'⟩
    · have hBase : p.cutoff<n := Nat.lt_of_not_ge hn
      have hn' : 0<n := (Nat.zero_le _).trans_lt hBase
      choose family gaps hh using fun m : {m : ℕ // m<n} => ih m.val m.property
      let families (m : ℕ) : ProtocolFamily m (Weights m) :=
        if h : m<n then family ⟨m,h⟩ else many.call m
      let kids (m : ℕ) : ℕ := if h : m<n then gaps ⟨m,h⟩ else 0
      have hKids (m : ℕ) (hm : m<n) : Solver kind C E (families m) (kids m) := by
        simpa [families,kids,hm] using hh ⟨m,hm⟩
      obtain ⟨f,hf⟩ := node_solver p kind Rq Re Mq Me Cq hCost round many mix paid hBase.le hn'
        families kids hKids
      exact ⟨f,nodeGap p Re E n paid.roundGap kids paid.mixGap,hf⟩

/-- The weighted solver combines recorded rounds and one strictly smaller roster of residual
copies. The cap can use the paid-progress bound on every tape. -/
theorem weightedRecursion (p : Parameters) (kind : Kind) (Rq Re Mq Me Cq : ℝ)
    (hCost : 0≤Rq ∧ 0≤Re ∧ 0≤Mq ∧ 0≤Me ∧ 0≤Cq)
    (round : RoundFamily p kind Rq Re) (many : ManyFamily kind Mq Me)
    (mix : MixFamily kind p.ζ Cq) (paid : PaidComponents p kind Rq Re Mq Me Cq round many mix) :
    let C := solverQueries p (Rq+3) Re Mq Me Cq
    let E := solverIntervals p Re Me
    0≤C ∧ 0≤E ∧
      ∀ n, ∃ (family : ProtocolFamily n (Weights n)) (gap : ℕ),
        ∀ w a, Balanced w a →
          WeightedSpec kind w (C*n) (E*n) (family.protocol w) ∧
          ∀ profile : Profile n, Normalized profile → PaidAt (family.protocol w) profile gap := by
  have hB := paddedNodeBudget p Rq Re Mq Me Cq hCost
  refine ⟨hB.1,hB.2.1,?_⟩
  intro n
  obtain ⟨family,gap,hs⟩ := all_solvers p kind Rq Re Mq Me Cq hCost round many mix paid n
  exact ⟨family,gap,fun w a hw => certificate_to_weighted _ _ _ _ _ (fun μ policy hN hP => hs w a hw μ hN policy hP)⟩


private theorem equalWeights_balanced (n : ℕ) (hn : 0<n) :
    Balanced (equalWeights n) (1/(n:ℝ)) := by
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  refine ⟨hn,one_div_pos.mpr hp,⟨⟨0,hn⟩,rfl⟩,?_,fun i => ⟨le_rfl,?_⟩⟩
  · simp [equalWeights,Finset.sum_const,nsmul_eq_mul,hp.ne']
  · change 1/(n:ℝ) ≤ 2*(1/(n:ℝ))
    linarith [one_div_pos.mpr hp]

private theorem many_ready (kind : Kind) :
    ∃ (C : ℝ) (family : ManyFamily kind C 1), 0<C ∧
      ∀ n w a profile, Balanced w a → Normalized profile →
        PaidAt ((family.call n).protocol w) profile 4 := by
  obtain ⟨C,hC,⟨F⟩⟩ := WeightedMany.manyFamilyCertified kind
  let family : ManyFamily kind C 1 := ⟨fun n => ⟨F.protocol n,F.measurable_next n⟩, by
    intro n w a profile hb hN policy hP
    obtain ⟨hl,hr,ht,hm,_⟩ := F.spec n w a profile hb hN policy hP
    refine ⟨hl,ht,(charge_eq_expected _ _ _).symm.trans_le hm,?_⟩
    intro seed t h D q hret
    obtain ⟨hc,hi,hS,hB⟩ := hr seed t h D q hret
    refine ⟨hc,by simpa only [one_mul] using hi,?_,hB⟩
    intro i
    have he := hS i
    change ShareAllowed kind (mass profile D i) (w i * (profile i).total) at he
    rw [hN i,mul_one] at he
    exact he⟩
  exact ⟨C,family,hC,fun n w a profile hw hN policy hp =>
    (F.spec n w a profile hw hN policy hp).2.2.2.2⟩

private theorem ζ_le_one (p : Parameters) : p.ζ≤1 := by
  have hη : η ≤ 1 := by norm_num [Upper.Parameters.η]
  have hg : 0≤p.γ := p.gamma_pos.le
  calc
    _ ≤ p.γ*η/2 := min_le_left _ _
    _ ≤ p.γ*1/2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hη hg) (by norm_num)
    _ ≤ 1 := by linarith [p.gamma_le_half]

/-- An observed paid round family gives a capped linear-query protocol on arbitrary profiles. -/
theorem linearUpperOfRounds (p : Parameters) (kind : Kind) (Rq Re : ℝ)
    (hRq : 0≤Rq) (hRe : 0≤Re) (round : RoundFamily p kind Rq Re) (roundGap : ℕ → ℕ)
    (hRoundPaid : ∀ n (w : Weights n) a (profile : Profile n),
      2*p.g≤n → Balanced w a → Normalized profile →
      PaidAt ((round.call n).protocol w) profile (roundGap n)) :
    LinearUpper kind := by
  obtain ⟨Mq,many,hMq,hManyGap⟩ := many_ready kind
  obtain ⟨mixConstant,hMix,_,hMixFamilies⟩ := Combine.combine kind
  have hζ : 0<p.ζ := ζ_pos p
  let Cq := mixConstant*(1+Real.log (1/p.ζ))
  have hCq : 0≤Cq := mul_nonneg hMix.le (by
    have hlog : 0≤Real.log (1/p.ζ) :=
      Real.log_nonneg ((le_div_iff₀ hζ).2 (by simpa using ζ_le_one p))
    linarith)
  obtain ⟨mix,hMixPaid⟩ := hMixFamilies p.ζ hζ
  let paid : PaidComponents p kind Rq Re Mq 1 Cq round many mix :=
    ⟨roundGap,fun _ => 4,fun _ _ => 4,hRoundPaid,hManyGap,hMixPaid⟩
  obtain ⟨hC,hE,hSolvers⟩ := weightedRecursion p kind Rq Re Mq 1 Cq
    ⟨hRq,hRe,hMq.le,by norm_num,hCq⟩ round many mix paid
  choose f gaps hf using hSolvers
  let C := solverQueries p (Rq+3) Re Mq 1 Cq
  let E := solverIntervals p Re 1
  let solver (m : ℕ) : Protocol m := (f m).protocol (equalWeights m)
  have hs (m : ℕ) (hm : 0<m) :
      WeightedSpec kind (equalWeights m) (C*m) (E*m) (solver m) :=
    (hf m (equalWeights m) (1/(m:ℝ)) (equalWeights_balanced m hm)).1
  have hgp (m : ℕ) (hm : 0<m) : ∀ μ : Profile m, Normalized μ →
      PaidAt (solver m) μ (gaps m) :=
    (hf m (equalWeights m) (1/(m:ℝ)) (equalWeights_balanced m hm)).2
  apply RandomizedProportionalCake.Fallback.linearUpperOfAttempts kind (1+⌈C⌉₊) (max 1 ⌈E⌉₊)
  intro n hn
  obtain ⟨pr,_,hr,hCost⟩ := ZeroTotals.zeroTotalsPrefixReady kind C E hC hE solver gaps hs hgp n hn
  exact ⟨pr,(Finset.range (n+1)).sup gaps,hr,hCost⟩

end RandomizedProportionalCake.Upper.WeightedRecursion
