import RandomizedProportionalCake.Upper.BurntProbeBudget
import RandomizedProportionalCake.Upper.BurntTrialFailure
import RandomizedProportionalCake.Upper.BurntTrialModel
import RandomizedProportionalCake.Upper.BurntRoundReplay
import RandomizedProportionalCake.Upper.BurntProbeReplay
import RandomizedProportionalCake.Upper.RoundAcceptance
import RandomizedProportionalCake.Upper.BurntGainAcceptance

set_option autoImplicit false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 1500000
noncomputable section

namespace RandomizedProportionalCake.Upper.BurntRoundAcceptance

open FairDivision.Cake

open Parameters (RoundParameters)
open RoundAcceptance (TrialFamily TrialInput FrameValid FailureEvents)
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical

theorem progress_of_bounded_return {k : ℕ} (F : Protocol k) (profile : Profile k)
    (policy : CutPolicy k) (h : History k) (qh : QueryHistory k) (steps : ℕ)
    (hbounded : ∀ seed, ∃ H q,
      F.runFrom profile policy seed (.running h qh 0) steps = .returned H ⟨0,Fin.elim0⟩ q) :
    Calls.StartProgress F profile policy h qh steps := by
  intro seed t H tr d ht
  obtain ⟨final,q,hf⟩ := hbounded seed
  have hle : t ≤ steps := by
    by_contra! h
    have hreplay := Replay.runFrom_return_absorbing F profile policy seed _ hf h.le
    rw [ht] at hreplay
    cases hreplay
  refine ⟨steps-t,by omega,Or.inr ⟨final,⟨0,Fin.elim0⟩,q,?_⟩⟩
  simpa only [Nat.add_sub_of_le hle] using hf

theorem observationQueries_bound {k m : ℕ} (p : RoundParameters) (hp : p.Valid)
    (hk : 2*p.g ≤ k) (hb : m+1=p.cells k) :
    observationQueries k m (ProbePool.probeCap Parameters.δ k) (RoundAcceptance.repairBudget k) ≤
      RoundAcceptance.trialQueryCoeff*k := by
  have hg := (Parameters.trial_bounds p hp hk).burnt_probe_floor_cap
  have hc : ProbePool.probeCap Parameters.δ k ≤ k := by
    have hR : (↑(ProbePool.probeCap Parameters.δ k) : ℝ) ≤ k := by
      unfold ProbePool.probeCap
      exact (hg.trans (min_le_right _ _)).trans (div_le_self (Nat.cast_nonneg _) (by norm_num))
    exact_mod_cast hR
  have hm : m+1 ≤ k := hb.le.trans (Nat.div_le_self _ _)
  exact (show observationQueries k m (ProbePool.probeCap Parameters.δ k)
      (RoundAcceptance.repairBudget k) ≤
      TrialReplay.goodsObservationQueryCap k m (RoundAcceptance.repairBudget k) by
    unfold observationQueries TrialReplay.goodsObservationQueryCap
    omega).trans (RoundAcceptance.goodsObservationQueryCap_le hm)

/-- Conditional on a reached repaired prefix, use the actual reduced offers and recorded
reply values to find a feasible burnt comparison witness outside one measurable event. -/
theorem fixed_entry_gain {k m : ℕ}
    [MeasurableSpace (Option (Fin (m+1)))] [MeasurableSingletonClass (Option (Fin (m+1)))]
    (p : RoundParameters) (hp : p.Valid) (hk : 2*p.g ≤ k) (hb : m+1 = p.cells k)
    (x : TrialInput k) (hw : TrialTest.WeightsValid x.1 x.2) (profile : Profile k)
    (hn : ∀ i, (profile i).total = 1)
    (cfg : SuggestionSweep.Config k m) (hkind : cfg.kind = .burntCake)
    (hpolicy : cfg.policy.Legal profile) (heval : cfg.eval = TrialReplay.runEval profile)
    (hprob : cfg.p.val = Parameters.K*p.γ) (hsmooth : cfg.s = p.s k)
    (h : History k) (qh : QueryHistory k) (offset : ℕ)
    (S : TrialReplay.RepairData k (m+1)) (hv : S.state.Valid) (r : Agent k)
    (θ : Fin (m+1) → ℝ) :
    let M := TrialReplay.gridMassTable profile cfg.grid hn
    RepairStage.Agrees S.state M r →
    Thresholds.Threshold .burntCake M θ →
    Thresholds.referenceGood .burntCake M θ r →
    ((RepairStage.listed S.state).card : ℝ) ≤ (k : ℝ)/20 →
    (∀ j i, i ∈ S.1 j → M.mass i j ≤ BurntWitness.listCap p x.2 S.1 j) →
    RepairStage.totalDeficit .burntCake S.state ≤ 2*RepairReplay.level .burntCake S.state θ →
    TrialTest.CubicBudget p.C₀ k (BurntWitness.integerCaps p M x.2 S.1) →
    ∃ failure : Set Seed, MeasurableSet failure ∧ seedLaw failure ≤ 1/100 ∧
      ∀ u ∉ failure, RoundAcceptance.Feasible p .burntCake x.1
        (RoundAcceptance.observedAfterFixedSuggestions profile cfg h qh u offset S) := by
  dsimp only
  intro ha hθ href hcount hcap hrepair hbudget
  let M := TrialReplay.gridMassTable profile cfg.grid hn
  let agent := S.unlistedEmbedding
  let L := Thresholds.excess .burntCake M θ r
  let d := BurntGainAcceptance.baseline S.state θ
  let draw (i : Fin S.unlistedRoster.length) (ω : Seed) : Option (Fin (m+1)) :=
    SuggestionSweep.outcomes cfg h qh agent
      (SuggestionSweep.rankBlock ω offset S.unlistedRoster.length) i
  have hcover (i : Agent k) : i ∉ RepairStage.listed S.state ↔ ∃ a, agent a = i := by
    constructor
    · intro hi
      have hall (j : Fin (m+1)) : i ∉ S.1 j :=
        fun hmem => hi (Finset.mem_biUnion.2 ⟨j,Finset.mem_univ _,hmem⟩)
      have hmem : i ∈ S.unlistedRoster := TrialReplay.mem_unlistedRoster.2 hall
      obtain ⟨a,ha⟩ := List.mem_iff_get.mp hmem
      exact ⟨a,ha⟩
    · rintro ⟨a,rfl⟩ hi
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.1 hi
      exact (TrialReplay.mem_unlistedRoster.1 (List.get_mem _ a)) j hj
  have hAgent (i : Fin S.unlistedRoster.length) (j : Fin (m+1)) : agent i ∉ S.1 j :=
    (TrialReplay.mem_unlistedRoster.1 (List.get_mem _ i)) j
  have h20 : (k : ℝ)/20 ≤
      ((Finset.univ.filter fun i => L ≤ Thresholds.excess .burntCake M θ (agent i)).card : ℝ) :=
    RoundAcceptance.referenceGood_roster_count .burntCake M θ r _ agent hcover hcount href
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hd (j : Fin (m+1)) : θ j ≤ d j := le_max_right _ _
  have he : Measurable cfg.eval := heval ▸ Replay.measurable_eval profile
  let _ : IsProbabilityMeasure seedLaw := by unfold seedLaw; infer_instance
  have hprod := RoundAcceptance.physical_suggestions_preserving cfg he profile hn hpolicy
    h qh agent offset
  have hind : (∀ i, MeasurePreserving (draw i) seedLaw (SuggestionSweep.marginal cfg (agent i))) ∧
      ProbabilityTheory.iIndepFun draw seedLaw :=
    RoundAcceptance.independent_product_outputs (fun i => SuggestionSweep.marginal cfg (agent i)) hprod
  have hm (i : Fin S.unlistedRoster.length) : Measurable (draw i) := (hind.1 i).measurable
  have hlaw (i : Fin S.unlistedRoster.length) (j : Fin (m+1)) :
      seedLaw (RetainedGain.fiber (draw i) j) =
        ENNReal.ofReal (Parameters.K*p.γ*((M.mean j+p.s k)/p.Z k)) := by
    have heq : seedLaw (RetainedGain.fiber (draw i) j) = SuggestionSweep.marginal cfg (agent i) {some j} := by
      rw [← (hind.1 i).map_eq,Measure.map_apply (hm i) (measurableSet_singleton _)]
      rfl
    rw [heq,(SuggestionSweep.marginal_singletons cfg (agent i) profile hn hpolicy).2 j,
      SuggestionStage.targetLaw_real,hkind,hprob,hsmooth]
    simp only [CellSampling.normalizer,Parameters.RoundParameters.Z,hb]
    rfl
  let failure : Set Seed :=
    {ω | (∑ j, ∑ i ∈ BurntGainAcceptance.retained p M θ agent draw ω j,
      BurntWitness.shiftGain p M d (agent i) j) < Parameters.K*p.γ*k*L/1280}
  have hFail : MeasurableSet failure ∧ seedLaw failure ≤ 1/100 :=
    BurntGainAcceptance.retained_gain_failure seedLaw hb hp hk hw hθ hd agent draw hm hind.2 hlaw L hL h20
  have hBounds {b : ℕ} (hh : b = p.cells k) (M : Thresholds.MassTable k b)
      (θ d : Fin b → ℝ) (hΘ : Thresholds.Threshold .burntCake M θ) (hD : ∀ j, θ j ≤ d j) :
      (∀ j, θ j ≤ 2*M.mean j) ∧ ∀ i j, 0 ≤ BurntGainLaw.load p M θ i j := by
    subst b
    have hh := BurntGainLaw.burnt_gain_bounds p hp hk M x.1 x.2 hw θ d hΘ hD
    exact ⟨hh.1,fun i j => (hh.2.2.1 i j).2.1⟩
  obtain ⟨hT,hLoad⟩ := hBounds hb M θ d hθ hd
  refine ⟨failure,hFail.1,hFail.2,?_⟩
  intro ω hω
  have hgain : Parameters.K*p.γ*k*L/1280 ≤
      ∑ j, ∑ i ∈ BurntGainAcceptance.retained p M θ agent draw ω j,
        BurntWitness.shiftGain p M d (agent i) j := le_of_not_gt hω
  obtain ⟨hlisted,hoffers⟩ := RoundAcceptance.observedAfterFixedSuggestions_spec
    profile hn cfg heval h qh ω offset S hv r ha
  exact BurntGainAcceptance.feasible_of_recorded_gain p hp hk M S.state hv x.1 x.2 hw θ
    hT r ha hcap hrepair hbudget agent hAgent draw ω _ hlisted hoffers
    (fun i j => hLoad (agent i) j) hgain

open TrialReplay

/-- Relate the paid sweep cap and cheapest retained rows to the bounds used by
the repair and suggestion phases. -/
theorem initial_retained_caps {k b : ℕ} (p : RoundParameters) (hp : p.Valid)
    (hk : 2*p.g ≤ k) (cfg : BurntListStage.Config k) (hδ : cfg.δ = Parameters.δ)
    (hγ : cfg.γ = p.γ) (profile : Profile k) (seed : Seed) (cells : List BurntListStage.Cell)
    (r : Fin b → ℝ) (S : RepairData k b)
    (hS : BurntProbeReplay.Retains r S (BurntListStage.run cfg profile seed cells).lists) :
    ((RepairStage.listed S.state).card : ℝ) ≤ min (Thresholds.δ*k/2) ((k : ℝ)/20) ∧
    ∀ j i, i ∈ S.1 j → S.2.2 j i ≤ BurntWitness.listCap p cfg.a S.1 j := by
  let R := BurntListStage.run cfg profile seed cells
  let available := BurntListStage.roster R.rows
  have allPresent : RepairStage.listed S.state ⊆ available := by
    intro i hi
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨rows,hrows,hroster,_⟩ := hS.2 j
    change i ∈ S.1 j at hj
    rw [hroster,BurntListStage.roster,List.mem_toFinset,List.mem_map] at hj
    obtain ⟨row,hrow,hi⟩ := hj
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨row,R.observed rows (List.mem_of_getElem? hrows) row hrow,hi⟩)
  have listLength : (RepairStage.listed S.state).card ≤ R.rows.length :=
    (Finset.card_le_card allPresent).trans (by simpa [available,BurntListStage.roster] using
      (List.toFinset_card_le (l := R.rows.map fun row => row.1.1)))
  have count : R.rows.length ≤ cfg.cap := (BurntListStage.run_pathwise cfg profile seed cells).1
  have rh : ((RepairStage.listed S.state).card : ℝ) ≤ cfg.cap := by
    exact_mod_cast listLength.trans count
  have cap := (Parameters.trial_bounds p hp hk).burnt_probe_floor_cap
  have hdelta : Thresholds.δ = Parameters.δ := by norm_num [Thresholds.δ,Parameters.δ,Parameters.K]
  refine ⟨rh.trans (by simpa only [BurntListStage.Config.cap,ProbePool.probeCap,hδ,hdelta] using cap),?_⟩
  intro j i hi
  obtain ⟨rows,hrows,hroster,hvalue⟩ := hS.2 j
  have hcheap := R.cheapest_ok rows (List.mem_of_getElem? hrows)
  have hc : (S.1 j).card=rows.length := by
    rw [hroster,BurntListStage.roster,List.toFinset_card_of_nodup hcheap.2.1,List.length_map]
  rw [hroster,BurntListStage.roster,List.mem_toFinset,List.mem_map] at hi
  obtain ⟨row,hrow,rfl⟩ := hi
  rw [hvalue row hrow,BurntWitness.listCap,hc,← hγ]
  exact hcheap.2.2 row hrow


/-- Every successful burnt replacement strictly lowers the entrant's cost
relative to the displaced row. -/
theorem ideal_preserves_ceiling {k b T : ℕ} (profile : Profile k) (G : Grid b)
    (ranks : Fin T → Point × Point) (S : RepairStage.State k b) (cap : Fin b → ℝ)
    (hcap : ∀ j i, i ∈ S.lists j → S.mass j i ≤ cap j) (t : ℕ) :
    let out := repairIdeal .burntCake profile G ranks S t
    ∀ j i, i ∈ out.lists j → out.mass j i ≤ cap j := by
  induction t with
  | zero => exact hcap
  | succ t ih =>
    let pre := repairIdeal .burntCake profile G ranks S t
    by_cases fit : t < T
    · let rank := ranks ⟨t,fit⟩
      change ∀ j i, i ∈ (if h : t < T then _ else pre).lists j →
        (if h : t < T then _ else pre).mass j i ≤ cap j
      simp only [dite_eq_left fit]
      change ∀ j i, i ∈ (RepairStage.attempt .burntCake pre G rank.1 rank.2
        (runEval profile)).next.lists j → _
      unfold RepairStage.attempt
      cases ho : RepairStage.chooseOffer .burntCake pre rank.1 rank.2 with
      | none => exact ih
      | some o =>
        let reply := runEval profile (RepairStage.evalFor G o)
        change ∀ j i, i ∈ (RepairStage.finish .burntCake pre o reply).lists j →
          (RepairStage.finish .burntCake pre o reply).mass j i ≤ cap j
        unfold RepairStage.finish
        cases hv : RepairStage.victim .burntCake pre o reply with
        | none => exact ih
        | some old =>
          change ∀ j i, i ∈ (RepairStage.replace pre o old reply).lists j →
            (RepairStage.replace pre o old reply).mass j i ≤ cap j
          have hist := RepairStage.victim_spec hv
          have hSmall : reply ≤ cap o.cell :=
            (neg_lt_neg_iff.mp (show -pre.mass o.cell old < -reply from hist.2.2)).le.trans
              (ih o.cell old (RepairStage.worst_spec hist.1).1)
          intro j i hi
          by_cases he : j = o.cell
          · subst j
            rw [RepairStage.replace_lists_at] at hi
            rcases Finset.mem_insert.mp hi with hnew|hkeep
            · subst i
              simpa [RepairStage.replace] using hSmall
            · have hm := (Finset.mem_erase.mp hkeep).2
              have hn : i ≠ o.agent := by
                intro he
                apply (Finset.mem_sdiff.mp hist.2.1).2
                exact Finset.mem_biUnion.mpr ⟨o.cell,Finset.mem_univ _,he ▸ hm⟩
              simpa [RepairStage.replace,hn] using ih o.cell i hm
          · have hm : i ∈ pre.lists j := by simpa [RepairStage.replace,he] using hi
            simpa [RepairStage.replace,he] using ih j i hm
    · simpa [repairIdeal,fit] using ih

/-- The reduced offer configuration used by the physical burnt trial. -/
def suggestionsConfig {k m : ℕ} (p : RoundParameters) (hp : p.Valid) (hk : 2*p.g≤k)
    (hk₀ : 0 < k) (profile : Profile k) (policy : CutPolicy k) (raw : Fin m → Point) :
    SuggestionSweep.Config k m :=
  ⟨hk₀,.burntCake,raw,policy,runEval profile,RoundAcceptance.goodsParticipation p hp hk,
    p.s k,RoundAcceptance.goodsSmoothNonneg k p hp⟩

/-- Two actual suggestion entries agree if they consumed the same prefix. -/
theorem reached_same_prefix {k m : ℕ} (cfg : BurntListStage.Config k)
    (prob coin : Point) (T : ℕ) (profile : Profile k) (hn : ∀ i, (profile i).total=1)
    (policy : CutPolicy k) (h : History k) (qh : QueryHistory k) {u v : Seed}
    {Hu Hv : History k} (U V : BurntReached k m)
    (hgu : GridStage.GoodRaw (GridStage.trace cfg.agents_pos policy h qh m
      (GridStage.rankBlock u 0 m)).raw)
    (hgv : GridStage.GoodRaw (GridStage.trace cfg.agents_pos policy h qh m
      (GridStage.rankBlock v 0 m)).raw)
    (hu : U.Valid cfg prob coin T profile hn policy u h qh 0 Hu hgu)
    (hv : V.Valid cfg prob coin T profile hn policy v h qh 0 Hv hgv)
    (hprefix : Replay.seedPrefix (2*m+1+cfg.cap+2*T) u =
      Replay.seedPrefix (2*m+1+cfg.cap+2*T) v) :
    (GridStage.trace cfg.agents_pos policy h qh m (GridStage.rankBlock u 0 m)).raw =
      (GridStage.trace cfg.agents_pos policy h qh m (GridStage.rankBlock v 0 m)).raw ∧
    U.readyAt = V.readyAt ∧ U.repaired = V.repaired := by
  simp only [BurntReached.Valid,Nat.zero_add] at hu hv
  obtain ⟨_,_,_,_,_,lu,ldu,ru,rdu,iu,_,_,_,_,_,du⟩ := hu
  obtain ⟨_,_,_,_,_,lv,ldv,rv,rdv,iv,_,_,_,_,_,dv⟩ := hv
  let prog := burntObservation cfg prob coin cfg.a m h.1 T
  let first := 2*m+1+cfg.cap
  let last := first+2*T
  have parsePrefix (n : ℕ) (hn : n ≤ last) : Replay.seedPrefix n u = Replay.seedPrefix n v := by
    funext i
    exact congrFun hprefix ⟨i.val,i.isLt.trans_le hn⟩
  have blockEq (d n : ℕ) (hb : d+2*n ≤ last) :
      GridStage.rankBlock u d n = GridStage.rankBlock v d n := by
    funext i
    apply Prod.ext
    · exact congrFun hprefix ⟨d+2*i.val,by have := i.isLt; omega⟩
    · exact congrFun hprefix ⟨d+2*i.val+1,by have := i.isLt; omega⟩
  have hGrid := blockEq 0 m (by unfold last first; omega)
  have hRaw : (GridStage.trace cfg.agents_pos policy h qh m (GridStage.rankBlock u 0 m)).raw =
      (GridStage.trace cfg.agents_pos policy h qh m (GridStage.rankBlock v 0 m)).raw :=
    congrArg (fun r => (GridStage.trace cfg.agents_pos policy h qh m r).raw) hGrid
  have lsame := runFrom_running_prefix prog profile policy (.running h qh 0)
    lu (parsePrefix first (Nat.le_add_right _ _))
  have ls := unique_preDraw_mark prog profile policy v (.running h qh 0) first lsame lv ldu ldv
  have readEq := congrArg (burntProbeAt cfg cfg.a m h.1) ls.2.1
  rw [du,dv] at readEq
  have hInitial : U.initial = V.initial := (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj readEq))).2
  have rsame := runFrom_running_prefix prog profile policy (.running h qh 0) ru hprefix
  have rs := unique_preDraw_mark prog profile policy v (.running h qh 0) last rsame rv rdu rdv
  refine ⟨hRaw,Prod.ext rs.2.1 rs.2.2,?_⟩
  have hRepair : U.repaired.state = V.repaired.state := by
    rw [iu,iv,hRaw,blockEq first T le_rfl,hInitial]
  have hf := RepairStage.State.mk.inj hRepair
  exact Prod.ext hf.1 (Prod.ext hf.2.1 hf.2.2)


/-- The real terminal roster is the recorded result of the fixed-entry
suggestion law, with all of its previous public query information. -/
theorem reached_observation {k m : ℕ} (p : RoundParameters) (hp : p.Valid) (hk : 2*p.g≤k)
    (cfg : BurntListStage.Config k) (T : ℕ) (profile : Profile k)
    (hn : ∀ i, (profile i).total=1) (policy : CutPolicy k) (u : Seed)
    (h : History k) (qh : QueryHistory k) (H : History k) (E : BurntReached k m)
    (hg : GridStage.GoodRaw (GridStage.trace cfg.agents_pos policy h qh m
      (GridStage.rankBlock u 0 m)).raw)
    (he : E.Valid cfg (RoundAcceptance.goodsParticipation p hp hk)
      (RoundAcceptance.goodsCoin k m p hp) T profile hn policy u h qh 0 H hg) :
    let raw := (GridStage.trace cfg.agents_pos policy h qh m (GridStage.rankBlock u 0 m)).raw
    let sc := suggestionsConfig p hp hk cfg.agents_pos profile policy raw
    RoundAcceptance.readRoster (burntCandidate cfg sc.p (RoundAcceptance.goodsCoin k m p hp)
      cfg.a m h.1 T H) = RoundAcceptance.observedAfterFixedSuggestions profile sc E.readyAt.1
      E.readyAt.2 u (2*m+1+cfg.cap+2*T) E.repaired := by
  dsimp only
  simp only [BurntReached.Valid,Nat.zero_add] at he
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hEnd,_,hCandidate,_,_⟩ := he
  unfold RoundAcceptance.observedAfterFixedSuggestions
  change RoundAcceptance.readRoster
      (burntCandidate cfg (RoundAcceptance.goodsParticipation p hp hk)
        (RoundAcceptance.goodsCoin k m p hp) cfg.a m h.1 T H) = _
  congr 1
  funext i
  rw [hCandidate i,hEnd]
  rfl


/-- The list bill is preserved by physical repair, and recorded entries are truthful. -/
theorem reached_truth {k m : ℕ} (p : RoundParameters) (hp : p.Valid) (hk : 2*p.g≤k)
    (cfg : BurntListStage.Config k) (hγ : cfg.γ=p.γ) (hδ : cfg.δ=Parameters.δ)
    (prob coin : Point) (T : ℕ) (profile : Profile k) (hn : ∀ i, (profile i).total=1)
    (policy : CutPolicy k) (u : Seed) (h : History k) (qh : QueryHistory k) (H : History k)
    (E : BurntReached k m)
    (hg : GridStage.GoodRaw (GridStage.trace cfg.agents_pos policy h qh m
      (GridStage.rankBlock u 0 m)).raw)
    (he : E.Valid cfg prob coin T profile hn policy u h qh 0 H hg) :
    let raw := (GridStage.trace cfg.agents_pos policy h qh m (GridStage.rankBlock u 0 m)).raw
    let M := gridMassTable profile raw hn
    let ag := referenceAgent cfg.agents_pos (u (2*m))
    E.initial.state.Valid ∧ RepairStage.Agrees E.initial.state M ag ∧
    ((RepairStage.listed E.initial.state).card : ℝ) ≤ Thresholds.δ*k/2 ∧
    E.repaired.state.Valid ∧ RepairStage.Agrees E.repaired.state M ag ∧
    ((RepairStage.listed E.repaired.state).card : ℝ) ≤ (k:ℝ)/20 ∧
    (∀ j i, i ∈ E.repaired.1 j → M.mass i j ≤ BurntWitness.listCap p cfg.a E.repaired.1 j) ∧
    BurntWitness.integerCaps p M cfg.a E.repaired.1 =
      BurntWitness.integerCaps p M cfg.a E.initial.1 := by
  dsimp only
  simp only [BurntReached.Valid,Nat.zero_add] at he
  obtain ⟨_,hListed,_,hRetains,_,_,_,_,_,hIdeal,hRepair,_,_,_,_,_⟩ := he
  let raw := (GridStage.trace cfg.agents_pos policy h qh m (GridStage.rankBlock u 0 m)).raw
  let M := gridMassTable profile raw hn
  let ag := referenceAgent cfg.agents_pos (u (2*m))
  let G := GridCells.grid raw
  let mono := (GridCells.strictMono_grid raw hg.1 hg.2).monotone
  let tr := GridStage.trace cfg.agents_pos policy h qh m (GridStage.rankBlock u 0 m)
  let ref := evalBlock profile (referenceRequests G cfg.agents_pos (u (2*m)))
    (referenceStart (tr.history,tr.transcript) (u (2*m))) (m+1)
  let pre := fixedDrawHistory ref.1 u (2*m+1) cfg.cap
  have truth := BurntProbeReplay.retained_state_recorded cfg profile (Replay.seedTail (2*m+1) u)
    G mono M ag (M.mass ag) (fun _ => rfl) (gridMassTable_eval profile raw hn) (pre,ref.2)
    E.initial hRetains
  have recorded : E.initial.Recorded G pre.1 E.listedAt.1 := by
    rw [hListed]
    exact truth.2.2
  obtain ⟨valid,agree,count⟩ := hRepair truth.1 truth.2.1 recorded
  have bounds := initial_retained_caps p hp hk cfg hδ hγ profile (Replay.seedTail (2*m+1) u)
    (BurntProbeReplay.cells G mono) (M.mass ag) E.initial hRetains
  have cardSum (S : RepairStage.State k (m+1)) (ok : S.Valid) :
      (RepairStage.listed S).card = ∑ j, (S.lists j).card := by
    unfold RepairStage.listed
    exact Finset.card_biUnion (fun j _ j' _ hne => ok.2 j j' hne)
  have cardEq : (RepairStage.listed E.repaired.state).card =
      (RepairStage.listed E.initial.state).card := by
    rw [cardSum _ valid,cardSum _ truth.1]
    exact Finset.sum_congr rfl fun j _ => count j
  have hr : ∀ j i, i ∈ E.repaired.1 j →
      E.repaired.2.2 j i ≤ BurntWitness.listCap p cfg.a E.initial.1 j := by
    change ∀ j i, i ∈ E.repaired.state.lists j →
      E.repaired.state.mass j i ≤ BurntWitness.listCap p cfg.a E.initial.1 j
    rw [hIdeal]
    exact ideal_preserves_ceiling profile G _ E.initial.state _ bounds.2 T
  refine ⟨truth.1,truth.2.1,bounds.1.trans (min_le_left _ _),valid,agree,
    by rw [cardEq]; exact bounds.1.trans (min_le_right _ _),?_,
    BurntGainAcceptance.integerCaps_eq_of_counts p M cfg.a _ _ count⟩
  intro j i hi
  rw [← agree.2 j i hi]
  change E.repaired.2.2 j i ≤ BurntWitness.listCap p cfg.a E.repaired.1 j
  rw [BurntWitness.listCap,count j]
  exact hr j i hi

/-- Inputs to the fresh gain argument at a physical post-repair mark. -/
def GainReady {k b : ℕ} (p : RoundParameters) (M : Thresholds.MassTable k b)
    (a : ℝ) (r : Agent k) (θ : Fin b → ℝ) (S : RepairData k b) : Prop :=
  Thresholds.referenceGood .burntCake M θ r ∧
  RepairStage.totalDeficit .burntCake S.state ≤ 2*RepairReplay.level .burntCake S.state θ ∧
  TrialTest.CubicBudget p.C₀ k (BurntWitness.integerCaps p M a S.1)

/-- Integrate the fixed reached repaired-state gain estimate on the exact
fresh suffix of the measured rejection event. -/
theorem measured_gain_rejection {k m : ℕ} (p : RoundParameters) (hp : p.Valid)
    (hk : 2*p.g≤k) (hb : m+1=p.cells k)
    (baseCfg : BurntListStage.Config k) (hδ : baseCfg.δ=Parameters.δ) (hγ : baseCfg.γ=p.γ)
    (x : TrialInput k) (hw : TrialTest.WeightsValid x.1 x.2) (profile : Profile k)
    (hn : ∀ i, (profile i).total=1) (policy : CutPolicy k) (hl : policy.Legal profile)
    (h : History k) (qh : QueryHistory k) (T : ℕ) (active : Set Seed) (hA : MeasurableSet active) :
    let cfg := { baseCfg with a := x.2 }
    let prob := RoundAcceptance.goodsParticipation p hp hk
    let coin := RoundAcceptance.goodsCoin k m p hp
    let steps := observationSteps k m cfg.cap T
    let F := BurntTrialModel.burntTrialFamily p baseCfg prob coin m T steps steps
    let raw (u : Seed) := (GridStage.trace cfg.agents_pos policy h qh m (GridStage.rankBlock u 0 m)).raw
    let M (u : Seed) := gridMassTable profile (raw u) hn
    let r (u : Seed) := referenceAgent cfg.agents_pos (u (2*m))
    let θ (u : Seed) := RoundAcceptance.thresholdCode cfg.agents_pos .burntCake (M u)
    MeasurableSet (F.acceptedTapes x profile policy h qh) →
    (∀ u ∈ active, ∃ (H : History k) (q : ℕ) (hg : GridStage.GoodRaw (raw u)) (E : BurntReached k m),
      (F.protocol (x,h)).runFrom profile policy u (.running h qh 0) F.steps =
        .returned H ⟨0,Fin.elim0⟩ q ∧
      observedGridCuts m h.1 H = raw u ∧ E.Valid cfg prob coin T profile hn policy u h qh 0 H hg ∧
      GainReady p (M u) x.2 (r u) (θ u) E.repaired) →
    seedLaw (active \ F.acceptedTapes x profile policy h qh) ≤ 1/100 := by
  dsimp only
  intro hacc qualified
  let _ : MeasurableSpace (Option (Fin (m+1))) := ⊤
  let _ : DiscreteMeasurableSpace (Option (Fin (m+1))) := inferInstanceAs
    (@DiscreteMeasurableSpace (Option (Fin (m+1))) ⊤)
  let cfg := { baseCfg with a := x.2 }
  let prob := RoundAcceptance.goodsParticipation p hp hk
  let coin := RoundAcceptance.goodsCoin k m p hp
  let steps := observationSteps k m cfg.cap T
  let F := BurntTrialModel.burntTrialFamily p baseCfg prob coin m T steps steps
  let last := 2*m+1+cfg.cap+2*T
  let raw (u : Seed) := (GridStage.trace cfg.agents_pos policy h qh m (GridStage.rankBlock u 0 m)).raw
  let M (u : Seed) := gridMassTable profile (raw u) hn
  let r (u : Seed) := referenceAgent cfg.agents_pos (u (2*m))
  let θ (u : Seed) := RoundAcceptance.thresholdCode cfg.agents_pos .burntCake (M u)
  let A := active \ F.acceptedTapes x profile policy h qh
  change seedLaw A ≤ 1/100
  apply PrefixLaws.seedLaw_le_of_sections last A (hA.diff hacc)
  intro pre
  let tails : Set Seed := {v | PrefixLaws.joinSeed (pre,v) ∈ A}
  change seedLaw tails ≤ 1/100
  by_cases hnSec : tails.Nonempty
  · obtain ⟨a₀,ha₀⟩ := hnSec
    let u₀ := PrefixLaws.joinSeed (pre,a₀)
    obtain ⟨H₀,q₀,hg₀,E₀,_,_,hE₀,hgood₀⟩ := qualified u₀ ha₀.1
    change GainReady p (M u₀) x.2 (r u₀) (θ u₀) E₀.repaired at hgood₀
    let sc := suggestionsConfig p hp hk cfg.agents_pos profile policy (raw u₀)
    have htruth := reached_truth p hp hk cfg hγ hδ prob coin T profile hn policy u₀
      h qh H₀ E₀ hg₀ hE₀
    obtain ⟨_,_,_,hv,ha,hcard,hcap,_⟩ := htruth
    obtain ⟨failure,_,hfail,hFeasible⟩ := fixed_entry_gain p hp hk hb x hw profile hn sc
      rfl hl rfl rfl rfl E₀.readyAt.1 E₀.readyAt.2 0 E₀.repaired hv (r u₀) (θ u₀)
      ha (RoundAcceptance.thresholdCode_threshold cfg.agents_pos .burntCake (M u₀))
      hgood₀.1 hcard hcap hgood₀.2.1 hgood₀.2.2
    refine (measure_mono ?_).trans hfail
    intro v hv
    let u := PrefixLaws.joinSeed (pre,v)
    obtain ⟨H,q,hg,E,hH,hRaw,hE,_⟩ := qualified u hv.1
    have hpref : Replay.seedPrefix last u = Replay.seedPrefix last u₀ := by simp [u,u₀]
    obtain ⟨hsameRaw,hsameReady,hsameData⟩ := reached_same_prefix cfg prob coin T profile hn policy h qh
      E E₀ hg hg₀ hE hE₀ hpref
    have hread := reached_observation p hp hk cfg T profile hn policy u h qh H E hg hE
    change RoundAcceptance.readRoster (burntCandidate cfg prob coin x.2 m h.1 T H) =
      RoundAcceptance.observedAfterFixedSuggestions profile
        (suggestionsConfig p hp hk cfg.agents_pos profile policy (raw u))
        E.readyAt.1 E.readyAt.2 u last E.repaired at hread
    change raw u = raw u₀ at hsameRaw
    rw [hsameRaw,hsameReady,hsameData] at hread
    have translate : (burntCandidate baseCfg prob coin x.2 m h.1 T H) =
        burntCandidate cfg prob coin x.2 m h.1 T H := by
      funext i
      exact (BurntTrialModel.burntCandidate_setA baseCfg prob coin x.2 x.2 m h.1 T H i).symm
    have hProbe : burntProbeAt baseCfg x.2 m h.1 H = .inr (.inr (E.spent,E.initial)) := by
      rw [← BurntTrialModel.burntProbeAt_setA baseCfg x.2 x.2]
      exact hE.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_contra notFailure
    have hFinal : RoundAcceptance.Feasible p .burntCake x.1
        (RoundAcceptance.readRoster (burntCandidate baseCfg prob coin x.2 m h.1 T H)) := by
      rw [translate,hread]
      rw [RoundAcceptance.observedAfterFixedSuggestions_joinSeed profile sc E₀.readyAt.1
        E₀.readyAt.2 pre v E₀.repaired]
      exact hFeasible v notFailure
    obtain ⟨w,hW⟩ := BurntTrialModel.burntTrialDecode_accepts_if_Feasible p hp baseCfg prob coin T
      x hw h H (hRaw.symm ▸ hg) E.spent E.initial hProbe hFinal
    exact hv.2 ⟨H,q,w,hH,hW⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hnSec,measure_empty]
    positivity

/-- Physical burnt returns are truthful on every tape and every legal history,
including the tapes rejected by the measured test. -/
theorem model_pathwise {k m : ℕ} (p : RoundParameters) (hp : p.Valid) (hk : 2*p.g≤k)
    (baseCfg : BurntListStage.Config k) (hδ : baseCfg.δ=Parameters.δ) (hγ : baseCfg.γ=p.γ)
    (hm : 0 < m) (_hb : m+1=p.cells k) (T : ℕ) (hT : 0<T)
    (hbudget : observationQueries k m baseCfg.cap T ≤ RoundAcceptance.trialQueryCoeff*k)
    (x : TrialInput k) (hw : TrialTest.WeightsValid x.1 x.2)
    (profile : Profile k) (hn : ∀ i, (profile i).total=1)
    (policy : CutPolicy k) (h : History k) (qh : QueryHistory k) :
    let prob := RoundAcceptance.goodsParticipation p hp hk
    let coin := RoundAcceptance.goodsCoin k m p hp
    let steps := observationSteps k m baseCfg.cap T
    let F := BurntTrialModel.burntTrialFamily p baseCfg prob coin m T steps steps
    FiniteCalls.AtStartLegal (F.protocol (x,h)) profile policy h qh ∧
    Calls.StartProgress (F.protocol (x,h)) profile policy h qh F.gap ∧
    (∀ u, ∃ H q,
      (F.protocol (x,h)).runFrom profile policy u (.running h qh 0) F.steps =
        .returned H ⟨0,Fin.elim0⟩ q ∧
      qh.1 < q ∧ q ≤ qh.1+RoundAcceptance.trialQueryCoeff*k ∧
      ∀ A, F.decode ((x,h),H) = .inr A → FrameValid p .burntCake x profile H A) ∧
    MeasurableSet (F.acceptedTapes x profile policy h qh) := by
  dsimp only
  let cfg := { baseCfg with a := x.2 }
  let prob := RoundAcceptance.goodsParticipation p hp hk
  let coin := RoundAcceptance.goodsCoin k m p hp
  let steps := observationSteps k m baseCfg.cap T
  let F := BurntTrialModel.burntTrialFamily p baseCfg prob coin m T steps steps
  let raw (u : Seed) := (GridStage.trace cfg.agents_pos policy h qh m (GridStage.rankBlock u 0 m)).raw
  let M (u : Seed) := gridMassTable profile (raw u) hn
  let r (u : Seed) := referenceAgent cfg.agents_pos (u (2*m))
  have hProg : F.protocol (x,h) = burntObservation cfg prob coin cfg.a m h.1 T :=
    BurntTrialModel.burntTrialFamily_protocol p baseCfg prob coin m T steps steps x h
  have hret (u : Seed) := burntObservation_bounded_return_stages cfg prob coin T hm hT
    profile hn policy u h qh 0
  have returns : ∀ u, ∃ H q,
      (F.protocol (x,h)).runFrom profile policy u (.running h qh 0) F.steps =
        .returned H ⟨0,Fin.elim0⟩ q := by
    intro u
    obtain ⟨H,q,hH,_,_,_,_⟩ := hret u
    exact ⟨H,q,hProg.symm ▸ hH⟩
  have hLegal : FiniteCalls.AtStartLegal (F.protocol (x,h)) profile policy h qh := by
    intro u t H Q d _
    rw [hProg]
    exact burntTrialNext_legal cfg prob coin cfg.a m h.1 T profile hn H
  have hProgress : Calls.StartProgress (F.protocol (x,h)) profile policy h qh F.gap :=
    progress_of_bounded_return (F.protocol (x,h)) profile policy h qh steps returns
  refine ⟨hLegal,hProgress,?_,F.measurableSet_acceptedTapes x profile policy h qh returns⟩
  intro u
  obtain ⟨H,q,hH,hpos,hcap,hraw,hstages⟩ := hret u
  refine ⟨H,q,hProg.symm ▸ hH,hpos,hcap.trans (Nat.add_le_add_left hbudget _),?_⟩
  intro A hA
  by_cases good : GridStage.GoodRaw (raw u)
  · let result := BurntListStage.run cfg profile (Replay.seedTail (2*m+1) u)
      (BurntProbeReplay.cells (GridCells.grid (raw u))
        (GridCells.strictMono_grid (raw u) good.1 good.2).monotone)
    have mark : if result.stopped then burntProbeAt cfg x.2 m h.1 H = .inl ()
        else ∃ E : BurntReached k m, E.Valid cfg prob coin T profile hn policy u h qh 0 H good := by
      simpa only [Nat.zero_add] using hstages good
    by_cases blocked : result.stopped = true
    · rw [ite_eq_left blocked] at mark
      have hblocked := mark
      have hBlockedBase : burntProbeAt baseCfg x.2 m h.1 H = .inl () :=
        (BurntTrialModel.burntProbeAt_setA baseCfg x.2 x.2 m h.1 H).symm.trans hblocked
      have hreject := BurntTrialModel.burntTrialDecode_rejects_of_blocked p baseCfg prob coin m T
        ((x,h),H) (by change BurntTrialModel.probeSucceeded (burntProbeAt baseCfg x.2 m h.1 H) = false
                      rw [hBlockedBase]; rfl)
      change BurntTrialModel.burntTrialDecode p baseCfg prob coin m T ((x,h),H) = .inr A at hA
      rw [hreject] at hA
      cases hA
    · rw [ite_eq_right blocked] at mark
      obtain ⟨E,hE⟩ := mark
      obtain ⟨_,_,_,hv,ha,_,_,_⟩ := reached_truth p hp hk cfg hγ hδ prob coin T
        profile hn policy u h qh H E good hE
      have hc := hE.2.2.2.2.1
      let sc := suggestionsConfig p hp hk cfg.agents_pos profile policy (raw u)
      have hR := reached_observation p hp hk cfg T profile hn policy u h qh H E good hE
      change RoundAcceptance.readRoster (burntCandidate cfg prob coin x.2 m h.1 T H) =
          RoundAcceptance.observedAfterFixedSuggestions profile sc E.readyAt.1 E.readyAt.2 u
            (2*m+1+cfg.cap+2*T) E.repaired at hR
      have hTruth := RoundAcceptance.observedAfterFixedSuggestions_truth profile hn sc rfl
        E.readyAt.1 E.readyAt.2 u (2*m+1+cfg.cap+2*T) E.repaired hv (r u) ha
      have rosterBase : burntCandidate baseCfg prob coin x.2 m h.1 T H =
          burntCandidate cfg prob coin x.2 m h.1 T H := by
        funext i
        exact (BurntTrialModel.burntCandidate_setA baseCfg prob coin x.2 x.2 m h.1 T H i).symm
      exact BurntTrialModel.burntTrialDecode_frame_valid p hp baseCfg prob coin T x hw profile hn h H
        (raw u) hraw hc (by rw [rosterBase,hR]; exact hTruth) A hA
  · change (if GridStage.GoodRaw (observedGridCuts m h.1 H) ∧
          BurntTrialModel.probeSucceeded (burntProbeAt baseCfg x.2 m h.1 H) = true then
        RoundAcceptance.decodeFrame p .burntCake x.1 (GridCells.grid (observedGridCuts m h.1 H))
          (burntCandidate baseCfg prob coin x.2 m h.1 T H) else .inl ()) = .inr A at hA
    rw [hraw] at hA
    rw [ite_eq_right (fun ht => good ht.1)] at hA
    cases hA

/-- All draws and paid queries are those of the actual bounded burnt trial. -/
theorem certified_burnt_trials (p : RoundParameters) (hp : p.Valid) :
    ∃ queryCoef : ℕ, ∀ k : ℕ, 2*p.g ≤ k →
      ∃ F : TrialFamily k (p.cells k), F.Certified p .burntCake queryCoef := by
  refine ⟨RoundAcceptance.trialQueryCoeff,?_⟩
  intro k hk
  let m := p.cells k-1
  have hbounds := Parameters.trial_bounds p hp hk
  have hcells := hbounds.cells_ge_two
  have hb : m+1=p.cells k := by dsimp [m]; omega
  have hm : 0<m := by dsimp [m]; omega
  have hk₀ : 0<k := by have := hbounds.g_pos; omega
  let T := RoundAcceptance.repairBudget k
  have hT : 0<T := by
    unfold T RoundAcceptance.repairBudget
    exact Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hk₀))
      (by norm_num [Thresholds.δ]))
  let baseCfg : BurntListStage.Config k :=
    ⟨Parameters.δ,by norm_num [Parameters.δ,Parameters.K],by norm_num [Parameters.δ,Parameters.K],
      hk₀,0,p.γ⟩
  let prob := RoundAcceptance.goodsParticipation p hp hk
  let coin := RoundAcceptance.goodsCoin k m p hp
  let steps := observationSteps k m baseCfg.cap T
  let F := BurntTrialModel.burntTrialFamily p baseCfg prob coin m T steps steps
  apply RoundAcceptance.trialFamily_certified_of_cells p .burntCake RoundAcceptance.trialQueryCoeff F hb
  intro x hw profile hn policy hl h qh
  let cfg := { baseCfg with a := x.2 }
  have hProg : F.protocol (x,h) = burntObservation cfg prob coin cfg.a m h.1 T :=
    BurntTrialModel.burntTrialFamily_protocol p baseCfg prob coin m T steps steps x h
  let raw (u : Seed) := (GridStage.trace cfg.agents_pos policy h qh m (GridStage.rankBlock u 0 m)).raw
  let M (u : Seed) := gridMassTable profile (raw u) hn
  let r (u : Seed) := referenceAgent cfg.agents_pos (u (2*m))
  let θ (u : Seed) := RoundAcceptance.thresholdCode cfg.agents_pos .burntCake (M u)
  let tail (u : Seed) := Replay.seedTail (2*m+1) u
  let cells (u : Seed) := BurntProbeReplay.cells (GridCells.grid (raw u))
    (BurntProbeBudget.grid_monotone (raw u))
  let Bprobe : Set Seed := {u | (BurntListStage.run cfg profile (tail u) (cells u)).stopped=true}
  let Bcubic : Set Seed := {u | ((p.C₀*k:ℕ):ℝ≥0∞) <
    BurntProbeReplay.cubicCharge cfg profile (cells u) (tail u)}
  let Bgeom : Set Seed := {u | ¬GridStage.GoodRaw (raw u)}
  let Bgrid := Bgeom ∪ Bcubic
  let Bref := BurntTrialFailure.burntReferenceEvent cfg m 0 profile hn policy h qh
  let Brepair := BurntTrialFailure.burntRepairEvent cfg prob coin m 0 steps profile hn policy h qh
  let active := (Bgrid ∪ Bref ∪ Brepair ∪ Bprobe)ᶜ
  let accepted := F.acceptedTapes x profile policy h qh
  have hQueries := observationQueries_bound p hp hk hb
  obtain ⟨hlegal,hprogress,hpaths,hacc⟩ := model_pathwise p hp hk baseCfg rfl rfl hm hb T hT hQueries
    x hw profile hn policy h qh
  refine ⟨hlegal,hprogress,hpaths,hacc,?_⟩
  have returned (u : Seed) := burntObservation_bounded_return_stages cfg prob coin T hm hT
    profile hn policy u h qh 0
  have hphys : MeasurableSet Bprobe ∧ seedLaw Bprobe ≤ 1/100 ∧
      MeasurableSet Bcubic ∧ seedLaw Bcubic ≤ 1/100 :=
    BurntProbeBudget.physicalBudget p hp hk hb cfg rfl rfl profile hn policy hl h qh x.1 hw
  have hraw : Measurable raw := (GridStage.measurable_trace_raw cfg.agents_pos policy h qh m).comp
    (RoundAcceptance.measurable_seedRankBlock 0 m)
  have hgeom : MeasurableSet Bgeom := (measurableSet_goodRaw.preimage hraw).compl
  have hgeomNull : seedLaw Bgeom = 0 := ae_iff.mp
    (RoundAcceptance.physical_grid_ae_valid cfg.agents_pos profile hn policy hl h qh m 0)
  have hgridMeas : MeasurableSet Bgrid := hgeom.union hphys.2.2.1
  have hgrid : seedLaw Bgrid ≤ 1/100 :=
    (measure_union_le _ _).trans (by simpa only [hgeomNull,zero_add] using hphys.2.2.2)
  have hRef := BurntTrialFailure.burntReferenceEvent_bound cfg m 0 profile hn policy h qh
  have hRepairMeas := BurntTrialFailure.measurableSet_burntRepairEvent cfg prob coin m 0 steps
    profile hn policy h qh
  have hRepair := BurntTrialFailure.physical_burntRepairEvent_bound cfg prob coin m 0 hm hT profile hn
    policy h qh (by
      intro u H E good he
      simp only [BurntReached.Valid,Nat.zero_add] at he
      obtain ⟨_,_,_,retains,_,_,_,_,_,_,_,_,_,_,_,_⟩ := he
      exact (initial_retained_caps p hp hk cfg rfl rfl profile (tail u) (cells u) ((M u).mass (r u))
        E.initial retains).1.trans (min_le_left _ _))
  have hActiveMeas : MeasurableSet active :=
    (((hgridMeas.union hRef.1).union hRepairMeas).union hphys.1).compl
  have hGain := measured_gain_rejection p hp hk hb baseCfg rfl rfl x hw profile hn policy hl
    h qh T active hActiveMeas hacc (by
      intro u hu
      change ¬(((u ∈ Bgrid ∨ u ∈ Bref) ∨ u ∈ Brepair) ∨ u ∈ Bprobe) at hu
      obtain ⟨h₁,noProbe⟩ := not_or.mp hu
      obtain ⟨h₂,noRepair⟩ := not_or.mp h₁
      obtain ⟨noGrid,noRef⟩ := not_or.mp h₂
      obtain ⟨noGeom,noCubic⟩ := not_or.mp noGrid
      have good : GridStage.GoodRaw (raw u) := not_not.mp noGeom
      have suc : (BurntListStage.run cfg profile (tail u) (cells u)).stopped=false :=
        Bool.eq_false_iff.mpr noProbe
      obtain ⟨H,q,hH,_,_,hRaw,hStage⟩ := returned u
      have stage := hStage good
      simp only [Nat.zero_add] at stage
      change (if (BurntListStage.run cfg profile (tail u) (cells u)).stopped then _ else _) at stage
      have notStopped : ¬(BurntListStage.run cfg profile (tail u) (cells u)).stopped = true := noProbe
      rw [ite_eq_right notStopped] at stage
      obtain ⟨E,he⟩ := stage
      have htr := reached_truth p hp hk cfg rfl rfl prob coin T profile hn policy u h qh H E good he
      have he' := he
      simp only [BurntReached.Valid,Nat.zero_add] at he'
      obtain ⟨_,_,_,retains,_,_,_,_,_,ideal,_,_,probe,_,_,_⟩ := he'
      have termProbe : BurntTrialFailure.terminalProbe cfg prob coin m 0 steps profile policy h qh u =
          .inr (.inr (E.spent,E.initial)) := by
        unfold BurntTrialFailure.terminalProbe BurntTrialFailure.burntRepairProtocol
        rw [show (burntObservation cfg prob coin cfg.a m h.1 T).runFrom profile policy u
          (.running h qh 0) steps = .returned H ⟨0,Fin.elim0⟩ q from hH]
        exact probe
      have floor := (BurntTrialFailure.burntRepairEvent_iff_of_reached cfg prob coin m 0 steps profile hn
        policy h qh u E.spent E.initial E.repaired good termProbe
        (by simpa only [BurntTrialFailure.beforeRepairDraws,BurntTrialFailure.trialRaw,Nat.zero_add] using ideal)).not.mp noRepair
      have deficit : RepairStage.totalDeficit .burntCake E.repaired.state ≤
          2*RepairReplay.level .burntCake E.repaired.state (θ u) := le_of_not_gt floor
      let R := BurntWitness.integerCaps p (M u) x.2 E.initial.1
      have billEq := BurntProbeBudget.retained_cubic cfg profile hn (raw u) ((M u).mass (r u))
        (tail u) E.initial suc retains
      have billNatural : ((∑ j,(1+R j)^3 : ℕ):ℝ≥0∞) =
          BurntProbeBudget.cardCubic cfg (M u).mean E.initial.1 := by
        simp only [R,BurntProbeBudget.cardCubic,BurntWitness.integerCaps,
          BurntWitness.burntCap,BurntWitness.listCap,Nat.cast_sum,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
        rfl
      have fit : (∑ j,(1+R j)^3 : ℕ) ≤ p.C₀*k := by
        have hBill : BurntProbeReplay.cubicCharge cfg profile (cells u) (tail u) ≤
            ((p.C₀*k:ℕ):ℝ≥0∞) := le_of_not_gt noCubic
        rw [billEq,← billNatural] at hBill
        exact_mod_cast hBill
      have positive (j : Fin (m+1)) : 1 ≤ R j := by
        have hcard : 0 < (E.initial.1 j).card := Finset.card_pos.mpr (htr.1.1 j)
        have hl : 0 < BurntWitness.listCap p x.2 E.initial.1 j :=
          div_pos (mul_pos hw.1 (Nat.cast_pos.mpr hcard)) (mul_pos (by norm_num) hp.gamma_pos)
        exact Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hk₀) (hl.trans_le (le_max_left _ _)))
      have hCube : TrialTest.CubicBudget p.C₀ k
          (BurntWitness.integerCaps p (M u) x.2 E.repaired.1) := by
        rw [htr.2.2.2.2.2.2.2]
        exact ⟨positive,fit⟩
      have refGood : Thresholds.referenceGood .burntCake (M u) (θ u) (r u) := by
        apply not_not.mp
        simpa only [Bref,BurntTrialFailure.burntReferenceEvent,BurntTrialFailure.trialRaw,
          Set.mem_ofPred_eq,Nat.zero_add,raw,M,r,θ] using noRef
      exact ⟨H,q,good,E,hProg.symm ▸ hH,hRaw,he,refGood,deficit,hCube⟩)
  let E : FailureEvents .burntCake :=
    ⟨Bgrid,Bref,Brepair,Bprobe,active \ accepted,hgridMeas,hRef.1,hRepairMeas,hphys.1,
      hActiveMeas.diff hacc,hgrid,hRef.2,hRepair,hphys.2.1,hGain⟩
  apply E.success_probability accepted
  intro u hu
  by_contra! reject
  have inActive : u ∈ active := by
    intro hu'
    exact hu (Or.inl hu')
  exact hu (Or.inr ⟨inActive,reject⟩)

end RandomizedProportionalCake.Upper.BurntRoundAcceptance
