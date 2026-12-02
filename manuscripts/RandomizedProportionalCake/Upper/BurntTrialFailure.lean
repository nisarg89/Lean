import RandomizedProportionalCake.Upper.BurntTrialModel
import RandomizedProportionalCake.Upper.BurntRoundReplay

/-! Failure probabilities for the actual burnt reference draw and repaired lists. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 1024
noncomputable section

namespace RandomizedProportionalCake.Upper.BurntTrialFailure

open FairDivision.Cake FairDivision.Cake.PrefixLaws

open RandomizedProportionalCake.Upper
open TrialReplay RoundAcceptance BurntRoundAcceptance MeasureTheory Set
open scoped ENNReal

def trialRaw {k : ℕ} (cfg : BurntListStage.Config k) (m d : ℕ)
    (policy : CutPolicy k) (h : History k) (qh : QueryHistory k) (u : Seed) : Fin m → Point :=
  (GridStage.trace cfg.agents_pos policy h qh m (GridStage.rankBlock u d m)).raw

def burntReferenceEvent {k : ℕ} (cfg : BurntListStage.Config k) (m d : ℕ)
    (profile : Profile k) (hn : ∀ i, (profile i).total = 1) (policy : CutPolicy k)
    (h : History k) (qh : QueryHistory k) : Set Seed :=
  {u | let M := gridMassTable profile (trialRaw cfg m d policy h qh u) hn
       ¬ Thresholds.referenceGood .burntCake M (thresholdCode cfg.agents_pos .burntCake M)
         (referenceAgent cfg.agents_pos (u (d + 2*m)))}

theorem burntReferenceEvent_bound {k : ℕ} (cfg : BurntListStage.Config k) (m d : ℕ)
    (profile : Profile k) (hn : ∀ i, (profile i).total = 1) (policy : CutPolicy k)
    (h : History k) (qh : QueryHistory k) :
    MeasurableSet (burntReferenceEvent cfg m d profile hn policy h qh) ∧
      seedLaw (burntReferenceEvent cfg m d profile hn policy h qh) ≤ 1 / 10 := by
  exact RoundAcceptance.physical_reference_failure_rate cfg.agents_pos .burntCake profile hn
    policy h qh m d

def beforeRepairDraws {k : ℕ} (cfg : BurntListStage.Config k) (m d : ℕ) : ℕ :=
  d + 2*m + 1 + cfg.cap

def burntRepairProtocol {k : ℕ} (cfg : BurntListStage.Config k) (prob coin : Point)
    (m : ℕ) (h : History k) : Protocol k :=
  burntObservation cfg prob coin cfg.a m h.1 (repairBudget k)

def terminalProbe {k : ℕ} (cfg : BurntListStage.Config k) (prob coin : Point) (m d steps : ℕ)
    (profile : Profile k) (policy : CutPolicy k) (h : History k) (qh : QueryHistory k)
    (u : Seed) : ProbeSweepResult k (m+1) :=
  burntProbeAt cfg cfg.a m h.1
    (replayHistory ((burntRepairProtocol cfg prob coin m h).runFrom profile policy u
      (.running h qh d) steps))

def probeData {k b : ℕ} : ProbeSweepResult k b → RepairData k b
  | .inr (.inr (_, S)) => S
  | _ => (fun _ => ∅, fun _ => 0, fun _ _ => 0)

def burntRepairEvent {k : ℕ} (cfg : BurntListStage.Config k) (prob coin : Point) (m d steps : ℕ)
    (profile : Profile k) (hn : ∀ i, (profile i).total = 1) (policy : CutPolicy k)
    (h : History k) (qh : QueryHistory k) : Set Seed :=
  {u | let raw := trialRaw cfg m d policy h qh u
       let M := gridMassTable profile raw hn
       let probe := terminalProbe cfg prob coin m d steps profile policy h qh u
       GridStage.GoodRaw raw ∧ BurntTrialModel.probeSucceeded probe = true ∧
         repairAnalysis .burntCake M (probeData probe) (Replay.seedTail (beforeRepairDraws cfg m d) u)
           (repairBudget k) ∈ repairBad .burntCake (thresholdCode cfg.agents_pos .burntCake M)}

set_option maxHeartbeats 2000000 in
theorem measurableSet_burntRepairEvent {k : ℕ} (cfg : BurntListStage.Config k)
    (prob coin : Point) (m d steps : ℕ) (profile : Profile k) (hn : ∀ i, (profile i).total = 1)
    (policy : CutPolicy k) (h : History k) (qh : QueryHistory k) :
    MeasurableSet (burntRepairEvent cfg prob coin m d steps profile hn policy h qh) := by
  let raw := trialRaw cfg m d policy h qh
  let M (u : Seed) := gridMassTable profile (raw u) hn
  let Q := terminalProbe cfg prob coin m d steps profile policy h qh
  let tail := Replay.seedTail (beforeRepairDraws cfg m d)
  have hraw : Measurable raw :=
    (GridStage.measurable_trace_raw cfg.agents_pos policy h qh m).comp (measurable_seedRankBlock d m)
  have hQ : Measurable Q := by
    let prog := burntRepairProtocol cfg prob coin m h
    let H (u : Seed) := replayHistory (prog.runFrom profile policy u (.running h qh d) steps)
    have hH : Measurable H := measurable_replayHistory.comp
      ((Replay.measurable_runFrom prog profile policy steps).comp (measurable_id.prodMk measurable_const))
    let f (z : (ℝ × ℕ) × History k) := burntProbeAt cfg z.1.1 m z.1.2 z.2
    let req (u : Seed) : (ℝ × ℕ) × History k := ((cfg.a,h.1),H u)
    have hreq : Measurable req := measurable_const.prodMk hH
    have hf : Measurable f := measurable_burntProbeAt cfg m
    change Measurable (f ∘ req)
    exact hf.comp hreq
  have hData : Measurable (@probeData k (m+1)) :=
    measurable_const.sumElim (measurable_const.sumElim measurable_snd)
  have htail : Measurable tail := Measurable.of_eval fun j => measurable_pi_apply _
  have hmass (i : Agent k) (j : Fin (m+1)) : Measurable (fun u => (M u).mass i j) :=
    (measurable_gridTableMass profile hn i j).comp hraw
  have hreq (j : Fin (m+1)) :
      Measurable (fun u => thresholdCode cfg.agents_pos .burntCake (M u) j) :=
    measurable_thresholdCode cfg.agents_pos .burntCake M hmass j
  let analysis (u : Seed) := repairAnalysis .burntCake (M u) (probeData (Q u)) (tail u) (repairBudget k)
  have hAnalysis : Measurable analysis := by
    let f (z : Seed × Seed) := repairAnalysis .burntCake (M z.1) (probeData (Q z.1))
      z.2 (repairBudget k)
    have hf : Measurable f :=
      measurable_repairAnalysis_family .burntCake M hmass (probeData ∘ Q) (hData.comp hQ) (repairBudget k)
    have hpair : Measurable (fun z : Seed => (z, tail z)) := measurable_id.prodMk htail
    change Measurable (f ∘ fun z => (z, tail z))
    exact hf.comp hpair
  let θ (u : Seed) := thresholdCode cfg.agents_pos .burntCake (M u)
  have h1 : MeasurableSet {u | GridStage.GoodRaw (raw u)} :=
    TrialReplay.measurableSet_goodRaw.preimage hraw
  have hs : Measurable (BurntTrialModel.probeSucceeded ∘ Q) :=
    BurntTrialModel.measurable_probeSucceeded.comp hQ
  have h2 : MeasurableSet {u | BurntTrialModel.probeSucceeded (Q u) = true} :=
    measurableSet_eq_fun hs measurable_const
  have h3 : MeasurableSet {u | analysis u ∈ repairBad .burntCake (θ u)} :=
    measurableSet_repairBad_family .burntCake θ hreq analysis hAnalysis
  change MeasurableSet ({u | GridStage.GoodRaw (raw u)} ∩
    ({u | BurntTrialModel.probeSucceeded (Q u) = true} ∩ {u | analysis u ∈ repairBad .burntCake (θ u)}))
  exact h1.inter (h2.inter h3)

structure ListedStart (k m : ℕ) where
  time : ℕ
  history : History k
  transcript : QueryHistory k
  spent : ℕ
  initial : RepairData k (m+1)

def ListedStart.Valid {k m : ℕ} (E : ListedStart k m) (cfg : BurntListStage.Config k)
    (prob coin : Point) (d steps : ℕ) (profile : Profile k) (hn : ∀ i, (profile i).total = 1)
    (policy : CutPolicy k) (h : History k) (qh : QueryHistory k) (u : Seed) : Prop :=
  let prog := burntRepairProtocol cfg prob coin m h
  let M := gridMassTable profile (trialRaw cfg m d policy h qh u) hn
  prog.runFrom profile policy u (.running h qh d) E.time =
    .running E.history E.transcript (beforeRepairDraws cfg m d) ∧
  prog.next E.history = .inr (.inl ()) ∧
  burntProbeAt cfg cfg.a m h.1 E.history = .inr (.inr (E.spent, E.initial)) ∧
  terminalProbe cfg prob coin m d steps profile policy h qh u = .inr (.inr (E.spent, E.initial)) ∧
  E.initial.state.Valid ∧
  RepairStage.Agrees E.initial.state M (referenceAgent cfg.agents_pos (u (d + 2*m))) ∧
  ((RepairStage.listed E.initial.state).card : ℝ) ≤ Thresholds.δ * k / 2

private def drawFloor {k : ℕ} (d : ℕ) : RunState k → Prop
  | .running _ _ n => d ≤ n
  | .returned _ _ _ => True

private theorem drawFloor_advance {k : ℕ} (p : Protocol k) (profile : Profile k)
    (policy : CutPolicy k) (u : Seed) {d : ℕ} (s : RunState k) (hs : drawFloor d s) :
    drawFloor d (p.advance profile policy u s) := by
  cases s with
  | returned => exact hs
  | running h q n =>
    cases he : p.next h with
    | inl req => cases req <;> simpa only [Protocol.advance,he,drawFloor] using hs
    | inr action =>
      cases action with
      | inl _ => exact (by simpa only [Protocol.advance,he,drawFloor] using Nat.le_succ_of_le hs)
      | inr _ => simp [Protocol.advance,he,drawFloor]

private theorem drawFloor_later {k : ℕ} (p : Protocol k) (profile : Profile k)
    (policy : CutPolicy k) (u : Seed) (s : RunState k) (d t t' : ℕ) (ht : t ≤ t')
    (hd : drawFloor d (p.runFrom profile policy u s t)) :
    drawFloor d (p.runFrom profile policy u s t') := by
  induction t', ht using Nat.le_induction with
  | base => exact hd
  | succ _ _ ih => exact drawFloor_advance p profile policy u _ ih

private theorem same_draw_checkpoint {k : ℕ} (p : Protocol k) (profile : Profile k)
    (policy : CutPolicy k) (u : Seed) (s : RunState k) {d t t' : ℕ}
    {h h' : History k} {q q' : QueryHistory k}
    (ht : p.runFrom profile policy u s t = .running h q d)
    (ht' : p.runFrom profile policy u s t' = .running h' q' d)
    (hdraw : p.next h = .inr (.inl ())) (hdraw' : p.next h' = .inr (.inl ())) :
    h = h' ∧ q = q' := by
  have noLater (a b : ℕ) (ha : a < b) (H : History k) (Q : QueryHistory k)
      (H' : History k) (Q' : QueryHistory k)
      (ha' : p.runFrom profile policy u s a = .running H Q d)
      (hb' : p.runFrom profile policy u s b = .running H' Q' d)
      (hn : p.next H = .inr (.inl ())) : False := by
    have hx : drawFloor (d+1) (p.runFrom profile policy u s (a+1)) := by
      simp [Protocol.runFrom,ha', Protocol.advance,hn,drawFloor]
    have hy := drawFloor_later p profile policy u s (d+1) (a+1) b ha hx
    rw [hb'] at hy
    exact Nat.not_succ_le_self _ hy
  have heq : t = t' := by
    rcases lt_trichotomy t t' with hlt | heq | hgt
    · exact (noLater _ _ hlt _ _ _ _ ht ht' hdraw).elim
    · exact heq
    · exact (noLater _ _ hgt _ _ _ _ ht' ht hdraw').elim
  rw [heq,ht'] at ht
  simpa only [RunState.running.injEq, and_true] using ht.symm

/-- Every failure section starts from the same physical, paid list checkpoint. -/
theorem burntRepairEvent_bound {k : ℕ} (cfg : BurntListStage.Config k)
    (prob coin : Point) (m d steps : ℕ) (profile : Profile k) (hn : ∀ i, (profile i).total = 1)
    (policy : CutPolicy k) (h : History k) (qh : QueryHistory k)
    (hlisted : ∀ u ∈ burntRepairEvent cfg prob coin m d steps profile hn policy h qh,
      ∃ E : ListedStart k m, E.Valid cfg prob coin d steps profile hn policy h qh u) :
    seedLaw (burntRepairEvent cfg prob coin m d steps profile hn policy h qh) ≤ 1 / 100 := by
  let B := burntRepairEvent cfg prob coin m d steps profile hn policy h qh
  let n := beforeRepairDraws cfg m d
  let raw := trialRaw cfg m d policy h qh
  let M (u : Seed) := gridMassTable profile (raw u) hn
  let r (u : Seed) := referenceAgent cfg.agents_pos (u (d + 2*m))
  let θ (u : Seed) := thresholdCode cfg.agents_pos .burntCake (M u)
  let prog := burntRepairProtocol cfg prob coin m h
  let start : RunState k := .running h qh d
  apply seedLaw_le_of_sections n B (measurableSet_burntRepairEvent cfg prob coin m d steps profile hn policy h qh)
  intro pre
  let tails : Set Seed := {v | joinSeed (pre,v) ∈ B}
  change seedLaw tails ≤ 1 / 100
  by_cases hsec : tails.Nonempty
  · obtain ⟨base,hbase⟩ := hsec
    let u₀ := joinSeed (pre,base)
    obtain ⟨E,hE⟩ := hlisted u₀ hbase
    obtain ⟨hReach,hDraw,hInitial,_,hValid,hTruth,hCap⟩ := hE
    have hEval : RepairReplay.Evaluates (M u₀) (GridCells.grid (raw u₀)) (runEval profile) := by
      intro o
      exact gridMassTable_eval profile (raw u₀) hn o.agent o.cell
    have hθ : RepairReplay.ThresholdCount .burntCake (M u₀) (θ u₀) := fun j =>
      (thresholdCode_threshold cfg.agents_pos .burntCake (M u₀) j).1
    have hbound := repair_failure_rate .burntCake (M u₀) E.initial (r u₀) hValid hTruth
      cfg.agents_pos hCap (GridCells.grid (raw u₀)) (runEval profile) hEval (θ u₀) hθ
    refine (measure_mono ?_).trans hbound
    intro v hv
    let u := joinSeed (pre,v)
    obtain ⟨F,hF⟩ := hlisted u hv
    obtain ⟨hReach',hDraw',hInitial',hTerminal',_,_,_⟩ := hF
    have hprefix : Replay.seedPrefix n u₀ = Replay.seedPrefix n u := by simp [u₀,u]
    have hAt := runFrom_running_prefix prog profile policy start hReach hprefix
    obtain ⟨he,_⟩ := same_draw_checkpoint prog profile policy u start hAt hReach' hDraw hDraw'
    have hS : F.initial = E.initial := by
      have hs : Sum.inr (Sum.inr (F.spent,F.initial)) =
          (Sum.inr (Sum.inr (E.spent,E.initial)) : ProbeSweepResult k (m+1)) := by
        rw [← hInitial', ← hInitial, he]
      exact congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj hs))
    have hraw : raw u = raw u₀ := by
      have hr : GridStage.rankBlock u d m = GridStage.rankBlock u₀ d m := by
        funext i
        have hi := i.isLt
        exact Prod.ext (congrFun hprefix.symm ⟨d+2*i.val, by dsimp [n,beforeRepairDraws]; omega⟩)
          (congrFun hprefix.symm ⟨d+2*i.val+1, by dsimp [n,beforeRepairDraws]; omega⟩)
      simp only [raw,trialRaw,hr]
    have hM : M u = M u₀ := by simp only [M,hraw]
    have hTail : Replay.seedTail n u = v := joinSeed_tail pre v
    have hu : u ∈ B := hv
    change GridStage.GoodRaw (raw u) ∧ BurntTrialModel.probeSucceeded
      (terminalProbe cfg prob coin m d steps profile policy h qh u) = true ∧
      repairAnalysis .burntCake (M u)
        (probeData (terminalProbe cfg prob coin m d steps profile policy h qh u))
        (Replay.seedTail n u) (repairBudget k) ∈ repairBad .burntCake (θ u) at hu
    rw [hTerminal', hM, hTail] at hu
    have hθeq : θ u = θ u₀ := congrArg (thresholdCode cfg.agents_pos .burntCake) hM
    change repairAnalysis .burntCake (M u₀) E.initial v (repairBudget k) ∈ repairBad .burntCake (θ u₀)
    simpa only [probeData,hS,hθeq] using hu.2.2
  · rw [Set.not_nonempty_iff_eq_empty.mp hsec,measure_empty]
    positivity

/-- The measured event is exactly the observed deficit event once the probe and repair have run. -/
theorem burntRepairEvent_iff_of_reached {k : ℕ} (cfg : BurntListStage.Config k)
    (prob coin : Point) (m d steps : ℕ) (profile : Profile k) (hn : ∀ i, (profile i).total = 1)
    (policy : CutPolicy k) (h : History k) (qh : QueryHistory k) (u : Seed) (spent : ℕ)
    (initial repaired : RepairData k (m+1))
    (hgood : GridStage.GoodRaw (trialRaw cfg m d policy h qh u))
    (hprobe : terminalProbe cfg prob coin m d steps profile policy h qh u = .inr (.inr (spent,initial)))
    (hrepair : repaired.state = repairIdeal .burntCake profile
      (GridCells.grid (trialRaw cfg m d policy h qh u))
      (GridStage.rankBlock u (beforeRepairDraws cfg m d) (repairBudget k)) initial.state (repairBudget k)) :
    u ∈ burntRepairEvent cfg prob coin m d steps profile hn policy h qh ↔
      repaired ∈ repairBad .burntCake
        (thresholdCode cfg.agents_pos .burntCake (gridMassTable profile (trialRaw cfg m d policy h qh u) hn)) := by
  let raw := trialRaw cfg m d policy h qh u
  let M := gridMassTable profile raw hn
  let n := beforeRepairDraws cfg m d
  let T := repairBudget k
  let tail := Replay.seedTail n u
  have hEval : RepairReplay.Evaluates M (GridCells.grid raw) (runEval profile) := by
    intro o
    exact gridMassTable_eval profile raw hn o.agent o.cell
  have hranks : GridStage.rankBlock tail 0 T = GridStage.rankBlock u n T := by
    funext i
    simp [GridStage.rankBlock, GridStage.rankPair, tail, Replay.seedTail, Nat.add_assoc]
  have hState : (repairAnalysis .burntCake M initial tail T).state = repaired.state := by
    rw [repairAnalysis_eq_ideal .burntCake M initial (GridCells.grid raw) profile hEval tail T le_rfl,
      hranks]
    exact hrepair.symm
  change (GridStage.GoodRaw raw ∧ BurntTrialModel.probeSucceeded
    (terminalProbe cfg prob coin m d steps profile policy h qh u) = true ∧
    repairAnalysis .burntCake M (probeData (terminalProbe cfg prob coin m d steps profile policy h qh u))
      tail T ∈ repairBad .burntCake (thresholdCode cfg.agents_pos .burntCake M)) ↔
    repaired ∈ repairBad .burntCake (thresholdCode cfg.agents_pos .burntCake M)
  change GridStage.GoodRaw raw at hgood
  simp only [hgood, hprobe, BurntTrialModel.probeSucceeded, probeData, true_and]
  simp only [repairBad, Set.mem_ofPred_eq, hState]

theorem physical_burntRepairEvent_bound {k : ℕ} (cfg : BurntListStage.Config k)
    (prob coin : Point) (m d : ℕ) (hm : 0 < m) (hT : 0 < repairBudget k)
    (profile : Profile k) (hn : ∀ i, (profile i).total = 1)
    (policy : CutPolicy k) (h : History k) (qh : QueryHistory k)
    (hcap : ∀ (u : Seed) (hf : History k) (E : BurntReached k m)
      (hgood : GridStage.GoodRaw (trialRaw cfg m d policy h qh u)),
      E.Valid cfg prob coin (repairBudget k) profile hn policy u h qh d hf hgood →
        ((RepairStage.listed E.initial.state).card : ℝ) ≤ Thresholds.δ * k / 2) :
    seedLaw (burntRepairEvent cfg prob coin m d (observationSteps k m cfg.cap (repairBudget k))
      profile hn policy h qh) ≤ 1 / 100 := by
  let T := repairBudget k
  let steps := observationSteps k m cfg.cap T
  apply burntRepairEvent_bound cfg prob coin m d steps profile hn policy h qh
  intro u hu
  let grid := GridStage.trace cfg.agents_pos policy h qh m (GridStage.rankBlock u d m)
  let raw := trialRaw cfg m d policy h qh u
  let G : Grid (m+1) := GridCells.grid raw
  let M := gridMassTable profile raw hn
  let r := referenceAgent cfg.agents_pos (u (d+2*m))
  obtain ⟨hf,q,hret,_,_,_,hcase⟩ :=
    burntObservation_bounded_return_stages cfg prob coin T hm hT profile hn policy u h qh d
  have hgood : GridStage.GoodRaw raw := hu.1
  have hgate : BurntTrialModel.probeSucceeded
      (terminalProbe cfg prob coin m d steps profile policy h qh u) = true := hu.2.1
  have hTerminal : terminalProbe cfg prob coin m d steps profile policy h qh u =
      burntProbeAt cfg cfg.a m h.1 hf := by
    unfold terminalProbe burntRepairProtocol
    rw [hret]
    rfl
  let hmono : Monotone G := (GridCells.strictMono_grid raw hgood.1 hgood.2).monotone
  let result := BurntListStage.run cfg profile (Replay.seedTail (d+2*m+1) u)
    (BurntProbeReplay.cells G hmono)
  have hc := hcase hgood
  change (if result.stopped then burntProbeAt cfg cfg.a m h.1 hf = .inl ()
    else ∃ E : BurntReached k m, E.Valid cfg prob coin T profile hn policy u h qh d hf hgood) at hc
  by_cases hStop : result.stopped = true
  · rw [ite_eq_left hStop] at hc
    rw [hTerminal,hc] at hgate
    exact Bool.noConfusion hgate
  · rw [ite_eq_right hStop] at hc
    obtain ⟨E,hE⟩ := hc
    have hc := hcap u hf E hgood hE
    obtain ⟨_,_,_,hKeeps,_,hAt,hDraw,_,_,_,_,_,hProbe,_,_,hStartProbe⟩ := hE
    let startRef := referenceStart (grid.history,grid.transcript) (u (d+2*m))
    let ref := evalBlock profile (referenceRequests G cfg.agents_pos (u (d+2*m))) startRef (m+1)
    let pre := fixedDrawHistory ref.1 u (d+2*m+1) cfg.cap
    have hEval (i : Agent k) (j : Fin (m+1)) : runEval profile (G.request i j) = M.mass i j :=
      gridMassTable_eval profile raw hn i j
    have retained : BurntProbeReplay.Retains (M.mass r) E.initial result.lists := hKeeps
    obtain ⟨hValid,hTruth,_⟩ :=
      BurntProbeReplay.retained_state_recorded cfg profile (Replay.seedTail (d+2*m+1) u)
        G hmono M r (M.mass r) (fun _ => rfl) hEval (pre,ref.2) E.initial retained
    exact ⟨⟨E.listTime,E.listedAt.1,E.listedAt.2,E.spent,E.initial⟩,
      hAt,hDraw,hStartProbe,hTerminal.trans hProbe,hValid,hTruth,hc⟩

end RandomizedProportionalCake.Upper.BurntTrialFailure
