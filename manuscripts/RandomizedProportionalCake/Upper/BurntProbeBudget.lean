import RandomizedProportionalCake.Upper.BurntProbeReplay
import RandomizedProportionalCake.Upper.RoundAcceptance

/-! Concrete measured burnt probe outcomes over the actual grid/tape split. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000
noncomputable section

namespace RandomizedProportionalCake.Upper.BurntProbeBudget

open FairDivision.Cake

open TrialReplay MeasureTheory Set
open scoped BigOperators ENNReal

private def finalHistory {k : ℕ} : RunState k → History k
  | .running h _ _ => h
  | .returned h _ _ => h

private theorem measurable_probeNext_empty {k b : ℕ} (cfg : BurntListStage.Config k) :
    Measurable (fun z : ProbeProtocolInput b cfg.cap × History k => burntProbeNext cfg z.1 0 z.2) := by
  let f : ProbeProtocolInput b cfg.cap × (ℕ × History k) → Step k :=
    fun z => burntProbeNext cfg z.1 z.2.1 z.2.2
  let g (z : ProbeProtocolInput b cfg.cap × History k) :
      ProbeProtocolInput b cfg.cap × (ℕ × History k) := (z.1,(0,z.2))
  have hf : Measurable f := measurable_burntProbeNext (k:=k) (b:=b) cfg
  have hg : Measurable g := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  change Measurable (f ∘ g)
  exact hf.comp hg

private theorem measurable_finalHistory {k : ℕ} : Measurable (finalHistory (k := k)) := by
  let via : Replay.StateCode k → History k := Sum.elim Prod.fst Prod.fst
  have hv : Measurable via := measurable_fst.sumElim measurable_fst
  have hc : Measurable (Replay.stateCode (n:=k)) := comap_measurable _
  have hEq : finalHistory (k:=k) = via ∘ Replay.stateCode := by
    funext s
    cases s <;> rfl
  rw [hEq]
  exact hv.comp hc

private def probeRun {k b : ℕ} (cfg : BurntListStage.Config k) (profile : Profile k)
    (policy : CutPolicy k) (z : ProbeProtocolInput b cfg.cap × Seed) : RunState k :=
  (burntProbeProtocol cfg z.1 0).runFrom profile policy z.2
    (.running History.empty QueryHistory.empty cfg.cap) (cfg.cap+1)

private theorem measurable_probeRun {k b : ℕ} (cfg : BurntListStage.Config k)
    (profile : Profile k) (policy : CutPolicy k) :
    Measurable (probeRun (b:=b) cfg profile policy) := by
  let I := ProbeProtocolInput b cfg.cap
  let family (v : I) := burntProbeProtocol cfg v 0
  let g (z : I × Seed) : (I × RunState k) × Seed :=
    ((z.1, .running History.empty QueryHistory.empty cfg.cap),z.2)
  let evaluate (z : (I × RunState k) × Seed) :=
    (family z.1.1).runFrom profile policy z.2 z.1.2 (cfg.cap+1)
  have hf : Calls.MeasurableFamily family := measurable_probeNext_empty cfg
  have he : Measurable evaluate := Calls.measurable_family_runFrom family hf profile policy _
  have hg : Measurable g := (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  change Measurable (evaluate ∘ g)
  exact he.comp hg

private def probeFrame {k b cap : ℕ} (z : ProbeProtocolInput b cap × History k) :
    (Fin b → ℝ) × ProbeFrame k b cap :=
  (z.1.1,z.1.2.1,z.1.2.2.1,z.1.2.2.2,0,z.2)

private theorem measurable_probeFrame {k b cap : ℕ} :
    Measurable (probeFrame (k:=k) (b:=b) (cap:=cap)) :=
  measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.fst.prodMk
    (measurable_fst.snd.snd.snd.prodMk (measurable_const.prodMk measurable_snd))))

private def probeRead {k b : ℕ} (cfg : BurntListStage.Config k) (profile : Profile k)
    (policy : CutPolicy k) (z : ProbeProtocolInput b cfg.cap × Seed) : ProbeSweepResult k b :=
  let fr := probeFrame (z.1,finalHistory (probeRun cfg profile policy z))
  burntListProbe cfg fr.1 fr.2

private theorem measurable_probeRead {k b : ℕ} (cfg : BurntListStage.Config k)
    (profile : Profile k) (policy : CutPolicy k) :
    Measurable (probeRead (b:=b) cfg profile policy) := by
  let X := ProbeProtocolInput b cfg.cap × Seed
  let g (z : X) : (Fin b → ℝ) × ProbeFrame k b cfg.cap :=
    probeFrame (z.1,finalHistory (probeRun cfg profile policy z))
  let f (z : (Fin b → ℝ) × ProbeFrame k b cfg.cap) := burntListProbe cfg z.1 z.2
  have hf : Measurable f := measurable_burntListProbe (k:=k) (b:=b) cfg
  have hH : Measurable (finalHistory ∘ (probeRun (b:=b) cfg profile policy)) :=
    measurable_finalHistory.comp (measurable_probeRun cfg profile policy)
  have hg : Measurable g := measurable_probeFrame.comp (measurable_fst.prodMk hH)
  change Measurable (f ∘ g)
  exact hf.comp hg

private def inputWithRanks {k m : ℕ} (cfg : BurntListStage.Config k)
    (z : (Fin m → Point) × (Fin (m+1) → ℝ) × Seed) : ProbeProtocolInput (m+1) cfg.cap × Seed :=
  ((z.2.1,cfg.a,GridCells.grid z.1,fun j => z.2.2 j.val),z.2.2)

private theorem measurable_inputWithRanks {k m : ℕ} (cfg : BurntListStage.Config k) :
    Measurable (inputWithRanks cfg (m:=m)) := by
  let X := (Fin m → Point) × (Fin (m+1) → ℝ) × Seed
  have hRanks : Measurable (fun z : X => fun j : Fin cfg.cap => z.2.2 j.val) :=
    Measurable.of_eval fun j => (measurable_pi_apply j.val).comp measurable_snd.snd
  exact (measurable_snd.fst.prodMk (measurable_const.prodMk
    ((GridCells.measurable_grid.comp measurable_fst).prodMk hRanks))).prodMk measurable_snd.snd

/-- Measuring the bounded evaluation-only probe command on its reserved tape. -/
def probeOutcome {k m : ℕ} (cfg : BurntListStage.Config k) (profile : Profile k)
    (policy : CutPolicy k) (raw : Fin m → Point) (r : Fin (m+1) → ℝ) (seed : Seed) :
    ProbeSweepResult k (m+1) :=
  probeRead cfg profile policy (inputWithRanks cfg (raw,r,seed))

theorem measurable_probeOutcome {k m : ℕ} (cfg : BurntListStage.Config k)
    (profile : Profile k) (policy : CutPolicy k) :
    Measurable (fun z : (Fin m → Point) × (Fin (m+1) → ℝ) × Seed =>
      probeOutcome cfg profile policy z.1 z.2.1 z.2.2) := by
  change Measurable (probeRead cfg profile policy ∘ inputWithRanks cfg (m:=m))
  exact (measurable_probeRead cfg profile policy).comp (measurable_inputWithRanks cfg)

theorem grid_monotone {m : ℕ} (raw : Fin m → Point) : Monotone (GridCells.grid raw) := by
  intro i j hij
  change i.val≤j.val at hij
  by_cases hi : i.val=0
  · rw [show i=0 from Fin.ext hi,GridCells.grid_zero]
    exact (GridCells.grid raw j).2.1
  by_cases hj : j.val=m+1
  · rw [show j=Fin.last (m+1) from Fin.ext hj,GridCells.grid_last]
    exact (GridCells.grid raw i).2.2
  let a : Fin m := ⟨i.val-1,by have := j.isLt; omega⟩
  let b : Fin m := ⟨j.val-1,by have := j.isLt; omega⟩
  have hea : i=a.succ.castSucc := Fin.ext (by change i.val=i.val-1+1; omega)
  have heb : j=b.succ.castSucc := Fin.ext (by change j.val=j.val-1+1; omega)
  rw [hea,heb,GridCells.grid_internal,GridCells.grid_internal]
  exact Tuple.monotone_sort raw (show a≤b by exact Nat.sub_le_sub_right hij _)

theorem probeOutcome_exact {k m : ℕ} (cfg : BurntListStage.Config k)
    (profile : Profile k) (policy : CutPolicy k) (raw : Fin m → Point)
    (r : Fin (m+1) → ℝ) (seed : Seed) :
    let result := BurntListStage.run cfg profile seed
      (BurntProbeReplay.cells (GridCells.grid raw) (grid_monotone raw))
    let obs := probeOutcome cfg profile policy raw r seed
    if result.stopped=true then obs=.inl () else
      ∃ D, obs=.inr (.inr (result.actualAfter,D)) ∧ BurntProbeReplay.Retains r D result.lists := by
  let G := GridCells.grid raw
  let start : History k × QueryHistory k := (History.empty,QueryHistory.empty)
  let ranks (j : Fin cfg.cap) := seed j.val
  let p := burntProbeProtocol cfg (r,cfg.a,G,ranks) 0
  let result := BurntListStage.run cfg profile seed (BurntProbeReplay.cells G (grid_monotone raw))
  let last := BurntProbeReplay.rowsToHistory start result.rows
  have hTail : Replay.seedTail 0 seed=seed := by funext j; simp [Replay.seedTail]
  have hCouple := BurntProbeReplay.probeReplay cfg G (grid_monotone raw) r profile policy seed 0 start
  simp only [hTail,Nat.zero_add] at hCouple
  have hEarly : p.runFrom profile policy seed (.running start.1 start.2 cfg.cap)
      (result.rows.length+1)=.returned last.1 ⟨0,Fin.elim0⟩ last.2.1 := hCouple.2.1
  have hn : result.rows.length≤cfg.cap := (BurntListStage.run_pathwise cfg profile seed _).1
  have hFinal := Replay.runFrom_return_absorbing p profile policy seed _ hEarly (Nat.succ_le_succ hn)
  have hObs : probeOutcome cfg profile policy raw r seed =
      burntListProbe cfg r (cfg.a,G,ranks,0,last.1) := by
    unfold probeOutcome inputWithRanks probeRead probeFrame probeRun
    change burntListProbe cfg r (cfg.a,G,ranks,0,finalHistory
      (p.runFrom profile policy seed (.running start.1 start.2 cfg.cap) (cfg.cap+1)))=_
    rw [hFinal]
    rfl
  rw [hObs]
  exact hCouple.2.2.1

/-- Bill computed with the actual retained list cardinalities and the grid's means. -/
def cardCubic {k b : ℕ} (cfg : BurntListStage.Config k) (mean : Fin b → ℝ)
    (L : Fin b → Finset (Agent k)) : ℝ≥0∞ :=
  ∑ j, (1 + (⌈(k:ℝ) * max (cfg.a * (L j).card / (2*cfg.γ)) (2*mean j)⌉₊ : ℝ≥0∞))^3

private def gridCells {m : ℕ} (raw : Fin m → Point) : List BurntListStage.Cell :=
  BurntProbeReplay.cells (GridCells.grid raw) (grid_monotone raw)

private theorem gridCells_length {m : ℕ} (raw : Fin m → Point) : (gridCells raw).length=m+1 := by
  simp [gridCells,BurntProbeReplay.cells]

private theorem gridCell_at {m : ℕ} (raw : Fin m → Point) (j : Fin (m+1)) :
    let G := GridCells.grid raw
    (gridCells raw).get (j.cast (gridCells_length raw).symm) =
      ⟨G j.castSucc,G j.succ,grid_monotone raw (by exact Nat.le_succ j.val)⟩ := by
  dsimp only
  have hOpt : (gridCells raw)[j.val]? = some
      (⟨GridCells.grid raw j.castSucc,GridCells.grid raw j.succ,
        grid_monotone raw (by exact Nat.le_succ j.val)⟩ : BurntListStage.Cell) := by
    unfold gridCells BurntProbeReplay.cells
    rw [List.getElem?_ofFn,dite_eq_left j.isLt]
    rfl
  have hj : j.val<(gridCells raw).length := by rw [gridCells_length]; exact j.isLt
  rw [List.getElem?_eq_getElem hj] at hOpt
  exact Option.some.inj hOpt

private theorem mean_on_grid {k m : ℕ} (profile : Profile k) (hn : ∀ i,(profile i).total=1)
    (raw : Fin m → Point) (j : Fin (m+1)) :
    BurntListLaw.cellMean profile ((gridCells raw).get (j.cast (gridCells_length raw).symm))=
      (gridMassTable profile raw hn).mean j := by
  rw [gridCell_at]
  unfold BurntListLaw.cellMean ProbePool.meanCost Thresholds.MassTable.mean
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact gridMassTable_eval profile raw hn i j

private theorem mean_sum {k b : ℕ} (hk : 0<k) (M : Thresholds.MassTable k b) :
    (∑ j,M.mean j)=1 := by
  unfold Thresholds.MassTable.mean
  rw [← Finset.sum_div,Finset.sum_comm]
  simp [M.row_total,Nat.ne_of_gt hk]

private theorem measurable_cardCubic {k b : ℕ} (cfg : BurntListStage.Config k) :
    Measurable (fun z : (Fin b → ℝ) × (Fin b → Finset (Agent k)) => cardCubic cfg z.1 z.2) := by
  apply Finset.measurable_sum _
  intro j _
  have hm : Measurable (fun z : (Fin b → ℝ) × (Fin b → Finset (Agent k)) => z.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  have hCard : Measurable (fun z : (Fin b → ℝ) × (Fin b → Finset (Agent k)) =>
      ((z.2 j).card:ℝ)) :=
    (measurable_of_countable (fun S : Finset (Agent k) => (S.card:ℝ))).comp
      ((measurable_pi_apply j).comp measurable_snd)
  have hLimit : Measurable (fun z : (Fin b → ℝ) × (Fin b → Finset (Agent k)) =>
      ⌈(k:ℝ) * max (cfg.a * (z.2 j).card / (2*cfg.γ)) (2*z.1 j)⌉₊) :=
    (measurable_const.mul (((measurable_const.mul hCard).div_const (2*cfg.γ)).max
      (measurable_const.mul hm))).nat_ceil
  have he : Measurable (fun z : (Fin b → ℝ) × (Fin b → Finset (Agent k)) =>
      (⌈(k:ℝ) * max (cfg.a * (z.2 j).card / (2*cfg.γ)) (2*z.1 j)⌉₊ : ℝ≥0∞)) :=
    (measurable_of_countable (fun a : ℕ => (a:ℝ≥0∞))).comp hLimit
  exact (measurable_const.add he).pow_const _

theorem retained_cubic {k m : ℕ} (cfg : BurntListStage.Config k) (profile : Profile k)
    (hn : ∀ i, (profile i).total=1) (raw : Fin m → Point) (r : Fin (m+1) → ℝ) (seed : Seed)
    (D : RepairData k (m+1)) :
    let cs := BurntProbeReplay.cells (GridCells.grid raw) (grid_monotone raw)
    let result := BurntListStage.run cfg profile seed cs
    result.stopped=false → BurntProbeReplay.Retains r D result.lists →
      BurntProbeReplay.cubicCharge cfg profile cs seed =
        cardCubic cfg (gridMassTable profile raw hn).mean D.1 := by
  let cs := gridCells raw
  let result := BurntListStage.run cfg profile seed cs
  change result.stopped=false → BurntProbeReplay.Retains r D result.lists →
    BurntProbeReplay.cubicCharge cfg profile cs seed=cardCubic cfg (gridMassTable profile raw hn).mean D.1
  intro hs hD
  change (if result.stopped=false then _ else 0)=_
  rw [ite_eq_left hs]
  let e := finCongr (gridCells_length raw).symm
  rw [← e.sum_comp (fun j => (1+(BurntListLaw.listLimit cfg profile cs j seed:ℝ≥0∞))^3)]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨L,hList,hRoster,_⟩ := hD.2 j
  have hl : L∈result.lists := List.mem_of_getElem? hList
  have hCard : (D.1 j).card=L.length := by
    rw [hRoster,BurntListStage.roster,List.toFinset_card_of_nodup (result.cheapest_ok L hl).2.1]
    simp
  have hMean : BurntListLaw.cellMean profile (cs.get (e j))=(gridMassTable profile raw hn).mean j :=
    mean_on_grid profile hn raw j
  have hList' : result.lists[(e j).val]?=some L := hList
  simp only [BurntListLaw.listLimit,hCard,hMean,
    show BurntListStage.run cfg profile seed cs=result from rfl,hList',Option.getD_some]

private def isBlocked {k b : ℕ} : ProbeSweepResult k b → Bool := Sum.elim (fun _ => true) (fun _ => false)

private theorem measurable_isBlocked {k b : ℕ} : Measurable (isBlocked (k:=k) (b:=b)) :=
  measurable_const.sumElim measurable_const

private instance : IsProbabilityMeasure seedLaw := by unfold seedLaw; infer_instance

private def recordedOutcome {k m : ℕ} (cfg : BurntListStage.Config k)
    (profile : Profile k) (policy : CutPolicy k) (z : (Fin m → Point) × Seed) :=
  probeOutcome cfg profile policy z.1 (fun _ => 0) z.2

private theorem measurable_recordedOutcome {k m : ℕ} (cfg : BurntListStage.Config k)
    (profile : Profile k) (policy : CutPolicy k) :
    Measurable (recordedOutcome cfg profile policy (m:=m)) := by
  let X := (Fin m → Point) × Seed
  let Y := (Fin m → Point) × (Fin (m+1) → ℝ) × Seed
  let f (z : Y) := probeOutcome cfg profile policy z.1 z.2.1 z.2.2
  let g (z : X) : Y := (z.1,(fun _ => 0),z.2)
  have hf : Measurable f := measurable_probeOutcome cfg profile policy
  have hg : Measurable g := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  change Measurable (f ∘ g)
  exact hf.comp hg

private def recordedBlocked {k m : ℕ} (cfg : BurntListStage.Config k) (profile : Profile k)
    (policy : CutPolicy k) (z : (Fin m → Point) × Seed) : Bool :=
  isBlocked (recordedOutcome cfg profile policy z)

private theorem measurable_recordedBlocked {k m : ℕ} (cfg : BurntListStage.Config k)
    (profile : Profile k) (policy : CutPolicy k) :
    Measurable (recordedBlocked cfg profile policy (m:=m)) := by
  change Measurable (isBlocked ∘ recordedOutcome cfg profile policy (m:=m))
  exact measurable_isBlocked.comp (measurable_recordedOutcome cfg profile policy)

private def cubicOfOutcome {k b : ℕ} (cfg : BurntListStage.Config k) :
    (Fin b → ℝ) × ProbeSweepResult k b → ℝ≥0∞
  | (means,.inr (.inr (_,D))) => cardCubic cfg means D.1
  | _ => 0

private theorem measurable_cubicOfOutcome {k b : ℕ} (cfg : BurntListStage.Config k) :
    Measurable (cubicOfOutcome cfg (b:=b)) := by
  apply Replay.measurable_prod_sum
  · exact measurable_const
  · apply Replay.measurable_prod_sum
    · exact measurable_const
    · let X := (Fin b → ℝ) × (ℕ × RepairData k b)
      let Y := (Fin b → ℝ) × (Fin b → Finset (Agent k))
      let g (z : X) : Y := (z.1,z.2.2.1)
      let f (z : Y) := cardCubic cfg z.1 z.2
      have hg : Measurable g := measurable_fst.prodMk measurable_snd.snd.fst
      have hf : Measurable f := measurable_cardCubic cfg
      change Measurable (f ∘ g)
      exact hf.comp hg

private theorem measurable_grid_mean {k m : ℕ} (profile : Profile k)
    (hn : ∀ i, (profile i).total=1) :
    Measurable (fun x : Fin m → Point => (gridMassTable profile x hn).mean) := by
  apply Measurable.of_eval
  intro j
  change Measurable (fun x : Fin m → Point => (∑ i,(gridMassTable profile x hn).mass i j)/(k:ℝ))
  exact (Finset.measurable_sum _ (fun i _ => RoundAcceptance.measurable_gridTableMass profile hn i j)).div_const _

private def recordedBill {k m : ℕ} (cfg : BurntListStage.Config k) (profile : Profile k)
    (policy : CutPolicy k) (hn : ∀ i, (profile i).total=1)
    (z : (Fin m → Point) × Seed) : ℝ≥0∞ :=
  cubicOfOutcome cfg ((gridMassTable profile z.1 hn).mean, recordedOutcome cfg profile policy z)

private theorem measurable_recordedBill {k m : ℕ} (cfg : BurntListStage.Config k)
    (profile : Profile k) (policy : CutPolicy k) (hn : ∀ i, (profile i).total=1) :
    Measurable (recordedBill cfg profile policy hn (m:=m)) := by
  let X := (Fin m → Point) × Seed
  let g (z : X) := ((gridMassTable profile z.1 hn).mean, recordedOutcome cfg profile policy z)
  have hg : Measurable g := ((measurable_grid_mean profile hn (m:=m)).comp measurable_fst).prodMk
    (measurable_recordedOutcome cfg profile policy)
  change Measurable (cubicOfOutcome cfg ∘ g)
  exact (measurable_cubicOfOutcome cfg).comp hg

private theorem recorded_exact {k m : ℕ} (cfg : BurntListStage.Config k) (profile : Profile k)
    (policy : CutPolicy k) (hn : ∀ i, (profile i).total=1) (x : Fin m → Point) (u : Seed) :
    recordedBlocked cfg profile policy (x,u)=(BurntListStage.run cfg profile u (gridCells x)).stopped ∧
    recordedBill cfg profile policy hn (x,u)=BurntProbeReplay.cubicCharge cfg profile (gridCells x) u := by
  let res := BurntListStage.run cfg profile u (gridCells x)
  let obs := probeOutcome cfg profile policy x (fun _ => 0) u
  have hEq := probeOutcome_exact cfg profile policy x (fun _ => 0) u
  change (if res.stopped=true then obs=.inl () else
    ∃ A, obs=.inr (.inr (res.actualAfter,A)) ∧ BurntProbeReplay.Retains _ A res.lists) at hEq
  change isBlocked obs=res.stopped ∧
    cubicOfOutcome cfg ((gridMassTable profile x hn).mean,obs)=
      BurntProbeReplay.cubicCharge cfg profile (gridCells x) u
  cases hs : res.stopped with
  | true =>
    rw [ite_eq_left hs] at hEq
    constructor
    · rw [hEq]; rfl
    · rw [hEq]
      change 0=(if res.stopped=false then _ else 0)
      simp [hs]
  | false =>
    rw [ite_eq_right (show ¬res.stopped=true by simp [hs])] at hEq
    obtain ⟨A,hReady,hRet⟩ := hEq
    constructor
    · rw [hReady]; rfl
    · rw [hReady]
      exact (retained_cubic cfg profile hn x (fun _ => 0) u A hs hRet).symm

private theorem physical_grid_product {k : ℕ} (hk : 0<k) (policy : CutPolicy k)
    (h : History k) (qh : QueryHistory k) (m : ℕ) :
    let raw (u : Seed) := (GridStage.trace hk policy h qh m (GridStage.rankBlock u 0 m)).raw
    let φ (u : Seed) := (raw u,Replay.seedTail (2*m+1) u)
    Measurable φ ∧ seedLaw.map φ=(seedLaw.map raw).prod seedLaw := by
  let X := Fin m → Point
  let raw (u : Seed) : X := (GridStage.trace hk policy h qh m (GridStage.rankBlock u 0 m)).raw
  let d := 2*m+1
  let φ (u : Seed) : X × Seed := (raw u,Replay.seedTail d u)
  let μ := seedLaw.map raw
  have hmraw : Measurable raw := (GridStage.measurable_trace_raw hk policy h qh m).comp
    (RoundAcceptance.measurable_seedRankBlock 0 m)
  let prefixGrid (v : Fin d → Point) : X :=
    (GridStage.trace hk policy h qh m
      (fun j => (v ⟨2*j.val,by dsimp [d]; have := j.isLt; omega⟩,
        v ⟨2*j.val+1,by dsimp [d]; have := j.isLt; omega⟩))).raw
  have hPrefix : Measurable prefixGrid := (GridStage.measurable_trace_raw hk policy h qh m).comp
    (Measurable.of_eval fun _ => (measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hRawPrefix : (prefixGrid ∘ Replay.seedPrefix d)=raw := by
    funext u
    simp only [prefixGrid,Replay.seedPrefix,Function.comp_apply,raw]
    apply congrArg (fun ranks => (GridStage.trace hk policy h qh m ranks).raw)
    funext j
    simp [GridStage.rankBlock,GridStage.rankPair]
  have hφ : Measurable φ :=
    hmraw.prodMk (Measurable.of_eval fun j => measurable_pi_apply (d+j))
  have hProduct : seedLaw.map φ=μ.prod seedLaw := by
    have hx := PrefixLaws.fixedPrefixTail_product d prefixGrid hPrefix
    rw [hRawPrefix] at hx
    have heq : φ=(fun u => (prefixGrid (Replay.seedPrefix d u),Replay.seedTail d u)) := by
      funext u
      exact Prod.ext (congrFun hRawPrefix u).symm rfl
    rw [heq,hx]
  exact ⟨hφ,hProduct⟩

set_option maxHeartbeats 1800000 in
-- Assemble product measurability, exact cell moments, and the two event pullbacks.
/-- The observed stop and oversized test events each cost at most one percentage
point of trial success for one actual tape and any frozen legal history. -/
theorem physicalBudget {k m : ℕ} (p : Parameters.RoundParameters) (hp : p.Valid)
    (hk : 2*p.g≤k) (hm : m+1=p.cells k)
    (cfg : BurntListStage.Config k) (hγ : cfg.γ=p.γ) (hδ : cfg.δ=Parameters.δ)
    (profile : Profile k) (hn : ∀ i, (profile i).total=1)
    (policy : CutPolicy k) (hl : policy.Legal profile) (h : History k) (qh : QueryHistory k)
    (w : Agent k → ℝ) (hw : TrialTest.WeightsValid w cfg.a) :
    let raw (u : Seed) := (GridStage.trace cfg.agents_pos policy h qh m (GridStage.rankBlock u 0 m)).raw
    let cs (u : Seed) := BurntProbeReplay.cells (GridCells.grid (raw u)) (grid_monotone (raw u))
    let tail (u : Seed) := Replay.seedTail (2*m+1) u
    let E : Set Seed := {u | (BurntListStage.run cfg profile (tail u) (cs u)).stopped=true}
    let F : Set Seed := {u | ((p.C₀*k:ℕ):ℝ≥0∞)<BurntProbeReplay.cubicCharge cfg profile (cs u) (tail u)}
    MeasurableSet E ∧ seedLaw E≤1/100 ∧ MeasurableSet F ∧ seedLaw F≤1/100 := by
  let X := Fin m → Point
  let raw (u : Seed) : X :=
    (GridStage.trace cfg.agents_pos policy h qh m (GridStage.rankBlock u 0 m)).raw
  let d := 2*m+1
  let φ (u : Seed) : X × Seed := (raw u,Replay.seedTail d u)
  let cs := gridCells (m:=m)
  let μ := seedLaw.map raw
  let ν := GridStage.averageLaw profile
  let B := recordedBlocked cfg profile policy (m:=m)
  let F := recordedBill cfg profile policy hn (m:=m)
  have hB : Measurable B := measurable_recordedBlocked cfg profile policy
  have hF : Measurable F := measurable_recordedBill cfg profile policy hn
  have hExact := recorded_exact cfg profile policy hn (m:=m)
  have hmraw : Measurable raw := (GridStage.measurable_trace_raw cfg.agents_pos policy h qh m).comp
    (RoundAcceptance.measurable_seedRankBlock 0 m)
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hmraw.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (GridStage.averageLaw profile)
    rw [← GridStage.sample_law cfg.agents_pos profile hn policy hl qh]
    infer_instance
  let _ : NullSingletonClass ν := ⟨fun _ => by
    simp [ν,GridStage.averageLaw,Measure.smul_apply,Measure.finsetSum_apply]⟩
  let mass (j : Fin (p.cells k)) (x : X) := ν (GridCells.ownedCell x (j.cast hm.symm))
  have hMass (j : Fin (p.cells k)) : Measurable (mass j) :=
    RoundAcceptance.measurable_ownedCell_mass ν _
  have hLen (x : X) : (cs x).length=p.cells k := (gridCells_length x).trans hm
  have hTotal (x : X) : (∑ j : Fin (cs x).length,BurntListLaw.cellMean profile ((cs x).get j))≤1 := by
    rw [← (finCongr (gridCells_length x).symm).sum_comp (fun j =>
      BurntListLaw.cellMean profile ((cs x).get j))]
    apply le_of_eq
    calc
      _ = ∑ j,(gridMassTable profile x hn).mean j :=
        Finset.sum_congr rfl (fun j _ => mean_on_grid profile hn x j)
      _ = 1 := mean_sum cfg.agents_pos _
  have hMassEq (j : Fin (p.cells k)) (x : X) :
      BurntListLaw.cellMean profile ((cs x).get (j.cast (hLen x).symm))=(mass j x).toReal := by
    have hIndex : j.cast (hLen x).symm = ((j.cast hm.symm).cast (gridCells_length x).symm) := Fin.ext rfl
    rw [hIndex,mean_on_grid profile hn x,RoundAcceptance.gridMassTable_mean_eq]
  have hMom (j : Fin (p.cells k)) : (∫⁻ x,mass j x ^ 3 ∂μ)=
      (((p.cells k+2).choose 3:ℕ):ℝ≥0∞)⁻¹ := by
    unfold μ
    rw [lintegral_map ((hMass j).pow_const _) hmraw]
    rw [← show m+3=p.cells k+2 by omega]
    exact RoundAcceptance.physical_grid_cell_thirdMoment cfg.agents_pos profile hn policy hl h qh m 0
      (j.cast hm.symm)
  obtain ⟨_,hFProd⟩ := BurntProbeReplay.sampledCubicFailure μ p hp hk cfg profile cs hγ hLen w hw
    mass hMass (fun _ _ => measure_ne_top ν _) hMassEq hMom F hF (fun x u => (hExact x u).2)
  have hBProd := BurntProbeReplay.sampledBlockedProbability μ p hp hk cfg profile cs hγ hδ hLen w hw
    hTotal B hB (fun x u => (hExact x u).1)
  obtain ⟨hφ,hProduct⟩ := physical_grid_product cfg.agents_pos policy h qh m
  have hEvtB : MeasurableSet {z : X × Seed | B z=true} := hB (measurableSet_singleton true)
  have hEvtF : MeasurableSet {z : X × Seed | ((p.C₀*k:ℕ):ℝ≥0∞)<F z} :=
    measurableSet_lt measurable_const hF
  have hPull (E : Set (X × Seed)) (hE : MeasurableSet E) :
      seedLaw (φ ⁻¹' E)=(μ.prod seedLaw) E := by
    rw [← Measure.map_apply hφ hE,hProduct]
  have hBSet : {u | (BurntListStage.run cfg profile (Replay.seedTail d u) (cs (raw u))).stopped=true}=
      φ ⁻¹' {z : X × Seed | B z=true} := by
    ext u
    exact iff_of_eq (congrArg (·=true) (hExact (raw u) (Replay.seedTail d u)).1.symm)
  have hFSet : {u | ((p.C₀*k:ℕ):ℝ≥0∞)<
      BurntProbeReplay.cubicCharge cfg profile (cs (raw u)) (Replay.seedTail d u)}=
      φ ⁻¹' {z : X × Seed | ((p.C₀*k:ℕ):ℝ≥0∞)<F z} := by
    ext u
    exact iff_of_eq (congrArg (fun s : ℝ≥0∞ => ((p.C₀*k:ℕ):ℝ≥0∞)<s)
      (hExact (raw u) (Replay.seedTail d u)).2.symm)
  let block : Set Seed := {u | (BurntListStage.run cfg profile (Replay.seedTail d u) (cs (raw u))).stopped=true}
  let cube : Set Seed := {u | ((p.C₀*k:ℕ):ℝ≥0∞)<
    BurntProbeReplay.cubicCharge cfg profile (cs (raw u)) (Replay.seedTail d u)}
  change MeasurableSet block ∧ seedLaw block≤1/100 ∧ MeasurableSet cube ∧ seedLaw cube≤1/100
  unfold block cube
  rw [hBSet,hFSet,hPull _ hEvtB,hPull _ hEvtF]
  exact ⟨hφ hEvtB,hBProd,hφ hEvtF,hFProd⟩

end RandomizedProportionalCake.Upper.BurntProbeBudget
