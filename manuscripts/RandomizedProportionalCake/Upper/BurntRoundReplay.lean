import RandomizedProportionalCake.Upper.BurntProbeReplay
import RandomizedProportionalCake.Upper.RoundAcceptance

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

def observationSteps (k m cap budget : ℕ) : ℕ :=
  3*m+(1+(m+1))+2*cap+3*budget+6*k+1

def observationQueries (k m cap budget : ℕ) : ℕ :=
  m+(m+1)+cap+budget+2*k


open TrialReplay

/-- Replay bounded repair under any history-stable implementation of its active command. -/
theorem replay_repairs {k b T : ℕ} (prog : Protocol k) (profile : Profile k)
    (policy : CutPolicy k) (seed : Seed) (h : History k) (qh : QueryHistory k) (d t : ℕ)
    (initial : RepairWork k b T) (P : History k → Prop) (hP : P h)
    (hpush : ∀ H e, P H → P (H.push e))
    (hnext : ∀ H q, P H → (Calls.scan (repairStep .burntCake) h.1 initial H).action .burntCake
      = .inr q → prog.next H = .inl (.inl q)) :
    let out := repairTrace .burntCake profile initial h qh t
    prog.runFrom profile policy seed (.running h qh d) out.paid =
      .running out.history out.transcript d ∧
    Calls.scan (repairStep .burntCake) h.1 initial out.history = out.work ∧ P out.history := by
  dsimp only
  have keep (n : ℕ) : P (repairTrace .burntCake profile initial h qh n).history :=
    repairTrace_history_invariant .burntCake profile initial h qh P hP hpush n
  have scan (n : ℕ) :
      Calls.scan (repairStep .burntCake) h.1 initial
          (repairTrace .burntCake profile initial h qh n).history =
        (repairTrace .burntCake profile initial h qh n).work :=
    (repairProtocol_replays .burntCake profile policy seed h qh d initial
      (fun _ => frontStop) measurable_const n).2
  refine ⟨?_, scan t, keep t⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    let pre := repairTrace .burntCake profile initial h qh t
    cases he : pre.work.action .burntCake with
    | inl _ =>
      have eq : repairTrace .burntCake profile initial h qh (t+1) = pre := by
        change (match pre.work.action .burntCake with | .inl _ => pre | .inr _ => _) = pre
        rw [he]
      rwa [eq]
    | inr q =>
      have hn : prog.next pre.history = .inl (.inl q) :=
        hnext _ _ (keep t) (by rw [scan t]; exact he)
      let out : RepairTrace k b T :=
        ⟨pre.work.respond .burntCake (runEval profile q), pre.history.push (.inl (q, runEval profile q)),
          pre.transcript.push (.inl (q, runEval profile q)), pre.paid + 1⟩
      have eq : repairTrace .burntCake profile initial h qh (t+1) = out := by
        change (match pre.work.action .burntCake with | .inl _ => pre | .inr _ => _) = out
        rw [he]
      rw [eq]
      change prog.runFrom profile policy seed (.running h qh d) (pre.paid+1) = _
      rw [Protocol.runFrom, ih, Protocol.advance, hn]
      rfl

/-- Replay the reserved random block and all paid suggestions without modifying the query transcript
used by the cut policy. -/
theorem replay_suggestions {k m : ℕ} (hk : 0 < k) (p c : Point)
    (prog : Protocol k) (profile : Profile k) (policy : CutPolicy k) (seed : Seed)
    (h : History k) (qh : QueryHistory k) (d : ℕ)
    (anchor : ℕ × ((Fin m → Point) × RepairData k (m + 1))) (hstart : anchor.1 = h.1)
    (P : History k → Prop) (hP : P h) (hpush : ∀ H e, P H → P (H.push e))
    (hnext : ∀ H, P H → prog.next H =
      suggestionsNext hk .burntCake p c (fun _ => frontStop) (anchor,H)) :
    let hd := fixedDrawHistory h seed d (4 * k)
    let inp := suggestionsInput p c (anchor,hd)
    let out := suggestionSeriesTrace hk .burntCake profile policy inp.2 inp.1 (hd,qh)
    let count := suggestionSeriesCost inp.2.2 inp.1
    prog.runFrom profile policy seed (.running h qh d) (4*k+count) =
      .running out.1 out.2 (d+4*k) ∧
    out.2.1 = qh.1+count ∧ count ≤ 2*k ∧ prog.next out.1 = frontStop ∧ P out.1 := by
  dsimp only
  let prep : Protocol k := fixedDrawProtocol h.1 (4 * k) (fun _ => frontStop) measurable_const
  let hd := fixedDrawHistory h seed d (4 * k)
  let inp := suggestionsInput p c (anchor, hd)
  let stage := suggestionSeriesProtocol hk .burntCake (fun _ => frontStop) measurable_const
    inp.1 inp.2 hd.1
  let out := suggestionSeriesTrace hk .burntCake profile policy inp.2 inp.1 (hd, qh)
  let count := suggestionSeriesCost inp.2.2 inp.1
  let start : RunState k := .running h qh d
  let mid : RunState k := .running hd qh (d + 4 * k)
  let term : RunState k := .running out.1 out.2 (d + 4 * k)
  have hpref (t : ℕ) (hw : t ≤ 4 * k) :
      prep.runFrom profile policy seed start t =
        .running (fixedDrawHistory h seed d t) qh (d + t) :=
    fixedDrawProtocol_replays (4 * k) (fun _ => frontStop) measurable_const
      profile policy seed h qh d t hw
  have hphase : prog.runFrom profile policy seed start (4 * k) = mid := by
    rw [runFrom_eq_of_next_eq profile policy seed prog prep start (4 * k)]
    · exact hpref _ le_rfl
    · intro t ht H Q dx he
      have hρ := trialRunFrom_history_invariant prep profile policy seed P h qh d
        hP hpush t H Q dx he
      have heq := hpref t ht.le
      rw [he] at heq
      have hhist : H = fixedDrawHistory h seed d t := (RunState.running.inj heq).1
      have ht' : H.1 < h.1 + 4 * k := by
        rw [hhist, fixedDrawHistory_length]
        omega
      have hbefore : H.1 < anchor.1 + 4 * k := by rw [show anchor.1 = h.1 from hstart]; exact ht'
      rw [hnext H hρ]
      simp [suggestionsNext, hbefore, prep, fixedDrawProtocol, fixedDrawNext, ht']
  have hD : P hd := trialRunFrom_history_invariant prep profile policy seed P h qh d
    hP hpush _ _ _ _ (hpref _ le_rfl)
  have hlen : hd.1 = anchor.1 + 4 * k := by
    change (fixedDrawHistory h seed d (4 * k)).1 = anchor.1 + 4 * k
    rw [fixedDrawHistory_length, show anchor.1 = h.1 from hstart]
  let Q (H : History k) : Prop :=
    P H ∧ anchor.1 + 4 * k ≤ H.1 ∧ suggestionsInput p c (anchor, H) = inp
  have hQ : Q hd := ⟨hD, hlen.ge, rfl⟩
  have hQpush (H : History k) (e : Event k) (hw : Q H) : Q (H.push e) :=
    ⟨hpush H e hw.1, hw.2.1.trans (Nat.le_succ _),
      (suggestionsInput_push_after_draws p c anchor H e hw.2.1).trans hw.2.2⟩
  have sameStep (H : History k) (hw : Q H) : prog.next H = stage.next H := by
    have hn : ¬H.1 < anchor.1 + 4 * k := not_lt.mpr hw.2.1
    rw [hnext H hw.1]
    simp [suggestionsNext, hn, hw.2.2, stage, suggestionSeriesProtocol, hlen]
  have hr := suggestionSeriesProtocol_replays hk .burntCake inp.2 inp.1 profile policy seed
    hd qh (d + 4 * k) (fun _ => frontStop) measurable_const
  have ht : stage.runFrom profile policy seed mid count = term := hr.1
  have hcost : out.2.1 = qh.1 + count := hr.2.2.1
  have hc : count ≤ 2 * k := by
    exact (suggestionSeriesCost_le inp.2.2 inp.1).trans
      (Nat.mul_le_mul_left _ anchor.2.2.unlistedRoster_length_le)
  have hfinish (H : History k) (hw : Q H) : prog.next H = stage.next H := sameStep H hw
  change prog.runFrom profile policy seed start (4 * k + count) = term ∧
    out.2.1 = qh.1 + count ∧ count ≤ 2*k ∧ prog.next out.1 = frontStop ∧ P out.1
  have hterminal : Q out.1 :=
    trialRunFrom_history_invariant stage profile policy seed Q hd qh
      (d + 4 * k) hQ hQpush count out.1 out.2 (d + 4 * k) ht
  refine ⟨?_, hcost, hc, (hfinish out.1 hterminal).trans hr.2.2.2, hterminal.1⟩
  · rw [trialRunFrom_add, hphase, runFrom_eq_of_next_eq profile policy seed prog stage mid count]
    · exact ht
    · intro l _ H QH dx he
      exact hfinish H (trialRunFrom_history_invariant stage profile policy seed Q hd qh
        (d + 4 * k) hQ hQpush l H QH dx he)


/-- Execute a fixed private block inside any controller whose next action is
the reserved draw throughout the block. -/
theorem replay_draw_block {k : ℕ} (prog : Protocol k) (profile : Profile k)
    (policy : CutPolicy k) (seed : Seed) (h : History k) (qh : QueryHistory k) (d n : ℕ)
    (P : History k → Prop) (hP : P h) (hpush : ∀ H e, P H → P (H.push e))
    (hnext : ∀ H, P H → H.1 < h.1 + n → prog.next H = .inr (.inl ())) :
    prog.runFrom profile policy seed (.running h qh d) n =
      .running (fixedDrawHistory h seed d n) qh (d+n) ∧ P (fixedDrawHistory h seed d n) := by
  let aux : Protocol k := fixedDrawProtocol h.1 n (fun _ => frontStop) measurable_const
  have ha (t : ℕ) (ht : t ≤ n) : aux.runFrom profile policy seed (.running h qh d) t =
      .running (fixedDrawHistory h seed d t) qh (d+t) :=
    fixedDrawProtocol_replays n (fun _ => frontStop) measurable_const profile policy seed h qh d t ht
  refine ⟨?_, trialRunFrom_history_invariant aux profile policy seed P h qh d hP hpush
    n _ _ _ (ha n le_rfl)⟩
  rw [runFrom_eq_of_next_eq profile policy seed prog aux _ n]
  · exact ha n le_rfl
  · intro t ht H Q dx he
    have hPH := trialRunFrom_history_invariant aux profile policy seed P h qh d hP hpush
      t H Q dx he
    have hh := (RunState.running.inj (he.symm.trans (ha t ht.le))).1
    have hlt : H.1 < h.1+n := by rw [hh,fixedDrawHistory_length]; omega
    rw [hnext H hPH hlt]
    simp [aux,fixedDrawProtocol,fixedDrawNext,hlt]


/-- On a completed, retained probe transcript, replay the exact repair ranks
and reduced suggestions through the actual physical command. -/
theorem suffix_after_probes {k m : ℕ} (cfg : BurntListStage.Config k) (p c : Point)
    (a : ℝ) (entry T : ℕ) (profile : Profile k) (policy : CutPolicy k) (seed : Seed)
    (h : History k) (qh : QueryHistory k) (d spent : ℕ)
    (raw : Fin m → Point) (S : RepairData k (m+1)) (hg : GridStage.GoodRaw raw)
    (hlen : h.1 = burntProbeDrawStart m entry + cfg.cap + spent)
    (P : History k → Prop) (hP : P h) (hpush : ∀ H e, P H → P (H.push e))
    (hread : ∀ H, P H → observedGridCuts m entry H = raw ∧
      burntProbeAt cfg a m entry H = .inr (.inr (spent,S))) :
    let prog := burntObservation cfg p c a m entry T
    let pre := fixedDrawHistory h seed d (2*T)
    let initial : RepairWork k (m+1) T :=
      (0,GridCells.grid raw,GridStage.rankBlock seed d T,S)
    let rep := repairTrace .burntCake profile initial pre qh T
    let anchor := (rep.history.1,raw,rep.work.2.2.2)
    let off := d+2*T
    let sdraw := fixedDrawHistory rep.history seed off (4*k)
    let inp := suggestionsInput p c (anchor,sdraw)
    let evals := suggestionSeriesCost inp.2.2 inp.1
    let out := suggestionSeriesTrace cfg.agents_pos .burntCake profile policy inp.2 inp.1
      (sdraw,rep.transcript)
    prog.runFrom profile policy seed (.running h qh d) (2*T+rep.paid) =
      .running rep.history rep.transcript off ∧
    prog.next rep.history = .inr (.inl ()) ∧
    prog.runFrom profile policy seed (.running h qh d) (2*T+rep.paid+(4*k+evals)+1) =
      .returned out.1 ⟨0,Fin.elim0⟩ out.2.1 ∧
    evals ≤ 2*k ∧ out.2.1 = qh.1+rep.paid+evals ∧
    observedGridCuts m entry out.1 = raw ∧
    burntProbeAt cfg a m entry out.1 = .inr (.inr (spent,S)) ∧
    P out.1 ∧
    (∀ i, burntCandidate cfg p c a m entry T out.1 i = suggestCandidate p c (anchor,out.1) i) ∧
    burntTailSuggestions T (burntTailInputAt cfg m entry out.1 (spent,S)) = (anchor,out.1) := by
  dsimp only
  let prog := burntObservation cfg p c a m entry T
  let pre := fixedDrawHistory h seed d (2*T)
  let initial : RepairWork k (m+1) T :=
    (0,GridCells.grid raw,GridStage.rankBlock seed d T,S)
  let rep := repairTrace .burntCake profile initial pre qh T
  let anchor := (rep.history.1,raw,rep.work.2.2.2)
  let off := d+2*T
  let sdraw := fixedDrawHistory rep.history seed off (4*k)
  let inp := suggestionsInput p c (anchor,sdraw)
  let evals := suggestionSeriesCost inp.2.2 inp.1
  let out := suggestionSeriesTrace cfg.agents_pos .burntCake profile policy inp.2 inp.1
    (sdraw,rep.transcript)
  let tail (H : History k) : BurntTailInput k m := (raw,h.1,S,H)
  let Later (H : History k) := P H ∧ h.1 ≤ H.1
  have pushLater (H : History k) (e : Event k) (hp : Later H) : Later (H.push e) :=
    ⟨hpush H e hp.1,hp.2.trans (Nat.le_succ _)⟩
  have nextTail (H : History k) (hp : Later H) :
      prog.next H = burntTailCommand cfg.agents_pos p c T (tail H) := by
    obtain ⟨hr,hprobe⟩ := hread H hp.1
    have ht : burntProbeDrawStart m entry + cfg.cap ≤ H.1 := by omega
    have hand : frontAction cfg.agents_pos m entry H = .inl () := by
      apply frontAction_handoff
      · unfold burntProbeDrawStart at ht; omega
      · rw [hr]; exact hg
    have he : burntTailInputAt cfg m entry H (spent,S) = tail H := by
      simp [burntTailInputAt,tail,hr,hlen]
    change burntTrialNext cfg p c a m entry T H = _
    rw [burntTrialNext,hand,Sum.elim_inl,burntTrialAfterFront,ite_eq_right (not_lt.mpr ht),
      hprobe,Sum.elim_inr,Sum.elim_inr,he]
  have hd := replay_draw_block prog profile policy seed h qh d (2*T) Later ⟨hP,le_rfl⟩
    pushLater (by
      intro H hp hlt
      rw [nextTail H hp]
      simp [burntTailCommand,burntTailSnapshot,burntTailStart,afterListsCommand,tail,hlt])
  have preLen : pre.1 = h.1+2*T := fixedDrawHistory_length h seed d (2*T)
  have preInitial : burntTailStart T (tail pre) = (pre.1,initial) := by
    change (h.1+2*T,0,GridCells.grid raw,
      repairPairs (observedDrawBlock (2*T) h.1 pre),S) = _
    rw [preLen,show repairPairs (observedDrawBlock (2*T) h.1 pre) =
      GridStage.rankBlock seed d T from observedRepairPairs h seed d T]
  let Q (H : History k) := Later H ∧ pre.1 ≤ H.1 ∧
    burntTailStart T (tail H) = (pre.1,initial)
  have pushQ (H : History k) (e : Event k) (hh : Q H) : Q (H.push e) := by
    have hb : h.1+2*T ≤ H.1 := preLen ▸ hh.2.1
    refine ⟨pushLater H e hh.1,hh.2.1.trans (Nat.le_succ _),?_⟩
    simpa only [burntTailStart,tail,observedDrawBlock_push_after (2*T) h.1 H e hb] using hh.2.2
  have snap (H : History k) (hh : Q H) :
      burntTailSnapshot T (tail H) =
        (pre.1,Calls.scan (repairStep .burntCake) pre.1 initial H) := by
    simp only [burntTailSnapshot,hh.2.2]
    rfl
  have repRun := replay_repairs prog profile policy seed pre qh off T initial Q
    ⟨hd.2,le_rfl,preInitial⟩ pushQ (by
      intro H q hh hact
      rw [nextTail H hh.1]
      simp [burntTailCommand,afterListsCommand,snap H hh,tail,not_lt.mpr hh.2.1,hact])
  have repDone : rep.work.action .burntCake = .inl () :=
    repairTrace_handoff .burntCake profile initial pre qh
  have repCounts := repairTrace_counts .burntCake profile initial pre qh T
  have repAnchor : pre.1 + rep.work.1 = rep.history.1 := by
    have hi : rep.work.1 = rep.paid := by simpa [initial] using repCounts.2.2.2.1
    rw [hi]
    exact repCounts.2.1.symm
  let R (H : History k) := Q H ∧ Calls.scan (repairStep .burntCake) pre.1 initial H = rep.work
  have pushR (H : History k) (e : Event k) (hh : R H) : R (H.push e) := by
    refine ⟨pushQ H e hh.1,?_⟩
    rw [Calls.scan_push _ _ _ _ _ hh.1.2.1,hh.2]
    exact repairStep_inactive .burntCake _ repDone e
  have phase (H : History k) (hh : R H) :
      burntTailSuggestions T (tail H) = (anchor,H) := by
    simp only [burntTailSuggestions,snap H hh.1,hh.2]
    change ((pre.1+rep.work.1,raw,rep.work.2.2.2),H) = _
    rw [repAnchor]
  have nextS (H : History k) (hh : R H) :
      prog.next H = suggestionsNext cfg.agents_pos .burntCake p c
        (fun _ => frontStop) (anchor,H) := by
    rw [nextTail H hh.1.1]
    simp [burntTailCommand,afterListsCommand,snap H hh.1,hh.2,tail,repDone,
      not_lt.mpr hh.1.2.1,phase H hh]
  have hReady : R rep.history := ⟨repRun.2.2,repRun.2.1⟩
  have sugRun := replay_suggestions cfg.agents_pos p c prog profile policy seed rep.history
    rep.transcript off anchor rfl R hReady pushR nextS
  have hstart : prog.runFrom profile policy seed (.running h qh d) (2*T+rep.paid) =
      .running rep.history rep.transcript off := by
    rw [trialRunFrom_add,hd.1]
    exact repRun.1
  have hmark : prog.next rep.history = .inr (.inl ()) := by
    rw [nextS _ hReady]
    have hp : rep.history.1 < anchor.1+4*k := by
      have hk := cfg.agents_pos
      change rep.history.1 < rep.history.1+4*k
      omega
    simp [suggestionsNext,hp]
  have hreturned : prog.runFrom profile policy seed (.running h qh d)
      (2*T+rep.paid+(4*k+evals)+1) = .returned out.1 ⟨0,Fin.elim0⟩ out.2.1 := by
    rw [Protocol.runFrom,trialRunFrom_add,hstart,sugRun.1,Protocol.advance,sugRun.2.2.2.1]
    rfl
  have hn : out.2.1 = qh.1+rep.paid+evals := sugRun.2.1.trans
    (congrArg (fun n => n+evals) repCounts.2.2.1)
  have hf : R out.1 := sugRun.2.2.2.2
  obtain ⟨hraw,hprobe⟩ := hread out.1 hf.1.1.1
  have endPhase : burntTailSuggestions T (burntTailInputAt cfg m entry out.1 (spent,S)) =
      (anchor,out.1) := by
    rw [show burntTailInputAt cfg m entry out.1 (spent,S) = tail out.1 by
          simp [burntTailInputAt,tail,hraw,hlen],phase _ hf]
  refine ⟨hstart,hmark,hreturned,sugRun.2.2.1,hn,hraw,hprobe,hf.1.1.1,?_,endPhase⟩
  intro i
  unfold burntCandidate
  rw [hprobe]
  change suggestCandidate p c (burntTailSuggestions T
    (burntTailInputAt cfg m entry out.1 (spent,S))) i = _
  rw [endPhase]

/-- The physical observation reserves exactly the configured number of probe
ranks and then follows every paid row in the certified recorded sweep. -/
theorem replay_probes {k m : ℕ} (cfg : BurntListStage.Config k) (p c : Point)
    (entry T : ℕ) (profile : Profile k) (policy : CutPolicy k) (seed : Seed)
    (h : History k) (qh : QueryHistory k) (d : ℕ)
    (raw : Fin m → Point) (hlen : h.1 = burntProbeDrawStart m entry)
    (hraw : observedGridCuts m entry h = raw) (hgood : GridStage.GoodRaw raw) :
    let G := GridCells.grid raw
    let Gmono := (GridCells.strictMono_grid raw hgood.1 hgood.2).monotone
    let prog := burntObservation cfg p c cfg.a m entry T
    let pre := fixedDrawHistory h seed d cfg.cap
    let result := BurntListStage.run cfg profile (Replay.seedTail d seed) (BurntProbeReplay.cells G Gmono)
    let endAt := BurntProbeReplay.rowsToHistory (pre,qh) result.rows
    prog.runFrom profile policy seed (.running h qh d) (cfg.cap+result.rows.length) =
      .running endAt.1 endAt.2 (d+cfg.cap) ∧
    endAt.1.1 = h.1+cfg.cap+result.rows.length ∧ endAt.2.1 = qh.1+result.rows.length ∧
    (∀ events : List (Event k), observedGridCuts m entry (events.foldl History.push endAt.1) = raw) ∧
    (if result.stopped then
      burntProbeAt cfg cfg.a m entry endAt.1 = .inl () ∧ prog.next endAt.1 = frontStop
    else ∃ S : RepairData k (m+1),
      BurntProbeReplay.Retains (observedReferenceMass m entry h) S result.lists ∧
      (∀ events : List (Event k), burntProbeAt cfg cfg.a m entry
        (events.foldl History.push endAt.1) = .inr (.inr (result.rows.length,S)))) := by
  dsimp only
  let G := GridCells.grid raw
  let Gmono := (GridCells.strictMono_grid raw hgood.1 hgood.2).monotone
  let prog := burntObservation cfg p c cfg.a m entry T
  let pre := fixedDrawHistory h seed d cfg.cap
  let result := BurntListStage.run cfg profile (Replay.seedTail d seed) (BurntProbeReplay.cells G Gmono)
  let endAt := BurntProbeReplay.rowsToHistory (pre,qh) result.rows
  let showProbe (H : History k) := burntListProbe cfg (observedReferenceMass m entry h)
    (cfg.a,G,(fun j : Fin cfg.cap => seed (d+j.val)),pre.1,H)
  let P (H : History k) := h.1 ≤ H.1 ∧ observedGridCuts m entry H = raw
  have pushP (H : History k) (e : Event k) (hp : P H) : P (H.push e) := by
    have hs := hp.1
    have hb : entry+3*m ≤ H.1 := by unfold burntProbeDrawStart at hlen; omega
    refine ⟨hp.1.trans (Nat.le_succ _),?_⟩
    rw [← hp.2]
    funext j
    have hj := j.isLt
    have ht : entry+3*j.val+2 < H.1 := by omega
    simp only [observedGridCuts,cutAt,observedEvent_push_old H e _ ht]
  have nextFront (H : History k) (hh : P H) :
      prog.next H = burntTrialAfterFront cfg p c cfg.a m entry T H := by
    have hs : entry+3*m+1+(m+1) ≤ H.1 := hlen.symm.trans_le hh.1
    have hG : GridStage.GoodRaw (observedGridCuts m entry H) := hh.2.symm ▸ hgood
    change burntTrialNext cfg p c cfg.a m entry T H = _
    rw [burntTrialNext,frontAction_handoff cfg.agents_pos _ _ _ hs hG]
    rfl
  have hDraw := replay_draw_block prog profile policy seed h qh d cfg.cap P ⟨le_rfl,hraw⟩
    pushP (by
      intro H hh ht
      rw [nextFront H hh]
      simp [burntTrialAfterFront,← hlen,ht])
  have preLen : pre.1 = h.1+cfg.cap := fixedDrawHistory_length _ _ _ _
  have rowsCount (rows : List (BurntListStage.Row k)) (s : History k × QueryHistory k) :
      (BurntProbeReplay.rowsToHistory s rows).1.1 = s.1.1+rows.length ∧
      (BurntProbeReplay.rowsToHistory s rows).2.1 = s.2.1+rows.length := by
    induction rows generalizing s with
    | nil => simp [BurntProbeReplay.rowsToHistory]
    | cons row rows ih =>
      obtain ⟨h₁,h₂⟩ := ih (s.1.push (.inl row),s.2.push (.inl row))
      change _ = (s.1.1+1)+rows.length at h₁
      change _ = (s.2.1+1)+rows.length at h₂
      change (BurntProbeReplay.rowsToHistory (s.1.push (.inl row),s.2.push (.inl row)) rows).1.1
          = s.1.1+(rows.length+1) ∧
        (BurntProbeReplay.rowsToHistory (s.1.push (.inl row),s.2.push (.inl row)) rows).2.1
          = s.2.1+(rows.length+1)
      constructor <;> omega
  have rowEvents (rows : List (BurntListStage.Row k)) (s : History k × QueryHistory k) :
      (BurntProbeReplay.rowsToHistory s rows).1 =
        (rows.map fun row => (Sum.inl row : Event k)).foldl History.push s.1 := by
    induction rows generalizing s with
    | nil => rfl
    | cons row rows ih =>
      exact ih (s.1.push (.inl row),s.2.push (.inl row))
  have foldP (events : List (Event k)) (H : History k) (hH : P H) :
      P (events.foldl History.push H) := by
    induction events generalizing H with
    | nil => exact hH
    | cons hd tl ih => exact ih (H.push hd) (pushP _ _ hH)
  have decode (rows : List (BurntListStage.Row k)) (events : List (Event k)) :
      burntProbeAt cfg cfg.a m entry
          (events.foldl History.push (BurntProbeReplay.rowsToHistory (pre,qh) rows).1) =
        showProbe (events.foldl History.push (BurntProbeReplay.rowsToHistory (pre,qh) rows).1) := by
    rw [rowEvents,← List.foldl_append]
    simpa only [hraw] using BurntProbeReplay.burntProbeAt_fixed cfg m entry h hlen seed d _
  have decodeNow (rows : List (BurntListStage.Row k)) :
      burntProbeAt cfg cfg.a m entry (BurntProbeReplay.rowsToHistory (pre,qh) rows).1 =
        showProbe (BurntProbeReplay.rowsToHistory (pre,qh) rows).1 :=
    decode rows []
  let aux := burntProbeProtocol cfg (observedReferenceMass m entry h,cfg.a,G,
    fun j : Fin cfg.cap => seed (d+j.val)) pre.1
  let mid : RunState k := .running pre qh (d+cfg.cap)
  have link := BurntProbeReplay.probeReplay cfg G Gmono (observedReferenceMass m entry h)
    profile policy seed d (pre,qh)
  have active (t : ℕ) (ht : t < result.rows.length) :
      let H := (BurntProbeReplay.rowsToHistory (pre,qh) (result.rows.take t)).1
      prog.next H = aux.next H := by
    dsimp only
    let rows := result.rows.take t
    let curr := BurntProbeReplay.rowsToHistory (pre,qh) rows
    have ha : P curr.1 := by
      change P (BurntProbeReplay.rowsToHistory (pre,qh) rows).1
      rw [rowEvents]
      exact foldP _ _ hDraw.2
    have htime : burntProbeDrawStart m entry + cfg.cap ≤ curr.1.1 := by
      have ht := (rowsCount rows (pre,qh)).1
      change curr.1.1 = pre.1+rows.length at ht
      omega
    have hEq : aux.next curr.1 =
      (burntProbeAt cfg cfg.a m entry curr.1).elim (fun _ => frontStop)
        (Sum.elim (fun q => .inl (.inl q)) (fun _ => frontStop)) := by
      rw [show burntProbeAt cfg cfg.a m entry curr.1 = showProbe curr.1 from decodeNow rows]
      rfl
    have hNoStop : aux.next curr.1 ≠ frontStop := by
      intro he
      have hr := link.1 (t+1) (Nat.succ_le_of_lt ht)
      have hpre : aux.runFrom profile policy seed mid t =
          .running curr.1 curr.2 (d+cfg.cap) := link.1 t ht.le
      change aux.runFrom profile policy seed mid (t+1) = .running _ _ _ at hr
      rw [Protocol.runFrom,hpre,Protocol.advance,he] at hr
      contradiction
    change prog.next curr.1 = aux.next curr.1
    rw [nextFront _ ha,burntTrialAfterFront,ite_eq_right (not_lt.mpr htime),hEq]
    cases he : burntProbeAt cfg cfg.a m entry curr.1 with
    | inl u => exact (hNoStop (by rw [hEq,he]; rfl)).elim
    | inr opt =>
      cases opt with
      | inl q => rfl
      | inr S => exact (hNoStop (by rw [hEq,he]; rfl)).elim
  have hpref : prog.runFrom profile policy seed mid result.rows.length =
      .running endAt.1 endAt.2 (d+cfg.cap) := by
    rw [runFrom_eq_of_next_eq profile policy seed prog aux mid result.rows.length]
    · have hr := link.1 result.rows.length le_rfl
      change aux.runFrom profile policy seed mid result.rows.length = .running
        (BurntProbeReplay.rowsToHistory (pre,qh) (result.rows.take result.rows.length)).1
        (BurntProbeReplay.rowsToHistory (pre,qh) (result.rows.take result.rows.length)).2 _ at hr
      simpa only [List.take_of_length_le le_rfl] using hr
    · intro t ht H Q cursor hr
      have hl := link.1 t ht.le
      change aux.runFrom profile policy seed mid t = .running _ _ _ at hl
      rw [hr] at hl
      rw [(RunState.running.inj hl).1]
      exact active t ht
  have hreach : prog.runFrom profile policy seed (.running h qh d) (cfg.cap+result.rows.length) =
      .running endAt.1 endAt.2 (d+cfg.cap) := by
    rw [trialRunFrom_add,hDraw.1]
    exact hpref
  have hc := rowsCount result.rows (pre,qh)
  have hlenEnd : endAt.1.1 = h.1+cfg.cap+result.rows.length := by
    exact hc.1.trans (congrArg (fun t => t+result.rows.length) preLen)
  have hEnd : P endAt.1 := by
    change P (BurntProbeReplay.rowsToHistory (pre,qh) result.rows).1
    rw [rowEvents]
    exact foldP _ _ hDraw.2
  have hFinish : if result.stopped then showProbe endAt.1 = .inl () else
      ∃ S : RepairData k (m+1), showProbe endAt.1 = .inr (.inr (result.actualAfter,S)) ∧
        BurntProbeReplay.Retains (observedReferenceMass m entry h) S result.lists := link.2.2.1
  have hAppend := link.2.2.2
  have hSpent : result.actualAfter = result.rows.length := by
    simpa [BurntListStage.Cursor.initial] using result.count_eq.symm
  refine ⟨hreach,hlenEnd,hc.2,fun events => (foldP _ _ hEnd).2,?_⟩
  cases hs : result.stopped with
  | true =>
    have hBlocked : showProbe endAt.1 = .inl () := by simpa [hs] using hFinish
    have hd : burntProbeAt cfg cfg.a m entry endAt.1 = .inl () :=
      (decodeNow result.rows).trans hBlocked
    have htime : burntProbeDrawStart m entry+cfg.cap ≤ endAt.1.1 := by omega
    simp only [ite_true]
    refine ⟨hd,?_⟩
    rw [nextFront _ hEnd,burntTrialAfterFront,ite_eq_right (not_lt.mpr htime),hd]
    rfl
  | false =>
    have hSuccess : ∃ S : RepairData k (m+1), showProbe endAt.1 = .inr (.inr (result.actualAfter,S)) ∧
        BurntProbeReplay.Retains (observedReferenceMass m entry h) S result.lists := by
      simpa [hs] using hFinish
    obtain ⟨S,he,hS⟩ := hSuccess
    simp only [Bool.false_eq_true,ite_false]
    refine ⟨S,hS,?_⟩
    intro events
    exact (decode result.rows events).trans ((hAppend events).trans (by rw [← hSpent]; exact he))

/-- The two concrete reached states used to condition repair and suggestion
probabilities. Both histories keep their original query-policy transcript. -/
structure BurntReached (k m : ℕ) where
  listedAt : History k × QueryHistory k
  readyAt : History k × QueryHistory k
  listTime : ℕ
  readyTime : ℕ
  initial : RepairData k (m+1)
  repaired : RepairData k (m+1)
  spent : ℕ

/-- Physical tape-dependent stages that already occurred at the two heads. -/
def BurntReached.Valid {k m : ℕ} (E : BurntReached k m) (cfg : BurntListStage.Config k)
    (prob coin : Point) (T : ℕ) (profile : Profile k) (hn : ∀ i, (profile i).total=1)
    (policy : CutPolicy k) (seed : Seed) (h : History k) (qh : QueryHistory k) (d : ℕ)
    (hf : History k) (hg : GridStage.GoodRaw
      (GridStage.trace cfg.agents_pos policy h qh m (GridStage.rankBlock seed d m)).raw) : Prop :=
  let prog := burntObservation cfg prob coin cfg.a m h.1 T
  let grid := GridStage.trace cfg.agents_pos policy h qh m (GridStage.rankBlock seed d m)
  let raw := grid.raw
  let G := GridCells.grid raw
  let M := gridMassTable profile raw hn
  let ag := referenceAgent cfg.agents_pos (seed (d+2*m))
  let st := referenceStart (grid.history,grid.transcript) (seed (d+2*m))
  let ref := evalBlock profile (referenceRequests G cfg.agents_pos (seed (d+2*m))) st (m+1)
  let pre := fixedDrawHistory ref.1 seed (d+2*m+1) cfg.cap
  let result := BurntListStage.run cfg profile (Replay.seedTail (d+2*m+1) seed)
    (BurntProbeReplay.cells G (GridCells.strictMono_grid raw hg.1 hg.2).monotone)
  let base := d+2*m+1+cfg.cap
  let off := base+2*T
  let anc := (E.readyAt.1.1,raw,E.repaired)
  let sdraw := fixedDrawHistory E.readyAt.1 seed off (4*k)
  let inp := suggestionsInput prob coin (anc,sdraw)
  let out := suggestionSeriesTrace cfg.agents_pos .burntCake profile policy inp.2 inp.1
    (sdraw,E.readyAt.2)
  result.stopped = false ∧
  E.listedAt = BurntProbeReplay.rowsToHistory (pre,ref.2) result.rows ∧
  E.spent = result.rows.length ∧
  BurntProbeReplay.Retains (M.mass ag) E.initial result.lists ∧
  (∀ t, G t ≠ 0 → G t ≠ 1 → hf.HasCut (G t)) ∧
  prog.runFrom profile policy seed (.running h qh d) E.listTime =
    .running E.listedAt.1 E.listedAt.2 base ∧
  prog.next E.listedAt.1 = .inr (.inl ()) ∧
  prog.runFrom profile policy seed (.running h qh d) E.readyTime =
    .running E.readyAt.1 E.readyAt.2 off ∧
  prog.next E.readyAt.1 = .inr (.inl ()) ∧
  E.repaired.state = repairIdeal .burntCake profile G (GridStage.rankBlock seed base T)
    E.initial.state T ∧
  (E.initial.state.Valid → RepairStage.Agrees E.initial.state M ag →
    E.initial.Recorded G pre.1 E.listedAt.1 →
      E.repaired.state.Valid ∧ RepairStage.Agrees E.repaired.state M ag ∧
      ∀ j, (E.repaired.1 j).card=(E.initial.1 j).card) ∧
  hf = out.1 ∧
  burntProbeAt cfg cfg.a m h.1 hf = .inr (.inr (E.spent,E.initial)) ∧
  (∀ i, burntCandidate cfg prob coin cfg.a m h.1 T hf i = suggestCandidate prob coin (anc,hf) i) ∧
  burntTailSuggestions T (burntTailInputAt cfg m h.1 hf (E.spent,E.initial)) = (anc,hf) ∧
  burntProbeAt cfg cfg.a m h.1 E.listedAt.1 = .inr (.inr (E.spent,E.initial))

/-- Every tape returns the exact query-counted physical observation,
including degenerate and blocked trials. Successful probe tapes retain the
two actual prefix states needed by the continuation. -/
theorem burntObservation_bounded_return_stages {k m : ℕ} (cfg : BurntListStage.Config k)
    (prob coin : Point) (T : ℕ) (hm : 0 < m) (hT : 0 < T)
    (profile : Profile k) (hn : ∀ i, (profile i).total = 1)
    (policy : CutPolicy k) (seed : Seed) (h : History k) (qh : QueryHistory k) (d : ℕ) :
    let prog := burntObservation cfg prob coin cfg.a m h.1 T
    let grid := GridStage.trace cfg.agents_pos policy h qh m (GridStage.rankBlock seed d m)
    ∃ hf q,
      prog.runFrom profile policy seed (.running h qh d) (observationSteps k m cfg.cap T) =
        .returned hf ⟨0,Fin.elim0⟩ q ∧
      qh.1 < q ∧ q ≤ qh.1+observationQueries k m cfg.cap T ∧
      observedGridCuts m h.1 hf = grid.raw ∧
      ∀ hg : GridStage.GoodRaw grid.raw,
        let result := BurntListStage.run cfg profile (Replay.seedTail (d+2*m+1) seed)
          (BurntProbeReplay.cells (GridCells.grid grid.raw)
            (GridCells.strictMono_grid grid.raw hg.1 hg.2).monotone)
        if result.stopped then burntProbeAt cfg cfg.a m h.1 hf = .inl ()
        else ∃ E : BurntReached k m, E.Valid cfg prob coin T profile hn policy seed h qh d hf hg := by
  dsimp only
  let entry := h.1
  let prog := burntObservation cfg prob coin cfg.a m entry T
  let after := burntTrialAfterFront cfg prob coin cfg.a m entry T
  have afterMeas : Measurable after :=
    (measurable_burntTrialAfterFront cfg prob coin m T).comp
      (show Measurable (fun H : History k => ((cfg.a,entry),H)) from
        measurable_const.prodMk measurable_id)
  have front : prog = frontProtocol cfg.agents_pos m entry after afterMeas :=
    burntObservation_eq_front cfg prob coin cfg.a m entry T
  let start : RunState k := .running h qh d
  let grid := GridStage.trace cfg.agents_pos policy h qh m (GridStage.rankBlock seed d m)
  let raw := grid.raw
  let G := GridCells.grid raw
  let dg := d+2*m
  have gridRun : prog.runFrom profile policy seed start (3*m) =
      .running grid.history grid.transcript dg := by
    rw [front]
    exact frontProtocol_replay_grid cfg.agents_pos m after afterMeas profile policy seed h qh d
  obtain ⟨qGrid,lGrid⟩ := GridStage.trace_counts cfg.agents_pos policy h qh m (GridStage.rankBlock seed d m)
  change grid.transcript.1 = qh.1+m at qGrid
  change grid.history.1 = entry+3*m at lGrid
  have rawGrid : observedGridCuts m entry grid.history = raw :=
    observedGridCuts_trace cfg.agents_pos policy h qh m _
  let horizon := observationSteps k m cfg.cap T
  have finish (t : ℕ) (ht : t ≤ horizon) (H : History k) (q : ℕ)
      (hr : prog.runFrom profile policy seed start t = .returned H ⟨0,Fin.elim0⟩ q) :
      prog.runFrom profile policy seed start horizon = .returned H ⟨0,Fin.elim0⟩ q := by
    have he : horizon = t+(horizon-t) := by omega
    nth_rewrite 1 [he]
    rw [trialRunFrom_add,hr]
    induction (horizon-t) with
    | zero => rfl
    | succ n ih => rw [Protocol.runFrom,ih]; rfl
  by_cases hg : GridStage.GoodRaw raw
  · have hg₀ : GridStage.GoodRaw (observedGridCuts m entry grid.history) := rawGrid.symm ▸ hg
    let req := referenceRequests G cfg.agents_pos (seed dg)
    let st := referenceStart (grid.history,grid.transcript) (seed dg)
    let ref := evalBlock profile req st (m+1)
    let rt := 1+(m+1)
    have hr := frontProtocol_replay_reference cfg.agents_pos m entry after afterMeas
      profile policy seed grid.history grid.transcript dg lGrid hg₀
    have refRun : prog.runFrom profile policy seed (.running grid.history grid.transcript dg) rt =
        .running ref.1 ref.2 (dg+1) := by
      rw [front]
      simpa only [rawGrid] using hr.1
    have refMeasured (j : Fin (m+1)) : observedReferenceMass m entry ref.1 j = runEval profile (req j) := by
      simpa only [rawGrid] using hr.2 j
    have refCounts := evalBlock_counts profile req st (m+1) le_rfl
    have refLen : ref.1.1 = burntProbeDrawStart m entry := by
      simpa [ref,st,referenceStart,lGrid,entry,History.push,burntProbeDrawStart] using refCounts.1
    have refQuery : ref.2.1 = qh.1+m+(m+1) := by
      simpa [ref,st,referenceStart,qGrid] using refCounts.2
    have rawRef : observedGridCuts m entry ref.1 = raw := by
      let P (H : History k) := entry+3*m ≤ H.1 ∧ observedGridCuts m entry H = raw
      have hpush (H : History k) (ev : Event k) (ph : P H) : P (H.push ev) := by
        refine ⟨ph.1.trans (Nat.le_succ _),?_⟩
        rw [← ph.2]
        funext j
        have hle := ph.1
        have hj := j.isLt
        have ht : entry+3*j.val+2 < H.1 := by omega
        simp only [observedGridCuts,cutAt,observedEvent_push_old H ev _ ht]
      exact (trialRunFrom_history_invariant prog profile policy seed P grid.history
        grid.transcript dg ⟨lGrid.ge,rawGrid⟩ hpush rt ref.1 ref.2 (dg+1) refRun).2
    let M := gridMassTable profile raw hn
    let ag := referenceAgent cfg.agents_pos (seed dg)
    have refTruth : observedReferenceMass m entry ref.1 = M.mass ag := by
      funext j
      exact (refMeasured j).trans (gridMassTable_eval profile raw hn ag j)
    let base := dg+1+cfg.cap
    let result := BurntListStage.run cfg profile (Replay.seedTail (dg+1) seed)
      (BurntProbeReplay.cells G (GridCells.strictMono_grid raw hg.1 hg.2).monotone)
    let prd := fixedDrawHistory ref.1 seed (dg+1) cfg.cap
    let listed := BurntProbeReplay.rowsToHistory (prd,ref.2) result.rows
    have replay := replay_probes cfg prob coin entry T profile policy seed ref.1 ref.2 (dg+1)
      raw refLen rawRef hg
    have probeRun : prog.runFrom profile policy seed (.running ref.1 ref.2 (dg+1))
        (cfg.cap+result.rows.length) = .running listed.1 listed.2 base := replay.1
    have listLength : listed.1.1 = burntProbeDrawStart m entry+cfg.cap+result.rows.length := by
      simpa only [refLen] using replay.2.1
    have listQueries : listed.2.1 = qh.1+m+(m+1)+result.rows.length := by
      simpa only [refQuery] using replay.2.2.1
    have listRaw (events : List (Event k)) :
        observedGridCuts m entry (events.foldl History.push listed.1) = raw := replay.2.2.2.1 events
    have hEnd : if result.stopped then
        burntProbeAt cfg cfg.a m entry listed.1 = .inl () ∧ prog.next listed.1 = frontStop
      else ∃ S : RepairData k (m+1),
        BurntProbeReplay.Retains (observedReferenceMass m entry ref.1) S result.lists ∧
        (∀ events : List (Event k), burntProbeAt cfg cfg.a m entry
          (events.foldl History.push listed.1) = .inr (.inr (result.rows.length,S))) :=
      replay.2.2.2.2
    have hCap : result.rows.length ≤ cfg.cap := (BurntListStage.run_pathwise cfg profile
      (Replay.seedTail (dg+1) seed) _).1
    let pt := cfg.cap+result.rows.length
    let lt := 3*m+(rt+pt)
    have listing : prog.runFrom profile policy seed start lt = .running listed.1 listed.2 base := by
      dsimp only [lt,pt]
      rw [trialRunFrom_add,gridRun,trialRunFrom_add,refRun,probeRun]
    have cut_push (x : Point) (H : History k) (ev : Event k) (hs : H.HasCut x) :
        (H.push ev).HasCut x := by
      obtain ⟨i,q,hq₀⟩ := hs
      exact ⟨i.succ,q,by simpa [History.push] using hq₀⟩
    have listCuts (t : Fin (m+2)) (h0 : G t ≠ 0) (h1 : G t ≠ 1) : listed.1.HasCut (G t) := by
      have ht0 : t.val ≠ 0 := fun e => h0 ((Fin.ext e : t = 0) ▸ GridCells.grid_zero raw)
      have ht1 : t.val ≠ m+1 :=
        fun e => h1 ((Fin.ext e : t = Fin.last (m+1)) ▸ GridCells.grid_last raw)
      let j : Fin m := ⟨t.val-1,by have := t.isLt; omega⟩
      have hj : j.succ.castSucc = t := by ext; change t.val-1+1=t.val; omega
      have hc : grid.history.HasCut (G t) := by
        rw [← hj]
        exact GridStage.trace_grid_fromCuts cfg.agents_pos policy h qh _ j
      have hl : prog.runFrom profile policy seed (.running grid.history grid.transcript dg) (rt+pt) =
          .running listed.1 listed.2 base := by
        rw [trialRunFrom_add,refRun,probeRun]
      exact trialRunFrom_history_invariant prog profile policy seed (fun H => H.HasCut (G t))
        grid.history grid.transcript dg hc (cut_push (G t)) _ _ _ _ hl
    by_cases blocked : result.stopped = true
    · have hB := hEnd
      rw [ite_eq_left blocked] at hB
      have hRet : prog.runFrom profile policy seed start (lt+1) =
          .returned listed.1 ⟨0,Fin.elim0⟩ listed.2.1 := by
        rw [Protocol.runFrom,listing,Protocol.advance,hB.2]
        rfl
      have htime : lt+1 ≤ horizon := by dsimp only [lt,pt,rt,horizon,observationSteps]; omega
      refine ⟨listed.1,listed.2.1,finish _ htime _ _ hRet,by omega,?_,listRaw [],?_⟩
      · unfold observationQueries
        omega
      · intro hg'
        change (if result.stopped then _ else _)
        rw [ite_eq_left blocked]
        exact hB.1
    · have hGood := hEnd
      rw [ite_eq_right blocked] at hGood
      obtain ⟨S,hS,reads⟩ := hGood
      let P (H : History k) := ∃ events : List (Event k), H = events.foldl History.push listed.1
      have hP : P listed.1 := ⟨[],rfl⟩
      have pushP (H : History k) (e : Event k) (hp : P H) : P (H.push e) := by
        obtain ⟨events,rfl⟩ := hp
        exact ⟨events++[e],by rw [List.foldl_append]; rfl⟩
      have readP (H : History k) (hp : P H) :
          observedGridCuts m entry H = raw ∧
          burntProbeAt cfg cfg.a m entry H = .inr (.inr (result.rows.length,S)) := by
        obtain ⟨events,rfl⟩ := hp
        exact ⟨listRaw events,reads events⟩
      have qs := suffix_after_probes cfg prob coin cfg.a entry T profile policy seed listed.1 listed.2
        base result.rows.length raw S hg listLength P hP pushP readP
      let pre := fixedDrawHistory listed.1 seed base (2*T)
      let initial : RepairWork k (m+1) T := (0,G,GridStage.rankBlock seed base T,S)
      let rep := repairTrace .burntCake profile initial pre listed.2 T
      let anchor := (rep.history.1,raw,rep.work.2.2.2)
      let off := base+2*T
      let sdraw := fixedDrawHistory rep.history seed off (4*k)
      let inp := suggestionsInput prob coin (anchor,sdraw)
      let evals := suggestionSeriesCost inp.2.2 inp.1
      let out := suggestionSeriesTrace cfg.agents_pos .burntCake profile policy inp.2 inp.1
        (sdraw,rep.transcript)
      have repCap : rep.paid ≤ T := (repairTrace_counts .burntCake profile initial pre listed.2 T).1
      have sugCap : evals ≤ 2*k := qs.2.2.2.1
      have outQueries : out.2.1 = listed.2.1+rep.paid+evals := qs.2.2.2.2.1
      let used := 2*T+rep.paid+(4*k+evals)+1
      have hRet : prog.runFrom profile policy seed start (lt+used) =
          .returned out.1 ⟨0,Fin.elim0⟩ out.2.1 := by
        rw [trialRunFrom_add,listing]
        exact qs.2.2.1
      have htime : lt+used ≤ horizon := by
        dsimp only [lt,pt,rt,used,horizon,observationSteps]
        omega
      have outCuts (t : Fin (m+2)) (h0 : G t ≠ 0) (h1 : G t ≠ 1) :
          out.1.HasCut (G t) := by
        obtain ⟨evs,hh⟩ : P out.1 := qs.2.2.2.2.2.2.2.1
        rw [hh]
        have foldCut (events : List (Event k)) (H : History k) (hc : H.HasCut (G t)) :
            (events.foldl History.push H).HasCut (G t) := by
          induction events generalizing H with
          | nil => exact hc
          | cons ev events ih => exact ih _ (cut_push _ _ _ hc)
        exact foldCut _ _ (listCuts t h0 h1)
      have retain : BurntProbeReplay.Retains (M.mass ag) S result.lists := refTruth ▸ hS
      have listDraw : prog.next listed.1 = .inr (.inl ()) := by
        have hrd : burntProbeAt cfg cfg.a m entry listed.1 = .inr (.inr (result.rows.length,S)) := reads []
        have hrl : observedGridCuts m entry listed.1 = raw := listRaw []
        have hs : entry+3*m+1+(m+1) ≤ listed.1.1 := by
          unfold burntProbeDrawStart at listLength
          omega
        have ht : ¬ listed.1.1 < burntProbeDrawStart m entry+cfg.cap := by omega
        have hFirst : listed.1.1 < listed.1.1+2*T := by omega
        change burntTrialNext cfg prob coin cfg.a m entry T listed.1 = _
        rw [burntTrialNext,frontAction_handoff cfg.agents_pos m entry _ hs (hrl.symm ▸ hg),
          Sum.elim_inl,burntTrialAfterFront,ite_eq_right ht,hrd,Sum.elim_inr,Sum.elim_inr]
        simp [burntTailCommand,burntTailSnapshot,burntTailStart,burntTailInputAt,afterListsCommand,
          ← listLength,hFirst]
      let et := lt+(2*T+rep.paid)
      have ready : prog.runFrom profile policy seed start et = .running rep.history rep.transcript off := by
        rw [trialRunFrom_add,listing]
        exact qs.1
      have repTruth (hv : S.state.Valid) (ha : RepairStage.Agrees S.state M ag)
          (hrc : S.Recorded G prd.1 listed.1) :
          rep.work.2.2.2.state.Valid ∧ RepairStage.Agrees rep.work.2.2.2.state M ag ∧
            ∀ j, (rep.work.2.2.2.1 j).card = (S.1 j).card := by
        have step (H : History k) (hr : S.Recorded G prd.1 H) (e : Event k) :
            S.Recorded G prd.1 (H.push e) := by
          intro j i hi
          obtain ⟨t,hte,ht,hq₀⟩ := hr j i hi
          exact ⟨t,hte,Nat.lt_succ_of_lt ht,(observedEvent_push_old H e t ht).trans hq₀⟩
        have recPre : S.Recorded G prd.1 pre := by
          change S.Recorded G prd.1 (fixedDrawHistory listed.1 seed base (2*T))
          induction (2*T) with
          | zero => exact hrc
          | succ n ih => exact step _ ih _
        have lenPre : prd.1 ≤ pre.1 := by
          have he : prd.1 = ref.1.1+cfg.cap := fixedDrawHistory_length ..
          have hl : pre.1 = listed.1.1+2*T := fixedDrawHistory_length ..
          omega
        have hEval (j : Fin (m+1)) (i : Agent k) :
            runEval profile (initial.2.1.request i j) = M.mass i j :=
          gridMassTable_eval profile raw hn i j
        have hR := repairTrace_preserves .burntCake profile M ag initial pre listed.2 prd.1
          lenPre hEval hv ha recPre T
        exact ⟨hR.1,hR.2.1,hR.2.2.2⟩
      refine ⟨out.1,out.2.1,finish _ htime _ _ hRet,by omega,?_,qs.2.2.2.2.2.1,?_⟩
      · unfold observationQueries
        omega
      · intro hg'
        change (if result.stopped then _ else _)
        rw [ite_eq_right blocked]
        let E : BurntReached k m := ⟨listed,(rep.history,rep.transcript),lt,et,S,rep.work.2.2.2,
          result.rows.length⟩
        refine ⟨E,?_⟩
        unfold BurntReached.Valid
        dsimp only
        exact ⟨Bool.eq_false_iff.mpr blocked,rfl,rfl,retain,outCuts,listing,listDraw,ready,qs.2.1,
          repairTrace_eq_ideal .burntCake profile G _ S pre listed.2 T le_rfl,repTruth,rfl,
          qs.2.2.2.2.2.2.1,qs.2.2.2.2.2.2.2.2.1,qs.2.2.2.2.2.2.2.2.2,reads []⟩
  · have hstop : prog.next grid.history = frontStop := by
      change burntTrialNext cfg prob coin cfg.a m entry T grid.history = _
      simp [burntTrialNext,frontAction_after_grid cfg.agents_pos m entry grid.history lGrid,
        rawGrid,hg]
    have hRet : prog.runFrom profile policy seed start (3*m+1) =
        .returned grid.history ⟨0,Fin.elim0⟩ grid.transcript.1 := by
      rw [Protocol.runFrom,gridRun,Protocol.advance,hstop]
      rfl
    have ht : 3*m+1 ≤ horizon := by unfold horizon observationSteps; omega
    refine ⟨grid.history,grid.transcript.1,finish _ ht _ _ hRet,by omega,?_,rawGrid,
      fun h => (hg h).elim⟩
    unfold observationQueries
    omega

end RandomizedProportionalCake.Upper.BurntRoundAcceptance
