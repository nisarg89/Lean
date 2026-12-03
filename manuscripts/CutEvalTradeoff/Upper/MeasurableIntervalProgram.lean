import CutEvalTradeoff.Upper.IntervalProgramReplay
import FairDivision.Cake.Protocol.FreshTape
import FairDivision.Cake.Protocol.Replay
import FairDivision.Cake.Protocol.MeasuredIntervalProgram

/-! Replay finite families of measurable interval programs after a fixed random tape. -/

set_option autoImplicit false

noncomputable section

namespace CutEvalTradeoff.Upper.MeasurableIntervalProgram

open FairDivision.Cake MeasureTheory
open FairDivision.Cake.MeasurableIntervalProgram
open scoped ENNReal

private theorem eventAt_push {n : ℕ} (h : History n) (e : Event n) (j : ℕ) :
    eventAt (h.push e) j = if j < h.1 then eventAt h j else if j = h.1 then some e else none := by
  by_cases hm : j < h.1
  · have hp : j < (h.push e).1 := Nat.lt_succ_of_lt hm
    rw [eventAt, dite_eq_left hp, if_pos hm, eventAt, dite_eq_left hm]
    change some (Fin.cons (α := fun _ => Event n) e h.2 ⟨h.1 + 1 - (j + 1), _⟩) =
      some (h.2 ⟨h.1 - (j + 1), _⟩)
    have hi : (⟨h.1 + 1 - (j + 1), by omega⟩ : Fin (h.1 + 1)) =
        (⟨h.1 - (j + 1), by omega⟩ : Fin h.1).succ := Fin.ext (by simp; omega)
    rw [hi, Fin.cons_succ]
  · rw [if_neg hm]
    by_cases he : j = h.1
    · subst j
      simp [eventAt, History.push]
    · have hn : ¬j < (h.push e).1 := by change ¬j < h.1 + 1; omega
      rw [eventAt, dite_eq_right hn, if_neg he]

private def eventOfQuery {n : ℕ} : QueryEvent n → Event n :=
  Sum.elim Sum.inl (fun x => .inr (.inl x))

private def queryHistory {n : ℕ} (entry : History n) : DetHistory n → History n
  | [] => entry
  | q :: t => match detEvent q with
    | none => queryHistory entry t
    | some e => (queryHistory entry t).push (eventOfQuery e)

private theorem queryHistory_size {n : ℕ} (entry : History n) (h : DetHistory n)
    (success : SuccessfulHistory h) : (queryHistory entry h).1 = entry.1 + h.length := by
  induction h with
  | nil => simp [queryHistory]
  | cons e h ih =>
    have hs : SuccessfulHistory h := fun _ _ _ he => success _ _ _ (List.mem_cons_of_mem _ he)
    rcases e with ⟨q, r⟩
    cases q with
    | eval i a b ab => simpa [queryHistory, detEvent, History.push, Nat.add_assoc] using congrArg (fun k : ℕ => k + 1) (ih hs)
    | cut i a v =>
      cases r with
      | none => exact False.elim (success i a v (List.mem_cons_self ..))
      | some x => simpa [queryHistory, detEvent, History.push, Nat.add_assoc] using congrArg (fun k : ℕ => k + 1) (ih hs)

private theorem queryHistory_counts {n : ℕ} (entry : History n) (h : DetHistory n)
    (success : SuccessfulHistory h) :
    (queryHistory entry h).cutCount = entry.cutCount + RobertsonWebb.History.cutCount h ∧
    (queryHistory entry h).evalCount = entry.evalCount + RobertsonWebb.History.evalCount h := by
  induction h with
  | nil => simp [queryHistory, RobertsonWebb.History.cutCount, RobertsonWebb.History.evalCount]
  | cons e h ih =>
    have hs : SuccessfulHistory h := fun _ _ _ he => success _ _ _ (List.mem_cons_of_mem _ he)
    obtain ⟨hc, he⟩ := ih hs
    rcases e with ⟨q, r⟩
    cases q with
    | eval i a b ab =>
      simp only [queryHistory, detEvent, eventOfQuery, Sum.elim_inl, History.cutCount_push,
        History.evalCount_push, Event.cutCount, Event.evalCount, zero_add, hc, he,
        RobertsonWebb.History.cutCount, RobertsonWebb.History.evalCount, List.countP_cons,
        RobertsonWebb.Query.isCut, Bool.false_eq_true, Bool.not_false, ite_false, ite_true,
        Nat.add_zero, Nat.add_left_comm, Nat.add_comm, and_self]
    | cut i a v =>
      cases r with
      | none => exact False.elim (success i a v (List.mem_cons_self ..))
      | some x =>
        simp only [queryHistory, detEvent, eventOfQuery, Sum.elim_inr, History.cutCount_push,
          History.evalCount_push, Event.cutCount, Event.evalCount, zero_add, hc, he,
          RobertsonWebb.History.cutCount, RobertsonWebb.History.evalCount, List.countP_cons,
          RobertsonWebb.Query.isCut, Bool.true_eq, Bool.not_true, Bool.false_eq_true, ite_false,
          ite_true, Nat.add_zero, Nat.add_left_comm, Nat.add_comm, and_self]

private theorem hasCut_push {n : ℕ} {h : History n} {e : Event n} {x : Point}
    (hc : h.HasCut x) : (h.push e).HasCut x := by
  obtain ⟨j, q, hj⟩ := hc
  exact ⟨j.succ, q, by simpa [History.push] using hj⟩

private theorem queryHistory_hasCut {n : ℕ} (entry : History n) {h : DetHistory n} {x : Point}
    (hc : RobertsonWebb.History.HasCut h x) : (queryHistory entry h).HasCut x := by
  obtain ⟨i, a, amount, mem⟩ := hc
  induction h with
  | nil => simp at mem
  | cons e h ih =>
    rcases List.mem_cons.mp mem with same | prior
    · subst e
      change ((queryHistory entry h).push (.inr (.inl ((i, a, amount), x)))).HasCut x
      exact ⟨⟨0, Nat.zero_lt_succ _⟩, (i, a, amount), by simp [History.push]⟩
    · have ht := ih prior
      cases he : detEvent e with
      | none => simpa [queryHistory, he] using ht
      | some q => simpa [queryHistory, he] using hasCut_push (e := eventOfQuery q) ht

private theorem queryHistory_size_le {n : ℕ} (entry : History n) (h : DetHistory n) :
    entry.1 ≤ (queryHistory entry h).1 := by
  induction h with
  | nil => exact le_rfl
  | cons e h ih =>
    cases he : detEvent e with
    | none => simpa [queryHistory, he] using ih
    | some q => exact ih.trans (by simp [queryHistory, he, History.push])

private theorem queryHistory_eventAt_before {n : ℕ} (entry : History n) (h : DetHistory n)
    {j : ℕ} (hj : j < entry.1) : eventAt (queryHistory entry h) j = eventAt entry j := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    cases he : detEvent e with
    | none => simpa [queryHistory, he] using ih
    | some q => simpa [queryHistory, he, eventAt_push, hj.trans_le (queryHistory_size_le entry h)] using ih

private def drawHistory {n : ℕ} (seed : Seed) : ℕ → History n
  | 0 => History.empty
  | j + 1 => (drawHistory seed j).push (.inr (.inr (seed j)))

@[simp] private theorem drawHistory_size {n : ℕ} (seed : Seed) (j : ℕ) :
    (drawHistory (n := n) seed j).1 = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [drawHistory, History.push, ih]

private theorem drawHistory_eventAt {n : ℕ} (seed : Seed) {j k : ℕ} (hj : j < k) :
    eventAt (drawHistory (n := n) seed k) j = some (.inr (.inr (seed j))) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [drawHistory, eventAt_push, drawHistory_size]
    by_cases hl : j < k
    · exact (if_pos hl).trans (ih hl)
    · have he : j = k := by omega
      simp [hl, he]

private theorem drawHistory_counts {n : ℕ} (seed : Seed) (j : ℕ) :
    (drawHistory (n := n) seed j).cutCount = 0 ∧ (drawHistory (n := n) seed j).evalCount = 0 := by
  induction j with
  | zero => simp [drawHistory]
  | succ j ih => simpa [drawHistory, Event.cutCount, Event.evalCount] using ih

private theorem run_drawHistory {n : ℕ} (draws : ℕ)
    (tree : (Fin draws → Point) → IntervalProgram n (Division n)) (meas : Family tree)
    (profile : NormalizedProfile n) (policy : CutPolicy n) (seed : Seed) {j : ℕ} (hj : j ≤ draws) :
    (compile draws tree meas).run (cakeProfile profile) policy seed j =
      .running (drawHistory seed j) QueryHistory.empty j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hl : j < draws := hj
    unfold Protocol.run at ih ⊢
    rw [Protocol.runFrom, ih hl.le]
    simp [Protocol.advance, compile, nextStep, hl, drawHistory]

private theorem repliesOf_future_none {n draws : ℕ} (h : History n) {cursor : ℕ}
    (size : h.1 = draws + cursor) :
    ∀ j ≥ cursor, repliesOf draws h j = none := by
  intro j hj
  unfold repliesOf eventAt
  have hn : ¬ draws + j < h.1 := by omega
  simp [hn, readReply]

private theorem repliesOf_push_previous {n draws : ℕ} (h : History n) {cursor j : ℕ}
    (size : h.1 = draws + cursor) (e : Event n) (hj : j < cursor) :
    repliesOf draws (h.push e) j = repliesOf draws h j := by
  simp [repliesOf, eventAt_push, show draws + j < h.1 by omega]

private theorem repliesOf_push_last {n draws : ℕ} (h : History n) {cursor : ℕ}
    (size : h.1 = draws + cursor) (e : Event n) :
    repliesOf draws (h.push e) cursor = readReply (some e) := by
  simp [repliesOf, eventAt_push, size]

private theorem tapeOf_queryHistory {n draws : ℕ} (h : DetHistory n) (seed : Seed) :
    tapeOf draws (queryHistory (drawHistory seed draws) h) = Replay.seedPrefix draws seed := by
  funext j
  unfold tapeOf Replay.seedPrefix
  rw [queryHistory_eventAt_before _ _ (by simpa using j.isLt), drawHistory_eventAt seed j.isLt]
  rfl

private theorem atContinuation_next {n draws : ℕ}
    (tree : (Fin draws → Point) → IntervalProgram n (Division n)) (meas : Family tree)
    (seed : Seed) (h : DetHistory n) (hs : SuccessfulHistory h)
    (current : IntervalProgram n (Division n))
    (reach : AtContinuation (tree (Replay.seedPrefix draws seed)) current
      (repliesOf draws (queryHistory (drawHistory seed draws) h)) h.length) :
    (compile draws tree meas).next (queryHistory (drawHistory seed draws) h) =
      emit (parse current (fun _ => none) h.length) := by
  let H : History n := queryHistory (drawHistory seed draws) h
  have hSize : H.1 = draws + h.length := by
    simp [H, queryHistory_size _ _ hs]
  have hn : ¬ H.1 < draws := by omega
  have he : prefixInput (repliesOf draws H) h.length (fun _ => none) = repliesOf draws H := by
    funext j
    unfold prefixInput
    by_cases hj : j < h.length
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj, repliesOf_future_none H hSize j (Nat.le_of_not_lt hj)]
  change nextStep draws tree H = _
  rw [nextStep, ite_eq_right hn, tapeOf_queryHistory]
  rw [← he]
  exact congrArg emit (reach _)

private theorem run_preserves {n : ℕ} {α : Type} (tree : IntervalProgram n α)
    (oracle : RobertsonWebb.Oracle (Agent n)) (h : DetHistory n) :
    h <:+ (tree.run oracle h).2 := by
  induction tree generalizing h with
  | done => exact List.suffix_rfl
  | ask q next ih => exact (List.suffix_cons _ _).trans (ih _ _)

private theorem trace_tail {n : ℕ} {profile : NormalizedProfile n} {h H : DetHistory n}
    (trace : PrefixTrace profile h H) (event : Sigma (RobertsonWebb.Query.Reply (Agent := Agent n)))
    (suffix : event :: h <:+ H) : PrefixTrace profile (event :: h) H := by
  cases trace with
  | nil => have hh := suffix.length_le; simp at hh
  | eval i x hr hx tail =>
    have same := (IntervalProgram.suffix_compare suffix tail.preserves (by simp)).eq_of_length (by simp)
    rw [same]
    exact tail
  | cut i a x hx tail =>
    have same := (IntervalProgram.suffix_compare suffix tail.preserves (by simp)).eq_of_length (by simp)
    rw [same]
    exact tail

private theorem successful_cons_eval {n : ℕ} {h : DetHistory n} (hs : SuccessfulHistory h)
    {i : Agent n} {a b : Point} (ab : a ≤ b) (r : ℝ) :
    SuccessfulHistory (⟨.eval i a b ab, r⟩ :: h) := by
  intro j c v hMem
  rcases List.mem_cons.mp hMem with hEq | hPrev
  · exact False.elim (by cases congrArg Sigma.fst hEq)
  · exact hs j c v hPrev

private theorem successful_cons_cut {n : ℕ} {h : DetHistory n} (hs : SuccessfulHistory h)
    {i : Agent n} {a : Point} {v : ℝ} (r : Point) :
    SuccessfulHistory (⟨.cut i a v, some r⟩ :: h) := by
  intro j c w hMem
  rcases List.mem_cons.mp hMem with hEq | hPrev
  · have hw := congrArg eventPoint hEq
    simp [eventPoint] at hw
  · exact hs j c w hPrev

private def LiveLegal {n : ℕ} (p : Protocol n) (profile : NormalizedProfile n) : RunState n → Prop
  | .returned _ _ _ => True
  | .running h _ _ => match p.next h with
    | .inl (.inl (_, a, b)) => a ≤ b ∧ a = 0 ∧ (b = 0 ∨ b = 1 ∨ h.HasCut b)
    | .inl (.inr (i, a, amount)) =>
        CutQuery.Feasible (n := n) (i, a, amount) (cakeProfile profile) ∧ a = 0
    | .inr _ => True

private theorem native_replay {n draws : ℕ}
    (tree : (Fin draws → Point) → IntervalProgram n (Division n)) (meas : Family tree)
    (profile : NormalizedProfile n) (policy : CutPolicy n) (seed : Seed)
    (current : IntervalProgram n (Division n)) (h : DetHistory n) (hs : SuccessfulHistory h)
    (wall : ℕ) (atWall : (compile draws tree meas).run (cakeProfile profile) policy seed wall =
      .running (queryHistory (drawHistory seed draws) h) (detTranscript h) draws)
    (reach : AtContinuation (tree (Replay.seedPrefix draws seed)) current
      (repliesOf draws (queryHistory (drawHistory seed draws) h)) h.length)
    (trace : PrefixTrace profile h (current.run (detOracle profile policy) h).2) :
    let result := current.run (detOracle profile policy) h
    let p := compile draws tree meas
    SuccessfulHistory result.2 ∧
      (∃ t, p.run (cakeProfile profile) policy seed (wall + t) =
        .returned (queryHistory (drawHistory seed draws) result.2) result.1 (detTranscript result.2).1) ∧
      ∀ t, LiveLegal p profile (p.run (cakeProfile profile) policy seed (wall + t)) := by
  classical
  let p := compile draws tree meas
  let H (raw : DetHistory n) : History n := queryHistory (drawHistory seed draws) raw
  let run := p.run (cakeProfile profile) policy seed
  have advance (t : ℕ) : run (t + 1) = p.advance (cakeProfile profile) policy seed (run t) := rfl
  change run wall = .running (H h) (detTranscript h) draws at atWall
  induction current generalizing h wall with
  | done D =>
    have next : p.next (H h) = .inr (.inr D) := by
      rw [atContinuation_next tree meas seed h hs _ reach]
      rfl
    have after : run (wall + 1) = .returned (H h) D (detTranscript h).1 := by
      rw [advance, atWall]
      simp [Protocol.advance, next]
    refine ⟨hs, ⟨1, after⟩, ?_⟩
    intro t
    cases t with
    | zero =>
      change LiveLegal p profile (run wall)
      rw [atWall]
      simp [LiveLegal, next]
    | succ t =>
      have ha := Replay.runFrom_return_absorbing p (cakeProfile profile) policy seed
        _ after (show wall + 1 ≤ wall + (t + 1) by omega)
      change run (wall + (t + 1)) = _ at ha
      change LiveLegal p profile (run (wall + (t + 1)))
      rw [ha]
      exact True.intro
  | ask q next ih =>
    let val := detOracle profile policy h q
    let h' : DetHistory n := ⟨q, val⟩ :: h
    have hTail : PrefixTrace profile h' ((next val).run (detOracle profile policy) h').2 :=
      trace_tail trace ⟨q, val⟩ (run_preserves _ _ _)
    have hReq : IntervalProgram.LegalPrefixRequest profile h q :=
      IntervalProgram.prefixTrace_legal_request profile trace List.suffix_rfl val (run_preserves _ _ _)
    have hSize : (H h).1 = draws + h.length := by simp [H, queryHistory_size _ _ hs]
    have hAdvance : SuccessfulHistory h' ∧
        run (wall + 1) = .running (H h') (detTranscript h') draws ∧
        AtContinuation (tree (Replay.seedPrefix draws seed)) (next val) (repliesOf draws (H h')) h'.length ∧
        LiveLegal p profile (run wall) := by
      cases q with
      | eval i a b ab =>
        have hv : val = (profile i).value a b := rfl
        let event : Event n := .inl ((i, a, b), (profile i).value a b)
        have hHist : H h' = (H h).push event := by simp [H, h', hv, event, queryHistory, detEvent, eventOfQuery]
        have hNext : p.next (H h) = .inl (.inl (i, a, b)) := by
          rw [atContinuation_next tree meas seed h hs _ reach]
          erw [parse.eq_2]
          rfl
        have hVirtual := (profile i).value_coe_eq_eval a b
        change (profile i).value a b = (cakeProfile profile i).eval a b at hVirtual
        refine ⟨successful_cons_eval hs ab _, ?_, ?_, ?_⟩
        · rw [advance, atWall]
          rw [hHist]
          simp [Protocol.advance, hNext, h', hv, detTranscript, detEvent, event, hVirtual]
        · change AtContinuation _ (next val) (repliesOf draws (H h')) (h.length + 1)
          rw [hHist]
          apply reach.eval
          · rw [repliesOf_push_last (H h) hSize event]
            simp [readReply, event, hv]
          · exact fun j hj => repliesOf_push_previous (H h) hSize event hj
        · rw [atWall]
          simp only [LiveLegal, hNext]
          have hb := (IntervalProgram.boundaryKnown_iff h b).mp hReq.2
          refine ⟨ab, hReq.1, ?_⟩
          rcases hb with hb | hb | hb
          · exact Or.inl hb
          · exact Or.inr (Or.inl hb)
          · exact Or.inr (Or.inr (queryHistory_hasCut (drawHistory seed draws) hb))
      | cut i a amount =>
        let mark := policy.reply (detTranscript h, i, a, amount)
        have hv : val = some mark := by
          change (if CutQuery.Feasible (n := n) (i, a, amount) (cakeProfile profile) then
            some mark else none) = some mark
          exact ite_eq_left hReq.2
        let event : Event n := .inr (.inl ((i, a, amount), mark))
        have hHist : H h' = (H h).push event := by simp [H, h', hv, event, queryHistory, detEvent, eventOfQuery]
        have hNext : p.next (H h) = .inl (.inr (i, a, amount)) := by
          rw [atContinuation_next tree meas seed h hs _ reach]
          erw [parse.eq_3]
          rfl
        have hSuccess : SuccessfulHistory h' := by
          change SuccessfulHistory (⟨.cut i a amount, val⟩ :: h)
          rw [hv]
          exact successful_cons_cut hs mark
        refine ⟨hSuccess, ?_, ?_, ?_⟩
        · rw [advance, atWall]
          rw [hHist]
          simp [Protocol.advance, hNext, h', hv, detTranscript, detEvent, event, mark]
        · change AtContinuation _ (next val) (repliesOf draws (H h')) (h.length + 1)
          rw [hHist, hv]
          apply reach.cut
          · exact repliesOf_push_last (H h) hSize event
          · exact fun j hj => repliesOf_push_previous (H h) hSize event hj
        · rw [atWall]
          simpa only [LiveLegal, hNext] using And.symm hReq
    obtain ⟨hs', reached, hReach, hGood⟩ := hAdvance
    obtain ⟨hSuccess, ⟨k, hEnd⟩, hLegal⟩ := ih val h' hs' (wall + 1) hReach hTail reached
    refine ⟨hSuccess, ⟨k + 1, ?_⟩, ?_⟩
    · simpa only [IntervalProgram.run, val, h', Nat.add_assoc, Nat.add_comm k 1] using hEnd
    · intro t
      cases t with
      | zero => simpa using hGood
      | succ t => simpa [Nat.add_assoc, Nat.add_comm t 1] using hLegal t

/-- Guarantees of the honest abstract run from the empty public history. -/
def TapeCorrect {n draws : ℕ} (tree : (Fin draws → Point) → IntervalProgram n (Division n))
    (domain : NormalizedProfile n → Prop) (kind : Kind) (cuts evals : ℝ) : Prop :=
  ∀ profile, domain profile → ∀ policy, policy.Legal (cakeProfile profile) →
    let result := fun seed : Seed =>
      (tree (fun j => seed j.val)).run (detOracle profile policy) []
    (∀ seed, PrefixTrace profile [] (result seed).2 ∧ (result seed).1.Complete ∧
      ApproxProportional 0 (result seed).1 kind profile ∧ (result seed).1.Connected ∧
      EndpointsFromCuts (fun x => BoundaryKnown (result seed).2 x) (result seed).1 ∧ (AddedCuts [] (result seed).2 : ℝ) ≤ cuts) ∧
    (∫⁻ seed, (AddedEvals [] (result seed).2 : ℝ≥0∞) ∂seedLaw) ≤ ENNReal.ofReal evals

theorem compile_spec {n : ℕ} (draws : ℕ) (tree : (Fin draws → Point) → IntervalProgram n (Division n))
    (meas : Family tree) (domain : NormalizedProfile n → Prop) (kind : Kind) (cuts evals : ℝ)
    (correct : TapeCorrect tree domain kind cuts evals) :
    let p := compile draws tree meas
    RandPrefix p domain ∧
    RandSolves p domain kind 0 (fun h D => D.Connected ∧ EndpointsFromCuts h.HasCut D) ∧
    ∀ profile, domain profile → ∀ policy, policy.Legal (cakeProfile profile) →
      (∀ seed, p.cutCost (cakeProfile profile) policy seed ≤ ENNReal.ofReal cuts) ∧
      p.expectedEvals (cakeProfile profile) policy ≤ ENNReal.ofReal evals := by
  let p := compile draws tree meas
  have check (profile : NormalizedProfile n) (hDomain : domain profile) (policy : CutPolicy n)
      (hPolicy : policy.Legal (cakeProfile profile)) :
      (∀ seed t, LiveLegal p profile (p.run (cakeProfile profile) policy seed t)) ∧
      (∀ seed, ∃ t h D q, p.run (cakeProfile profile) policy seed t = .returned h D q ∧
        D.Complete ∧ ApproxProportional 0 D kind profile ∧ D.Connected ∧ EndpointsFromCuts h.HasCut D) ∧
      (∀ seed, p.cutCost (cakeProfile profile) policy seed ≤ ENNReal.ofReal cuts) ∧
      p.expectedEvals (cakeProfile profile) policy ≤ ENNReal.ofReal evals := by
    let result := fun seed => (tree (Replay.seedPrefix draws seed)).run (detOracle profile policy) []
    obtain ⟨correctTape, hIntegral⟩ := correct profile hDomain policy hPolicy
    have known (seed : Seed) :
        let R := result seed
        let H := queryHistory (drawHistory seed draws) R.2
        (∃ t, p.run (cakeProfile profile) policy seed t = .returned H R.1 (detTranscript R.2).1) ∧
          (∀ t, LiveLegal p profile (p.run (cakeProfile profile) policy seed t)) ∧
          H.cutCount = AddedCuts [] R.2 ∧ H.evalCount = AddedEvals [] R.2 := by
      let T := tree (Replay.seedPrefix draws seed)
      have trace : PrefixTrace profile [] (T.run (detOracle profile policy) []).2 := (correctTape seed).1
      have hInit := run_drawHistory draws tree meas profile policy seed (j := draws) le_rfl
      have hs : SuccessfulHistory ([] : DetHistory n) := by simp [SuccessfulHistory]
      obtain ⟨success, ⟨u, finished⟩, live⟩ := native_replay tree meas profile policy seed T [] hs
        draws hInit (atContinuation_zero T _) trace
      obtain ⟨hc, he⟩ := queryHistory_counts (drawHistory seed draws) (result seed).2 success
      obtain ⟨hc₀, he₀⟩ := drawHistory_counts (n := n) seed draws
      refine ⟨⟨draws + u, finished⟩, ?_, ?_, ?_⟩
      · intro t
        by_cases small : t < draws
        · rw [run_drawHistory draws tree meas profile policy seed small.le]
          simp [LiveLegal, p, compile, nextStep, small]
        · have ht : t = draws + (t - draws) := by omega
          rw [ht]
          exact live _
      · rwa [hc₀, zero_add, IntervalProgram.cutCount_eq_addedCuts] at hc
      · rwa [he₀, zero_add, IntervalProgram.evalCount_eq_addedEvals] at he
    refine ⟨fun seed t => (known seed).2.1 t, ?_, ?_, ?_⟩
    · intro seed
      obtain ⟨⟨t, ht⟩, _, _, _⟩ := known seed
      obtain ⟨_, hC, hFair, hConn, hEnds, _⟩ := correctTape seed
      refine ⟨t, _, (result seed).1, _, ht, hC, hFair, hConn, ?_⟩
      have convertKnown (x : Point) (hx : x = 0 ∨ x = 1 ∨ BoundaryKnown (result seed).2 x) :
          x = 0 ∨ x = 1 ∨ (queryHistory (drawHistory seed draws) (result seed).2).HasCut x := by
        rcases hx with hx | hx | hx
        · exact Or.inl hx
        · exact Or.inr (Or.inl hx)
        · rcases (IntervalProgram.boundaryKnown_iff (result seed).2 x).mp hx with hx | hx | hx
          · exact Or.inl hx
          · exact Or.inr (Or.inl hx)
          · exact Or.inr (Or.inr (queryHistory_hasCut (drawHistory seed draws) hx))
      intro j
      exact ⟨convertKnown _ (hEnds j).1, convertKnown _ (hEnds j).2⟩
    · intro seed
      obtain ⟨⟨t, ht⟩, _, hc, _⟩ := known seed
      rw [Replay.cutCost_of_return p (cakeProfile profile) policy seed ht, hc, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (correctTape seed).2.2.2.2.2
    · have hCosts (seed : Seed) : p.evalCost (cakeProfile profile) policy seed =
          (AddedEvals [] (result seed).2 : ℝ≥0∞) := by
        obtain ⟨⟨t, ht⟩, _, _, he⟩ := known seed
        rw [Replay.evalCost_of_return p (cakeProfile profile) policy seed ht, he]
      unfold Protocol.expectedEvals
      change (∫⁻ seed, (AddedEvals [] (result seed).2 : ℝ≥0∞) ∂seedLaw) ≤ _ at hIntegral
      simpa only [hCosts] using hIntegral
  refine ⟨?_, ?_, fun profile hd policy hp => (check profile hd policy hp).2.2⟩
  · intro profile hd policy hp seed t h transcript d active
    have hLegal := (check profile hd policy hp).1 seed t
    rw [active] at hLegal
    cases hNext : p.next h with
    | inl q =>
      cases q with
      | inl eval =>
        rcases eval with ⟨i, a, b⟩
        exact ((by simpa only [LiveLegal, hNext] using hLegal) :
          a ≤ b ∧ a = 0 ∧ (b = 0 ∨ b = 1 ∨ h.HasCut b)).2
      | inr cut =>
        rcases cut with ⟨i, a, amount⟩
        exact ((by simpa only [LiveLegal, hNext] using hLegal) :
          CutQuery.Feasible (n := n) (i, a, amount) (cakeProfile profile) ∧ a = 0).2
    | inr _ => trivial
  · intro profile hd policy hp
    refine ⟨?_, (check profile hd policy hp).2.1⟩
    intro seed t h transcript d active
    have hLegal := (check profile hd policy hp).1 seed t
    rw [active] at hLegal
    cases hNext : p.next h with
    | inl q =>
      cases q with
      | inl eval =>
        rcases eval with ⟨i, a, b⟩
        exact ((by simpa only [LiveLegal, hNext] using hLegal) :
          a ≤ b ∧ a = 0 ∧ (b = 0 ∨ b = 1 ∨ h.HasCut b)).1
      | inr cut =>
        rcases cut with ⟨i, a, amount⟩
        exact ((by simpa only [LiveLegal, hNext] using hLegal) :
          CutQuery.Feasible (n := n) (i, a, amount) (cakeProfile profile) ∧ a = 0).1
    | inr _ => trivial

end CutEvalTradeoff.Upper.MeasurableIntervalProgram
