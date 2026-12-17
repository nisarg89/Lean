import Algorithms.SC.Scale
import SantaClaus.Algorithm.Submodular.RoundInitialize
import SantaClaus.Algorithm.Submodular.ProcessSize
import SantaClaus.Algorithm.Submodular.PotentialBits
import SantaClaus.Algorithm.Submodular.RoundStateWords
import SantaClaus.Algorithm.Submodular.SubtreeWords
import SantaClaus.Algorithm.Submodular.ImplicitCut
import SantaClaus.Algorithm.Submodular.RoundOutcomeWords
import SantaClaus.Algorithm.Submodular.RoundPotentialWords
import SantaClaus.Algorithm.Submodular.SelectedWords
import SantaClaus.Algorithm.Submodular.CappedQuery
import SantaClaus.Algorithm.Submodular.SuccessWord
import SantaClaus.Algorithm.Submodular.AttemptMinimum

/-! Bounded activation on a tested relaxation point. -/
noncomputable section
open scoped Classical
namespace SantaClaus.Submodular

def roundStateWord (s : SMExchangeInput) (x : Layout.Point s)
    (D : PathData (Layout.readFlow s x)) (r : RootChoice D) (a : ProcessState s) : Word :=
  pack [ExchangeTree.Writer.input s.projection, s.word, Oracle.pointWord x,
    normalizedPathWord D, subtreeWord D,
    pack [pack (r.initial.map (trailBits s.projection)), setBitsSC r.endpoints],
    RoundState.processWord a]

structure RoundReplay {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    (r : RootChoice D) where
  state : ProcessState s
  actions : List (RoundAction s)
  replay : state = actions.foldl RoundAction.apply r.state
  invariant : RoundingInvariant r state
  budget : actions.length + remainingWork state ≤ s.projection.I.n * s.projection.I.m

theorem RoundReplay.start {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    (r : RootChoice D) (hr : r.state.valid D) (hp : phi D r.state < 1/8)
    (hm : lossSC s.projection.I.n s.projection.h < s.projection.I.m) :
    ∃ a : RoundReplay r, a.state = r.state := by
  let checked : RoundReplay r :=
    { state := r.state
      actions := []
      replay := rfl
      invariant := initial_invariant r hr hp hm
      budget := by simpa only [List.length_nil, Nat.zero_add] using remainingWork_le hr }
  exact ⟨checked, rfl⟩

theorem RoundReplay.advance {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    {r : RootChoice D} (a : RoundReplay r) (action : RoundAction s)
    (h : RoundingInvariant r (action.apply a.state))
    (hwork : remainingWork (action.apply a.state) < remainingWork a.state) :
    ∃ b : RoundReplay r, b.state = action.apply a.state := by
  let checked : RoundReplay r :=
    { state := action.apply a.state
      actions := a.actions ++ [action]
      replay := by
        rw [List.foldl_append, ← a.replay]
        rfl
      invariant := h
      budget := by
        have hbudget := a.budget
        simp only [List.length_append, List.length_singleton]
        omega }
  exact ⟨checked, rfl⟩

theorem RoundReplay.finish {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    (he : Explicit t) (hm : lossSC s.projection.I.n s.projection.h < s.projection.I.m)
    {r : RootChoice D} (a : RoundReplay r) (h : ∀ u, a.state.remaining u = 0) :
    ∃ fin : Finished r, fin.state = a.state := by
  have hcount : a.actions.length ≤ s.projection.I.n * s.projection.I.m :=
    (Nat.le_add_right _ _).trans a.budget
  exact finishReplay_exact he hm a.actions a.state a.replay hcount a.invariant h

def RoundBodySpec {s : SMExchangeInput} {t : SMFlow s} {D : PathData t} {r : RootChoice D}
    (body : OracleProgram) (encode : ProcessState s → Word) (clock : ℝ) : Prop :=
  ∀ a : RoundReplay r,
    (∃ z : RoundReply t, ∃ q ≤ remainingWork a.state * (s.projection.I.m + 1),
      OracleRuns body (valueOracle s.rawInstance) (encode a.state) (oracleLoopDone z.word) q clock) ∨
    (∃ b : RoundReplay r, remainingWork b.state < remainingWork a.state ∧ ∃ q ≤ s.projection.I.m + 1,
      OracleRuns body (valueOracle s.rawInstance) (encode a.state) (oracleLoopNext (encode b.state)) q clock)

theorem roundTrace {s : SMExchangeInput} {t : SMFlow s} {D : PathData t} {r : RootChoice D}
    {body : OracleProgram} {encode : ProcessState s → Word} {clock : ℝ} (hclock : 0 ≤ clock)
    (hr : @RoundBodySpec s t D r body encode clock)
    (a : RoundReplay r) (fuel : ℕ) (hf : remainingWork a.state < fuel) :
    ∃ z : RoundReply t, ∃ q ≤ remainingWork a.state * (s.projection.I.m + 1),
      ∃ time ≤ (fuel : ℝ) * clock,
      OracleLoopTrace body (valueOracle s.rawInstance) fuel (encode a.state) z.word q time := by
  induction fuel generalizing a with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨z, q, hq, hrun⟩ | ⟨b, hb, q, hq, hrun⟩ := hr a
    · have hclock' : clock ≤ ((fuel + 1 : ℕ) : ℝ) * clock :=
        le_mul_of_one_le_left hclock (by exact_mod_cast Nat.succ_pos fuel)
      exact ⟨z, q, hq, clock, hclock', .done hrun⟩
    · obtain ⟨z, q', hq', time, ht, htrace⟩ := ih b (by omega)
      have hqFinal : q + q' ≤ remainingWork a.state * (s.projection.I.m + 1) := by
        calc
          _ ≤ (s.projection.I.m + 1) + remainingWork b.state * (s.projection.I.m + 1) :=
            Nat.add_le_add hq hq'
          _ = (remainingWork b.state + 1) * (s.projection.I.m + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      refine ⟨z, q + q', hqFinal, clock + time, ?_, .next hrun htrace⟩
      push_cast
      nlinarith only [ht]

private structure RoundInput where
  s : SMExchangeInput
  point : Layout.Point s
  explicit : Explicit (Layout.readFlow s point)
  enoughGoods : lossSC s.projection.I.n s.projection.h < s.projection.I.m
  D : PathData (Layout.readFlow s point)
  root : RootChoice D
  replay : RoundReplay root

private def RoundInput.word (z : RoundInput) : Word :=
  roundStateWord z.s z.point z.D z.root z.replay.state

private theorem RoundInput.source :
    ExchangeTree.Writer.Source RoundInput.word (fun z => z.s.projection) := by
  exact ((ExchangeTree.Writer.W.self RoundInput.word).field (ExchangeTree.Writer.N.const 0)).congr
    fun z => by simp [RoundInput.word,roundStateWord,fieldAt_pack]

private theorem RoundInput.process :
    RoundState.ReadProcess RoundInput.word RoundInput.s (fun z => z.replay.state) := by
  refine ⟨RoundInput.source,?_⟩
  exact ((ExchangeTree.Writer.W.self RoundInput.word).field (ExchangeTree.Writer.N.const 6)).congr
    fun z => by simp [RoundInput.word,roundStateWord,fieldAt_pack]

private def RoundInput.hasWork (z : RoundInput) : Prop :=
  ∃ u : FlowNode z.s, 0 < z.replay.state.remaining u.val

private abbrev WorkInput := {z : RoundInput // z.hasWork}

private def WorkInput.word (z : WorkInput) : Word := z.val.word

private theorem WorkInput.process :
    RoundState.ReadProcess WorkInput.word (fun z => z.val.s) (fun z => z.val.replay.state) := by
  exact RoundInput.process.pull Subtype.val (ExchangeTree.Writer.W.self WorkInput.word)

private structure WorkReader where
  node : ∀ z : WorkInput, FlowNode z.val.s
  agent : ∀ z : WorkInput, Agent z.val.s
  nodeCode : ExchangeTree.Writer.N WorkInput.word (fun z => RoundState.historyNumber (node z))
  agentCode : ExchangeTree.Writer.N WorkInput.word (fun z => (agent z).val)
  facts : ∀ z, (node z).val ∈ z.val.replay.state.active ∧
    0 < z.val.replay.state.remaining (node z).val ∧ (node z).val.head? = some (agent z)

private theorem workReader : Nonempty WorkReader := by
  obtain ⟨u,i,hu,hi,h⟩ := WorkInput.process.selectActive
    (fun z => z.val.replay.invariant.valid) (fun z => z.property)
  exact ⟨⟨u,i,hu,hi,h⟩⟩

private def WorkReader.set (r : WorkReader) (z : WorkInput) : Finset (Good z.val.s) :=
  z.val.replay.state.setOfGoods (r.node z).val

private def WorkReader.adequate (r : WorkReader) (z : WorkInput) : Prop :=
  sigma ≤ z.val.s.valuation (r.agent z) (r.set z)

set_option maxHeartbeats 1000000 in
private theorem WorkReader.adequateReader (r : WorkReader) :
    ExchangeTree.Writer.P WorkInput.word r.adequate := by
  open ExchangeTree.Writer in
  have hValue := (WorkInput.process.selectedValue r.node r.nodeCode (fun z p hp =>
    (z.val.replay.invariant.valid.1 p.node
      (z.val.replay.invariant.valid.2.2.2 p hp).1).2.1)).congr
    (fun z => z.val.replay.invariant.sum_exact _ (r.facts z).1 _ (r.facts z).2.2)
  exact (Q.const sigma).le hValue

private abbrev AttemptInput (r : WorkReader) := {z : WorkInput // ¬ r.adequate z}

private def AttemptInput.raw {r : WorkReader} (z : AttemptInput r) : Word := z.val.word

private def AttemptInput.queried {r : WorkReader} (z : AttemptInput r) : Word :=
  pack [z.raw, gainWord (z.val.val.s.valuation (r.agent z.val)) (r.set z.val)]

open ExchangeTree.Writer in
private theorem AttemptInput.context {r : WorkReader} :
    ExchangeTree.Writer.W (fun z : AttemptInput r => z.queried) (fun z => z.val.word) := by
  exact ((W.self (fun z : AttemptInput r => z.queried)).field (N.const 0)).congr
    fun z => by simp [AttemptInput.queried,AttemptInput.raw,fieldAt_pack]

open ExchangeTree.Writer in
set_option maxHeartbeats 1000000 in
private theorem AttemptInput.tape {r : WorkReader} :
    ImplicitCut.Tape (AttemptInput r) (fun z => z.queried) (fun z => z.val.val.s)
      (fun z => z.val.val.point) (fun z => r.node z.val) (fun z => r.agent z.val)
      (fun z => r.set z.val) := by
  let e (z : AttemptInput r) := z.queried
  have hc : ExchangeTree.Writer.W e (fun z => z.val.word) := AttemptInput.context
  have hs := RoundInput.source.pull (fun z : AttemptInput r => z.val.val) hc
  have hn := r.nodeCode.pull Subtype.val hc
  have hi := r.agentCode.pull Subtype.val hc
  have hx : ExchangeTree.Writer.W e (fun z => Oracle.pointWord z.val.val.point) :=
    (hc.field (N.const 2)).congr fun z =>
      by simp [WorkInput.word, RoundInput.word, roundStateWord, fieldAt_pack]
  have hv : ExchangeTree.Writer.W e (fun z => gainWord (z.val.val.s.valuation (r.agent z.val)) (r.set z.val)) :=
    ((W.self e).field (N.const 1)).congr fun z => by simp [e, AttemptInput.queried, fieldAt_pack]
  exact ⟨hs, hx, hn, hi, hv⟩

namespace RoundEmit

open ExchangeTree.Writer

variable {X : Type} {e : X → Word} {s : X → SMExchangeInput}
  {x : ∀ z, Layout.Point (s z)} {D : ∀ z, PathData (Layout.readFlow (s z) (x z))}
  {r : ∀ z, RootChoice (D z)} {a : ∀ z, ProcessState (s z)}

set_option maxHeartbeats 1600000 in
theorem replaceProcess (h : ExchangeTree.Writer.W e (fun z => roundStateWord (s z) (x z) (D z) (r z) (a z)))
    (b : ∀ z, ProcessState (s z)) (hb : ExchangeTree.Writer.W e (fun z => RoundState.processWord (b z))) :
    ExchangeTree.Writer.W e (fun z => roundStateWord (s z) (x z) (D z) (r z) (b z)) := by
  have input : ExchangeTree.Writer.W e (fun z => ExchangeTree.Writer.input (s z).projection) :=
    (h.field (N.const 0)).congr (fun z => by simp [roundStateWord, fieldAt_pack])
  have source : ExchangeTree.Writer.W e (fun z => (s z).word) :=
    (h.field (N.const 1)).congr (fun z => by simp [roundStateWord, fieldAt_pack])
  have point : ExchangeTree.Writer.W e (fun z => Oracle.pointWord (x z)) :=
    (h.field (N.const 2)).congr (fun z => by simp [roundStateWord, fieldAt_pack])
  have paths : ExchangeTree.Writer.W e (fun z => normalizedPathWord (D z)) :=
    (h.field (N.const 3)).congr (fun z => by simp [roundStateWord, fieldAt_pack])
  have subtree : ExchangeTree.Writer.W e (fun z => subtreeWord (D z)) :=
    (h.field (N.const 4)).congr (fun z => by simp [roundStateWord, fieldAt_pack])
  have roots : ExchangeTree.Writer.W e (fun z =>
      pack [pack ((r z).initial.map (trailBits (s z).projection)), setBitsSC (r z).endpoints]) :=
    (h.field (N.const 5)).congr (fun z => by simp [roundStateWord, fieldAt_pack])
  let framed := @ForestWords.framed X e
  have packet := ForestWords.append (framed input) (ForestWords.append (framed source)
    (ForestWords.append (framed point) (ForestWords.append (framed paths)
      (ForestWords.append (framed subtree) (ForestWords.append (framed roots) (framed hb))))))
  exact packet.congr fun z => by simp [roundStateWord, pack]

theorem next (h : ExchangeTree.Writer.W e (fun z => roundStateWord (s z) (x z) (D z) (r z) (a z)))
    (b : ∀ z, ProcessState (s z)) (hb : ExchangeTree.Writer.W e (fun z => RoundState.processWord (b z))) :
    ExchangeTree.Writer.W e (fun z =>
      oracleLoopNext (roundStateWord (s z) (x z) (D z) (r z) (b z))) := by
  have tag : ExchangeTree.Writer.W e (fun _ => [true]) :=
    ⟨_, Complexity.constFn_mem_FP _, fun _ => rfl⟩
  exact tag.pair (replaceProcess h b hb)

theorem cancelNext
    (h : ExchangeTree.Writer.W e (fun z => roundStateWord (s z) (x z) (D z) (r z) (a z)))
    (p : RoundState.ReadProcess e s a) (u : ∀ z, FlowNode (s z))
    (hu : N e (fun z => ExchangeTree.Layout.number (s z).projection (u z).val)) :
    ExchangeTree.Writer.W e (fun z =>
      oracleLoopNext (roundStateWord (s z) (x z) (D z) (r z) (cancel (a z) (u z).val))) := by
  exact next h _ (p.cancel u hu).state

theorem terminalDone
    (h : ExchangeTree.Writer.W e (fun z => roundStateWord (s z) (x z) (D z) (r z) (a z)))
    (p : RoundState.ReadProcess e s a) (fin : ∀ z, Finished (r z))
    (hf : ∀ z, (fin z).state = a z) :
    ExchangeTree.Writer.W e (fun z => oracleLoopDone
      (RoundReply.word (Sum.inr ⟨D z, r z, fin z⟩ : RoundReply (Layout.readFlow (s z) (x z))))) := by
  have root : ExchangeTree.Writer.W e (fun z =>
      pack [pack ((r z).initial.map (trailBits (s z).projection)), setBitsSC (r z).endpoints]) :=
    (h.field (N.const 5)).congr (fun z => by simp [roundStateWord, fieldAt_pack])
  have initial : ExchangeTree.Writer.W e (fun z => pack ((r z).initial.map (trailBits (s z).projection))) :=
    (root.field (N.const 0)).congr (fun z => by simp [fieldAt_pack])
  have ends : ExchangeTree.Writer.W e (fun z => setBitsSC (r z).endpoints) :=
    (root.field (N.const 1)).congr (fun z => by simp [fieldAt_pack])
  have ready : RoundState.ReadProcess e s (fun z => (fin z).state) :=
    ⟨p.source, p.state.congr (fun z => by rw [hf z])⟩
  have tag : ExchangeTree.Writer.W e (fun _ => [false]) :=
    ⟨_, Complexity.constFn_mem_FP _, fun _ => rfl⟩
  exact tag.pair (RoundState.read_success_reply fin ready initial ends)

end RoundEmit

namespace RoundClock

variable {X : Type}

def scale (s : X → SMExchangeInput) (pointCap : X → ℕ) : Scale X where
  bound z := (candidateTime 1 1 (s z) (pointCap z) : ℝ)
  one := by
    intro z
    exact_mod_cast (show 1 ≤ candidateTime 1 1 (s z) (pointCap z) by
      simp [candidateTime])

variable {s : X → SMExchangeInput} {pointCap : X → ℕ}

private theorem cols_covers (s₀ : SMExchangeInput) :
    s₀.projection.I.n ≤ Layout.cols s₀ ∧
    s₀.projection.I.m ≤ Layout.cols s₀ ∧
    ExchangeTree.Layout.count s₀.projection.I.n s₀.projection.h ≤ Layout.cols s₀ := by
  let I := s₀.projection
  have hc : 1 ≤ ExchangeTree.Layout.count I.I.n I.h := by
    cases I.h <;> simp [ExchangeTree.Layout.count]
  have hw : 1 ≤ ExchangeTree.Layout.width I := by
    unfold ExchangeTree.Layout.width
    omega
  have hOld : ExchangeTree.Layout.cols I ≤ Layout.cols s₀ := Nat.le_add_right _ _
  have wider : ExchangeTree.Layout.width I ≤ ExchangeTree.Layout.cols I := by
    simpa [ExchangeTree.Layout.cols] using
      Nat.mul_le_mul_right (ExchangeTree.Layout.width I) hc
  have more : ExchangeTree.Layout.count I.I.n I.h ≤ ExchangeTree.Layout.cols I := by
    simpa [ExchangeTree.Layout.cols] using
      Nat.mul_le_mul_left (ExchangeTree.Layout.count I.I.n I.h) hw
  refine ⟨?_, ?_, more.trans hOld⟩
  · exact (show I.I.n ≤ ExchangeTree.Layout.width I by
      unfold ExchangeTree.Layout.width
      omega).trans (wider.trans hOld)
  · exact (show I.I.m ≤ ExchangeTree.Layout.width I by
      unfold ExchangeTree.Layout.width
      omega).trans (wider.trans hOld)

private theorem dimensionSmall :
    (scale s pointCap).Small (fun z => (s z).projection.I.n) ∧
    (scale s pointCap).Small (fun z => (s z).projection.I.m) ∧
    (scale s pointCap).Small (fun z =>
      ExchangeTree.Layout.count (s z).projection.I.n (s z).projection.h) := by
  have cols : (scale s pointCap).Small (fun z => Layout.cols (s z)) :=
    (scale s pointCap).self.mono fun z => by
      change (Layout.cols (s z) : ℝ) ≤ (candidateTime 1 1 (s z) (pointCap z) : ℝ)
      exact_mod_cast (show Layout.cols (s z) ≤ candidateTime 1 1 (s z) (pointCap z) by
        simp only [candidateTime, pow_one, one_mul]
        omega)
  exact ⟨cols.mono fun z => by exact_mod_cast (cols_covers (s z)).1,
    cols.mono fun z => by exact_mod_cast (cols_covers (s z)).2.1,
    cols.mono fun z => by exact_mod_cast (cols_covers (s z)).2.2⟩

private theorem natAdd {T : Scale X} {f g : X → ℕ} (hf : T.Small (fun z => (f z : ℝ)))
    (hg : T.Small (fun z => (g z : ℝ))) : T.Small (fun z => ((f z + g z : ℕ) : ℝ)) := by
  simpa only [Nat.cast_add] using hf.add hg

private theorem natMul {T : Scale X} {f g : X → ℕ} (hf : T.Small (fun z => (f z : ℝ)))
    (hg : T.Small (fun z => (g z : ℝ))) : T.Small (fun z => ((f z * g z : ℕ) : ℝ)) := by
  simpa only [Nat.cast_mul] using hf.mul hg (fun z => Nat.cast_nonneg (f z))
    (fun z => Nat.cast_nonneg (g z))

private theorem pack_pair_length (a b : Word) :
    (pack [a,b]).length = 2 * (a.length + b.length) + 2 := by
  simp only [pack, List.flatMap_cons, List.flatMap_nil, frame, List.length_replicate,
    List.length_cons, List.length_nil, List.length_append]
  omega

set_option maxHeartbeats 1000000 in
private theorem action_records {s₀ : SMExchangeInput} (a : ProcessState s₀)
    (action : RoundAction s₀) : (action.apply a).recorded.length ≤ a.recorded.length + 1 := by
  have activate_records (b : ProcessState s₀) (u : FlowHistory s₀) :
      (b.activate u).recorded = b.recorded := by
    unfold ProcessState.activate
    split
    · rfl
    · split <;> rfl
  cases action with
  | cancelRemaining u => exact Nat.le_add_right _ _
  | attempt u p =>
    cases p with
    | none => exact Nat.le_add_right _ _
    | some q =>
      cases h : q.child u <;>
        simp only [RoundAction.apply, step, h, Option.elim, activate_records, List.length_append,
          List.length_cons, List.length_nil, Nat.zero_add, Nat.le_refl]

theorem candidateBound {time : X → ℝ} (h : (scale s pointCap).Small time) :
    ∃ C d : ℕ, ∀ z, time z ≤ (candidateTime C d (s z) (pointCap z) : ℝ) := by
  obtain ⟨C, d, hC⟩ := h
  refine ⟨C, d, fun z => ?_⟩
  have hz := hC z
  change time z ≤ (C : ℝ) * (candidateTime 1 1 (s z) (pointCap z) : ℝ)^d at hz
  simpa only [candidateTime, pow_one, one_mul, Nat.cast_mul, Nat.cast_pow] using hz

theorem rawPacketSmall (x : ∀ z, Layout.Point (s z))
    (hPoint : ∀ z, (Oracle.pointWord (x z)).length ≤ pointCap z) :
    (scale s pointCap).Small (fun z => (pack [(s z).word, Oracle.pointWord (x z)]).length) := by
  refine ⟨2, 1, fun z => ?_⟩
  have h : (pack [(s z).word, Oracle.pointWord (x z)]).length ≤
      2 * candidateTime 1 1 (s z) (pointCap z) := by
    rw [pack_pair_length]
    simp only [candidateTime, pow_one, one_mul]
    have hz := hPoint z
    rw [show 2 * ((s z).word.length + (Oracle.pointWord (x z)).length) + 2 =
      2 * ((s z).word.length + (Oracle.pointWord (x z)).length + 1) by omega]
    exact Nat.mul_le_mul_left 2 (by omega : (s z).word.length +
      (Oracle.pointWord (x z)).length + 1 ≤
      Layout.cols (s z) + (s z).bits + (s z).word.length + pointCap z + 1)
  simpa only [scale, pow_one, Nat.cast_mul] using
    (show ((pack [(s z).word, Oracle.pointWord (x z)]).length : ℝ) ≤
      ((2 * candidateTime 1 1 (s z) (pointCap z) : ℕ) : ℝ) by exact_mod_cast h)

set_option maxHeartbeats 1000000 in
theorem initialPacketSmall (x : ∀ z, Layout.Point (s z))
    (D : ∀ z, PathData (Layout.readFlow (s z) (x z)))
    (r : ∀ z, RootChoice (D z)) (fuel : X → ℕ)
    (hPoint : ∀ z, (Oracle.pointWord (x z)).length ≤ pointCap z)
    {init : Word → Word} (hInit : init ∈ Complexity.FP)
    (hExact : ∀ z, init (pack [(s z).word, Oracle.pointWord (x z)]) =
      oracleLoopInput (fuel z) (roundStateWord (s z) (x z) (D z) (r z) (r z).state)) :
    (scale s pointCap).Small (fun z =>
      (roundStateWord (s z) (x z) (D z) (r z) (r z).state).length) := by
  let packet z := roundStateWord (s z) (x z) (D z) (r z) (r z).state
  have hLoop : (scale s pointCap).Small (fun z =>
      (oracleLoopInput (fuel z) (packet z)).length) :=
    ((scale s pointCap).fp (rawPacketSmall x hPoint) hInit hExact).size
  refine hLoop.mono fun z => ?_
  have hSize : (packet z).length ≤ (oracleLoopInput (fuel z) (packet z)).length := by
    rw [oracleLoopInput, pack_pair_length]
    omega
  exact_mod_cast hSize

theorem recorded_le {s₀ : SMExchangeInput} {t : SMFlow s₀} {D : PathData t}
    {r : RootChoice D} (a : RoundReplay r) :
    a.state.recorded.length ≤ s₀.projection.I.n * s₀.projection.I.m := by
  have folded (actions : List (RoundAction s₀)) (b : ProcessState s₀) :
      (actions.foldl RoundAction.apply b).recorded.length ≤ b.recorded.length + actions.length := by
    induction actions generalizing b with
    | nil => simp
    | cons action rest ih =>
      simp only [List.foldl_cons, List.length_cons]
      have ha := action_records b action
      have hr := ih (action.apply b)
      omega
  rw [a.replay]
  simpa [RootChoice.state] using (folded a.actions r.state).trans
    (show r.state.recorded.length + a.actions.length ≤ s₀.projection.I.n * s₀.projection.I.m by
      simp only [RootChoice.state, List.length_nil, zero_add]
      have h := a.budget
      omega)

theorem charge_le {s₀ : SMExchangeInput} {t : SMFlow s₀} {D : PathData t}
    {r : RootChoice D} (a : RoundReplay r) (p : RecordedPath s₀)
    (hp : p ∈ a.state.recorded) : (ratBits p.charge).length ≤ cappedMarginalCap s₀ := by
  have hs : p ∈ a.state.selected p.node := by simp [ProcessState.selected, hp]
  have hg : p.path.first ∈ (a.state.selected p.node).map (fun b => b.path.first) :=
    List.mem_map.mpr ⟨p, hs, rfl⟩
  rw [a.invariant.actual p.node p hs, SMValuation.supportWeights, ite_eq_left hg]
  exact capped_marginal_bits s₀ p.path.trail.1 _ p.path.first

private theorem target_length (s₀ : SMExchangeInput) :
    (ratBits s₀.target).length ≤ s₀.word.length := by
  have h := ListMeter.field_width s₀.word 1
  simpa [SMExchangeInput.word, fieldAt_pack] using h

private theorem chargeCapSmall :
    (scale s pointCap).Small (fun z => cappedMarginalCap (s z)) := by
  refine ⟨109, 1, fun z => ?_⟩
  have h := target_length (s z)
  have hn : cappedMarginalCap (s z) ≤ 109 * candidateTime 1 1 (s z) (pointCap z) := by
    simp only [cappedMarginalCap, candidateTime, pow_one, one_mul]
    omega
  simpa only [scale, pow_one, Nat.cast_mul] using
    (show (cappedMarginalCap (s z) : ℝ) ≤ ((109 * candidateTime 1 1 (s z) (pointCap z) : ℕ) : ℝ)
      by exact_mod_cast hn)

private theorem processCapSmall {pathBytes : X → ℕ}
    (hp : (scale s pointCap).Small (fun z => pathBytes z)) :
    (scale s pointCap).Small (fun z => processCap (s z) (pathBytes z) (cappedMarginalCap (s z))) := by
  let T := scale s pointCap
  obtain ⟨hn, hm, hh⟩ := dimensionSmall (s := s) (pointCap := pointCap)
  have hc : T.Small (fun z => cappedMarginalCap (s z)) := chargeCapSmall
  have row {n b : X → ℕ} (h₁ : T.Small (fun z => n z)) (h₂ : T.Small (fun z => b z)) :
      T.Small (fun z => PermutationLoop.rowBound (n z) (b z)) :=
    natMul h₁ (natAdd (natMul (T.const 2) h₂) (T.const 1))
  have records := natAdd (natMul (T.const 2) (natAdd (natAdd hh hp) hc)) (T.const 3)
  have rows := natAdd
    (natAdd (natAdd (row hh (T.const 1)) (row hh hm)) (row hn (T.const 1)))
    (row (natMul hn hm) records)
  exact natAdd (natMul (T.const 2) rows) (T.const 4)

private theorem static_path_length (s₀ : SMExchangeInput) (x : Layout.Point s₀)
    (D : PathData (Layout.readFlow s₀ x)) (r : RootChoice D) :
    (normalizedPathWord D).length ≤ (roundStateWord s₀ x D r r.state).length := by
  simp only [roundStateWord, pack, List.flatMap_cons, List.flatMap_nil, frame,
    List.length_replicate, List.length_cons, List.length_nil, List.length_append]
  omega

private theorem packet_growth (s₀ : SMExchangeInput) (x : Layout.Point s₀)
    (D : PathData (Layout.readFlow s₀ x)) (r : RootChoice D) (a : ProcessState s₀) :
    (roundStateWord s₀ x D r a).length ≤
      (roundStateWord s₀ x D r r.state).length + 2 * (RoundState.processWord a).length + 1 := by
  simp only [roundStateWord, pack, List.flatMap_cons, List.flatMap_nil, frame,
    List.length_replicate, List.length_cons, List.length_nil, List.length_append]
  omega

theorem packetSmall (x : ∀ z, Layout.Point (s z))
    (D : ∀ z, PathData (Layout.readFlow (s z) (x z)))
    (r : ∀ z, RootChoice (D z)) (a : ∀ z, RoundReplay (r z))
    (hInit : (scale s pointCap).Small (fun z =>
      (roundStateWord (s z) (x z) (D z) (r z) (r z).state).length)) :
    (scale s pointCap).Small (fun z =>
      (roundStateWord (s z) (x z) (D z) (r z) (a z).state).length) := by
  let T := scale s pointCap
  have hPath : T.Small (fun z => (normalizedPathWord (D z)).length) :=
    hInit.mono fun z => by exact_mod_cast static_path_length (s z) (x z) (D z) (r z)
  have hProcess : T.Small (fun z => (RoundState.processWord (a z).state).length) :=
    (processCapSmall hPath).mono fun z => by
      exact_mod_cast processWord_size (a z).invariant.valid (recorded_le (a z))
        (cappedMarginalCap (s z)) (charge_le (a z))
  exact (natAdd (natAdd hInit (natMul (T.const 2) hProcess)) (T.const 1)).mono fun z => by
    exact_mod_cast packet_growth (s z) (x z) (D z) (r z) (a z).state

theorem wordBudgetSmall {input : X → Word} (C d : ℕ)
    (hInput : (scale s pointCap).Small (fun z => (input z).length)) :
    (scale s pointCap).Small (fun z =>
      wordBudget C d (s z).projection.I.n (s z).projection.I.m (s z).bits (input z).length) := by
  let T := scale s pointCap
  obtain ⟨hn, hm, _⟩ := dimensionSmall (s := s) (pointCap := pointCap)
  have hBits : T.Small (fun z => (s z).bits) := T.self.mono fun z => by
    change ((s z).bits : ℝ) ≤ (candidateTime 1 1 (s z) (pointCap z) : ℝ)
    exact_mod_cast (show (s z).bits ≤ candidateTime 1 1 (s z) (pointCap z) by
      simp only [candidateTime, pow_one, one_mul]
      omega)
  exact (((hn.add hm).add hBits).add hInput).poly (fun _ => by positivity) C d

theorem stageOutputSmall {P : OracleProgram} {input output : X → Word}
    {query : X → ℕ} {time : X → ℝ} (hTime : (scale s pointCap).Small time)
    (hRun : ∀ z, StageRuns P (s z).rawInstance (input z) (output z) (query z) (time z)) :
    (scale s pointCap).Small (fun z => (output z).length) := by
  refine hTime.mono fun z => ?_
  obtain ⟨q, _, calls, elapsed, trace, _, ht⟩ := hRun z
  have traceBound {P₀ : OracleProgram} {o : WordOracle} {M : Machine} {u v : Word}
      {as : List OracleCall} {steps : ℕ} (tr : OracleTrace P₀ o M u v as steps) :
      v.length ≤ steps := by
    induction tr with
    | done => omega
    | ask _ _ _ ih => omega
  exact (show ((output z).length : ℝ) ≤ (elapsed : ℝ) by
    exact_mod_cast traceBound trace).trans ht

theorem joinSmall {time₁ time₂ : X → ℝ} (C d : ℕ)
    (h₁ : (scale s pointCap).Small time₁) (h₂ : (scale s pointCap).Small time₂)
    (h₁₀ : ∀ z, 0 ≤ time₁ z) (h₂₀ : ∀ z, 0 ≤ time₂ z) :
    (scale s pointCap).Small (fun z => (C : ℝ) * (time₁ z + time₂ z + 1)^d) := by
  exact (h₁.add h₂).poly (fun z => add_nonneg (h₁₀ z) (h₂₀ z)) C d

theorem loopSmall {fuel : X → ℕ} {input : X → Word} {time : X → ℝ} (C d : ℕ)
    (hFuel : ∀ z, fuel z ≤ (s z).projection.I.n * (s z).projection.I.m + 1)
    (hInput : (scale s pointCap).Small (fun z => (input z).length))
    (hTime : (scale s pointCap).Small time) (hTime₀ : ∀ z, 0 ≤ time z) :
    (scale s pointCap).Small (fun z =>
      (C : ℝ) * ((fuel z : ℝ) * time z + (oracleLoopInput (fuel z) (input z)).length + 1)^d) := by
  let T := scale s pointCap
  obtain ⟨hn, hm, _⟩ := dimensionSmall (s := s) (pointCap := pointCap)
  have fuelSmall : T.Small (fun z => fuel z) :=
    (natAdd (natMul hn hm) (T.const 1)).mono fun z => by exact_mod_cast hFuel z
  have fuelBits : T.Small (fun z => (natBits (fuel z)).length) :=
    fuelSmall.mono fun z => by exact_mod_cast sampledBits_length (fuel z)
  have loopInput : T.Small (fun z => (oracleLoopInput (fuel z) (input z)).length) :=
    (natAdd (natMul (T.const 2) (natAdd fuelBits hInput)) (T.const 2)).mono fun z => by
      exact_mod_cast (pack_pair_length (natBits (fuel z)) (input z)).le
  have internal := fuelSmall.mul hTime (fun z => Nat.cast_nonneg (fuel z)) hTime₀
  exact joinSmall C d internal loopInput
    (fun z => mul_nonneg (Nat.cast_nonneg (fuel z)) (hTime₀ z)) (fun _ => by positivity)

end RoundClock

private def RoundInput.accepts (z : RoundInput) (output : Word) (q : ℕ) : Prop :=
  (∃ reply : RoundReply (Layout.readFlow z.s z.point),
    q ≤ remainingWork z.replay.state * (z.s.projection.I.m + 1) ∧
      output = oracleLoopDone reply.word) ∨
  (∃ b : RoundReplay z.root, remainingWork b.state < remainingWork z.replay.state ∧
    q ≤ z.s.projection.I.m + 1 ∧
      output = oracleLoopNext (roundStateWord z.s z.point z.D z.root b.state))

private def bodyScale {α : Type} (z : α → RoundInput) : Scale α where
  bound a := (z a).s.projection.I.n + (z a).s.projection.I.m + (z a).s.bits + (z a).word.length + 1
  one a := by
    linarith [Nat.cast_nonneg (α := ℝ) (z a).s.projection.I.n,
      Nat.cast_nonneg (α := ℝ) (z a).s.projection.I.m,
      Nat.cast_nonneg (α := ℝ) (z a).s.bits, Nat.cast_nonneg (α := ℝ) (z a).word.length]

private def ExecutesBody {α : Type} (z : α → RoundInput) : Prop :=
  ∃ (P : OracleProgram) (clock : α → ℝ), (bodyScale z).Small clock ∧
    ∀ a, ∃ out q, (z a).accepts out q ∧
      OracleRuns P (valueOracle (z a).s.rawInstance) (z a).word out q (clock a)

private theorem round_word_small {α : Type} (z : α → RoundInput) :
    (bodyScale z).Small (fun b => ((z b).word.length : ℝ)) := by
  refine (bodyScale z).self.mono (fun b => ?_)
  simp only [bodyScale]
  linarith [Nat.cast_nonneg (α := ℝ) (z b).s.projection.I.n,
    Nat.cast_nonneg (α := ℝ) (z b).s.projection.I.m,Nat.cast_nonneg (α := ℝ) (z b).s.bits]

private theorem exec_pure {α : Type} {z : α → RoundInput} {out : α → Word}
    (h : ExchangeTree.Writer.W (fun a => (z a).word) out)
    (ok : ∀ a, (z a).accepts (out a) 0) : ExecutesBody z := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨P,C,d,run⟩ := OracleProgram.implementPure hf
  refine ⟨P,_,(round_word_small z).poly (fun _ => by positivity) C d,fun a => ?_⟩
  exact ⟨out a,0,ok a,by simpa only [he] using run (valueOracle (z a).s.rawInstance) (z a).word⟩

private theorem selector_fp (b : Bool) : (branchInput b) ∈ Complexity.FP := by
  open Complexity in
  change (fun w => branchInput b w) ∈ Complexity.FP
  open Complexity in
  simpa only [branchInput, pack, List.flatMap_cons, List.flatMap_nil, List.append_nil, id_eq] using
    Cobham.appendFn_mem_FP (constFn_mem_FP (frame [b])) (frame_fp id_mem_FP)

private theorem exec_branch {α : Type} {z : α → RoundInput} {p : α → Prop}
    (hp : ExchangeTree.Writer.P (fun a => (z a).word) p)
    (hy : ExecutesBody (fun a : {a // p a} => z a.val))
    (hn : ExecutesBody (fun a : {a // ¬ p a} => z a.val)) : ExecutesBody z := by
  obtain ⟨b,hb,be⟩ := hp
  obtain ⟨Y,y,⟨Cy,dy,ySmall⟩,yrun⟩ := hy
  obtain ⟨N,n,⟨Cn,dn,nSmall⟩,nrun⟩ := hn
  obtain ⟨M,C,d,run⟩ := runs_of_fp (hb.ite_mem_FP (selector_fp true) (selector_fp false))
  obtain ⟨P,K,k,pRun⟩ := OracleProgram.branch M Y N
  let ts := fun a : α => (C : ℝ) * ((z a).word.length + 1 : ℝ)^d
  let tn := fun a : α => if ha : p a then y ⟨a,ha⟩ else n ⟨a,ha⟩
  have hsmall : (bodyScale z).Small tn := by
    refine ⟨Cy+Cn,dy+dn,fun a => ?_⟩
    by_cases ha : p a
    · rw [show tn a = y ⟨a,ha⟩ by simp [tn,ha]]
      exact (ySmall ⟨a,ha⟩).trans (mul_le_mul
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) Cn])
        (pow_le_pow_right₀ ((bodyScale z).one a) (Nat.le_add_right _ _))
        (pow_nonneg (((zero_le_one : (0 : ℝ) ≤ 1)).trans ((bodyScale z).one a)) _) (by positivity))
    · rw [show tn a = n ⟨a,ha⟩ by simp [tn,ha]]
      exact (nSmall ⟨a,ha⟩).trans (mul_le_mul
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) Cy])
        (pow_le_pow_right₀ ((bodyScale z).one a) (Nat.le_add_left _ _))
        (pow_nonneg (((zero_le_one : (0 : ℝ) ≤ 1)).trans ((bodyScale z).one a)) _) (by positivity))
  have hts : (bodyScale z).Small ts :=
    (round_word_small z).poly (fun _ => by positivity) C d
  refine ⟨P,_,(hts.add hsmall).poly (fun a => ?_) K k,?_⟩
  · have h0 : 0 ≤ ts a := by dsimp [ts]; positivity
    have h1 : 0 ≤ tn a := by
      by_cases ha : p a
      · obtain ⟨_,_,_,calls,t,_,_,ht⟩ := yrun ⟨a,ha⟩
        exact (Nat.cast_nonneg t).trans (by simpa [tn,ha] using ht)
      · obtain ⟨_,_,_,calls,t,_,_,ht⟩ := nrun ⟨a,ha⟩
        exact (Nat.cast_nonneg t).trans (by simpa [tn,ha] using ht)
    exact add_nonneg h0 h1
  · intro a
    by_cases ha : p a
    · obtain ⟨out,q,hok,hr⟩ := yrun ⟨a,ha⟩
      have hs : Runs M (z a).word (branchInput true (z a).word) (ts a) := by
        simpa only [ite_eq_left ((be a).mpr ha)] using run (z a).word
      refine ⟨out,q,hok,?_⟩
      simpa [tn,ha] using pRun _ _ _ _ true _ _ _ hs (by simpa using hr)
    · obtain ⟨out,q,hok,hr⟩ := nrun ⟨a,ha⟩
      have hs : Runs M (z a).word (branchInput false (z a).word) (ts a) := by
        simpa only [ite_eq_right (mt (be a).mp ha)] using run (z a).word
      refine ⟨out,q,hok,?_⟩
      simpa [tn,ha] using pRun _ _ _ _ false _ _ _ hs (by simpa using hr)

private abbrev DoneInput := {z : RoundInput // ¬ z.hasWork}

private theorem exec_terminal : ExecutesBody (fun z : DoneInput => z.val) := by
  have hzero (z : DoneInput) (u : FlowHistory z.val.s) :
      z.val.replay.state.remaining u = 0 := by
    by_contra h
    have ha : u ∈ z.val.replay.state.active := by
      by_contra hu
      exact h ((z.val.replay.invariant.valid.2.2.1 u).2 hu)
    let v : FlowNode z.val.s := ⟨u,(z.val.replay.invariant.valid.1 u ha).2.1⟩
    exact z.property ⟨v,Nat.pos_of_ne_zero h⟩
  have hfin (z : DoneInput) : ∃ fin : Finished z.val.root, fin.state = z.val.replay.state :=
    z.val.replay.finish z.val.explicit z.val.enoughGoods (hzero z)
  choose fin hstate using hfin
  let e := fun z : DoneInput => z.val.word
  have hProcess := RoundInput.process.pull Subtype.val (ExchangeTree.Writer.W.self e)
  refine exec_pure (RoundEmit.terminalDone (ExchangeTree.Writer.W.self e) hProcess fin hstate) ?_
  intro z
  exact Or.inl ⟨.inr ⟨z.val.D,z.val.root,fin z⟩, Nat.zero_le _, rfl⟩

private abbrev CancelInput (r : WorkReader) := {z : WorkInput // r.adequate z}

set_option maxHeartbeats 1000000 in
private theorem exec_cancel (r : WorkReader) : ExecutesBody (fun z : CancelInput r => z.val.val) := by
  let row (z : CancelInput r) := z.val.val
  let e (z : CancelInput r) := z.val.word
  have hInput : ExchangeTree.Writer.W e (fun z =>
      roundStateWord (row z).s (row z).point (row z).D (row z).root (row z).replay.state) :=
    ExchangeTree.Writer.W.self e
  have hProcess := WorkInput.process.pull Subtype.val (ExchangeTree.Writer.W.self e)
  have hNode := r.nodeCode.pull Subtype.val (ExchangeTree.Writer.W.self e)
  have hout : ExchangeTree.Writer.W e (fun z =>
      oracleLoopNext (roundStateWord (row z).s (row z).point (row z).D (row z).root
        (cancel (row z).replay.state (r.node z.val).val))) :=
    RoundEmit.cancelNext hInput hProcess (fun z => r.node z.val) hNode
  refine exec_pure (z := row) hout ?_
  intro z
  let a := (row z).replay
  let u := (r.node z.val).val
  obtain ⟨hu,hr,hi⟩ := r.facts z.val
  have h := invariant_cancel (row z).explicit a.invariant u (r.agent z.val) hi z.property
  have hwork := work_cancel_lt a.state u hu hr
  obtain ⟨b,hb⟩ := a.advance (.cancelRemaining u) h hwork
  change b.state = cancel a.state u at hb
  exact Or.inr ⟨b, by rw [hb]; exact hwork, Nat.zero_le _, by rw [hb]⟩

theorem StageRuns.mapPure {X : Type} {I : X → SMInst} {input middle : X → Word}
    {cap : X → ℕ} {P : OracleProgram} {C d : ℕ} {f : Word → Word}
    (hf : f ∈ Complexity.FP)
    (h : ∀ z, StageRuns P (I z) (input z) (middle z) (cap z)
      (wordBudget C d (I z).n (I z).m (I z).B (input z).length)) :
    ∃ (R : OracleProgram) (A b : ℕ), ∀ z,
      StageRuns R (I z) (input z) (f (middle z)) (cap z)
        (wordBudget A b (I z).n (I z).m (I z).B (input z).length) := by
  let T : Scale X :=
    ⟨fun z => ((I z).n : ℝ) + (I z).m + (I z).B + (input z).length + 1,
      fun z => le_add_of_nonneg_left (by positivity)⟩
  let firstTime z := wordBudget C d (I z).n (I z).m (I z).B (input z).length
  have firstSmall : T.Small firstTime := ⟨C, d, fun _ => le_rfl⟩
  have first_nonneg (z : X) : 0 ≤ firstTime z := by
    dsimp [firstTime, wordBudget]
    positivity
  have output_le {oracle : WordOracle} {M : Machine} {u v : Word}
      {calls : List OracleCall} {t : ℕ} (trace : OracleTrace P oracle M u v calls t) :
      v.length ≤ t := by
    induction trace with
    | done => omega
    | ask _ _ _ ih => omega
  have middleSmall : T.Small (fun z => (middle z).length) := firstSmall.mono fun z => by
    obtain ⟨q, _, calls, t, trace, _, ht⟩ := h z
    exact (show ((middle z).length : ℝ) ≤ (t : ℝ) by
      exact_mod_cast output_le trace).trans ht
  obtain ⟨F, A, a, finish⟩ := OracleProgram.implementPure hf
  obtain ⟨R, K, k, joint⟩ := OracleProgram.seq P F
  let finishTime z := (A : ℝ) * ((middle z).length + 1 : ℝ)^a
  have finishSmall : T.Small finishTime := middleSmall.poly (fun z => Nat.cast_nonneg _) A a
  have finish_nonneg (z : X) : 0 ≤ finishTime z := by
    dsimp [finishTime]
    positivity
  obtain ⟨B, b, timeBound⟩ := (firstSmall.add finishSmall).poly
    (fun z => add_nonneg (first_nonneg z) (finish_nonneg z)) K k
  refine ⟨R, B, b, fun z => ?_⟩
  obtain ⟨q, hq, run⟩ := h z
  have finalRun := joint (valueOracle (I z)) (input z) (middle z) (f (middle z))
    q 0 (firstTime z) (finishTime z) run (finish _ _)
  refine ⟨q, hq, ?_⟩
  change OracleRuns R (valueOracle (I z)) (input z) (f (middle z)) q ((B : ℝ) * T.bound z ^ b)
  simpa only [Nat.add_zero] using finalRun.mono (timeBound z)


open ExchangeTree.Writer in
private theorem run_query (r : WorkReader) :
    ∃ P C d, ∀ z : AttemptInput r,
      StageRuns P z.val.val.s.rawInstance z.raw z.queried (z.val.val.s.projection.I.m + 1)
        (wordBudget C d z.val.val.s.projection.I.n z.val.val.s.projection.I.m
          z.val.val.s.bits z.raw.length) := by
  let back := W.self (fun z : AttemptInput r => z.raw)
  have src := RoundInput.source.pull (fun z : AttemptInput r => z.val.val) back
  have agent := r.agentCode.pull Subtype.val back
  have proc := WorkInput.process.pull Subtype.val back
  have node := r.nodeCode.pull Subtype.val back
  have mask := proc.selectedMask (fun z => r.node z.val) node (fun z p hp =>
    (z.val.val.replay.invariant.valid.1 p.node
      (z.val.val.replay.invariant.valid.2.2.2 p hp).1).2.1)
  have raw : ExchangeTree.Writer.W (fun z : AttemptInput r => z.raw) (fun z => z.val.val.s.word) :=
    (back.field (N.const 1)).congr fun z => by
      simp [AttemptInput.raw,WorkInput.word,RoundInput.word,roundStateWord,fieldAt_pack]
  have target : Q (fun z : AttemptInput r => z.raw) (fun z => z.val.val.s.target) :=
    (raw.field (N.const 1)).congr fun z => by simp [SMExchangeInput.word,fieldAt_pack]
  exact AttemptWords.queryCappedMarginals src agent mask target

open ExchangeTree.Writer in
private theorem post_outcome_tape {r : WorkReader} :
    RoundOutcome.OutcomeTape (fun z : AttemptInput r => z.queried) (fun z => z.val.val.s)
      (fun z => z.val.val.D) (fun z => z.val.val.replay.state)
      (fun z => r.node z.val) (fun z => r.agent z.val) := by
  let cut : ImplicitCut.Tape (AttemptInput r) (fun z => z.queried) _ _ _ _ _ := AttemptInput.tape
  let hc : ExchangeTree.Writer.W (fun z : AttemptInput r => z.queried) (fun z => z.val.word) :=
    AttemptInput.context
  refine ⟨WorkInput.process.pull Subtype.val hc,cut.node, ?_,cut.gains⟩
  exact (hc.field (N.const 3)).congr fun z => by
    simp [RoundInput.word,WorkInput.word,roundStateWord,fieldAt_pack]

private theorem RoundInput.accepts_mono {z : RoundInput} {out : Word} {q Q : ℕ}
    (h : z.accepts out Q) (hq : q ≤ Q) : z.accepts out q := by
  rcases h with ⟨reply,hcount,hout⟩ | ⟨b,hle,hcount,hout⟩
  · exact Or.inl ⟨reply,hq.trans hcount,hout⟩
  · exact Or.inr ⟨b,hle,hq.trans hcount,hout⟩

private def HasPostprocessor (r : WorkReader) :=
  ∃ f : Word → Word, f ∈ Complexity.FP ∧ ∀ z : AttemptInput r,
    z.val.val.accepts (f z.queried) (z.val.val.s.projection.I.m + 1)

set_option maxHeartbeats 1000000 in
private theorem exec_attempt (r : WorkReader) (post : HasPostprocessor r) :
    ExecutesBody (fun z : AttemptInput r => z.val.val) := by
  obtain ⟨f,hf,good⟩ := post
  obtain ⟨P,C,d,hp⟩ := run_query r
  have hr : ∀ z : AttemptInput r,
      StageRuns P z.val.val.s.rawInstance z.raw z.queried (z.val.val.s.rawInstance.m + 1)
        (wordBudget C d z.val.val.s.rawInstance.n z.val.val.s.rawInstance.m
          z.val.val.s.rawInstance.B z.raw.length) := hp
  obtain ⟨R,A,b,run⟩ := StageRuns.mapPure hf hr
  refine ⟨R, _, ⟨A,b,fun _ => le_rfl⟩, fun z => ?_⟩
  obtain ⟨q,hq,hR⟩ := run z
  exact ⟨f z.queried,q,RoundInput.accepts_mono (good z) hq,hR⟩

private theorem exec_controller (post : ∀ r : WorkReader, HasPostprocessor r) :
    ExecutesBody (fun z : RoundInput => z) := by
  obtain ⟨r⟩ := workReader
  exact exec_branch RoundInput.process.hasWork
    (exec_branch r.adequateReader (exec_cancel r) (exec_attempt r (post r)))
    exec_terminal

private structure ClockedRound (init : Word → Word) where
  round : RoundInput
  cap : ℕ
  pointBound : (Oracle.pointWord round.point).length ≤ cap
  initialExact : init (pack [round.s.word, Oracle.pointWord round.point]) =
    oracleLoopInput (round.s.projection.I.n * round.s.projection.I.m + 1)
      (roundStateWord round.s round.point round.D round.root round.root.state)

set_option maxHeartbeats 1600000 in
private theorem exec_fixed (post : ∀ r : WorkReader, HasPostprocessor r)
    {init : Word → Word} (hInit : init ∈ Complexity.FP) :
    ∃ (body : OracleProgram) (C d : ℕ), ∀ (s : SMExchangeInput) (x : Layout.Point s) (pointCap : ℕ),
      (Oracle.pointWord x).length ≤ pointCap →
      lossSC s.projection.I.n s.projection.h < s.projection.I.m →
      Explicit (Layout.readFlow s x) →
      ∀ (D : PathData (Layout.readFlow s x)) (r : RootChoice D),
      init (pack [s.word, Oracle.pointWord x]) =
        oracleLoopInput (s.projection.I.n*s.projection.I.m+1) (roundStateWord s x D r r.state) →
      @RoundBodySpec s (Layout.readFlow s x) D r body (roundStateWord s x D r)
        (candidateTime C d s pointCap : ℝ) := by
  obtain ⟨P,clock,⟨C,d,hSmall⟩,run⟩ := exec_controller post
  let X := ClockedRound init
  let s₀ := fun z : X => z.round.s
  let cap := fun z : X => z.cap
  have hStart := RoundClock.initialPacketSmall (s := s₀) (pointCap := cap)
    (fun z => z.round.point) (fun z => z.round.D) (fun z => z.round.root)
    (fun z => z.round.s.projection.I.n*z.round.s.projection.I.m+1)
    (fun z => z.pointBound) hInit (fun z => z.initialExact)
  have hPacket := RoundClock.packetSmall (fun z : X => z.round.point) (fun z => z.round.D)
    (fun z => z.round.root) (fun z => z.round.replay) hStart
  have hTime : (RoundClock.scale s₀ cap).Small (fun z => clock z.round) :=
    (RoundClock.wordBudgetSmall C d hPacket).mono (fun z => hSmall z.round)
  obtain ⟨A,k,hClock⟩ := RoundClock.candidateBound hTime
  refine ⟨P,A,k,?_⟩
  intro s x cap hp hm he D r hExact a
  let z : RoundInput := ⟨s,x,he,hm,D,r,a⟩
  let w : X := ⟨z,cap,hp,hExact⟩
  obtain ⟨out,q,ha,hRun⟩ := run z
  have hR := hRun.mono (hClock w)
  rcases ha with ⟨reply,hq,rfl⟩ | ⟨b,hwork,hq,rfl⟩
  · exact Or.inl ⟨reply,q,hq,hR⟩
  · exact Or.inr ⟨b,hwork,q,hq,hR⟩

namespace RoundContinuation
open ExchangeTree.Writer

structure Context (α : Type) (e : α → Word) where
  s : α → SMExchangeInput
  x : ∀ z, Layout.Point (s z)
  paths : ∀ z, PathData (Layout.readFlow (s z) (x z))
  root : ∀ z, RootChoice (paths z)
  replay : ∀ z, RoundReplay (root z)
  node : ∀ z, FlowNode (s z)
  agent : ∀ z, Agent (s z)
  explicit : ∀ z, Explicit (Layout.readFlow (s z) (x z))
  enough : ∀ z, lossSC (s z).projection.I.n (s z).projection.h < (s z).projection.I.m
  active : ∀ z, (node z).val ∈ (replay z).state.active
  head : ∀ z, (node z).val.head? = some (agent z)
  remaining : ∀ z, 0 < (replay z).state.remaining (node z).val
  unfinished : ∀ z, (s z).valuation (agent z) ((replay z).state.setOfGoods (node z).val) < sigma
  original : ExchangeTree.Writer.W e (fun z => roundStateWord (s z) (x z) (paths z) (root z) (replay z).state)
  cut : ImplicitCut.Tape α e s x node agent (fun z => (replay z).state.setOfGoods (node z).val)
  outcome : RoundOutcome.OutcomeTape e s paths (fun z => (replay z).state) node agent
  subtree : ExchangeTree.Writer.W e (fun z => subtreeWord (paths z))

abbrev NextWriter : Prop :=
  ∀ {α : Type} {e : α → Word} {s : α → SMExchangeInput}
    {x : ∀ z, Layout.Point (s z)} {D : ∀ z, PathData (Layout.readFlow (s z) (x z))}
    {r : ∀ z, RootChoice (D z)} {a : ∀ z, ProcessState (s z)},
    ExchangeTree.Writer.W e (fun z => roundStateWord (s z) (x z) (D z) (r z) (a z)) →
    ∀ b : ∀ z, ProcessState (s z), ExchangeTree.Writer.W e (fun z => RoundState.processWord (b z)) →
      ExchangeTree.Writer.W e (fun z =>
        oracleLoopNext (roundStateWord (s z) (x z) (D z) (r z) (b z)))

variable {α β : Type} {e : α → Word} {enc : β → Word}

private def Context.pull (c : Context α e) (f : β → α) (hf : ExchangeTree.Writer.W enc (fun b => e (f b))) :
    Context β enc where
  s b := c.s (f b)
  x b := c.x (f b)
  paths b := c.paths (f b)
  root b := c.root (f b)
  replay b := c.replay (f b)
  node b := c.node (f b)
  agent b := c.agent (f b)
  explicit b := c.explicit (f b)
  enough b := c.enough (f b)
  active b := c.active (f b)
  head b := c.head (f b)
  remaining b := c.remaining (f b)
  unfinished b := c.unfinished (f b)
  original := c.original.pull f hf
  cut := c.cut.pull f hf
  outcome := c.outcome.pull f hf
  subtree := c.subtree.pull f hf

private abbrev Context.state (c : Context α e) (z : α) := (c.replay z).state

private abbrev Context.bundle (c : Context α e) (z : α) :=
  (c.state z).setOfGoods (c.node z).val

private theorem Context.small (c : Context α e) (z : α) :
    c.bundle z ⊆ (c.s z).small (c.agent z) :=
  selected_small (c.paths z) (c.replay z).invariant.valid (c.node z).val (c.agent z) (c.head z)

private abbrev Context.cutId (c : Context α e) (z : α) : CutId (c.s z) :=
  attemptCut (Layout.readFlow (c.s z) (c.x z)) (c.node z) (c.agent z) (c.head z) (c.bundle z) (c.small z)

private abbrev Context.row (c : Context α e) (z : α) :=
  Layout.writeCut (c.s z) (c.cutId z)

private theorem Context.goods_pos (c : Context α e) (z : α) : 0 < (c.s z).projection.I.m :=
  Nat.zero_lt_of_lt (c.enough z)

private theorem Context.law_exists (c : Context α e)
    (holds : ∀ z, Cut (Layout.readFlow (c.s z) (c.x z)) (c.cutId z)) (z : α) :
    Nonempty (AttemptLaw (c.paths z) (c.node z).val (c.bundle z)) := by
  have live := ((c.replay z).invariant.valid.1 (c.node z).val (c.active z)).2.2
  exact attemptLaw_of_cut (c.paths z) (c.explicit z) (c.goods_pos z) (c.node z)
    (c.agent z) (c.head z) live (c.bundle z) (c.small z) (c.unfinished z) (holds z)

private abbrev Context.outcomeCount (c : Context α e) (z : α) :=
  ((c.paths z).paths (c.node z).val).length + 1

private abbrev Context.score (c : Context α e) (z : α) (k : Fin (c.outcomeCount z)) : ℚ :=
  phi (c.paths z) (RoundOutcome.indexedStep (c.paths z) (c.state z) (c.node z) k) +
    temporary (RoundOutcome.indexedStep (c.paths z) (c.state z) (c.node z) k)
      (c.node z).val (c.agent z)

private abbrev Context.beforeScore (c : Context α e) (z : α) : ℚ :=
  phi (c.paths z) (c.state z) + temporary (c.state z) (c.node z).val (c.agent z)

private theorem some_eligible (c : Context α e)
    (law : ∀ z, AttemptLaw (c.paths z) (c.node z).val (c.bundle z)) (z : α) :
    ∃ k : Fin (c.outcomeCount z),
      0 < (law z).probability (RoundOutcome.indexOutcome k) ∧ c.score z k ≤ c.beforeScore z := by
  obtain ⟨k, hk, hscore⟩ := choose_attempt (c.paths z) (c.explicit z) (c.state z)
    (c.replay z).invariant.valid (c.replay z).invariant.charges (c.node z).val (c.agent z)
    (c.active z) (c.remaining z) (c.enough z) (c.unfinished z) (law z)
  cases k with
  | none =>
    exact ⟨0, by simpa [RoundOutcome.indexOutcome] using hk,
      by simpa [Context.score, Context.beforeScore, RoundOutcome.indexedStep,
        RoundOutcome.indexOutcome] using hscore⟩
  | some j =>
    exact ⟨j.succ, by simpa [RoundOutcome.indexOutcome] using hk,
      by simpa [Context.score, Context.beforeScore, RoundOutcome.indexedStep,
        RoundOutcome.indexOutcome] using hscore⟩

private theorem certified_successor (c : Context α e)
    (law : ∀ z, AttemptLaw (c.paths z) (c.node z).val (c.bundle z))
    (k : ∀ z, Fin (c.outcomeCount z))
    (eligible : ∀ z, 0 < (law z).probability (RoundOutcome.indexOutcome (k z)))
    (cost : ∀ z, c.score z (k z) ≤ c.beforeScore z) (z : α) :
    ∃ b : RoundReplay (c.root z),
      b.state = RoundOutcome.indexedStep (c.paths z) (c.state z) (c.node z) (k z) ∧
      remainingWork b.state < remainingWork (c.state z) := by
  let outcome := RoundOutcome.indexOutcome (k z)
  let path := outcome.map ((c.paths z).paths (c.node z).val).get
  have mem (p : LocalPath (c.s z)) (hp : path = some p) :
      p ∈ (c.paths z).paths (c.node z).val := by
    obtain ⟨j, _, rfl⟩ := Option.map_eq_some_iff.mp hp
    exact List.get_mem _ j
  have fresh (p : LocalPath (c.s z)) (hp : path = some p) : p.first ∉ c.bundle z := by
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hp
    exact (law z).fresh j (hj ▸ eligible z)
  have dec : remainingWork (step (c.state z) (c.node z).val path) < remainingWork (c.state z) := by
    have h := work_step (c.paths z) (c.explicit z) (c.state z) (c.replay z).invariant.valid
      (c.node z).val (c.active z) (c.remaining z) path mem
    omega
  have invariant := invariant_step (c.explicit z) (c.replay z).invariant (c.enough z)
    (c.node z).val (c.agent z) (c.active z) (c.head z) path mem fresh (cost z)
  obtain ⟨b, hb⟩ := (c.replay z).advance (.attempt (c.node z).val path) invariant dec
  exact ⟨b, hb, by rw [hb]; exact dec⟩

set_option maxHeartbeats 1800000 in
private theorem on_pass (c : Context α e) (emit : NextWriter)
    (holds : ∀ z, Cut (Layout.readFlow (c.s z) (c.x z)) (c.cutId z)) :
    ∃ b : ∀ z, RoundReplay (c.root z),
      (∀ z, remainingWork (b z).state < remainingWork (c.state z)) ∧
      ExchangeTree.Writer.W e (fun z => oracleLoopNext
        (roundStateWord (c.s z) (c.x z) (c.paths z) (c.root z) (b z).state)) := by
  let law (z : α) : AttemptLaw (c.paths z) (c.node z).val (c.bundle z) :=
    (c.law_exists holds z).some
  let n := c.outcomeCount
  have count : N e (fun z => ((c.paths z).paths (c.node z).val).length) :=
    (c.outcome.pathList.size).congr (fun z => by simp)
  have hn : N e n := count.add (N.const 1)
  let p := ask_outer e n
  let indexed := c.outcome.pull Sigma.fst p
  let eligible (z : α) (k : Fin (n z)) := 0 < (law z).probability (RoundOutcome.indexOutcome k)
  have hEligible : P (ask e n) (fun j : Index n => eligible j.1 j.2) :=
    (Q.const 0).lt (indexed.probabilities (fun j => c.head j.1) (fun j => law j.1)
      (fun j => j.2) (ask_inner e n))
  have hScore : Q (ask e n) (fun j : Index n => c.score j.1 j.2) :=
    indexed.nextScore (fun j => c.explicit j.1) (fun j => (c.replay j.1).invariant.valid)
      (fun j => c.active j.1) (fun j => c.head j.1) (fun j => j.2) (ask_inner e n)
      (c.subtree.pull Sigma.fst p)
  obtain ⟨k, hk, best⟩ := AttemptWords.minimizingReader hn eligible hEligible c.score hScore
    (fun z => (some_eligible c law z).imp (fun _ h => h.1))
  have cost (z : α) : c.score z (k z) ≤ c.beforeScore z := by
    obtain ⟨j, hel, hcost⟩ := some_eligible c law z
    exact ((best z).2 j hel).trans hcost
  choose b bState bWork using certified_successor c law k (fun z => (best z).1) cost
  have next := c.outcome.readNext c.explicit (fun z => (c.replay z).invariant.valid)
    c.active c.head k hk
  have nextWord : ExchangeTree.Writer.W e (fun z => RoundState.processWord (b z).state) :=
    next.state.congr (fun z => congrArg RoundState.processWord (bState z).symm)
  exact ⟨b, bWork, emit c.original (fun z => (b z).state) nextWord⟩

set_option maxHeartbeats 1600000 in
-- uses: ImplicitCut.Tape.row ImplicitCut.Tape.violated RoundOutcome.OutcomeTape.nextScore
-- uses: RoundOutcome.OutcomeTape.readNext AttemptWords.minimizingReader RoundReplay.advance
theorem postQuery (c : Context α e) (emit : NextWriter) :
    ∃ f : Word → Word, f ∈ Complexity.FP ∧ ∀ z,
      (∃ reply : RoundReply (Layout.readFlow (c.s z) (c.x z)),
        f (e z) = oracleLoopDone reply.word) ∨
      (∃ b : RoundReplay (c.root z), remainingWork b.state < remainingWork (c.replay z).state ∧
        f (e z) = oracleLoopNext (roundStateWord (c.s z) (c.x z) (c.paths z) (c.root z) b.state)) := by
  let violated (z : α) := (c.row z).Violated (c.x z)
  let Passed := {z : α // ¬ violated z}
  let passWord (z : Passed) := e z.val
  let pass := c.pull Subtype.val (ExchangeTree.Writer.W.self passWord)
  have test : P e violated := c.cut.violated c.goods_pos c.head c.small
  have hRow : ExchangeTree.Writer.W e (fun z => Oracle.rowWord (c.row z)) :=
    c.cut.row c.goods_pos c.head c.small
  have tag : ExchangeTree.Writer.W e (fun _ => [false]) :=
    ⟨_, Complexity.constFn_mem_FP _, fun _ => rfl⟩
  obtain ⟨cutWord, cutFP, cutExact⟩ := tag.pair (tag.pair hRow)
  have holds (z : Passed) : Cut (Layout.readFlow (pass.s z) (pass.x z)) (pass.cutId z) :=
    (Layout.cut_iff (c.s z.val) (c.cutId z.val) (c.x z.val) (c.goods_pos z.val)).mp
      (le_of_not_gt z.property)
  obtain ⟨b, bWork, nextWord, nextFP, nextExact⟩ := on_pass pass emit holds
  obtain ⟨viol, violFP, violExact⟩ := test
  refine ⟨fun w => if viol w then cutWord w else nextWord w, violFP.ite_mem_FP cutFP nextFP, ?_⟩
  intro z
  by_cases hz : violated z
  · have rejected : ¬ Cut (Layout.readFlow (c.s z) (c.x z)) (c.cutId z) := by
      intro hc
      exact (not_lt_of_ge ((Layout.cut_iff (c.s z) (c.cutId z) (c.x z) (c.goods_pos z)).mpr hc)) hz
    let reply : RoundReply (Layout.readFlow (c.s z) (c.x z)) := .inl ⟨c.cutId z, rejected⟩
    exact Or.inl ⟨reply, (ite_eq_left ((violExact z).mpr hz)).trans (cutExact z)⟩
  · let j : Passed := ⟨z, hz⟩
    exact Or.inr ⟨b j, bWork j,
      (ite_eq_right (fun hv => hz ((violExact z).mp hv))).trans (nextExact j)⟩

end RoundContinuation

set_option maxHeartbeats 1800000 in
private theorem postprocessor (r : WorkReader) : HasPostprocessor r := by
  let e := fun z : AttemptInput r => z.queried
  let c : RoundContinuation.Context (AttemptInput r) e := {
    s := fun z => z.val.val.s
    x := fun z => z.val.val.point
    paths := fun z => z.val.val.D
    root := fun z => z.val.val.root
    replay := fun z => z.val.val.replay
    node := fun z => r.node z.val
    agent := fun z => r.agent z.val
    explicit := fun z => z.val.val.explicit
    enough := fun z => z.val.val.enoughGoods
    active := fun z => (r.facts z.val).1
    head := fun z => (r.facts z.val).2.2
    remaining := fun z => (r.facts z.val).2.1
    unfinished := fun z => lt_of_not_ge z.property
    original := AttemptInput.context
    cut := AttemptInput.tape
    outcome := post_outcome_tape
    subtree := (AttemptInput.context.field (ExchangeTree.Writer.N.const 4)).congr fun z =>
      by simp [WorkInput.word, RoundInput.word, roundStateWord, fieldAt_pack] }
  obtain ⟨f,hf,run⟩ := RoundContinuation.postQuery c (fun h b hb => RoundEmit.next h b hb)
  refine ⟨f,hf,fun z => ?_⟩
  rcases run z with ⟨reply,hr⟩ | ⟨b,hw,hr⟩
  · have hPos : 0 < remainingWork z.val.val.replay.state := by
      unfold remainingWork
      have hsum := Finset.single_le_sum
        (fun v _ => Nat.zero_le (z.val.val.replay.state.remaining v)) (r.facts z.val).1
      exact ((r.facts z.val).2.1.trans_le hsum).trans_le (Nat.le_add_left _ _)
    have hq := Nat.mul_le_mul_right (z.val.val.s.projection.I.m + 1) (Nat.one_le_of_lt hPos)
    have hCount : z.val.val.s.projection.I.m + 1 ≤
        remainingWork z.val.val.replay.state * (z.val.val.s.projection.I.m + 1) := by
      simpa only [Nat.one_mul] using hq
    exact Or.inl ⟨reply,hCount,hr⟩
  · exact Or.inr ⟨b,hw,le_rfl,hr⟩

namespace RoundAssembly

open Complexity

private structure RoundCase where
  problem : SMExchangeInput
  point : Layout.Point problem
  cap : ℕ
  size : (Oracle.pointWord point).length ≤ cap

private def request (z : RoundCase) : Word := pack [z.problem.word, Oracle.pointWord z.point]

private def fuel (z : RoundCase) : ℕ := z.problem.projection.I.n*z.problem.projection.I.m+1

private def scale : Scale RoundCase where
  bound z := (Layout.cols z.problem + z.problem.bits + z.problem.word.length + z.cap + 1 : ℕ)
  one z := by
    exact_mod_cast (Nat.succ_pos
      (Layout.cols z.problem + z.problem.bits + z.problem.word.length + z.cap))

private theorem request_small : scale.Small (fun z => (request z).length) := by
  refine ⟨2,1,fun z => ?_⟩
  have word : (request z).length = 2 * z.problem.word.length + 2 * (Oracle.pointWord z.point).length + 2 := by
    simp [request, pack, frame]
    omega
  have h : (request z).length ≤
      2 * (Layout.cols z.problem + z.problem.bits + z.problem.word.length + z.cap + 1) := by
    rw [word]
    have hcap := z.size
    omega
  simpa only [scale, pow_one, Nat.cast_ofNat] using (show
    ((request z).length : ℝ) ≤ (2 : ℕ) *
      ((Layout.cols z.problem + z.problem.bits + z.problem.word.length + z.cap + 1 : ℕ) : ℝ)
    by exact_mod_cast h)

private theorem fuel_small : scale.Small (fun z => fuel z) := by
  refine ⟨1,1,fun z => ?_⟩
  have width : z.problem.projection.I.n * z.problem.projection.I.m ≤
      ExchangeTree.Layout.width z.problem.projection := by
    unfold ExchangeTree.Layout.width
    omega
  have count : 1 ≤ ExchangeTree.Layout.count z.problem.projection.I.n z.problem.projection.h := by
    cases z.problem.projection.h <;> simp [ExchangeTree.Layout.count]
  have cols : z.problem.projection.I.n * z.problem.projection.I.m ≤ Layout.cols z.problem :=
    width.trans <| (Nat.le_mul_of_pos_left _ count).trans (Nat.le_add_right _ _)
  have h : fuel z ≤ Layout.cols z.problem + z.problem.bits + z.problem.word.length + z.cap + 1 := by
    unfold fuel
    omega
  simp only [scale, Nat.cast_one, one_mul, pow_one]
  exact_mod_cast h

private theorem clock_small (C d : ℕ) : scale.Small (fun z => (candidateTime C d z.problem z.cap : ℝ)) := by
  refine ⟨C,d, fun z => ?_⟩
  simp only [candidateTime, scale, Nat.cast_mul, Nat.cast_pow, le_refl]

private theorem trace_time_nonneg {body : OracleProgram} {oracle : WordOracle}
    {fuel : ℕ} {state output : Word} {q : ℕ} {time : ℝ}
    (trace : OracleLoopTrace body oracle fuel state output q time) : 0 ≤ time := by
  induction trace with
  | done h =>
    obtain ⟨_, steps, _, _, hs⟩ := h
    exact (Nat.cast_nonneg steps).trans hs
  | next h _ ih =>
    obtain ⟨_, steps, _, _, hs⟩ := h
    exact add_nonneg ((Nat.cast_nonneg steps).trans hs) ih

/-- Compile initialization and the bounded evaluation loop around a fixed charged body. -/
theorem roundPoint_of_body (init : Word → Word) (hiFP : init ∈ FP)
    (initCorrect : ∀ {s : SMExchangeInput} (x : Layout.Point s),
      Explicit (Layout.readFlow s x) → 0 < s.projection.I.m →
      ∃ (D : PathData (Layout.readFlow s x)) (r : RootChoice D),
        init (pack [s.word, Oracle.pointWord x]) =
          oracleLoopInput (s.projection.I.n*s.projection.I.m+1) (roundStateWord s x D r r.state) ∧
        r.state.valid D ∧ phi D r.state < 1/8)
    (body : OracleProgram) (bodyC bodyD : ℕ)
    (bodyRuns : ∀ (s : SMExchangeInput) (x : Layout.Point s) (pointCap : ℕ),
      (Oracle.pointWord x).length ≤ pointCap →
      lossSC s.projection.I.n s.projection.h < s.projection.I.m →
      Explicit (Layout.readFlow s x) →
      ∀ (D : PathData (Layout.readFlow s x)) (r : RootChoice D),
      init (pack [s.word, Oracle.pointWord x]) =
        oracleLoopInput (s.projection.I.n*s.projection.I.m+1) (roundStateWord s x D r r.state) →
      @RoundBodySpec s (Layout.readFlow s x) D r body (roundStateWord s x D r)
        (candidateTime bodyC bodyD s pointCap : ℝ)) :
    ∃ (P : OracleProgram) (C d : ℕ), ∀ (s : SMExchangeInput) (x : Layout.Point s)
    (pointCap : ℕ), (Oracle.pointWord x).length ≤ pointCap →
    lossSC s.projection.I.n s.projection.h < s.projection.I.m →
    Explicit (Layout.readFlow s x) →
    ∃ z : RoundReply (Layout.readFlow s x),
      StageRuns P s.rawInstance (pack [s.word, Oracle.pointWord x]) z.word
        (candidateQueryBound s) (candidateTime C d s pointCap : ℝ) := by
  obtain ⟨Init, A, a, hInit⟩ := OracleProgram.implementPure hiFP
  obtain ⟨Loop, B, b, hLoop⟩ := OracleProgram.boundedLoop body
  obtain ⟨P, E, e, hSeq⟩ := OracleProgram.seq Init Loop
  let initialTime (z : RoundCase) : ℝ := (A : ℝ) * ((request z).length + 1 : ℝ)^a
  let clock (z : RoundCase) : ℝ := candidateTime bodyC bodyD z.problem z.cap
  let traceTime (z : RoundCase) : ℝ := (fuel z : ℝ) * clock z
  let loopTime (z : RoundCase) : ℝ := (B : ℝ) * (traceTime z + (init (request z)).length + 1)^b
  have initialSmall : scale.Small initialTime := request_small.poly (fun _ => Nat.cast_nonneg _) A a
  have traceSmall : scale.Small traceTime := fuel_small.mul (clock_small bodyC bodyD)
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
  have initSize : scale.Small (fun z => (init (request z)).length) :=
    (Scale.fp (T := scale) request_small hiFP (fun _ => rfl)).size
  have loopSmall : scale.Small loopTime := (traceSmall.add initSize).poly
    (fun z => by dsimp only [traceTime, clock]; positivity) B b
  obtain ⟨C,d,hCD⟩ := (initialSmall.add loopSmall).poly
    (fun z => by dsimp only [initialTime, loopTime, traceTime, clock]; positivity) E e
  refine ⟨P,C,d,fun s x pointCap hx hm he => ?_⟩
  let z : RoundCase := ⟨s,x,pointCap,hx⟩
  obtain ⟨D,r,packet,valid,potential⟩ := initCorrect x he (Nat.zero_lt_of_lt hm)
  let encode := roundStateWord s x D r
  have hp : init (request z) = oracleLoopInput (fuel z) (encode r.state) := packet
  obtain ⟨state, hstate⟩ := RoundReplay.start r valid potential hm
  have hwork : remainingWork state.state ≤ s.projection.I.n*s.projection.I.m := by
    rw [hstate]
    exact remainingWork_le valid
  have hclock : 0 ≤ clock z := Nat.cast_nonneg _
  have hlt : remainingWork state.state < fuel z := Nat.lt_succ_of_le hwork
  obtain ⟨reply,q,hq,time,htime,trace⟩ := roundTrace hclock
    (bodyRuns s x pointCap hx hm he D r packet) state (fuel z) hlt
  have inputRun : OracleRuns Init (valueOracle s.rawInstance) (request z)
      (init (request z)) 0 (initialTime z) := hInit _ _
  have compiled := hLoop _ _ _ _ _ _ trace
  rw [hstate, ← hp] at compiled
  have loopRun : OracleRuns Loop (valueOracle s.rawInstance) (init (request z)) reply.word q (loopTime z) := by
    refine compiled.mono ?_
    unfold loopTime
    have ht0 := trace_time_nonneg trace
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    dsimp only [traceTime]
    linarith only [htime]
  have run := hSeq _ _ _ _ _ _ _ _ inputRun loopRun
  have hTime : (E : ℝ) * (initialTime z + loopTime z + 1)^e ≤
      (candidateTime C d s pointCap : ℝ) := by
    simpa only [scale, z, candidateTime, Nat.cast_mul, Nat.cast_pow] using hCD z
  exact ⟨reply,q,hq.trans (Nat.mul_le_mul_right _ hwork), by simpa only [Nat.zero_add, request, z] using run.mono hTime⟩

end RoundAssembly


-- uses: normalizedPaths chooseRoots finishNodes evalStep evalRoot
theorem roundPoint :
    ∃ (P : OracleProgram) (C d : ℕ), ∀ (s : SMExchangeInput) (x : Layout.Point s)
    (pointCap : ℕ), (Oracle.pointWord x).length ≤ pointCap →
    lossSC s.projection.I.n s.projection.h < s.projection.I.m →
    Explicit (Layout.readFlow s x) →
    ∃ z : RoundReply (Layout.readFlow s x),
      StageRuns P s.rawInstance (pack [s.word, Oracle.pointWord x]) z.word
        (candidateQueryBound s) (candidateTime C d s pointCap : ℝ) := by
  obtain ⟨init,hInit,hInitCorrect⟩ := initializeActivation
  obtain ⟨body,C,d,hBody⟩ := exec_fixed postprocessor hInit
  exact RoundAssembly.roundPoint_of_body init hInit hInitCorrect body C d hBody

end SantaClaus.Submodular
