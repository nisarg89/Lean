import SantaClaus.Algorithm.Submodular.PotentialBits
import SantaClaus.Algorithm.Submodular.RoundStateWords
import SantaClaus.Algorithm.Submodular.SubtreeWords
import SantaClaus.Algorithm.RetainRows

/-! Initialization of the charged adaptive activation loop. -/
noncomputable section
open scoped Classical
namespace SantaClaus.Submodular

/-- The fixed input and path tables travel with the root paths and current
activation state. -/
def activationPacket {s : SMExchangeInput} (x : Layout.Point s)
    (D : PathData (Layout.readFlow s x)) (r : RootChoice D) (a : ProcessState s) : Word :=
  pack [ExchangeTree.Writer.input s.projection, s.word, Oracle.pointWord x,
    normalizedPathWord D, subtreeWord D,
    pack [pack (r.initial.map (trailBits s.projection)), setBitsSC r.endpoints],
    RoundState.processWord a]

open ExchangeTree.Writer Complexity

section ReadInitialState
variable {α : Type} {e : α → Word} {s : α → SMExchangeInput}
  {t : ∀ a, SMFlow (s a)} {D : ∀ a, PathData (t a)} {r : ∀ a, RootChoice (D a)}

set_option maxHeartbeats 1400000 in
private theorem read_initial_state
    (source : ExchangeTree.Writer.Source e (fun a => (s a).projection))
    (roots : ExchangeTree.Writer.W e (fun a =>
      pack [pack ((r a).initial.map (trailBits (s a).projection)), setBitsSC (r a).endpoints])) :
    ExchangeTree.Writer.W e (fun a => RoundState.processWord (r a).state) := by
  let histories := fun a => RoundState.historyCount (s a)
  let agents := fun a => (s a).projection.I.n
  let listed := ask e histories
  let choices := fun b : Index histories => agents b.1
  let node := fun b : Index histories => RoundState.historyAt (s b.1) b.2
  let input := ask_outer e histories
  let retrieve := ask_outer listed choices
  have outer_source : ExchangeTree.Writer.Source listed (fun b => (s b.1).projection) :=
    ExchangeTree.Writer.W.pull source Sigma.fst input
  have mask : ExchangeTree.Writer.W e (fun a => setBitsSC (r a).endpoints) :=
    (roots.field (N.const 1)).congr (fun a => by simp [fieldAt_pack])
  have member : P (ask listed choices) (fun b => b.2 ∈ (r b.1.1).endpoints) :=
    BatchWords.member (d := fun b : Index choices => (s b.1.1).projection)
    (H := fun b => (r b.1.1).endpoints) (i := fun b => b.2)
    (mask.pull (fun b : Index choices => b.1.1) (input.pull Sigma.fst retrieve)) (ask_inner listed choices)
  have eqRank : P (ask listed choices) (fun b => b.1.2.val = b.2.val + 1) :=
    ((ask_inner e histories).pull Sigma.fst retrieve).eq
      ((ask_inner listed choices).add (N.const 1))
  let child (b : Index histories) (i : Fin (choices b)) : FlowNode (s b.1) :=
    ⟨[i], by simpa using (s b.1).projection.depth.1⟩
  have active : P listed (fun b => (node b).val ∈ (r b.1).state.active) := by
    refine (ExchangeTree.RouteWords.test outer_source.agents
      (fun b i => i ∈ (r b.1).endpoints ∧ b.2.val = i.val + 1) (member.and eqRank)).congr ?_
    intro b
    have same (i : Fin (choices b)) : b.2.val = i.val + 1 ↔ (child b i).val = (node b).val := by
      let num := ExchangeTree.Layout.numbering (s b.1).projection (s b.1).projection.h
      have hchild : (num (child b i)).val = i.val + 1 := by
        rw [ExchangeTree.Layout.numbering_val]
        simp [child, ExchangeTree.Layout.number]
      have hnode : num (node b) = b.2 := num.apply_symm_apply b.2
      rw [← hchild, ← hnode, Fin.val_inj]
      exact ⟨fun h => congrArg Subtype.val (num.injective h).symm,
        fun h => congrArg num (Subtype.ext h.symm)⟩
    change (∃ i, i ∈ (r b.1).endpoints ∧ b.2.val = i.val + 1) ↔
      (node b).val ∈ (r b.1).endpoints.image (fun i => [i])
    constructor
    · rintro ⟨i, hi, hindex⟩
      exact Finset.mem_image.mpr ⟨i, hi, (same i).mp hindex⟩
    · intro hmem
      obtain ⟨i, hi, hindex⟩ := Finset.mem_image.mp hmem
      exact ⟨i, hi, (same i).mpr hindex⟩
  have remaining : N listed (fun b => (r b.1).state.remaining (node b).val) :=
    (active.selectNat outer_source.goods (N.const 0)).congr (fun _ => rfl)
  have labels : P (ask e agents) (fun b => b.2 ∈ (r b.1).endpoints) :=
    BatchWords.member (d := fun b : Index agents => (s b.1).projection)
    (H := fun b => (r b.1).endpoints) (i := fun b => b.2)
    (mask.pull Sigma.fst (ask_outer e agents)) (ask_inner e agents)
  have labelMatch : P (ask e agents) (fun b => b.2 ∈ (r b.1).state.labels) := by
    refine labels.congr fun b => ?_
    rw [ProcessState.mem_labels]
    constructor
    · intro hi
      exact ⟨[b.2], Finset.mem_image.mpr ⟨b.2, hi, rfl⟩, rfl⟩
    · rintro ⟨u, hu, tag⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      have hEq : i = b.2 := Option.some.inj tag
      simpa only [hEq] using hi
  have records : ExchangeTree.Writer.W e (fun a => pack (((r a).state.recorded).map RoundState.recordWord)) :=
    (ForestWords.empty e).congr (fun _ => rfl)
  have ready := RoundState.ReadProcess.assemble (s := s) (a := fun a => (r a).state)
    source active remaining labelMatch records
  exact ready.state

end ReadInitialState

section ReadRootPacket
variable {α : Type} {e : α → Word} {s : α → SMExchangeInput}
  {x : ∀ a, Layout.Point (s a)} {D : ∀ a, PathData (Layout.readFlow (s a) (x a))}

private theorem unaryPadding {n : α → ℕ} (hn : N e n) :
    ExchangeTree.Writer.W e (fun a => List.replicate (n a) false) := by
  obtain ⟨f, hf, exactN⟩ := hn
  exact ⟨_, hf.replicate_mem_FP false, fun a => by rw [exactN]⟩

set_option maxHeartbeats 1400000 in
private theorem read_root_packet
    (source : ExchangeTree.Writer.Source e (fun a => (s a).projection))
    (point : ExchangeTree.Writer.W e (fun a => Oracle.pointWord (x a)))
    (subtree : ExchangeTree.Writer.W e (fun a => subtreeWord (D a))) :
    ExchangeTree.Writer.W e (fun a => rootPacket (D a)
      (fun i => ((Layout.readFlow (s a) (x a)).flow [i]).mass)) := by
  let goods (a : α) := (s a).projection.I.m
  let outer := ask e goods
  let agents (b : Index goods) := (s b.1).projection.I.n
  let inner := ask outer agents
  let goodInput := ask_outer e goods
  let agentInput := ask_outer outer agents
  let base (b : Index agents) := b.1.1
  have outerSource : ExchangeTree.Writer.Source outer (fun b => (s b.1).projection) :=
    ExchangeTree.Writer.W.pull source Sigma.fst goodInput
  have baseInput : ExchangeTree.Writer.W inner (fun b => e (base b)) :=
    goodInput.pull Sigma.fst agentInput
  have innerSource : ExchangeTree.Writer.Source inner (fun b => (s (base b)).projection) :=
    ExchangeTree.Writer.W.pull source base baseInput
  let node (b : Index agents) : FlowNode (s (base b)) :=
    ⟨[b.2], by simpa using (s (base b)).projection.depth.1⟩
  have number : N inner (fun b => ExchangeTree.Layout.number (s (base b)).projection (node b).val) :=
    ((ask_inner outer agents).add (N.const 1)).congr (fun b => by simp [node, ExchangeTree.Layout.number])
  have mass := read_path_mass (u := node) innerSource (point.pull base baseInput) number
  have nodeRow : ExchangeTree.Writer.W inner (fun b => tab (fun g : Good (s (base b)) =>
      pack [ratBits (U (D (base b)) [b.2] g), ratBits (W (D (base b)) [b.2] g)])) := by
    refine ((subtree.pull base baseInput).field number).congr fun b => ?_
    rw [subtreeWord, ← ExchangeTree.Layout.numbering_val (s (base b)).projection
      (s (base b)).projection.h (node b), fieldAt_tab]
    simp [node]
  have rowCell : ExchangeTree.Writer.W inner (fun b =>
      pack [ratBits (U (D (base b)) [b.2] b.1.2), ratBits (W (D (base b)) [b.2] b.1.2)]) :=
    (nodeRow.field ((ask_inner e goods).pull Sigma.fst agentInput)).congr
      (fun b => fieldAt_tab _ b.1.2)
  have u : Q inner (fun b => U (D (base b)) [b.2] b.1.2) :=
    (rowCell.field (N.const 0)).congr (fun b => by simp [fieldAt_pack])
  have w : Q inner (fun b => W (D (base b)) [b.2] b.1.2) :=
    (rowCell.field (N.const 1)).congr (fun b => by simp [fieldAt_pack])
  have entry : ExchangeTree.Writer.W inner (fun b => pack
      [ratBits (((Layout.readFlow (s (base b)) (x (base b))).flow [b.2]).mass),
        ratBits (U (D (base b)) [b.2] b.1.2), ratBits (W (D (base b)) [b.2] b.1.2)]) :=
    (ForestWords.append (ForestWords.framed mass)
      (ForestWords.append (ForestWords.framed u) (ForestWords.framed w))).congr
      (fun _ => by simp [pack, node])
  have vector := ExchangeTree.Writer.W.table outerSource.agents
    (fun b i => pack [ratBits (((Layout.readFlow (s b.1) (x b.1)).flow [i]).mass),
      ratBits (U (D b.1) [i] b.2), ratBits (W (D b.1) [i] b.2)]) entry
  have occupied : P outer (fun b => (s b.1).projection.M b.2 ≠ none) :=
    ((outerSource.owner (g := fun b => b.2) (ask_inner e goods)).eq (N.const 0)).not.congr
      (fun b => by cases (s b.1).projection.M b.2 <;> simp)
  have mark : ExchangeTree.Writer.W outer (fun b => [decide ((s b.1).projection.M b.2 ≠ none)]) := by
    have yes : ExchangeTree.Writer.W outer (fun _ => [true]) := ⟨_, constFn_mem_FP _, fun _ => rfl⟩
    have no : ExchangeTree.Writer.W outer (fun _ => [false]) := ⟨_, constFn_mem_FP _, fun _ => rfl⟩
    exact (ForestWords.choice occupied yes no).congr (fun b => by split <;> simp_all)
  have table := ExchangeTree.Writer.W.table source.goods
    (fun a g => pack [[decide ((s a).projection.M g ≠ none)],
      tab (fun i : Agent (s a) => pack [ratBits (((Layout.readFlow (s a) (x a)).flow [i]).mass),
        ratBits (U (D a) [i] g), ratBits (W (D a) [i] g)])]) (mark.pair vector)
  exact (ForestWords.append (ForestWords.framed (unaryPadding source.goods))
    (ForestWords.append (ForestWords.framed (unaryPadding (Estimate.congestion_read source)))
      (ForestWords.framed table))).congr (fun _ => by simp [rootPacket, SMExchangeInput.kappa, pack])

end ReadRootPacket

private structure InitializationInput where
  s : SMExchangeInput
  x : Layout.Point s
  explicit : Explicit (Layout.readFlow s x)
  goods_pos : 0 < s.projection.I.m

/-- The pure initialization computes paths, roots, and the first loop state
for the same relaxation point. -/
theorem initializeActivation :
    ∃ init ∈ Complexity.FP, ∀ {s : SMExchangeInput} (x : Layout.Point s),
      Explicit (Layout.readFlow s x) → 0 < s.projection.I.m →
      ∃ (D : PathData (Layout.readFlow s x)) (r : RootChoice D),
        init (pack [s.word, Oracle.pointWord x]) =
          oracleLoopInput (s.projection.I.n*s.projection.I.m+1) (activationPacket x D r r.state) ∧
        r.state.valid D ∧ phi D r.state < 1/8 := by
  let input (a : InitializationInput) := pack [a.s.word, Oracle.pointWord a.x]
  have inputWord := ExchangeTree.Writer.W.self input
  have sourceWord : ExchangeTree.Writer.W input (fun a => a.s.word) :=
    (inputWord.field (N.const 0)).congr (fun a => by simp [input, fieldAt_pack])
  have point : ExchangeTree.Writer.W input (fun a => Oracle.pointWord a.x) :=
    (inputWord.field (N.const 1)).congr (fun a => by simp [input, fieldAt_pack])
  have source := writerSource_of_point sourceWord point
  obtain ⟨D, paths⟩ := read_normalized_paths source point (fun a => a.explicit)
  have subtree := read_subtree_words source point paths
  have packet := read_root_packet source point subtree
  have rootInput : ExchangeTree.Writer.W input (fun a => rootStageWord a.x (D a)) :=
    (ForestWords.append (ForestWords.framed sourceWord)
      (ForestWords.append (ForestWords.framed point) (ForestWords.framed packet))).congr
      (fun _ => by simp [rootStageWord, pack])
  obtain ⟨f, hf, evaluates⟩ := evalRoot
  obtain ⟨run, hrun, rootCorrect⟩ := rootStageFP f hf (fun d v => evaluates d v)
  have chooses (a : InitializationInput) := rootCorrect a.x (D a) a.explicit a.goods_pos
  choose r trace valid potential using chooses
  have roots : ExchangeTree.Writer.W input (fun a =>
      pack [pack ((r a).initial.map (trailBits a.s.projection)), setBitsSC (r a).endpoints]) := by
    obtain ⟨p, hp, ep⟩ := rootInput
    exact ⟨run ∘ p, mem_FP_comp hp hrun,
      fun a => by rw [Function.comp_apply, ep, trace]⟩
  have state := read_initial_state source roots
  have activation : ExchangeTree.Writer.W input (fun a => activationPacket a.x (D a) (r a) (r a).state) :=
    (ForestWords.append (ForestWords.framed source)
      (ForestWords.append (ForestWords.framed sourceWord)
        (ForestWords.append (ForestWords.framed point)
          (ForestWords.append (ForestWords.framed paths)
            (ForestWords.append (ForestWords.framed subtree) (roots.pair state)))))).congr
      (fun _ => by simp [activationPacket, pack])
  have fuel := ((source.agents.mul source.goods).add (N.const 1)).bits
  obtain ⟨init, initFP, initEq⟩ := fuel.pair activation
  refine ⟨init, initFP, fun {s} x he hm => ?_⟩
  let a : InitializationInput := ⟨s, x, he, hm⟩
  exact ⟨D a, r a, initEq a, valid a, potential a⟩

end SantaClaus.Submodular
