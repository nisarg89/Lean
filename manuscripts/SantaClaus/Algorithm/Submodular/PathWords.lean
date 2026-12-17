import SantaClaus.Algorithm.Submodular.Layout
import SantaClaus.Algorithm.ForestWords
import SantaClaus.Algorithm.Submodular.Decomposition

/-! Convert the graph-decomposition tape into the indexed normalized path table. -/
noncomputable section
open scoped Classical
namespace SantaClaus.Submodular
open ExchangeTree.Writer Complexity

def localPathWord {s : SMExchangeInput} (p : LocalPath s) : Word :=
  pack [trailBits s.projection p.trail, natBits p.first.val, ratBits p.mass, ratBits p.budget]

def normalizedPathWord {s : SMExchangeInput} {t : SMFlow s} (D : PathData t) : Word :=
  tab fun i =>
    let u := (ExchangeTree.Layout.numbering s.projection s.projection.h).symm i
    pack ((D.paths u.val).map localPathWord)

section PointFields
open ExchangeTree.Writer
variable {α : Type} {e : α → Word} {s : α → SMExchangeInput}
  {x : ∀ a, Layout.Point (s a)} {u : ∀ a, FlowNode (s a)}

theorem read_path_field (hs : ExchangeTree.Writer.Source e (fun a => (s a).projection))
    (hx : ExchangeTree.Writer.W e (fun a => Oracle.pointWord (x a)))
    (hn : N e (fun a => ExchangeTree.Layout.number (s a).projection (u a).val))
    (f : ∀ a, ExchangeTree.Layout.Field (s a).projection)
    (hf : N e (fun a => (ExchangeTree.Layout.fieldIndex (s a).projection (f a)).val)) :
    Q e (fun a => ExchangeTree.Layout.lookup (s a).projection (u a).val (f a)
      (Layout.oldPoint (s a) (x a))) := by
  let j (a : α) := ExchangeTree.Layout.column (s a).projection (u a,f a)
  let k (a : α) : Fin (Layout.cols (s a)) := Fin.castAdd _ (j a)
  have rank : N e (fun a => (k a).val) := (hf.add (hs.width.mul hn)).congr fun a => by
    let p := (s a).projection
    change (ExchangeTree.Layout.fieldIndex p (f a)).val +
        ExchangeTree.Layout.width p * ExchangeTree.Layout.number p (u a).val =
      (finProdFinEquiv (ExchangeTree.Layout.numbering p p.h (u a),
        ExchangeTree.Layout.fieldIndex p (f a))).val
    rw [finProdFinEquiv_apply_val, ExchangeTree.Layout.numbering_val]
  refine (hx.field rank).congr fun a => ?_
  rw [Oracle.pointWord, fieldAt_tab _ (k a)]
  unfold ExchangeTree.Layout.lookup Layout.oldPoint
  simp only [dite_eq_left (u a).property, LinearMap.proj_apply]
  rfl

theorem read_path_mass (hs : ExchangeTree.Writer.Source e (fun a => (s a).projection))
    (hx : ExchangeTree.Writer.W e (fun a => Oracle.pointWord (x a)))
    (hn : N e (fun a => ExchangeTree.Layout.number (s a).projection (u a).val)) :
    Q e (fun a => ((Layout.readFlow (s a) (x a)).flow (u a).val).mass) :=
  read_path_field hs hx hn (fun _ => .inl 0) (N.const 0)

theorem read_path_budget (hs : ExchangeTree.Writer.Source e (fun a => (s a).projection))
    (hx : ExchangeTree.Writer.W e (fun a => Oracle.pointWord (x a)))
    (hn : N e (fun a => ExchangeTree.Layout.number (s a).projection (u a).val))
    (g : ∀ a, Good (s a)) (hg : N e (fun a => (g a).val)) :
    Q e (fun a => (Layout.readFlow (s a) (x a)).budget (u a).val (g a)) := by
  have rank : N e (fun a => (Layout.budgetColumn (s a) (u a) (g a)).val) := by
    refine ((hs.count.mul hs.width).add (hg.add (hs.goods.mul hn))).congr fun a => ?_
    unfold Layout.budgetColumn
    rw [Fin.val_natAdd, finProdFinEquiv_apply_val, ExchangeTree.Layout.numbering_val]
    rfl
  refine (hx.field rank).congr fun a => ?_
  rw [Oracle.pointWord, fieldAt_tab]
  simp only [Layout.readFlow, dite_eq_left (u a).property]

end PointFields

section TapeEntry
open ExchangeTree.Writer ExchangeTree.RouteWords

variable {α : Type} {e : α → Word} {s : α → SMExchangeInput}
  {t : ∀ a, SMFlow (s a)} {u : ∀ a, FlowHistory (s a)}
  {i : ∀ a, Agent (s a)} {σ : ∀ a, ExchangeTree.PathSplit.Cycle (s a).projection}
  {w : α → ℚ}

private theorem read_path_frame (h : ReadCycle e (fun a => (s a).projection) σ)
    (i_reader : N e (fun a => (i a).val)) (weight : Q e w)
    (live : ∀ a, σ a none ≠ none)
    (node_mass : Q e (fun a => ((t a).flow (u a)).mass))
    (first_budget : ∀ g : ∀ a, Good (s a), N e (fun a => (g a).val) →
      Q e (fun a => firstFlow (t a) (u a) (g a)) ∧ Q e (fun a => (t a).budget (u a) (g a))) :
    ExchangeTree.Writer.W e (fun a =>
      (localPathFrom (t a) (u a) (i a) (w a,σ a)).elim [] (fun p => frame (localPathWord p))) := by
  have hfirst (a : α) : ∃ g, σ a none = some g := by
    cases eq : σ a none with
    | none => exact (live a eq).elim
    | some g => exact ⟨g,rfl⟩
  choose g hg using hfirst
  have first : N e (fun a => (g a).val) := by
    refine ((h.visit (N.const 1)).sub (N.const 1)).congr fun a => ?_
    simp [hg, idx_some]
  have trail : ExchangeTree.Writer.W e (fun a => trailBits (s a).projection
      (i a, ExchangeTree.PathSplit.path (σ a))) := i_reader.bits.pair h.path
  have scale : Q e (fun a => ExchangeTree.PathSplit.scale (s a).projection) :=
    h.src.goods.rat.add (Q.const 1)
  have mass := ((scale.mul weight).div node_mass)
  obtain ⟨source,budget⟩ := first_budget g first
  have charge := budget.div source
  have payload := ForestWords.append (ForestWords.framed trail)
    (ForestWords.append (ForestWords.framed first.bits)
      (ForestWords.append (ForestWords.framed mass) (ForestWords.framed charge)))
  refine (ForestWords.framed payload).congr fun a => ?_
  unfold localPathFrom
  split
  · rename_i eq
    cases eq.symm.trans (hg a)
  · rename_i f eq
    have same : f = g a := Option.some.inj (eq.symm.trans (hg a))
    subst f
    simp [localPathWord, pack]

end TapeEntry

private theorem pack_filter_map {α β : Type*} (l : List α) (f : α → Option β) (w : β → Word) :
    (l.map (fun a => (f a).elim [] (fun b => frame (w b)))).flatten =
      pack ((l.filterMap f).map w) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : f a <;> simp [h, ih, pack]

private theorem cycle_starts_at_none {α : Type} {e : α → Word} {d : α → ExchangeInput}
    {σ : ∀ a, ExchangeTree.PathSplit.Cycle (d a)}
    (h : ExchangeTree.RouteWords.ReadCycle e d σ) :
    ExchangeTree.Writer.P e (fun a => σ a none = none) := by
  open ExchangeTree.Writer ExchangeTree.RouteWords in
  refine ((h.visit (N.const 1)).eq (N.const 0)).congr fun a => ?_
  cases eq : σ a none <;> simp [eq, idx_none, idx_some]


private theorem read_live_label {α : Type} {e : α → Word} {s : α → SMExchangeInput}
    {u : ∀ a, FlowNode (s a)} (hs : ExchangeTree.Writer.Source e (fun a => (s a).projection))
    (hn : ExchangeTree.Writer.N e (fun a => ExchangeTree.Layout.number (s a).projection (u a).val))
    {i : ∀ a, Agent (s a)} {tail : ∀ a, FlowHistory (s a)}
    (tag : ∀ a, (u a).val = i a :: tail a) :
    ExchangeTree.Writer.N e (fun a => (i a).val) := by
  open ExchangeTree.Writer in
  refine ((hn.sub (N.const 1)).mod hs.agents).congr fun a => ?_
  rw [tag,ExchangeTree.Layout.number,Nat.add_sub_cancel,Nat.mul_comm,
    Nat.mul_add_mod,Nat.mod_eq_of_lt (i a).isLt]


section NodeReaders
open ExchangeTree.Writer ExchangeTree.RouteWords

variable {α : Type} {e : α → Word} {s : α → SMExchangeInput}
  {x : ∀ a, Layout.Point (s a)} {u : ∀ a, FlowNode (s a)}

private theorem read_path_graph (hs : ExchangeTree.Writer.Source e (fun a => (s a).projection))
    (hx : ExchangeTree.Writer.W e (fun a => Oracle.pointWord (x a)))
    (hn : N e (fun a => ExchangeTree.Layout.number (s a).projection (u a).val)) :
    Q e (fun a => ((Layout.readFlow (s a) (x a)).flow (u a).val).mass) ∧
    ReadFlow e (fun a => (s a).projection) (fun a => (Layout.readFlow (s a) (x a)).flow (u a).val) := by
  refine ⟨read_path_field hs hx hn (fun _ => .inl 0) (N.const 0), hs, ?_⟩
  intro β w k hk i hi
  have source : ExchangeTree.Writer.Source w (fun b => (s (k b)).projection) :=
    ExchangeTree.Writer.W.pull hs k hk
  have point := hx.pull k hk
  have number := hn.pull k hk
  have n := source.agents
  have m := source.goods
  have d := N.const (e := w) 2
  refine ⟨read_path_field source point number (fun b => .inr (.inl (1,i b)))
    (d.add (hi.add (n.mul (N.const 1)))), ?_⟩
  intro g hg
  have b := hg.add (m.mul hi)
  exact ⟨read_path_field source point number (fun z => .inr (.inr (.inl (0,i z,g z))))
    (d.add ((d.mul n).add (b.add ((n.mul m).mul (N.const 0))))),
    read_path_field source point number (fun z => .inr (.inr (.inl (1,i z,g z))))
      (d.add ((d.mul n).add (b.add ((n.mul m).mul (N.const 1)))))⟩

end NodeReaders

section TapeRows
open ExchangeTree.Writer ExchangeTree.RouteWords

variable {α : Type} {e : α → Word} {s : α → SMExchangeInput}
  {t : ∀ a, SMFlow (s a)} {u : ∀ a, FlowHistory (s a)}
  {i : ∀ a, Agent (s a)} {l : ∀ a, ExchangeTree.PathSplit.Tape (s a).projection}

set_option maxHeartbeats 900000 in
private theorem read_paths_from_tape (tape : ReadTape e (fun a => (s a).projection) l)
    (label : N e (fun a => (i a).val)) (mass : Q e (fun a => ((t a).flow (u a)).mass))
    (budget : ∀ {β : Type} {v : β → Word} (k : β → α), ExchangeTree.Writer.W v (fun b => e (k b)) →
      ∀ g : ∀ b, Good (s (k b)), N v (fun b => (g b).val) →
        Q v (fun b => firstFlow (t (k b)) (u (k b)) (g b)) ∧
        Q v (fun b => (t (k b)).budget (u (k b)) (g b))) :
    ExchangeTree.Writer.W e (fun a => pack ((pathsFromTape (t a) (u a) (i a) (l a)).map localPathWord)) := by
  let len (a : α) := (l a).length
  let enc := ask e len
  let val (a : α) (p : Fin (len a)) :=
    (localPathFrom (t a) (u a) (i a) ((l a).get p)).elim [] (fun path => frame (localPathWord path))
  have parent := ask_outer e len
  obtain ⟨coefficient,cycle⟩ := (tape.pull Sigma.fst parent).atIndex
    (fun b : Index len => b.2) (ask_inner e len)
  let σ (b : Index len) := ((l b.1).get b.2).2
  have encoded : ExchangeTree.Writer.W enc (fun b => val b.1 b.2) := by
    let P (b : Index len) := σ b none = none
    have test : ExchangeTree.Writer.P enc P := cycle_starts_at_none cycle
    refine Estimate.word_cases test ?_ ?_
    · let B := {b : Index len // P b}
      refine (ForestWords.empty (fun b : B => enc b.val)).congr fun b => ?_
      have zero : σ b.val none = none := b.property
      unfold val localPathFrom
      split
      · rfl
      · rename_i g eq
        have e : some g = none := eq.symm.trans zero
        cases e
    · let B := {b : Index len // ¬ P b}
      let encB (b : B) := enc b.val
      have lookup := ExchangeTree.Writer.W.self encB
      have keep : ExchangeTree.Writer.W encB (fun b => e b.val.1) := parent.pull Subtype.val lookup
      let proj (b : B) := b.val.1
      let val' (b : B) := (l (proj b)).get b.val.2
      have live (b : B) : (val' b).2 none ≠ none := b.property
      have cycles : ReadCycle encB (fun b => (s (proj b)).projection) (fun b => (val' b).2) :=
        ReadCycle.pull cycle Subtype.val lookup
      have labels : N encB (fun b => (i (proj b)).val) := N.pull label proj keep
      have weights : Q encB (fun b => (val' b).1) := Q.pull coefficient Subtype.val lookup
      have nodeMass : Q encB (fun b => ((t (proj b)).flow (u (proj b))).mass) :=
        @Q.pull α B e encB (fun a => ((t a).flow (u a)).mass) mass proj keep
      have charges : ∀ g : ∀ b, Good (s (proj b)), N encB (fun b => (g b).val) →
          Q encB (fun b => firstFlow (t (proj b)) (u (proj b)) (g b)) ∧
          Q encB (fun b => (t (proj b)).budget (u (proj b)) (g b)) :=
        budget (β := B) (v := encB) proj keep
      have result := @read_path_frame B encB (fun b => s (proj b)) (fun b => t (proj b))
        (fun b => u (proj b)) (fun b => i (proj b)) (fun b => (val' b).2)
        (fun b => (val' b).1) cycles labels weights live nodeMass charges
      exact result.congr fun b => by
        change (localPathFrom (t (proj b)) (u (proj b)) (i (proj b)) ((val' b).1,(val' b).2)).elim
           [] (fun p => frame (localPathWord p)) =
          (localPathFrom (t (proj b)) (u (proj b)) (i (proj b)) (val' b)).elim
           [] (fun p => frame (localPathWord p))
        cases val' b
        rfl
  refine (ForestWords.gather tape.length val encoded).congr fun a => ?_
  have reindex : List.ofFn (val a) =
      (l a).map (fun p => (localPathFrom (t a) (u a) (i a) p).elim []
        (fun path => frame (localPathWord path))) := by
    change List.ofFn ((fun p => (localPathFrom (t a) (u a) (i a) p).elim []
      (fun path => frame (localPathWord path))) ∘ (l a).get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [reindex]
  exact pack_filter_map (l a) (localPathFrom (t a) (u a) (i a)) localPathWord

end TapeRows


set_option maxHeartbeats 1500000 in
open ExchangeTree.Writer ExchangeTree.RouteWords in
theorem read_normalized_paths {α : Type} {e : α → Word} {s : α → SMExchangeInput}
    {x : ∀ a, Layout.Point (s a)}
    (hs : ExchangeTree.Writer.Source e (fun a => (s a).projection))
    (hx : ExchangeTree.Writer.W e (fun a => Oracle.pointWord (x a)))
    (he : ∀ a, Explicit (Layout.readFlow (s a) (x a))) :
    ∃ D : ∀ a, PathData (Layout.readFlow (s a) (x a)),
      ExchangeTree.Writer.W e (fun a => normalizedPathWord (D a)) := by
  let t (a : α) := Layout.readFlow (s a) (x a)
  obtain ⟨writer, hwriter, computes⟩ := graphDecompose
  have witness (a : α) := normalizedPathsFromWriter (he a) writer
    (fun u hu hn => computes (s a) (t a) u (he a) hu hn)
  choose D encoded using witness
  refine ⟨D, ExchangeTree.Writer.W.table hs.count _ ?_⟩
  let n (a : α) := ExchangeTree.Layout.count (s a).projection.I.n (s a).projection.h
  let row := ask e n
  let u (b : Index n) : FlowNode (s b.1) :=
    (ExchangeTree.Layout.numbering (s b.1).projection (s b.1).projection.h).symm b.2
  let payload (b : Index n) := pack (((D b.1).paths (u b).val).map localPathWord)
  change ExchangeTree.Writer.W row payload
  have heRow := ask_outer e n
  have source : ExchangeTree.Writer.Source row (fun b => (s b.1).projection) :=
    ExchangeTree.Writer.W.pull hs Sigma.fst heRow
  have point := hx.pull Sigma.fst heRow
  have number : N row (fun b => ExchangeTree.Layout.number (s b.1).projection (u b).val) :=
    (ask_inner e n).congr fun b => by
      rw [← ExchangeTree.Layout.numbering_val (s b.1).projection (s b.1).projection.h]
      simp [u]
  obtain ⟨mass,graph⟩ := read_path_graph (u := u) source point number
  have isRoot : P row (fun b => (u b).val = []) :=
    (number.eq (N.const 0)).congr fun b => by
      cases (u b).val <;> simp [ExchangeTree.Layout.number]
  let active (b : Index n) := (u b).val ≠ [] ∧ 0 < ((t b.1).flow (u b).val).mass
  have test : P row active := isRoot.not.and ((Q.const 0).lt mass)
  refine Estimate.word_cases test ?_ ?_
  · let B := {b : Index n // active b}
    let bw (b : B) := row b.val
    let a (b : B) := b.val.1
    have outer := ExchangeTree.Writer.W.self bw
    have htag (b : B) : ∃ (i : Agent (s (a b))) (tail : FlowHistory (s (a b))),
        (u b.val).val = i :: tail := List.exists_cons_of_ne_nil b.property.1
    choose i tail tag using htag
    have tape_spec (b : B) : ∃ l : ExchangeTree.PathSplit.Tape (s (a b)).projection,
        (D (a b)).paths (u b.val).val = pathsFromTape (t (a b)) (u b.val).val (i b) l ∧
        writer (PermutationLoop.input (ExchangeTree.RouteWords.square
          ((t (a b)).flow (u b.val).val))) = ExchangeTree.RouteWords.code l := by
      have hu : (i b :: tail b).length ≤ (s (a b)).projection.h := by
        rw [← tag b]
        exact (u b.val).property
      have hm : 0 < ((t (a b)).flow (i b :: tail b)).mass := by
        rw [← tag b]
        exact b.property.2
      rw [tag b]
      exact encoded (a b) (i b) (tail b) hu hm
    choose tape htape using tape_spec
    let F := graph.pull Subtype.val outer
    have readTape : ReadTape bw (fun b => (s (a b)).projection) tape := by
      obtain ⟨q,hq,eq⟩ := F.square
      exact ⟨F.src, writer ∘ q, mem_FP_comp hq hwriter, fun b => by
        rw [Function.comp_apply, eq]
        exact (htape b).2⟩
    have tlabel : N bw (fun b => (i b).val) := read_live_label F.src (number.pull Subtype.val outer) tag
    have tmass : Q bw (fun b => ((t (a b)).flow (u b.val).val).mass) := Q.pull mass Subtype.val outer
    have budget : ∀ {β : Type} {v : β → Word} (k : β → B),
        ExchangeTree.Writer.W v (fun z => bw (k z)) →
        ∀ g : ∀ z, Good (s (a (k z))), N v (fun z => (g z).val) →
          Q v (fun z => firstFlow (t (a (k z))) (u (k z).val).val (g z)) ∧
          Q v (fun z => (t (a (k z))).budget (u (k z).val).val (g z)) := by
      intro β v k hk g hg
      let k' := fun z => (k z).val
      have hk' : ExchangeTree.Writer.W v (fun z => row (k' z)) := hk
      have read := read_path_budget (u := fun z => u (k' z))
        (ExchangeTree.Writer.W.pull source k' hk') (point.pull k' hk') (number.pull k' hk') g hg
      exact ⟨((graph.pull k' hk').source hg), read⟩
    have ret := @read_paths_from_tape B bw (fun b => s (a b)) (fun b => t (a b))
      (fun b => (u b.val).val) i tape readTape tlabel tmass budget
    refine ret.congr fun b => ?_
    change pack ((pathsFromTape (t (a b)) (u b.val).val (i b) (tape b)).map localPathWord) =
      pack (((D (a b)).paths (u b.val).val).map localPathWord)
    rw [(htape b).1]
  · let B := {b : Index n // ¬ active b}
    refine (ForestWords.empty (fun b : B => row b.val)).congr fun b => ?_
    have outside : (u b.val).val = [] ∨ (s b.val.1).projection.h < (u b.val).val.length ∨
        ((t b.val.1).flow (u b.val).val).mass ≤ 0 := by
      by_cases root : (u b.val).val = []
      · exact Or.inl root
      · exact Or.inr (Or.inr (le_of_not_gt fun h => b.property ⟨root,h⟩))
    change [] = pack (((D b.val.1).paths (u b.val).val).map localPathWord)
    rw [(D b.val.1).outside _ outside]
    rfl

end SantaClaus.Submodular
