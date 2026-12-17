import SantaClaus.Algorithm.Submodular.Activation
import SantaClaus.Algorithm.Submodular.Layout
import SantaClaus.Algorithm.PivotLoop
import SantaClaus.Algorithm.EstimateWords

/-! Encodings and exact rational comparisons for the two rounding potentials. -/
noncomputable section
open scoped Classical
namespace SantaClaus.Submodular

open SantaClaus.ExchangeTree
open SantaClaus.ExchangeTree.Writer (N P Q Index ask ask_outer ask_inner)

def potentialWordOrder {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (a : ProcessState s) (order : List (FlowHistory s)) : Word :=
  pack [List.replicate s.projection.I.m false, List.replicate s.kappa false,
    tab (fun g : Good s => pack [[decide (s.projection.M g ≠ none)], List.replicate (a.load g) false,
      ratBits (a.risk g), pack (order.map (fun u =>
        pack [natBits (a.remaining u), ratBits (U D u g), ratBits (W D u g)]))])]

def potentialWord {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (a : ProcessState s) : Word := potentialWordOrder D a a.active.toList

theorem load_le_recorded {s : SMExchangeInput} (a : ProcessState s) (g : Good s) :
    a.load g ≤ a.recorded.length := by
  unfold ProcessState.load trailLoad
  simpa only [List.length_map] using List.length_filter_le _ (a.recorded.map fun r => r.path.trail)

def rootWord {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (x : Agent s → ℚ) : Word :=
  pack [List.replicate s.projection.I.m false, List.replicate s.kappa false,
    tab (fun g : Good s => pack [[decide (s.projection.M g ≠ none)],
      tab (fun i : Agent s => pack [ratBits (x i), ratBits (U D [i] g),
        ratBits (W D [i] g)])])]

private theorem readTable {X : Type} {input : X → Word} {count : X → ℕ}
    {entry : ∀ x, Fin (count x) → Word}
    (h : Writer.W input (fun x => tab (entry x))) :
    Writer.W (ask input count) (fun x => entry x.1 x.2) :=
  ((h.pull Sigma.fst (ask_outer input count)).field (ask_inner input count)).congr
    (fun x => fieldAt_tab (entry x.1) x.2)

private theorem countTable {X : Type} {input : X → Word} {count : X → ℕ}
    {entry : ∀ x, Fin (count x) → Word}
    (h : Writer.W input (fun x => tab (entry x))) : N input count := by
  change Writer.W input (fun x => pack (List.ofFn (entry x))) at h
  exact h.size.congr (fun x => List.length_ofFn)

private theorem rationalPower {X : Type} {input : X → Word} {base : X → ℚ} {power : X → ℕ}
    (hb : Q input base) (hp : N input power) : Q input (fun x => base x ^ power x) :=
  (Estimate.product hp (fun x _ => base x) (hb.pull Sigma.fst (ask_outer input power))).congr
    (fun _ => by simp)

private theorem univProductExcept {n : ℕ} (f : Fin n → ℚ) (i : Fin n) :
    (∏ j : Fin n, if i = j then 1 else f j) = ∏ j ∈ Finset.univ.erase i, f j := by
  rw [← Finset.filter_ne, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : i = j <;> simp [h]

private structure RootEvalInput where
  s : SMExchangeInput
  t : SMFlow s
  D : PathData t
  x : Agent s → ℚ

private def RootEvalInput.word (x : RootEvalInput) : Word := rootWord x.D x.x

private def RootEvalInput.goods (x : RootEvalInput) : ℕ := x.s.projection.I.m

private abbrev RootGood := Index RootEvalInput.goods

private def rootGoodWord : RootGood → Word := ask RootEvalInput.word RootEvalInput.goods

private def rootAgents (g : RootGood) : ℕ := g.1.s.projection.I.n

private abbrev RootEntry := Index rootAgents

private def rootEntryWord : RootEntry → Word := ask rootGoodWord rootAgents

private def rootContribution (g : RootGood) (i : Fin (rootAgents g)) : DualNumber ℚ :=
  ⟨1 + g.1.x i * (rootFactor g.1.D i g.2 - 1), g.1.x i * rootFactor g.1.D i g.2 * W g.1.D [i] g.2⟩

private theorem entriesOfList {X Y : Type} (xs : List X) (f : X → Y) :
    List.ofFn (fun i : Fin xs.length => f xs[i.val]) = xs.map f := by
  have h := List.map_ofFn (f := fun i : Fin xs.length => xs[i.val]) (g := f)
  rw [List.ofFn_getElem] at h
  exact h.symm

private theorem productOverList {X : Type} (S : Finset X) (xs : List X) (h : xs.Perm S.toList) (f : X → ℚ) :
    (∏ i : Fin xs.length, f xs[i.val]) = ∏ x ∈ S, f x := by
  rw [← List.prod_ofFn, entriesOfList, (h.map f).prod_eq, Finset.prod_map_toList]

private theorem sumOverList {X : Type} (S : Finset X) (xs : List X) (h : xs.Perm S.toList) (f : X → ℚ) :
    (∑ i : Fin xs.length, f xs[i.val]) = ∑ x ∈ S, f x := by
  rw [← List.sum_ofFn, entriesOfList, (h.map f).sum_eq, Finset.sum_map_toList]

private structure StepEvalInput where
  s : SMExchangeInput
  t : SMFlow s
  D : PathData t
  a : ProcessState s
  order : List (FlowHistory s)
  order_perm : order.Perm a.active.toList
  valid : a.valid D

private def StepEvalInput.word (x : StepEvalInput) : Word := potentialWordOrder x.D x.a x.order

private def StepEvalInput.goods (x : StepEvalInput) : ℕ := x.s.projection.I.m

private abbrev StepGood := Index StepEvalInput.goods

private def stepGoodWord : StepGood → Word := ask StepEvalInput.word StepEvalInput.goods

private def stepNodes (g : StepGood) : ℕ := g.1.order.length

private abbrev StepEntry := Index stepNodes

private def stepEntryWord : StepEntry → Word := ask stepGoodWord stepNodes

private def stepNode (g : StepGood) (i : Fin (stepNodes g)) : FlowHistory g.1.s :=
  g.1.order[i.val]'i.isLt

/-- The step evaluator accepts every enumeration of the active histories. -/
theorem evalStepOrder :
    ∃ f : Word → Word, f ∈ Complexity.FP ∧
      ∀ {s : SMExchangeInput} {t : SMFlow s} (D : PathData t) (a : ProcessState s)
        (order : List (FlowHistory s)), order.Nodup → order.toFinset = a.active → a.valid D →
        f (potentialWordOrder D a order) = ratBits (phi D a) := by
  let baseWord := StepEvalInput.word
  let cell (z : StepEntry) := pack [natBits (z.1.1.a.remaining (stepNode z.1 z.2)),
    ratBits (U z.1.1.D (stepNode z.1 z.2) z.1.2), ratBits (W z.1.1.D (stepNode z.1 z.2) z.1.2)]
  let cells (z : StepGood) := tab (fun i : Fin (stepNodes z) => cell ⟨z, i⟩)
  let flag (z : StepGood) : Word := [decide (z.1.s.projection.M z.2 ≠ none)]
  let row (z : StepGood) := pack [flag z, List.replicate (z.1.a.load z.2) false,
    ratBits (z.1.a.risk z.2), cells z]
  have hw := Writer.W.self baseWord
  have hgoods : N baseWord StepEvalInput.goods :=
    (hw.field (N.const 0)).length.congr (fun z => by
      simp [baseWord, StepEvalInput.word, potentialWordOrder, StepEvalInput.goods, fieldAt_pack])
  have hkappa : N baseWord (fun z => z.s.kappa) :=
    (hw.field (N.const 1)).length.congr (fun z => by
      simp [baseWord, StepEvalInput.word, potentialWordOrder, fieldAt_pack])
  have hcellsWord (z : StepGood) : cells z = pack (z.1.order.map (fun u =>
      pack [natBits (z.1.a.remaining u), ratBits (U z.1.D u z.2), ratBits (W z.1.D u z.2)])) := by
    unfold cells tab cell
    rw [← entriesOfList]
    rfl
  have hrows : Writer.W baseWord (fun z => tab (fun g : Fin (StepEvalInput.goods z) => row ⟨z, g⟩)) :=
    (hw.field (N.const 2)).congr (fun z => by
      simp [baseWord, StepEvalInput.word, potentialWordOrder, row, flag, hcellsWord, fieldAt_pack]
      rfl)
  have hrow : Writer.W stepGoodWord row := readTable hrows
  have hflag : P stepGoodWord (fun z => z.1.s.projection.M z.2 ≠ none) :=
    (hrow.field (N.const 0)).bit.congr (fun z => by simp [row, flag, fieldAt_pack])
  have hload : N stepGoodWord (fun z => z.1.a.load z.2) :=
    (hrow.field (N.const 1)).length.congr (fun z => by simp [row, fieldAt_pack])
  have hrisk : Q stepGoodWord (fun z => z.1.a.risk z.2) :=
    (hrow.field (N.const 2)).congr (fun z => by simp [row, fieldAt_pack])
  have hcells : Writer.W stepGoodWord cells := (hrow.field (N.const 3)).congr
    (fun z => by simp [row, fieldAt_pack])
  have hnodes : N stepGoodWord stepNodes := countTable hcells
  have hcell : Writer.W stepEntryWord cell := readTable hcells
  have hu : Q stepEntryWord (fun z => U z.1.1.D (stepNode z.1 z.2) z.1.2) :=
    (hcell.field (N.const 1)).congr (fun z => by simp [cell, fieldAt_pack])
  have hwgt : Q stepEntryWord (fun z => W z.1.1.D (stepNode z.1 z.2) z.1.2) :=
    (hcell.field (N.const 2)).congr (fun z => by simp [cell, fieldAt_pack])
  have hmGood : N stepGoodWord (fun z => z.1.s.projection.I.m) :=
    hgoods.pull Sigma.fst (ask_outer baseWord StepEvalInput.goods)
  have hmEntry : N stepEntryWord (fun z => z.1.1.s.projection.I.m) :=
    hmGood.pull Sigma.fst (ask_outer stepGoodWord stepNodes)
  have hremaining : N stepEntryWord (fun z => z.1.1.a.remaining (stepNode z.1 z.2)) := by
    have hrem : Writer.W stepEntryWord (fun z => natBits (z.1.1.a.remaining (stepNode z.1 z.2))) :=
      (hcell.field (N.const 0)).congr (fun z => by simp [cell, fieldAt_pack])
    exact (hrem.decode hmEntry).congr (fun z => cappedNat_bits (z.1.1.valid.2.2.1 _).1)
  let factor (z : StepGood) (i : Fin (stepNodes z)) :=
    (1 + U z.1.D (stepNode z i) z.2 / (z.1.s.projection.I.m : ℚ)) ^ z.1.a.remaining (stepNode z i)
  let weighted (z : StepGood) (i : Fin (stepNodes z)) :=
    (z.1.a.remaining (stepNode z i) : ℚ) / (z.1.s.projection.I.m : ℚ) * W z.1.D (stepNode z i) z.2
  have hfactor : Q stepEntryWord (fun z => factor z.1 z.2) :=
    rationalPower ((Q.const 1).add (hu.div hmEntry.rat)) hremaining
  have hweighted : Q stepEntryWord (fun z => weighted z.1 z.2) := (hremaining.rat.div hmEntry.rat).mul hwgt
  have hprod := Estimate.product hnodes factor hfactor
  have hsum := Q.sum hnodes weighted hweighted
  have hmark : Q stepGoodWord (fun z => if z.1.s.projection.M z.2 = none then (0 : ℚ) else 1) :=
    (hflag.choose (Q.const 1) (Q.const 0)).congr (fun z => by by_cases h : z.1.s.projection.M z.2 = none <;> simp [h])
  have hgood : Q stepGoodWord (fun z => phiGood z.1.D z.1.a z.2) := by
    apply (((Estimate.two_power hload).mul hprod).mul
      (hmark.add ((Q.const (2 / sigma)).mul (hrisk.add hsum)))).congr
    intro z
    have hp := productOverList z.1.a.active z.1.order z.1.order_perm (fun u =>
      (1 + U z.1.D u z.2 / (z.1.s.projection.I.m : ℚ)) ^ z.1.a.remaining u)
    have hs := sumOverList z.1.a.active z.1.order z.1.order_perm (fun u =>
      (z.1.a.remaining u : ℚ) / (z.1.s.projection.I.m : ℚ) * W z.1.D u z.2)
    change (∏ i, factor z i) = _ at hp
    change (∑ i, weighted z i) = _ at hs
    rw [hp, hs]
    rfl
  have hanswer : Q baseWord (fun z => phi z.D z.a) :=
    (Q.sum hgoods (fun z g => phiGood z.D z.a g) hgood).div (Estimate.two_power hkappa)
  obtain ⟨f, hf, he⟩ := hanswer
  refine ⟨f, hf, fun {s t} D a order hn heq h => ?_⟩
  have hp : order.Perm a.active.toList := List.perm_of_nodup_nodup_toFinset_eq hn (Finset.nodup_toList _)
    (by simpa using heq)
  exact he ⟨s, t, D, a, order, hp, h⟩

theorem evalStep :
    ∃ f : Word → Word, f ∈ Complexity.FP ∧
      ∀ {s : SMExchangeInput} {t : SMFlow s} (D : PathData t) (a : ProcessState s),
        a.valid D → f (potentialWord D a) = ratBits (phi D a) := by
  obtain ⟨f, hf, h⟩ := evalStepOrder
  exact ⟨f, hf, fun {s t} D a ha => h D a _ (Finset.nodup_toList _) (by simp) ha⟩

theorem evalRoot :
    ∃ f : Word → Word, f ∈ Complexity.FP ∧
      ∀ {s : SMExchangeInput} {t : SMFlow s} (D : PathData t) (x : Agent s → ℚ),
        f (rootWord D x) = ratBits (rootObjective D x) := by
  let baseWord := RootEvalInput.word
  let cell (z : RootEntry) := pack [ratBits (z.1.1.x z.2), ratBits (U z.1.1.D [z.2] z.1.2),
    ratBits (W z.1.1.D [z.2] z.1.2)]
  let cells (z : RootGood) := tab (fun i : Fin (rootAgents z) => cell ⟨z, i⟩)
  let flag (z : RootGood) : Word := [decide (z.1.s.projection.M z.2 ≠ none)]
  let row (z : RootGood) := pack [flag z, cells z]
  have hw := Writer.W.self baseWord
  have hgoods : N baseWord RootEvalInput.goods :=
    (hw.field (N.const 0)).length.congr (fun z => by
      simp [baseWord, RootEvalInput.word, rootWord, RootEvalInput.goods, fieldAt_pack])
  have hkappa : N baseWord (fun z => z.s.kappa) :=
    (hw.field (N.const 1)).length.congr (fun z => by
      simp [baseWord, RootEvalInput.word, rootWord, fieldAt_pack])
  have hrows : Writer.W baseWord (fun z => tab (fun g : Fin (RootEvalInput.goods z) => row ⟨z, g⟩)) :=
    (hw.field (N.const 2)).congr (fun z => by
      simp [baseWord, RootEvalInput.word, rootWord, row, flag, cells, cell, fieldAt_pack]
      rfl)
  have hrow : Writer.W rootGoodWord row := readTable hrows
  have hflag : P rootGoodWord (fun z => z.1.s.projection.M z.2 ≠ none) :=
    (hrow.field (N.const 0)).bit.congr (fun z => by simp [row, flag, fieldAt_pack])
  have hcells : Writer.W rootGoodWord cells := (hrow.field (N.const 1)).congr
    (fun z => by simp [row, fieldAt_pack])
  have hagents : N rootGoodWord rootAgents := countTable hcells
  have hcell : Writer.W rootEntryWord cell := readTable hcells
  have hx : Q rootEntryWord (fun z => z.1.1.x z.2) :=
    (hcell.field (N.const 0)).congr (fun z => by simp [cell, fieldAt_pack])
  have hu : Q rootEntryWord (fun z => U z.1.1.D [z.2] z.1.2) :=
    (hcell.field (N.const 1)).congr (fun z => by simp [cell, fieldAt_pack])
  have hwgt : Q rootEntryWord (fun z => W z.1.1.D [z.2] z.1.2) :=
    (hcell.field (N.const 2)).congr (fun z => by simp [cell, fieldAt_pack])
  have hmGood : N rootGoodWord (fun z => z.1.s.projection.I.m) :=
    hgoods.pull Sigma.fst (ask_outer baseWord RootEvalInput.goods)
  have hmEntry : N rootEntryWord (fun z => z.1.1.s.projection.I.m) :=
    hmGood.pull Sigma.fst (ask_outer rootGoodWord rootAgents)
  have hfactor : Q rootEntryWord (fun z => rootFactor z.1.1.D z.2 z.1.2) :=
    rationalPower ((Q.const 1).add (hu.div hmEntry.rat)) hmEntry
  have hcontribution : Estimate.D rootEntryWord (fun z => rootContribution z.1 z.2) := by
    constructor
    · exact (Q.const 1).add (hx.mul (hfactor.sub (Q.const 1)))
    · exact (hx.mul hfactor).mul hwgt
  have hprod := Estimate.D.prod hagents rootContribution hcontribution
  let total (g : RootGood) := ∏ i, rootContribution g i
  have hmark : Q rootGoodWord (fun z => if z.1.s.projection.M z.2 = none then (0 : ℚ) else 1) :=
    (hflag.choose (Q.const 1) (Q.const 0)).congr (fun z => by by_cases h : z.1.s.projection.M z.2 = none <;> simp [h])
  let perGood (g : RootGood) :=
    (if g.1.s.projection.M g.2 = none then 0 else 1) * (total g).fst + 2 / sigma * (total g).snd
  have hperGood : Q rootGoodWord perGood := (hmark.mul hprod.1).add ((Q.const (2 / sigma)).mul hprod.2)
  have hsum := Q.sum hgoods (fun z g => perGood ⟨z, g⟩) hperGood
  have hanswer : Q baseWord (fun z => rootObjective z.D z.x) := by
    apply (hsum.div (Estimate.two_power hkappa)).congr
    intro z
    unfold rootObjective
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    dsimp only [perGood, total]
    rw [Estimate.fst_prod Finset.univ (rootContribution ⟨z, g⟩),
      Estimate.snd_prod Finset.univ (rootContribution ⟨z, g⟩)]
    simp only [rootContribution, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk, univProductExcept]
    rfl
  obtain ⟨f, hf, he⟩ := hanswer
  exact ⟨f, hf, fun {s t} D x => he ⟨s, t, D, x⟩⟩

def candidateQueryBound (s : SMExchangeInput) : ℕ :=
  s.projection.I.n * s.projection.I.m * (s.projection.I.m + 1)

def candidateTime (C d : ℕ) (s : SMExchangeInput) (pointCap : ℕ) : ℕ :=
  C * (Layout.cols s + s.bits + s.word.length + pointCap + 1) ^ d

def RoundReply {s : SMExchangeInput} (t : SMFlow s) :=
  {k : CutId s // ¬ Cut t k} ⊕ (Σ D : PathData t, Σ r : RootChoice D, Finished r)

def RoundReply.word {s : SMExchangeInput} {t : SMFlow s} : RoundReply t → Word
  | .inl k => pack [[false], Oracle.rowWord (Layout.writeCut s k.1)]
  | .inr ⟨_,r,a⟩ =>
    pack [[true], pack (r.initial.map (trailBits s.projection)), setBitsSC r.endpoints,
      setBitsSC a.state.labels, pack (a.state.recorded.map (fun p =>
        pack [trailBits s.projection p.path.trail, ratBits p.charge]))]

end SantaClaus.Submodular
