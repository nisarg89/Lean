import SantaClaus.Algorithm.Submodular.PotentialBits
import SantaClaus.Algorithm.Submodular.RoundStateWords
import SantaClaus.Algorithm.Submodular.ImplicitCut
import SantaClaus.Algorithm.Submodular.RoundStepWords
import SantaClaus.Algorithm.Submodular.RoundPotentialWords
import SantaClaus.Algorithm.Submodular.SelectedWords

noncomputable section
namespace SantaClaus.Submodular.RoundOutcome
open scoped Classical
open ExchangeTree.Writer

def indexOutcome {n : ℕ} (k : Fin (n + 1)) : Option (Fin n) :=
  Fin.cases none some k

structure OutcomeTape {α : Type} (e : α → Word) (s : α → SMExchangeInput)
    {t : ∀ z, SMFlow (s z)} (D : ∀ z, PathData (t z))
    (a : ∀ z, ProcessState (s z)) (u : ∀ z, FlowNode (s z)) (i : ∀ z, Agent (s z)) : Prop where
  process : RoundState.ReadProcess e s a
  node : N e (fun z => RoundState.historyNumber (u z))
  paths : ExchangeTree.Writer.W e (fun z => normalizedPathWord (D z))
  gains : ExchangeTree.Writer.W e (fun z => gainWord ((s z).valuation (i z)) ((a z).setOfGoods (u z).val))

variable {α : Type} {e : α → Word} {s : α → SMExchangeInput} {t : ∀ z, SMFlow (s z)}
    {D : ∀ z, PathData (t z)} {a : ∀ z, ProcessState (s z)} {u : ∀ z, FlowNode (s z)}
    {i : ∀ z, Agent (s z)}

theorem OutcomeTape.pull {β : Type} {view : β → Word}
    (h : OutcomeTape e s D a u i) (f : β → α)
    (hf : ExchangeTree.Writer.W view fun z => e (f z)) :
    OutcomeTape view (fun z => s (f z)) (fun z => D (f z)) (fun z => a (f z))
      (fun z => u (f z)) (fun z => i (f z)) := by
  exact ⟨h.process.pull f hf,h.node.pull f hf,h.paths.pull f hf,h.gains.pull f hf⟩

theorem OutcomeTape.pathList (h : OutcomeTape e s D a u i) :
    ExchangeTree.Writer.W e (fun z => pack (((D z).paths (u z).val).map localPathWord)) := by
  refine (h.paths.field h.node).congr fun z => ?_
  rw [RoundState.historyNumber, ← ExchangeTree.Layout.numbering_val (s z).projection
    (s z).projection.h (u z), normalizedPathWord, fieldAt_tab]
  simp

theorem OutcomeTape.path (h : OutcomeTape e s D a u i)
    (k : ∀ z, PathIndex (D z) (u z).val) (hk : N e (fun z => (k z).val)) :
    ExchangeTree.Writer.W e (fun z => localPathWord (((D z).paths (u z).val).get (k z))) := by
  refine (h.pathList.field hk).congr fun z => ?_
  have hb : (k z).val < (((D z).paths (u z).val).map localPathWord).length := by simp
  rw [fieldAt_pack _ _ hb, List.getElem_map]
  rfl

theorem OutcomeTape.pathGain (h : OutcomeTape e s D a u i)
    (hi : ∀ z, (u z).val.head? = some (i z))
    (k : ∀ z, PathIndex (D z) (u z).val) (hk : N e (fun z => (k z).val)) :
    Q e (fun z => gain ((a z).setOfGoods (u z).val) (((D z).paths (u z).val).get (k z))) := by
  let p := fun z => ((D z).paths (u z).val).get (k z)
  have hFirst : N e (fun z => (p z).first.val) :=
    (((h.path k hk).field (N.const 1)).decode h.process.source.goods).congr fun z => by
      simpa [p,localPathWord,fieldAt_pack] using cappedNat_bits (p z).first.isLt.le
  have hTab : ExchangeTree.Writer.W e (fun z => tab (fun g =>
      ratBits (((s z).valuation (i z)).marginal ((a z).setOfGoods (u z).val) g))) :=
    (h.gains.field (N.const 1)).congr fun z => by simp [gainWord,fieldAt_pack]
  refine (hTab.field hFirst).congr fun z => ?_
  have hm : p z ∈ (D z).paths (u z).val := ((D z).paths (u z).val).get_mem (k z)
  have hLabel : (p z).trail.1 = i z :=
    Option.some.inj (((D z).labels _ _ hm).symm.trans (hi z))
  rw [fieldAt_tab _ (p z).first]
  change ratBits (((s z).valuation (i z)).marginal ((a z).setOfGoods (u z).val) (p z).first) =
    ratBits (gain ((a z).setOfGoods (u z).val) (p z))
  rw [gain, hLabel]

private theorem OutcomeTape.pathProbability (h : OutcomeTape e s D a u i)
    (hi : ∀ z, (u z).val.head? = some (i z))
    (k : ∀ z, PathIndex (D z) (u z).val) (hk : N e (fun z => (k z).val)) :
    Q e (fun z => attemptProbability ((a z).setOfGoods (u z).val)
      (((D z).paths (u z).val).get (k z))) := by
  let p := fun z => ((D z).paths (u z).val).get (k z)
  have hPath := h.path k hk
  have hMass : Q e (fun z => (p z).mass) :=
    (hPath.field (N.const 2)).congr fun z => by simp [p,localPathWord,fieldAt_pack]
  have hBudget : Q e (fun z => (p z).budget) :=
    (hPath.field (N.const 3)).congr fun z => by simp [p,localPathWord,fieldAt_pack]
  exact AttemptWords.probability h.process.source.goods hMass hBudget (h.pathGain hi k hk)

theorem OutcomeTape.probabilities (h : OutcomeTape e s D a u i)
    (hi : ∀ z, (u z).val.head? = some (i z))
    (law : ∀ z, AttemptLaw (D z) (u z).val ((a z).setOfGoods (u z).val))
    (k : ∀ z, Fin (((D z).paths (u z).val).length + 1)) (hk : N e (fun z => (k z).val)) :
    Q e (fun z => (law z).probability (indexOutcome (k z))) := by
  let n := fun z => ((D z).paths (u z).val).length
  have hn : N e n := by simpa [n] using h.pathList.size
  have hsum := Q.sum hn (fun z (j : Fin (n z)) => attemptProbability ((a z).setOfGoods (u z).val)
    (((D z).paths (u z).val).get j))
    ((h.pull Sigma.fst (ask_outer e n)).pathProbability (fun j => hi j.1)
      (fun j => j.2) (ask_inner e n))
  have hBlank : Q e (fun z => (law z).probability none) :=
    ((Q.const 1).sub hsum).congr fun z => (law z).blank_exact.symm
  apply Q.split (hk.eq (N.const 0))
  · let enc := fun z : {z // (k z).val = 0} => e z.val
    exact (hBlank.pull Subtype.val (ExchangeTree.Writer.W.self enc)).congr fun z => by
      have hz : k z.val = 0 := Fin.ext z.property
      rw [hz, indexOutcome, Fin.cases_zero]
  · let enc := fun z : {z // (k z).val ≠ 0} => e z.val
    let j (z : {z // (k z).val ≠ 0}) : Fin (n z.val) :=
      ⟨(k z.val).val - 1,by have hl := (k z.val).isLt; dsimp [n]; omega⟩
    have hj : N enc (fun z => (j z).val) :=
      (hk.pull Subtype.val (ExchangeTree.Writer.W.self enc)).sub (N.const 1)
    refine ((h.pull Subtype.val (ExchangeTree.Writer.W.self enc)).pathProbability
      (fun z => hi z.val) j hj).congr fun z => ?_
    have he : (j z).succ = k z.val := by
      apply Fin.ext
      change (k z.val).val - 1 + 1 = (k z.val).val
      omega
    rw [← he, indexOutcome, Fin.cases_succ, (law z.val).exact]


open Complexity

/-- The exact process state after taking the named outcome. Index zero is the
blank outcome and the successor indices follow the normalized path table. -/
def indexedStep {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (a : ProcessState s) (u : FlowNode s) (k : Fin ((D.paths u.val).length + 1)) : ProcessState s :=
  step a u.val ((indexOutcome k).map (D.paths u.val).get)

private def positiveIndex {n : ℕ} (k : Fin (n + 1)) (hn : k.val ≠ 0) : Fin n :=
  ⟨k.val - 1, by have hlt := k.isLt; omega⟩

private theorem indexOutcome_positive {n : ℕ} (k : Fin (n + 1)) (hn : k.val ≠ 0) :
    indexOutcome k = some (positiveIndex k hn) := by
  have eq : (positiveIndex k hn).succ = k := by
    apply Fin.ext
    change k.val - 1 + 1 = k.val
    omega
  calc
    indexOutcome k = indexOutcome (positiveIndex k hn).succ := congrArg indexOutcome eq.symm
    _ = _ := by simp [indexOutcome]

private theorem indexedStep_zero {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (a : ProcessState s) (u : FlowNode s) (k : Fin ((D.paths u.val).length + 1))
    (zero : k.val = 0) : indexedStep D a u k = step a u.val none := by
  have eq : k = 0 := Fin.ext zero
  rw [eq, indexedStep, indexOutcome, Fin.cases_zero]
  rfl

private theorem indexedStep_positive {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (a : ProcessState s) (u : FlowNode s) (k : Fin ((D.paths u.val).length + 1))
    (positive : k.val ≠ 0) : indexedStep D a u k =
      step a u.val (some ((D.paths u.val).get (positiveIndex k positive))) := by
  rw [indexedStep, indexOutcome_positive k positive]
  rfl

set_option maxHeartbeats 1400000 in
/-- Uniformly read the process state for the specified outcome. -/
theorem OutcomeTape.readNext (h : OutcomeTape e s D a u i)
    (he : ∀ z, Explicit (t z)) (hv : ∀ z, (a z).valid (D z))
    (active : ∀ z, (u z).val ∈ (a z).active) (head : ∀ z, (u z).val.head? = some (i z))
    (k : ∀ z, Fin (((D z).paths (u z).val).length + 1)) (hk : N e (fun z => (k z).val)) :
    RoundState.ReadProcess e s (fun z => indexedStep (D z) (a z) (u z) (k z)) := by
  let nonblank := {z : α // (k z).val ≠ 0}
  let input (z : nonblank) := e z.val
  have inputRead := ExchangeTree.Writer.W.self input
  let j (z : nonblank) := positiveIndex (k z.val) z.property
  have jRead : N input (fun z => (j z).val) :=
    (hk.pull Subtype.val inputRead).sub (N.const 1)
  have tape : OutcomeTape input (fun z => s z.val) (fun z => D z.val) (fun z => a z.val)
      (fun z => u z.val) (fun z => i z.val) :=
    ⟨h.process.pull Subtype.val inputRead, h.node.pull Subtype.val inputRead,
      h.paths.pull Subtype.val inputRead, h.gains.pull Subtype.val inputRead⟩
  let p (z : nonblank) := ((D z.val).paths (u z.val).val).get (j z)
  have childDepth (z : nonblank) (label : Agent (s z.val))
      (endLabel : trailEndpoint (p z).trail = some label) :
      (label :: (u z.val).val).length ≤ (s z.val).projection.h := by
    obtain ⟨hne, depth, mass⟩ := (hv z.val).1 (u z.val).val (active z.val)
    have mem : p z ∈ (D z.val).paths (u z.val).val := List.get_mem _ (j z)
    have child : (p z).child (u z.val).val = some (label :: (u z.val).val) := by
      rw [LocalPath.child, endLabel]
      rfl
    exact ((D z.val).child_live (he z.val) hne depth mass mem child).2.1
  have someRead := tape.process.step_some (fun z => u z.val) tape.node p (tape.path j jRead)
    (tape.pathGain (fun z => head z.val) j jRead) childDepth
  have blankRead := h.process.step_none u h.node
  obtain ⟨test, testFP, testEq⟩ := hk.eq (N.const 0)
  obtain ⟨blank, blankFP, blankEq⟩ := blankRead.state
  obtain ⟨takePath, pathFP, pathEq⟩ := someRead.state
  refine ⟨h.process.source, _, testFP.ite_mem_FP blankFP pathFP, fun z => ?_⟩
  change (if test (e z) then blank (e z) else takePath (e z)) =
    RoundState.processWord (indexedStep (D z) (a z) (u z) (k z))
  by_cases zero : (k z).val = 0
  · rw [ite_eq_left ((testEq z).mpr zero), blankEq, indexedStep_zero _ _ _ _ zero]
  · rw [ite_eq_right (fun hzero => zero ((testEq z).mp hzero)), indexedStep_positive _ _ _ _ zero]
    exact pathEq ⟨z, zero⟩

set_option maxHeartbeats 1400000 in
/-- Evaluate the exact potential and temporary penalty after the named outcome. -/
theorem OutcomeTape.nextScore (h : OutcomeTape e s D a u i)
    (he : ∀ z, Explicit (t z)) (hv : ∀ z, (a z).valid (D z))
    (active : ∀ z, (u z).val ∈ (a z).active) (head : ∀ z, (u z).val.head? = some (i z))
    (k : ∀ z, Fin (((D z).paths (u z).val).length + 1)) (hk : N e (fun z => (k z).val))
    (subtree : ExchangeTree.Writer.W e (fun z => subtreeWord (D z))) :
    Q e (fun z => phi (D z) (indexedStep (D z) (a z) (u z) (k z)) +
      temporary (indexedStep (D z) (a z) (u z) (k z)) (u z).val (i z)) := by
  let next (z : α) := indexedStep (D z) (a z) (u z) (k z)
  have nextRead := h.readNext he hv active head k hk
  have nextValid (z : α) : (next z).valid (D z) := by
    apply step_valid (D z) (he z) (hv z) (active z)
    intro p hp
    obtain ⟨j, _, rfl⟩ := Option.map_eq_some_iff.mp hp
    exact List.get_mem _ j
  have currValue : Q e (fun z => (s z).valuation (i z) ((a z).setOfGoods (u z).val)) :=
    (h.gains.field (N.const 0)).congr (fun z => by simp [gainWord, fieldAt_pack])
  have nextValue : Q e (fun z => (s z).valuation (i z) ((next z).setOfGoods (u z).val)) := by
    apply Q.split (hk.eq (N.const 0))
    · let input (z : {z : α // (k z).val = 0}) := e z.val
      refine (currValue.pull Subtype.val (ExchangeTree.Writer.W.self input)).congr fun z => ?_
      dsimp only [next]
      rw [indexedStep_zero _ _ _ _ z.property]
      rfl
    · let nonblank := {z : α // (k z).val ≠ 0}
      let input (z : nonblank) := e z.val
      have inputRead := ExchangeTree.Writer.W.self input
      let j (z : nonblank) := positiveIndex (k z.val) z.property
      have jRead : N input (fun z => (j z).val) :=
        (hk.pull Subtype.val inputRead).sub (N.const 1)
      have tape : OutcomeTape input (fun z => s z.val) (fun z => D z.val) (fun z => a z.val)
          (fun z => u z.val) (fun z => i z.val) :=
        ⟨h.process.pull Subtype.val inputRead, h.node.pull Subtype.val inputRead,
          h.paths.pull Subtype.val inputRead, h.gains.pull Subtype.val inputRead⟩
      have gained := tape.pathGain (fun z => head z.val) j jRead
      refine ((currValue.pull Subtype.val inputRead).add gained).congr fun z => ?_
      let p := ((D z.val).paths (u z.val).val).get (j z)
      have member : p ∈ (D z.val).paths (u z.val).val := List.get_mem _ (j z)
      have label : p.trail.1 = i z.val := Option.some.inj
        (((D z.val).labels _ _ member).symm.trans (head z.val))
      dsimp only [next]
      rw [indexedStep_positive _ _ _ _ z.property, goods_step_same]
      change _ + gain ((a z.val).setOfGoods (u z.val).val) p =
        (s z.val).valuation (i z.val) (insert p.first ((a z.val).setOfGoods (u z.val).val))
      rw [gain, label, SMValuation.marginal]
      ring
  have charges := nextRead.selectedCharges u h.node
    (fun z r hr => ((nextValid z).1 r.node ((nextValid z).2.2.2 r hr).1).2.1)
  exact (nextRead.evalPotentialFromSubtree D nextValid subtree).add
    (nextRead.temporaryScore u h.node i nextValue charges)


end SantaClaus.Submodular.RoundOutcome
