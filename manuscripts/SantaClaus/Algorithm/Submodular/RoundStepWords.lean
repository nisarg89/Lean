import SantaClaus.Algorithm.Submodular.RoundStateWords
import SantaClaus.Algorithm.TrailRead

/-! Exact word transitions for one attempt in the adaptive activation loop. -/
noncomputable section
open scoped Classical
namespace SantaClaus.Submodular.RoundState
open ExchangeTree.Writer Complexity

variable {α : Type} {e : α → Word} {s : α → SMExchangeInput} {a : ∀ z, ProcessState (s z)}


private theorem read_endpoint
    (source : ExchangeTree.Writer.Source e (fun z => (s z).projection))
    (p : ∀ z, LocalPath (s z))
    (hp : ExchangeTree.Writer.W e (fun z => localPathWord (p z))) :
    N e (fun z => (trailEndpoint (p z).trail).elim 0 (fun i => i.val + 1)) := by
  let trail (z : α) := (p z).trail
  have trailWord : ExchangeTree.Writer.W e (fun z => trailBits (s z).projection (trail z)) :=
    (hp.field (N.const 0)).congr (fun z => by simp [localPathWord, fieldAt_pack, trail])
  let count (z : α) := (trail z).2.length
  have countRead : N e count := BatchWords.path_length trailWord
  have nonempty (z : α) : (trail z).2 ≠ [] := by
    intro h
    have first := (p z).first_eq
    change (trail z).2.head? = some (p z).first at first
    simp [h] at first
  let lastIndex (z : α) : Fin (count z) :=
    ⟨count z - 1, Nat.sub_lt (List.length_pos_iff.mpr (nonempty z)) (by decide)⟩
  let last (z : α) := (trail z).2.get (lastIndex z)
  have lastRead : N e (fun z => (last z).val) :=
    BatchWords.get_good source trailWord lastIndex (countRead.sub (N.const 1))
  refine (source.owner (g := last) lastRead).congr fun z => ?_
  have getlast : (p z).trail.2.getLast? = some (last z) := by
    change (trail z).2.getLast? = some (last z)
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (lastIndex z).isLt]
    rfl
  simp only [trailEndpoint, getlast]

/-- A blank attempt consumes one attempt at its current node. -/
theorem ReadProcess.step_none (h : ReadProcess e s a) (u : ∀ z, FlowNode (s z))
    (hu : N e (fun z => historyNumber (u z))) :
    ReadProcess e s (fun z => step (a z) (u z).val none) := by
  exact h.setRemaining u hu (fun z => (a z).remaining (u z).val - 1)
    ((h.remaining u hu).sub (N.const 1))

set_option maxHeartbeats 1200000 in
/-- A successful attempt consumes one attempt, appends its actual charge,
and activates its endpoint history when that endpoint introduces a new label. -/
theorem ReadProcess.step_some (h : ReadProcess e s a) (u : ∀ z, FlowNode (s z))
    (hu : N e (fun z => historyNumber (u z))) (p : ∀ z, LocalPath (s z))
    (hp : ExchangeTree.Writer.W e (fun z => localPathWord (p z)))
    (charge : Q e (fun z => gain ((a z).setOfGoods (u z).val) (p z)))
    (childDepth : ∀ z i, trailEndpoint (p z).trail = some i →
      (i :: (u z).val).length ≤ (s z).projection.h) :
    ReadProcess e s (fun z => step (a z) (u z).val (some (p z))) := by
  let next (z : α) : ProcessState (s z) :=
    { a z with remaining := Function.update (a z).remaining (u z).val ((a z).remaining (u z).val - 1) }
  have nextRead : ReadProcess e s next :=
    h.setRemaining u hu (fun z => (a z).remaining (u z).val - 1) ((h.remaining u hu).sub (N.const 1))
  let record (z : α) : RecordedPath (s z) := ⟨(u z).val, p z, gain ((a z).setOfGoods (u z).val) (p z)⟩
  have recordRead : ExchangeTree.Writer.W e (fun z => recordWord (record z)) :=
    (ForestWords.append (ForestWords.framed hu.bits)
      (ForestWords.append (ForestWords.framed hp) (ForestWords.framed charge))).congr
      (fun _ => by simp [record, recordWord, historyNumber, pack])
  let logged (z : α) : ProcessState (s z) := { next z with recorded := (a z).recorded ++ [record z] }
  have logRead : ReadProcess e s logged := nextRead.appendRecord record recordRead
  let hasChild (z : α) := trailEndpoint (p z).trail ≠ none
  have endpoint := read_endpoint h.source p hp
  have test : P e hasChild := by
    refine ((endpoint.eq (N.const 0)).not).congr fun z => ?_
    cases endpointEq : trailEndpoint (p z).trail <;> simp [hasChild, endpointEq]
  let linked := { z // hasChild z }
  let linkInput (b : linked) := e b.val
  have linkRead : ExchangeTree.Writer.W linkInput (fun b => e b.val) :=
    ExchangeTree.Writer.W.self linkInput
  have existsLabel (b : linked) : ∃ i, trailEndpoint (p b.val).trail = some i := by
    cases eq : trailEndpoint (p b.val).trail with
    | none => exact (b.property eq).elim
    | some i => exact ⟨i,rfl⟩
  choose label endLabel using existsLabel
  have readLabel : N linkInput (fun b => (label b).val) := by
    refine ((endpoint.pull Subtype.val linkRead).sub (N.const 1)).congr fun b => ?_
    simp [endLabel b]
  let child (b : linked) : FlowNode (s b.val) :=
    ⟨label b :: (u b.val).val, childDepth b.val (label b) (endLabel b)⟩
  have childRead : N linkInput (fun b => historyNumber (child b)) :=
    ((((hu.pull Subtype.val linkRead).mul (h.source.agents.pull Subtype.val linkRead)).add
      readLabel).add (N.const 1)).congr (fun _ => rfl)
  have hChild := (logRead.pull Subtype.val linkRead).activate child childRead label readLabel (fun _ => rfl)
  have linkedRead : ExchangeTree.Writer.W linkInput
      (fun b => processWord (step (a b.val) (u b.val).val (some (p b.val)))) :=
    hChild.state.congr (fun b => by simp [step, LocalPath.child, endLabel b, next, logged, record, child])
  obtain ⟨decision, decisionFP, decides⟩ := test
  obtain ⟨yes, yesFP, yesEq⟩ := linkedRead
  obtain ⟨no, noFP, noEq⟩ := logRead.state
  refine ⟨h.source, _, decisionFP.ite_mem_FP yesFP noFP, fun z => ?_⟩
  change (if decision (e z) then yes (e z) else no (e z)) = _
  by_cases hz : hasChild z
  · rw [ite_eq_left ((decides z).mpr hz)]
    exact yesEq ⟨z, hz⟩
  · rw [ite_eq_right (fun hd => hz ((decides z).mp hd)), noEq]
    have hEnd : trailEndpoint (p z).trail = none := Classical.not_not.mp hz
    simp [step, LocalPath.child, hEnd, logged, next, record]

end SantaClaus.Submodular.RoundState
