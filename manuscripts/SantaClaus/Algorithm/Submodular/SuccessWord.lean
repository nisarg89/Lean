import SantaClaus.Algorithm.Submodular.PotentialBits
import SantaClaus.Algorithm.Submodular.RoundStateWords
import SantaClaus.Algorithm.TrailRead

/-! Project the checked process tape to the public successful rounding reply. -/
noncomputable section
open scoped Classical

namespace SantaClaus.Submodular.RoundState

open ExchangeTree.Writer

variable {α : Type} {e : α → Word} {s : α → SMExchangeInput}
  {a : ∀ z, ProcessState (s z)}

private theorem read_reply_labels (h : ReadProcess e s a) :
    ExchangeTree.Writer.W e (fun z => setBitsSC (a z).labels) := by
  let n := fun z => (s z).projection.I.n
  let p := ask_outer e n
  have hmem : P (ask e n) (fun z : Index n => z.2 ∈ (a z.1).labels) :=
    (h.pull Sigma.fst p).label (fun z => z.2) (ask_inner e n)
  have yes : ExchangeTree.Writer.W (ask e n) (fun _ => [true]) :=
    ⟨_, Complexity.constFn_mem_FP _, fun _ => rfl⟩
  have no : ExchangeTree.Writer.W (ask e n) (fun _ => [false]) :=
    ⟨_, Complexity.constFn_mem_FP _, fun _ => rfl⟩
  exact ExchangeTree.Writer.W.table h.source.agents (fun z i => [decide (i ∈ (a z).labels)])
    ((ForestWords.choice hmem yes no).congr fun z => by
      by_cases hm : z.2 ∈ (a z.1).labels <;> simp [hm])

private def replyRecord {s : SMExchangeInput} (p : RecordedPath s) : Word :=
  pack [trailBits s.projection p.path.trail, ratBits p.charge]

private theorem read_reply_records (h : ReadProcess e s a) :
    ExchangeTree.Writer.W e (fun z => pack ((a z).recorded.map replyRecord)) := by
  let records := fun z => (a z).recorded
  let n := fun z => (records z).length
  have hn : N e n := BatchWords.size (l := records) (code := fun _ => recordWord) h.records
  let p := ask_outer e n
  let k := ask_inner e n
  let r (z : Index n) := (records z.1).get z.2
  have hr : ExchangeTree.Writer.W (ask e n) (fun z => recordWord (r z)) :=
    BatchWords.atIndex (l := fun z : Index n => records z.1) (code := fun _ => recordWord)
      (h.records.pull Sigma.fst p) (fun z => z.2) k
  have hTrail : ExchangeTree.Writer.W (ask e n) (fun z => trailBits (s z.1).projection (r z).path.trail) :=
    ((hr.field (N.const 1)).field (N.const 0)).congr
      (fun z => by simp [recordWord, localPathWord, fieldAt_pack])
  have hCharge : Q (ask e n) (fun z => (r z).charge) :=
    (hr.field (N.const 2)).congr (fun z => by simp [recordWord, fieldAt_pack])
  have hTable := ExchangeTree.Writer.W.table hn
    (fun z k => replyRecord ((records z).get k)) (hTrail.pair hCharge)
  refine hTable.congr (fun z => ?_)
  change pack (List.ofFn (replyRecord ∘ (records z).get)) = _
  rw [← List.map_ofFn, List.ofFn_get]

-- uses: RoundState.ReadProcess.label RoundState.ReadProcess.records BatchWords.atIndex
theorem read_success_reply
    {t : ∀ z, SMFlow (s z)} {D : ∀ z, PathData (t z)} {r : ∀ z, RootChoice (D z)}
    (fin : ∀ z, Finished (r z))
    (h : ReadProcess e s (fun z => (fin z).state))
    (hInitial : ExchangeTree.Writer.W e (fun z => pack ((r z).initial.map (trailBits (s z).projection))))
    (hEnds : ExchangeTree.Writer.W e (fun z => setBitsSC (r z).endpoints)) :
    ExchangeTree.Writer.W e (fun z =>
      RoundReply.word (Sum.inr ⟨D z, r z, fin z⟩ : RoundReply (t z))) := by
  have tag : ExchangeTree.Writer.W e (fun _ => [true]) := ⟨_, Complexity.constFn_mem_FP _, fun _ => rfl⟩
  let framed := @ForestWords.framed α e
  have hReply := ForestWords.append (framed tag) (ForestWords.append (framed hInitial)
    (ForestWords.append (framed hEnds) (ForestWords.append (framed (read_reply_labels h))
      (framed (read_reply_records h)))))
  refine hReply.congr (fun z => ?_)
  have hRecord : @replyRecord (s z) = (fun p =>
      frame (trailBits (s z).projection p.path.trail) ++ frame (ratBits p.charge)) := by
    funext p
    simp [replyRecord, pack]
  simp [RoundReply.word, pack, hRecord]

end SantaClaus.Submodular.RoundState
