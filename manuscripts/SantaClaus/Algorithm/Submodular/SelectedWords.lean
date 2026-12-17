import SantaClaus.Algorithm.Submodular.RoundStateWords
import SantaClaus.Algorithm.TrailRead

/-! Read the live history and its already charged bundle from the process tape. -/
noncomputable section
open scoped Classical

namespace SantaClaus.Submodular.RoundState
open ExchangeTree.Writer

variable {α : Type} {e : α → Word} {s : α → SMExchangeInput}
  {a : ∀ z, ProcessState (s z)}

-- uses: ReadProcess.remaining RouteWords.test
theorem ReadProcess.hasWork (h : ReadProcess e s a) :
    P e (fun z => ∃ u : FlowNode (s z), 0 < (a z).remaining u.val) := by
  let n := fun z => historyCount (s z)
  let node (j : Index n) := historyAt (s j.1) j.2
  have hn : N (ask e n) (fun j => historyNumber (node j)) := by
    refine (ask_inner e n).congr (fun j => ?_)
    rw [show historyNumber (node j) =
      ExchangeTree.Layout.number (s j.1).projection (node j).val from rfl,
      ← ExchangeTree.Layout.numbering_val]
    simp [node, historyAt]
  have hCount := (h.pull Sigma.fst (ask_outer e n)).remaining node hn
  have test := ExchangeTree.RouteWords.test h.source.count
    (fun z j => 0 < (a z).remaining (historyAt (s z) j).val) ((N.const 0).lt hCount)
  refine test.congr (fun z => ?_)
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨historyAt (s z) j, hj⟩
  · rintro ⟨u, hu⟩
    refine ⟨ExchangeTree.Layout.numbering (s z).projection (s z).projection.h u, ?_⟩
    simpa [historyAt] using hu

theorem ReadProcess.labelAt (h : ReadProcess e s a) (u : ∀ z, FlowNode (s z))
    (hu : N e fun z => historyNumber (u z)) (i : ∀ z, Agent (s z))
    (hHead : ∀ z, (u z).val.head? = some (i z)) :
    N e (fun z => (i z).val) := by
  refine ((hu.sub (N.const 1)).mod h.source.agents).congr (fun z => ?_)
  have hh := hHead z
  cases huz : (u z).val with
  | nil => simp [huz] at hh
  | cons label tail =>
    have hl : label = i z := by simpa [huz] using hh
    subst label
    simp [historyNumber, huz, ExchangeTree.Layout.number, Nat.add_mod, Nat.mod_eq_of_lt (i z).isLt]

private abbrev entries (a : ∀ z, ProcessState (s z)) (z : α) : ℕ := (a z).recorded.length

private abbrev entry (a : ∀ z, ProcessState (s z)) (j : Index (entries a)) : RecordedPath (s j.1) :=
  (a j.1).recorded.get j.2

private theorem ReadProcess.readEntry (h : ReadProcess e s a) :
    ExchangeTree.Writer.W (ask e (entries a)) (fun j => recordWord (entry a j)) :=
  BatchWords.atIndex (l := fun j : Index (entries a) => (a j.1).recorded)
    (code := fun _ => recordWord) (h.records.pull Sigma.fst (ask_outer e (entries a)))
    (fun j => j.2) (ask_inner e (entries a))

private theorem ReadProcess.sameNode (h : ReadProcess e s a) (u : ∀ z, FlowNode (s z))
    (hu : N e fun z => historyNumber (u z))
    (hNodes : ∀ z r, r ∈ (a z).recorded → r.node.length ≤ (s z).projection.h) :
    P (ask e (entries a)) (fun j => (entry a j).node = (u j.1).val) := by
  let p := ask_outer e (entries a)
  let v (j : Index (entries a)) : FlowNode (s j.1) :=
    ⟨(entry a j).node, hNodes j.1 _ (List.get_mem _ _)⟩
  have hw : ExchangeTree.Writer.W (ask e (entries a)) (fun j => natBits (historyNumber (v j))) :=
    (h.readEntry.field (N.const 0)).congr (fun j => by simp [recordWord, historyNumber, v, fieldAt_pack])
  have hn : N (ask e (entries a)) (fun j => historyNumber (v j)) := by
    refine (hw.decode (h.source.count.pull Sigma.fst p)).congr (fun j => cappedNat_bits ?_)
    rw [historyNumber, ← ExchangeTree.Layout.numbering_val]
    exact ((ExchangeTree.Layout.numbering _ _ (v j)).isLt).le
  refine (hn.eq (hu.pull Sigma.fst p)).congr (fun j => ?_)
  change historyNumber (v j) = historyNumber (u j.1) ↔ (v j).val = (u j.1).val
  rw [historyNumber, historyNumber, ← ExchangeTree.Layout.numbering_val, ← ExchangeTree.Layout.numbering_val]
  constructor
  · intro he
    exact congrArg Subtype.val ((ExchangeTree.Layout.numbering _ _).injective (Fin.ext he))
  · intro he
    exact congrArg (fun w => (ExchangeTree.Layout.numbering _ _ w).val) (Subtype.ext he)

private theorem ReadProcess.firstGood (h : ReadProcess e s a) :
    N (ask e (entries a)) (fun j => (entry a j).path.first.val) := by
  let p := ask_outer e (entries a)
  have hw : ExchangeTree.Writer.W (ask e (entries a)) (fun j => natBits (entry a j).path.first.val) :=
    ((h.readEntry.field (N.const 1)).field (N.const 1)).congr
      (fun j => by simp [recordWord, localPathWord, fieldAt_pack])
  exact (hw.decode (h.source.goods.pull Sigma.fst p)).congr
    (fun j => cappedNat_bits (entry a j).path.first.isLt.le)

private theorem ReadProcess.readCharge (h : ReadProcess e s a) :
    Q (ask e (entries a)) (fun j => (entry a j).charge) :=
  (h.readEntry.field (N.const 2)).congr (fun j => by simp [recordWord, fieldAt_pack])

private theorem selected_membership (u : ∀ z, FlowNode (s z)) (z : α) (g : Good (s z)) :
    (∃ j : Fin (entries a z), (entry a ⟨z,j⟩).node = (u z).val ∧ (entry a ⟨z,j⟩).path.first = g) ↔
      g ∈ (a z).setOfGoods (u z).val := by
  simp only [ProcessState.setOfGoods, List.mem_toFinset, List.mem_map,
    ProcessState.selected, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, hg⟩
    exact ⟨entry a ⟨z,j⟩, ⟨List.get_mem _ _, hj⟩, hg⟩
  · rintro ⟨r, ⟨hr, hj⟩, hg⟩
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨j, hj, hg⟩

-- uses: ReadProcess.records BatchWords.atIndex RouteWords.test
theorem ReadProcess.selectedMask (h : ReadProcess e s a) (u : ∀ z, FlowNode (s z))
    (hu : N e fun z => historyNumber (u z))
    (hNodes : ∀ z r, r ∈ (a z).recorded → r.node.length ≤ (s z).projection.h) :
    ExchangeTree.Writer.W e (fun z => setBitsSC ((a z).setOfGoods (u z).val)) := by
  let m := fun z => (s z).projection.I.m
  let p := ask_outer e m
  let hGood := h.pull Sigma.fst p
  let rows := fun j : Index m => (a j.1).recorded
  let count := fun j : Index m => (rows j).length
  have hn : N (ask e m) count := BatchWords.size (l := rows) (code := fun _ => recordWord) hGood.records
  have hFirst : P (ask (ask e m) count) (fun j : Index count =>
      ((rows j.1).get j.2).path.first = j.1.2) :=
    (hGood.firstGood.eq ((ask_inner e m).pull Sigma.fst (ask_outer (ask e m) count))).congr
      (fun _ => Fin.val_inj)
  have hNode := hGood.sameNode (fun j => u j.1) (hu.pull Sigma.fst p)
    (fun j => hNodes j.1)
  have hMem : P (ask e m) (fun j : Index m => j.2 ∈ (a j.1).setOfGoods (u j.1).val) :=
    (ExchangeTree.RouteWords.test hn (fun j k =>
      ((rows j).get k).node = (u j.1).val ∧ ((rows j).get k).path.first = j.2)
      (hNode.and hFirst)).congr (fun j => selected_membership u j.1 j.2)
  have yes : ExchangeTree.Writer.W (ask e m) (fun _ => [true]) :=
    ⟨_, Complexity.constFn_mem_FP _, fun _ => rfl⟩
  have no : ExchangeTree.Writer.W (ask e m) (fun _ => [false]) :=
    ⟨_, Complexity.constFn_mem_FP _, fun _ => rfl⟩
  exact ExchangeTree.Writer.W.table h.source.goods
    (fun z g => [decide (g ∈ (a z).setOfGoods (u z).val)])
    ((ForestWords.choice hMem yes no).congr (fun j => by
      by_cases hm : j.2 ∈ (a j.1).setOfGoods (u j.1).val <;> simp [hm]))

-- uses: ReadProcess.records BatchWords.atIndex ForestWords.gather
theorem ReadProcess.selectedCharges (h : ReadProcess e s a) (u : ∀ z, FlowNode (s z))
    (hu : N e fun z => historyNumber (u z))
    (hNodes : ∀ z r, r ∈ (a z).recorded → r.node.length ≤ (s z).projection.h) :
    ExchangeTree.Writer.W e (fun z => pack (((a z).selected (u z).val).map (fun r => ratBits r.charge))) := by
  have hn : N e (entries a) := BatchWords.size (l := fun z => (a z).recorded)
    (code := fun _ => recordWord) h.records
  let chunk (z : α) (r : RecordedPath (s z)) :=
    if r.node = (u z).val then frame (ratBits r.charge) else []
  have hChunks := ForestWords.choice (h.sameNode u hu hNodes) (ForestWords.framed h.readCharge)
    (ForestWords.empty (ask e (entries a)))
  refine (ForestWords.gather hn (fun z j => chunk z (entry a ⟨z,j⟩)) hChunks).congr (fun z => ?_)
  change (List.ofFn (chunk z ∘ (a z).recorded.get)).flatten = _
  rw [← List.map_ofFn, List.ofFn_get]
  unfold ProcessState.selected pack
  generalize (a z).recorded = rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases hNode : r.node = (u z).val <;> simp [chunk, hNode, ih]

-- uses: ReadProcess.selectedCharges BatchWords.sum BatchWords.atIndex
theorem ReadProcess.selectedValue (h : ReadProcess e s a) (u : ∀ z, FlowNode (s z))
    (hu : N e fun z => historyNumber (u z))
    (hNodes : ∀ z r, r ∈ (a z).recorded → r.node.length ≤ (s z).projection.h) :
    Q e (fun z => (((a z).selected (u z).val).map RecordedPath.charge).sum) := by
  let rows := fun z => (a z).selected (u z).val
  let n := fun z => (rows z).length
  have hw := h.selectedCharges u hu hNodes
  exact BatchWords.sum (l := rows) (code := fun _ r => ratBits r.charge) hw
    (fun _ r => r.charge)
    (BatchWords.atIndex (l := fun j : Index n => rows j.1) (code := fun _ r => ratBits r.charge)
      (hw.pull Sigma.fst (ask_outer e n)) (fun j => j.2) (ask_inner e n))

private theorem zeroPadding {n : α → ℕ} (hn : N e n) :
    ExchangeTree.Writer.W e (fun z => List.replicate (n z) false) := by
  obtain ⟨f, hf, he⟩ := hn
  exact ⟨_, hf.replicate_mem_FP false, fun z => by rw [he]⟩

-- uses: ReadProcess.remaining ForestWords.framed ForestWords.append
theorem ReadProcess.temporaryPacket (h : ReadProcess e s a) (u : ∀ z, FlowNode (s z))
    (hu : N e fun z => historyNumber (u z)) (i : ∀ z, Agent (s z))
    (hValue : Q e (fun z => (s z).valuation (i z) ((a z).setOfGoods (u z).val)))
    (hCharges : ExchangeTree.Writer.W e (fun z =>
      pack (((a z).selected (u z).val).map (fun r => ratBits r.charge)))) :
    ExchangeTree.Writer.W e (fun z => AttemptWords.temporaryWord (a z) (u z).val (i z)) :=
  ForestWords.append (ForestWords.framed (zeroPadding h.source.loss))
    (ForestWords.append (ForestWords.framed (zeroPadding h.source.goods))
      (ForestWords.append (ForestWords.framed (zeroPadding (h.remaining u hu)))
        (hValue.pair hCharges)))

-- uses: ReadProcess.temporaryPacket AttemptWords.evalTemporary
theorem ReadProcess.temporaryScore (h : ReadProcess e s a) (u : ∀ z, FlowNode (s z))
    (hu : N e fun z => historyNumber (u z)) (i : ∀ z, Agent (s z))
    (hValue : Q e (fun z => (s z).valuation (i z) ((a z).setOfGoods (u z).val)))
    (hCharges : ExchangeTree.Writer.W e (fun z =>
      pack (((a z).selected (u z).val).map (fun r => ratBits r.charge)))) :
    Q e (fun z => temporary (a z) (u z).val (i z)) := by
  obtain ⟨write, hWrite, encodes⟩ := h.temporaryPacket u hu i hValue hCharges
  obtain ⟨eval, hEval, evaluates⟩ := AttemptWords.evalTemporary
  exact ⟨eval ∘ write, Complexity.mem_FP_comp hWrite hEval, fun z => by
    rw [Function.comp_apply, encodes, evaluates]⟩

-- uses: ReadProcess.selectWorking ReadProcess.labelAt
theorem ReadProcess.selectActive (h : ReadProcess e s a)
    {t : ∀ z, SMFlow (s z)} {D : ∀ z, PathData (t z)}
    (hValid : ∀ z, (a z).valid (D z))
    (hWork : ∀ z, ∃ u : FlowNode (s z), 0 < (a z).remaining u.val) :
    ∃ (u : ∀ z, FlowNode (s z)) (i : ∀ z, Agent (s z)),
      N e (fun z => historyNumber (u z)) ∧ N e (fun z => (i z).val) ∧
      ∀ z, (u z).val ∈ (a z).active ∧ 0 < (a z).remaining (u z).val ∧
        (u z).val.head? = some (i z) := by
  obtain ⟨u, hu, hp⟩ := h.selectWorking hWork
  have active (z : α) : (u z).val ∈ (a z).active := by
    by_contra hnot
    exact (hp z).ne' (((hValid z).2.2.1 (u z).val).2 hnot)
  have head (z : α) : ∃ i : Agent (s z), (u z).val.head? = some i := by
    cases he : (u z).val.head? with
    | none => exact (((hValid z).1 (u z).val (active z)).1 (List.head?_eq_none_iff.mp he)).elim
    | some i => exact ⟨i, rfl⟩
  choose i hi using head
  exact ⟨u, i, hu, h.labelAt u hu i hi, fun z => ⟨active z, hp z, hi z⟩⟩

-- uses: ReadProcess.setRemaining
theorem ReadProcess.cancel (h : ReadProcess e s a) (u : ∀ z, FlowNode (s z))
    (hu : N e fun z => historyNumber (u z)) :
    ReadProcess e s (fun z => Submodular.cancel (a z) (u z).val) := by
  exact h.setRemaining u hu (fun _ => 0) (N.const 0)

end SantaClaus.Submodular.RoundState
