import SantaClaus.Algorithm.Submodular.AttemptWords
import SantaClaus.Algorithm.Submodular.PathWords
import SantaClaus.Algorithm.TableMin

noncomputable section
namespace SantaClaus.Submodular.RoundState
open scoped Classical
open ExchangeTree.Writer

def recordWord {s : SMExchangeInput} (r : RecordedPath s) : Word :=
  pack [natBits (ExchangeTree.Layout.number s.projection r.node),
    localPathWord r.path, ratBits r.charge]

def processWord {s : SMExchangeInput} (a : ProcessState s) : Word :=
  let u := fun j => ((ExchangeTree.Layout.numbering s.projection s.projection.h).symm j).val
  pack [tab (fun j => List.replicate (if u j ∈ a.active then 1 else 0) false),
    tab (fun j => List.replicate (a.remaining (u j)) false),
    tab (fun i => List.replicate (if i ∈ a.labels then 1 else 0) false),
    pack (a.recorded.map recordWord)]

structure ReadProcess {α : Type} (e : α → Word) (s : α → SMExchangeInput)
    (a : ∀ z, ProcessState (s z)) : Prop where
  source : ExchangeTree.Writer.Source e (fun z => (s z).projection)
  state : ExchangeTree.Writer.W e (fun z => processWord (a z))

variable {α : Type} {e : α → Word} {s : α → SMExchangeInput} {a : ∀ z, ProcessState (s z)}

private theorem read_history_field
    (u : ∀ z, FlowNode (s z))
    (hu : N e (fun z => ExchangeTree.Layout.number (s z).projection (u z).val))
    (f : ∀ z, Fin (ExchangeTree.Layout.count (s z).projection.I.n (s z).projection.h) → Word)
    (hw : ExchangeTree.Writer.W e (fun z => tab (f z))) :
    ExchangeTree.Writer.W e (fun z => f z (ExchangeTree.Layout.numbering _ _ (u z))) :=
  (hw.field hu).congr fun z => by
    rw [← ExchangeTree.Layout.numbering_val (s z).projection (s z).projection.h (u z),
      fieldAt_tab]

theorem ReadProcess.remaining (h : ReadProcess e s a) (u : ∀ z, FlowNode (s z))
    (hu : N e (fun z => ExchangeTree.Layout.number (s z).projection (u z).val)) :
    N e (fun z => (a z).remaining (u z).val) := by
  let f := fun z j => List.replicate ((a z).remaining
    (((ExchangeTree.Layout.numbering (s z).projection (s z).projection.h).symm j).val)) false
  have hw : ExchangeTree.Writer.W e (fun z => tab (f z)) :=
    (h.state.field (N.const 1)).congr (fun z => by simp [processWord,f,fieldAt_pack])
  exact ((read_history_field u hu f hw).length).congr (fun z => by simp [f])

theorem ReadProcess.active (h : ReadProcess e s a) (u : ∀ z, FlowNode (s z))
    (hu : N e (fun z => ExchangeTree.Layout.number (s z).projection (u z).val)) :
    P e (fun z => (u z).val ∈ (a z).active) := by
  let f := fun z j => List.replicate
    (if ((ExchangeTree.Layout.numbering (s z).projection (s z).projection.h).symm j).val
      ∈ (a z).active then 1 else 0) false
  have hw : ExchangeTree.Writer.W e (fun z => tab (f z)) :=
    (h.state.field (N.const 0)).congr (fun z => by simp [processWord,f,fieldAt_pack])
  have hRead : N e (fun z => if (u z).val ∈ (a z).active then 1 else 0) :=
    ((read_history_field u hu f hw).length).congr (fun z => by simp [f])
  exact (hRead.eq (N.const 1)).congr (fun z => by split <;> simp_all)

theorem ReadProcess.label (h : ReadProcess e s a) (i : ∀ z, Agent (s z))
    (hi : N e (fun z => (i z).val)) : P e (fun z => i z ∈ (a z).labels) := by
  let f := fun z (j : Agent (s z)) => List.replicate (if j ∈ (a z).labels then 1 else 0) false
  have hw : ExchangeTree.Writer.W e (fun z => tab (f z)) :=
    (h.state.field (N.const 2)).congr (fun z => by simp [processWord,f,fieldAt_pack])
  have hRead : N e (fun z => if i z ∈ (a z).labels then 1 else 0) :=
    ((hw.field hi).length).congr (fun z => by simp [fieldAt_tab _ (i z),f])
  exact (hRead.eq (N.const 1)).congr (fun z => by split <;> simp_all)

theorem ReadProcess.records (h : ReadProcess e s a) :
    ExchangeTree.Writer.W e (fun z => pack ((a z).recorded.map recordWord)) := by
  exact (h.state.field (N.const 3)).congr (fun z => by simp [processWord,fieldAt_pack])

abbrev historyCount (s : SMExchangeInput) := ExchangeTree.Layout.count s.projection.I.n s.projection.h

def historyAt (s : SMExchangeInput) (k : Fin (historyCount s)) : FlowNode s :=
  (ExchangeTree.Layout.numbering s.projection s.projection.h).symm k

def historyNumber {s : SMExchangeInput} (u : FlowNode s) : ℕ :=
  ExchangeTree.Layout.number s.projection u.val

private theorem unary_word {α : Type} {e : α → Word} {n : α → ℕ} (h : N e n) :
    ExchangeTree.Writer.W e (fun a => List.replicate (n a) false) := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨_,hf.replicate_mem_FP false,fun z => by rw [he]⟩

theorem ReadProcess.pull {β : Type} {t : β → Word} (h : ReadProcess e s a) (f : β → α)
    (hf : ExchangeTree.Writer.W t fun z => e (f z)) :
    ReadProcess t (fun z => s (f z)) (fun z => a (f z)) := by
  exact ⟨h.source.pull f hf,h.state.pull f hf⟩

theorem ReadProcess.assemble
    (h : ExchangeTree.Writer.Source e (fun z => (s z).projection))
    (ha : P (ask e (fun z => historyCount (s z))) fun j => (historyAt (s j.1) j.2).val ∈ (a j.1).active)
    (hr : N (ask e (fun z => historyCount (s z))) fun j => (a j.1).remaining (historyAt (s j.1) j.2).val)
    (hl : P (ask e (fun z => (s z).projection.I.n)) fun j => j.2 ∈ (a j.1).labels)
    (hp : ExchangeTree.Writer.W e fun z => pack ((a z).recorded.map recordWord)) :
    ReadProcess e s a := by
  have active := ExchangeTree.Writer.W.table h.count
    (fun z j => List.replicate (if (historyAt (s z) j).val ∈ (a z).active then 1 else 0) false)
    (unary_word ha.indicator)
  have remaining := ExchangeTree.Writer.W.table h.count
    (fun z j => List.replicate ((a z).remaining (historyAt (s z) j).val) false) (unary_word hr)
  have labels := ExchangeTree.Writer.W.table h.agents
    (fun z j => List.replicate (if j ∈ (a z).labels then 1 else 0) false)
    (unary_word hl.indicator)
  refine ⟨h, ?_⟩
  have packed := ForestWords.append (ForestWords.framed active)
    (ForestWords.append (ForestWords.framed remaining)
      (ForestWords.append (ForestWords.framed labels) (ForestWords.framed hp)))
  refine packed.congr fun z => ?_
  simp [processWord, historyAt, pack]
  apply congrArg frame
  apply congrArg tab
  funext j
  by_cases hj : ((ExchangeTree.Layout.numbering (s z).projection (s z).projection.h).symm j).val
      ∈ (a z).active <;> simp [hj]

private theorem historyNumber_at (s : SMExchangeInput) (j : Fin (historyCount s)) :
    historyNumber (historyAt s j) = j.val := by
  rw [historyNumber, ← ExchangeTree.Layout.numbering_val]
  simp [historyAt]

private theorem historyNumber_inj {s : SMExchangeInput} {u v : FlowNode s} :
    historyNumber u = historyNumber v ↔ u.val = v.val := by
  rw [historyNumber, historyNumber, ← ExchangeTree.Layout.numbering_val, ← ExchangeTree.Layout.numbering_val]
  exact ⟨fun h => congrArg Subtype.val ((ExchangeTree.Layout.numbering _ _).injective (Fin.ext h)),
    fun h => congrArg Fin.val (congrArg _ (Subtype.ext h))⟩

theorem ReadProcess.setRemaining (h : ReadProcess e s a) (u : ∀ z, FlowNode (s z))
    (hu : N e fun z => historyNumber (u z)) (k : α → ℕ) (hk : N e k) :
    ReadProcess e s (fun z => { a z with remaining := Function.update (a z).remaining (u z).val (k z) }) := by
  let n := fun z => historyCount (s z)
  let m := fun z => (s z).projection.I.n
  let q := fun j : Index n => historyAt (s j.1) j.2
  have hIdx : N (ask e n) (fun j : Index n => historyNumber (q j)) :=
    (ask_inner e n).congr fun j => (historyNumber_at (s j.1) j.2).symm
  have hState := h.pull Sigma.fst (ask_outer e n)
  have hOld := hState.remaining q hIdx
  have hEq : P (ask e n) (fun j : Index n => (q j).val = (u j.1).val) :=
    (hIdx.eq (hu.pull Sigma.fst (ask_outer e n))).congr fun _ => historyNumber_inj
  have hNew := (hEq.selectNat (hk.pull Sigma.fst (ask_outer e n)) hOld).congr
    (m := fun j : Index n => Function.update (a j.1).remaining (u j.1).val (k j.1) (q j).val)
    (fun j => by by_cases he : (q j).val = (u j.1).val <;> simp [Function.update,he])
  exact ReadProcess.assemble h.source (hState.active q hIdx) hNew
    ((h.pull Sigma.fst (ask_outer e m)).label (fun j : Index m => j.2) (ask_inner e m))
    h.records

theorem ReadProcess.appendRecord (h : ReadProcess e s a) (r : ∀ z, RecordedPath (s z))
    (hr : ExchangeTree.Writer.W e fun z => recordWord (r z)) :
    ReadProcess e s (fun z => { a z with recorded := (a z).recorded ++ [r z] }) := by
  let n := fun z => historyCount (s z)
  let m := fun z => (s z).projection.I.n
  let q := fun j : Index n => historyAt (s j.1) j.2
  have hIdx : N (ask e n) (fun j : Index n => historyNumber (q j)) :=
    (ask_inner e n).congr fun j => (historyNumber_at (s j.1) j.2).symm
  have hState := h.pull Sigma.fst (ask_outer e n)
  refine ReadProcess.assemble h.source (hState.active q hIdx) (hState.remaining q hIdx)
    ((h.pull Sigma.fst (ask_outer e m)).label (fun j : Index m => j.2) (ask_inner e m)) ?_
  exact (ForestWords.append h.records (ForestWords.framed hr)).congr fun z => by simp [pack]

theorem ReadProcess.activate (h : ReadProcess e s a) (u : ∀ z, FlowNode (s z))
    (hu : N e fun z => historyNumber (u z)) (i : ∀ z, Agent (s z))
    (hi : N e fun z => (i z).val) (hHead : ∀ z, (u z).val.head? = some (i z)) :
    ReadProcess e s (fun z => (a z).activate (u z).val) := by
  let n := fun z => historyCount (s z)
  let m := fun z => (s z).projection.I.n
  let q := fun j : Index n => historyAt (s j.1) j.2
  have hIdx : N (ask e n) (fun j : Index n => historyNumber (q j)) :=
    (ask_inner e n).congr fun j => (historyNumber_at (s j.1) j.2).symm
  have hState := h.pull Sigma.fst (ask_outer e n)
  have hEq : P (ask e n) (fun j : Index n => (q j).val = (u j.1).val) :=
    (hIdx.eq (hu.pull Sigma.fst (ask_outer e n))).congr fun _ => historyNumber_inj
  have hFreshN := (hState.label (fun j : Index n => i j.1)
    (hi.pull Sigma.fst (ask_outer e n))).not
  have hNew := hFreshN.and hEq
  have hActive := (hNew.or (hState.active q hIdx)).congr
    (q := fun j : Index n => (q j).val ∈ ((a j.1).activate (u j.1).val).active)
    (fun j => by
      by_cases hj : i j.1 ∈ (a j.1).labels <;>
        simp [ProcessState.activate,hHead,hj,Finset.mem_insert])
  have hRes := (hNew.selectNat (h.source.goods.pull Sigma.fst (ask_outer e n))
    (hState.remaining q hIdx)).congr
    (m := fun j : Index n => ((a j.1).activate (u j.1).val).remaining (q j).val)
    (fun j => by
      by_cases hj : i j.1 ∈ (a j.1).labels <;>
        simp [ProcessState.activate,hHead,hj,Function.update])
  have hTag : P (ask e m) (fun j : Index m => j.2 = i j.1) :=
    ((ask_inner e m).eq (hi.pull Sigma.fst (ask_outer e m))).congr fun _ => Fin.ext_iff.symm
  let hStateM := h.pull Sigma.fst (ask_outer e m)
  have hLabelOld := hStateM.label (fun j : Index m => j.2) (ask_inner e m)
  have hFreshM := (hStateM.label (fun j : Index m => i j.1)
    (hi.pull Sigma.fst (ask_outer e m))).not
  have hLabel := ((hFreshM.and hTag).or hLabelOld).congr
    (q := fun j : Index m => j.2 ∈ ((a j.1).activate (u j.1).val).labels)
    (fun j => by
      by_cases hj : i j.1 ∈ (a j.1).labels
      · simp [ProcessState.activate,hHead,hj]
      · simp only [hj,not_false_eq_true,true_and, ProcessState.activate,hHead,ite_false]
        rw [ProcessState.mem_labels, ProcessState.mem_labels]
        simp only [Finset.mem_insert]
        constructor
        · rintro (he | ⟨v,hv,hj'⟩)
          · exact ⟨(u j.1).val,Or.inl rfl,(hHead _).trans (congrArg some he.symm)⟩
          · exact ⟨v,Or.inr hv,hj'⟩
        · rintro ⟨v,he | hv,hj'⟩
          · subst v
            exact Or.inl (Option.some.inj (hj'.symm.trans (hHead _)))
          · exact Or.inr ⟨v,hv,hj'⟩)
  exact ReadProcess.assemble h.source hActive hRes hLabel
    (h.records.congr fun z => by by_cases hz : i z ∈ (a z).labels <;> simp [ProcessState.activate,hHead,hz])

theorem ReadProcess.selectWorking (h : ReadProcess e s a)
    (he : ∀ z, ∃ u : FlowNode (s z), 0 < (a z).remaining u.val) :
    ∃ u : ∀ z, FlowNode (s z), N e (fun z => historyNumber (u z)) ∧
      ∀ z, 0 < (a z).remaining (u z).val := by
  let n := fun z => historyCount (s z)
  let q := fun j : Index n => historyAt (s j.1) j.2
  let p := fun z j => 0 < (a z).remaining (historyAt (s z) j).val
  have hIdx : N (ask e n) (fun j : Index n => historyNumber (q j)) :=
    (ask_inner e n).congr fun j => (historyNumber_at (s j.1) j.2).symm
  have hRem := (h.pull Sigma.fst (ask_outer e n)).remaining q hIdx
  have hfirst (z : α) : ∃ j, p z j ∧ ∀ k, p z k → j.val ≤ k.val := by
    obtain ⟨u,hu⟩ := he z
    have hp : p z (ExchangeTree.Layout.numbering (s z).projection (s z).projection.h u) := by
      simpa [p,historyAt] using hu
    obtain ⟨j,hj,hle⟩ := Finset.exists_min_image (Finset.univ.filter (p z)) Fin.val ⟨_,by simpa using hp⟩
    exact ⟨j,(Finset.mem_filter.mp hj).2,fun k hk => hle k (by simpa using hk)⟩
  choose j hj hmin using hfirst
  exact ⟨fun z => historyAt (s z) (j z),
    (h.source.count.first p ((N.const 0).lt hRem) j hj hmin).congr (fun z => (historyNumber_at _ _).symm),hj⟩

end SantaClaus.Submodular.RoundState
