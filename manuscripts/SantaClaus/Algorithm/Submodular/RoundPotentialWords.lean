import SantaClaus.Algorithm.Submodular.PotentialBits
import SantaClaus.Algorithm.Submodular.RoundStateWords
import SantaClaus.Algorithm.Submodular.SubtreeWords
import SantaClaus.Algorithm.TableMin
import SantaClaus.Appendix.MaskWords

/-! Exact history order and readers for the activation potential packet. -/
noncomputable section
namespace SantaClaus.Submodular.RoundState
open scoped Classical
open ExchangeTree.Writer
open Complexity

abbrev HistoryIndex (s : SMExchangeInput) := Fin (ExchangeTree.Layout.count s.projection.I.n s.projection.h)

def activeHistoryIndices {s : SMExchangeInput} (a : ProcessState s) : List (HistoryIndex s) :=
  (List.finRange _).filter (fun i => decide ((historyAt s i).val ∈ a.active))

def activeHistoryOrder {s : SMExchangeInput} (a : ProcessState s) : List (FlowHistory s) :=
  (activeHistoryIndices a).map (fun i => (historyAt s i).val)

theorem activeHistoryOrder_exact {s : SMExchangeInput} (a : ProcessState s)
    (h : ∀ u ∈ a.active, u.length ≤ s.projection.h) :
    (activeHistoryOrder a).Nodup ∧ (activeHistoryOrder a).toFinset = a.active := by
  let lookup := fun i : HistoryIndex s => (historyAt s i).val
  have hinj : Function.Injective lookup := Subtype.val_injective.comp (ExchangeTree.Layout.numbering _ _).symm.injective
  constructor
  · exact (List.nodup_finRange _).filter _ |>.map hinj
  · ext u
    simp only [activeHistoryOrder, activeHistoryIndices, List.mem_toFinset, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hu
      let nd : FlowNode s := ⟨u, h u hu⟩
      let j := ExchangeTree.Layout.numbering s.projection s.projection.h nd
      have hj : historyAt s j = nd := (ExchangeTree.Layout.numbering s.projection s.projection.h).symm_apply_apply nd
      exact ⟨j, by rw [hj]; exact hu, by rw [hj]⟩

private theorem filteredTable {α : Type} {e : α → Word} {n : α → ℕ} (hn : N e n)
    (keep : ∀ x, Fin (n x) → Prop) [∀ x i, Decidable (keep x i)]
    (hp : P (ask e n) (fun z => keep z.1 z.2))
    (f : ∀ x, Fin (n x) → Word) (hf : ExchangeTree.Writer.W (ask e n) (fun z => f z.1 z.2)) :
    ExchangeTree.Writer.W e (fun x => pack (((List.finRange (n x)).filter (fun i => decide (keep x i))).map (f x))) := by
  obtain ⟨count, hCount, eCount⟩ := hn
  obtain ⟨test, hTest, eTest⟩ := hp
  obtain ⟨write, hWrite, eWrite⟩ := hf
  let entry (w : Word) := if test w then frame (write w) else []
  have hEntry : entry ∈ FP := hTest.ite_mem_FP (frame_fp hWrite) (constFn_mem_FP [])
  refine ⟨_, FairDivision.Optimization.UniformLaxProgramFP.emit_fp hCount hEntry, ?_⟩
  intro x
  change emitList (count (e x)) (fun j => entry (FairDivision.Optimization.UniformLaxProgramFP.child (e x) j)) = _
  rw [eCount, emitList_fin]
  let v (j : Fin (n x)) := if keep x j then frame (f x j) else []
  calc
    _ = (List.finRange (n x)).flatMap v := by
      apply List.flatMap_congr
      intro j _
      change entry (ask e n ⟨x, j⟩) = v j
      have ht := eTest ⟨x, j⟩
      have hw := eWrite ⟨x, j⟩
      by_cases hk : keep x j
      · simp [entry, v, hk, ht.mpr hk, hw]
      · have hh : ¬test (ask e n ⟨x, j⟩) := fun h => hk (ht.mp h)
        simp [entry, v, hk, hh]
    _ = _ := by
      have hFilter (l : List (Fin (n x))) : l.flatMap v =
          pack ((l.filter (fun i => decide (keep x i))).map (f x)) := by
        induction l with
        | nil => rfl
        | cons j l ih =>
          by_cases hk : keep x j <;> simp [v, pack, hk] at ih ⊢ <;> rw [ih]
      exact hFilter _

private theorem activeIndexWords {α : Type} {e : α → Word} {s : α → SMExchangeInput}
    {a : ∀ z, ProcessState (s z)} (h : ReadProcess e s a) :
    ExchangeTree.Writer.W e (fun z => pack ((activeHistoryIndices (a z)).map (fun j => natBits j.val))) := by
  let n (z : α) := ExchangeTree.Layout.count (s z).projection.I.n (s z).projection.h
  let input := ask e n
  have ho := ask_outer e n
  have hRead : ReadProcess input (fun z => s z.1) (fun z => a z.1) :=
    ⟨h.source.pull Sigma.fst ho, h.state.pull Sigma.fst ho⟩
  have hi : N input (fun z => ExchangeTree.Layout.number (s z.1).projection (historyAt (s z.1) z.2).val) :=
    (ask_inner e n).congr (fun z => by
      rw [← ExchangeTree.Layout.numbering_val]
      simp [historyAt])
  exact filteredTable h.source.count
    (fun z j => (historyAt (s z) j).val ∈ (a z).active) (hRead.active _ hi)
    (fun _ j => natBits j.val) (ask_inner e n).bits

-- uses: ReadProcess.active emitList_fp emitList_fin
theorem activeHistoryOrderReader {α : Type} {e : α → Word} {s : α → SMExchangeInput}
    {a : ∀ z, ProcessState (s z)} (h : ReadProcess e s a) :
    N e (fun z => (activeHistoryOrder (a z)).length) ∧
    N (ask e (fun z => (activeHistoryOrder (a z)).length))
      (fun z => ExchangeTree.Layout.number (s z.1).projection ((activeHistoryOrder (a z.1))[z.2.val]'z.2.isLt)) := by
  let n (z : α) := (activeHistoryOrder (a z)).length
  let input := ask e n
  have words := activeIndexWords h
  have hCount : N e n := words.size.congr (fun z => by simp [n, activeHistoryOrder])
  refine ⟨hCount, ?_⟩
  have hPacked := words.pull Sigma.fst (ask_outer e n)
  let index (z : Index n) : HistoryIndex (s z.1) :=
    (activeHistoryIndices (a z.1))[z.2.val]'(by simpa [n, activeHistoryOrder] using z.2.isLt)
  have hField : ExchangeTree.Writer.W input (fun z => natBits (index z).val) := by
    refine (hPacked.field (ask_inner e n)).congr ?_
    intro z
    rw [fieldAt_pack _ _ (by simpa [n, activeHistoryOrder] using z.2.isLt), List.getElem_map]
  have hMax := h.source.count.pull Sigma.fst (ask_outer e n)
  refine ((hField.decode hMax).congr (fun z => cappedNat_bits (index z).isLt.le)).congr ?_
  intro z
  have he : (activeHistoryOrder (a z.1))[z.2.val]'z.2.isLt = (historyAt (s z.1) (index z)).val := by
    let mapper (i : HistoryIndex (s z.1)) := (historyAt (s z.1) i).val
    have hi : z.2.val < ((activeHistoryIndices (a z.1)).map mapper).length := z.2.isLt
    exact List.getElem_map mapper (h := hi)
  rw [he, ← ExchangeTree.Layout.numbering_val]
  simp [historyAt]

private theorem mapOfIndexedList {α : Type} {A : α → Type}
    (xs : ∀ x, List (A x)) {Y : Type} (f : ∀ x, A x → Y) (x : α) :
    List.ofFn (fun i : Fin (xs x).length => f x (xs x)[i.val]) = (xs x).map (f x) := by
  have h := List.map_ofFn (f := fun i : Fin (xs x).length => (xs x)[i.val]) (g := f x)
  rw [List.ofFn_getElem] at h
  exact h.symm

private theorem readListEntry {α : Type} {e : α → Word} {A : α → Type}
    (xs : ∀ x, List (A x)) (code : ∀ x, A x → Word)
    (h : ExchangeTree.Writer.W e (fun x => pack ((xs x).map (code x)))) :
    ExchangeTree.Writer.W (ask e (fun x => (xs x).length)) (fun z => code z.1 (xs z.1)[z.2.val]) := by
  let n (x : α) := (xs x).length
  have hw := h.pull Sigma.fst (ask_outer e n)
  refine (hw.field (ask_inner e n)).congr ?_
  intro z
  have hi : z.2.val < ((xs z.1).map (code z.1)).length := by
    rw [List.length_map]
    exact z.2.isLt
  rw [fieldAt_pack _ _ hi, List.getElem_map]

-- uses: ReadProcess.records RouteWords.test Q.sum
theorem recordedMetrics {α : Type} {e : α → Word} {s : α → SMExchangeInput}
    {a : ∀ z, ProcessState (s z)} (h : ReadProcess e s a)
    (g : ∀ z, Good (s z)) (hg : N e (fun z => (g z).val)) :
    N e (fun z => (a z).load (g z)) ∧ Q e (fun z => (a z).risk (g z)) := by
  let count (x : α) := (a x).recorded.length
  let entryInput := ask e count
  let record (z : Index count) := (a z.1).recorded[z.2.val]
  let trail (z : Index count) := (record z).path.trail.2
  let trailCount (z : Index count) := (trail z).length
  have hCount : N e count := (h.records.size).congr (fun z => by simp [count])
  have hrecord : ExchangeTree.Writer.W entryInput (fun z => recordWord (record z)) :=
    readListEntry (fun z => (a z).recorded) (fun _ r => recordWord r) h.records
  have htrail : ExchangeTree.Writer.W entryInput (fun z => pack ((trail z).map (fun i => natBits i.val))) := by
    refine (((hrecord.field (N.const 1)).field (N.const 0)).field (N.const 1)).congr ?_
    intro z
    simp [recordWord, localPathWord, trailBits, trail, fieldAt_pack]
  have hTrailCount : N entryInput trailCount := htrail.size.congr (fun z => by simp [trailCount])
  have hTrailCode : ExchangeTree.Writer.W (ask entryInput trailCount)
      (fun z => natBits ((trail z.1)[z.2.val]).val) :=
    readListEntry trail (fun _ i => natBits i.val) htrail
  have hgood := hg.pull Sigma.fst (ask_outer e count)
  have hSource : ExchangeTree.Writer.Source entryInput (fun z => (s z.1).projection) :=
    h.source.pull Sigma.fst (ask_outer e count)
  have hmax := hSource.goods.pull Sigma.fst (ask_outer entryInput trailCount)
  have hReadGood : N (ask entryInput trailCount) (fun z => ((trail z.1)[z.2.val]).val) :=
    (hTrailCode.decode hmax).congr (fun z => cappedNat_bits ((trail z.1)[z.2.val]).isLt.le)
  have hsame := hReadGood.eq (hgood.pull Sigma.fst (ask_outer entryInput trailCount))
  have htest : P (ask entryInput trailCount) (fun z => (trail z.1)[z.2.val] = g z.1.1) :=
    hsame.congr (fun _ => Fin.ext_iff.symm)
  have hmember : P entryInput (fun z => g z.1 ∈ trail z) := by
    apply (ExchangeTree.RouteWords.test hTrailCount (fun z j => (trail z)[j.val] = g z.1) htest).congr
    intro z
    rw [List.mem_iff_getElem]
    exact ⟨fun ⟨j, hj⟩ => ⟨j.val, j.isLt, hj⟩, fun ⟨j, hj, he⟩ => ⟨⟨j, hj⟩, he⟩⟩
  have hd : N e (fun x => ∑ j : Fin (count x), if g x ∈ trail ⟨x,j⟩ then 1 else 0) :=
    N.sum hCount (fun x j => if g x ∈ trail ⟨x,j⟩ then 1 else 0) hmember.indicator
  have hload : N e (fun z => (a z).load (g z)) := hd.congr (fun x => by
    rw [← List.sum_ofFn, mapOfIndexedList (fun z => (a z).recorded)
      (fun x r => if g x ∈ r.path.trail.2 then (1 : ℕ) else 0)]
    unfold ProcessState.load trailLoad
    generalize (a x).recorded = rs
    induction rs with
    | nil => rfl
    | cons r rs ih => by_cases hr : g x ∈ r.path.trail.2 <;> simp [hr, ih, Nat.add_comm])
  have hne (z : Index count) : trail z ≠ [] := by
    intro hz
    have hh := (record z).path.first_eq
    change (trail z).head? = some (record z).path.first at hh
    simp [hz] at hh
  have lastIndex (z : Index count) : (trail z).length - 1 < (trail z).length := by
    have hp := List.length_pos_of_ne_nil (hne z)
    omega
  let lastGood (z : Index count) := (trail z).getLast (hne z)
  have hlastCode : ExchangeTree.Writer.W entryInput (fun z => natBits (lastGood z).val) := by
    refine (htrail.field (hTrailCount.sub (N.const 1))).congr ?_
    intro z
    have hi : trailCount z - 1 < ((trail z).map (fun i => natBits i.val)).length := by
      rw [List.length_map]
      exact lastIndex z
    rw [fieldAt_pack _ _ hi, List.getElem_map]
    change natBits ((trail z)[(trail z).length - 1]'(lastIndex z)).val = _
    simp [lastGood, List.getLast_eq_getElem]
  have hlast : N entryInput (fun z => (lastGood z).val) :=
    (hlastCode.decode hSource.goods).congr (fun z => cappedNat_bits (lastGood z).isLt.le)
  have hunmatched : P entryInput (fun z => (s z.1).projection.M (g z.1) = none) := by
    refine ((hSource.owner hgood).eq (N.const 0)).congr ?_
    intro z
    cases (s z.1).projection.M (g z.1) <;> simp
  have hfree : P entryInput (fun z => (record z).path.freeEnd (g z.1)) := by
    refine ((hlast.eq hgood).and hunmatched).congr ?_
    intro z
    simp only [LocalPath.freeEnd, ← Fin.ext_iff]
    change (lastGood z = g z.1 ∧ _) ↔ ((trail z).getLast? = some (g z.1) ∧ _)
    rw [List.getLast?_eq_some_getLast (hne z)]
    simp [lastGood]
  have hcharge : Q entryInput (fun z => (record z).charge) :=
    (hrecord.field (N.const 2)).congr (fun z => by simp [recordWord, fieldAt_pack])
  have hsum := Q.sum hCount (fun x j => if (record ⟨x,j⟩).path.freeEnd (g x) then (record ⟨x,j⟩).charge else 0)
    (hfree.choose hcharge (Q.const 0))
  refine ⟨hload, hsum.congr ?_⟩
  intro z
  rw [← List.sum_ofFn, mapOfIndexedList (fun z => (a z).recorded)
    (fun z r => if r.path.freeEnd (g z) then r.charge else 0)]
  rfl

private def goodsCount {α : Type} (s : α → SMExchangeInput) (x : α) : ℕ := (s x).projection.I.m

private def activeCount {α : Type} {s : α → SMExchangeInput}
    (order : ∀ x, List (FlowHistory (s x))) (g : Index (goodsCount s)) : ℕ := (order g.1).length

private def activeAt {α : Type} {s : α → SMExchangeInput}
    (order : ∀ x, List (FlowHistory (s x))) (z : Index (activeCount order)) : FlowHistory (s z.1.1) :=
  (order z.1.1)[z.2.val]'z.2.isLt

private theorem unaryFalse {α : Type} {e : α → Word} {n : α → ℕ} (h : N e n) :
    ExchangeTree.Writer.W e (fun z => List.replicate (n z) false) := by
  obtain ⟨read, hr, he⟩ := h
  exact ⟨_, hr.replicate_mem_FP false, fun z => congrArg (fun j => List.replicate j false) (he z)⟩

private theorem flagWord {α : Type} {e : α → Word} {p : α → Prop} [DecidablePred p] (h : P e p) :
    ExchangeTree.Writer.W e (fun z => [decide (p z)]) := by
  obtain ⟨test, ht, he⟩ := h
  refine ⟨_, ht.ite_mem_FP (constFn_mem_FP [true]) (constFn_mem_FP [false]), ?_⟩
  intro z
  by_cases hp : p z
  · simp [hp, (he z).mpr hp]
  · have hn : ¬test (e z) := fun htest => hp ((he z).mp htest)
    simp [hp, hn]

private theorem prependField {α : Type} {e : α → Word} {p q : α → Word}
    (hp : ExchangeTree.Writer.W e p) (hq : ExchangeTree.Writer.W e q) : ExchangeTree.Writer.W e (fun z => frame (p z) ++ q z) := by
  obtain ⟨readP, hp, heP⟩ := hp
  obtain ⟨readQ, hq, heQ⟩ := hq
  exact ⟨_, Cobham.appendFn_mem_FP (frame_fp hp) hq, fun z => by rw [heP, heQ]⟩

-- uses: Source.owner Estimate.congestion_read W.table
theorem potentialPacket {α : Type} {e : α → Word} {s : α → SMExchangeInput}
    {t : ∀ z, SMFlow (s z)} (D : ∀ z, PathData (t z)) (a : ∀ z, ProcessState (s z))
    (source : ExchangeTree.Writer.Source e (fun z => (s z).projection)) (order : ∀ z, List (FlowHistory (s z)))
    (hn : N e (fun z => (order z).length))
    (hload : N (ask e (goodsCount s)) (fun z => (a z.1).load z.2))
    (hrisk : Q (ask e (goodsCount s)) (fun z => (a z.1).risk z.2))
    (hrem : N (ask (ask e (goodsCount s)) (activeCount order))
      (fun z => (a z.1.1).remaining (activeAt order z)))
    (hu : Q (ask (ask e (goodsCount s)) (activeCount order)) (fun z => U (D z.1.1) (activeAt order z) z.1.2))
    (hw : Q (ask (ask e (goodsCount s)) (activeCount order)) (fun z => Submodular.W (D z.1.1) (activeAt order z) z.1.2)) :
    ExchangeTree.Writer.W e (fun z => potentialWordOrder (D z) (a z) (order z)) := by
  let goods := goodsCount s
  let gInput := ask e goods
  have hgoods : N e goods := source.goods
  have hkappa : N e (fun z => (s z).kappa) := Estimate.congestion_read source
  have sourceGood : ExchangeTree.Writer.Source gInput (fun z => (s z.1).projection) := source.pull Sigma.fst (ask_outer e goods)
  have howner := sourceGood.owner (g := fun z : Index goods => z.2) (ask_inner e goods)
  have hmatched : P gInput (fun z : Index goods => (s z.1).projection.M z.2 ≠ none) := by
    apply (howner.eq (N.const 0)).not.congr
    intro z
    cases (s z.1).projection.M z.2 <;> simp
  have hactive : N gInput (activeCount order) := hn.pull Sigma.fst (ask_outer e goods)
  let row (g : Index goods) (i : Fin (activeCount order g)) : Word :=
    let node := activeAt order ⟨g, i⟩
    pack [natBits ((a g.1).remaining node), ratBits (U (D g.1) node g.2), ratBits (Submodular.W (D g.1) node g.2)]
  have hrow : ExchangeTree.Writer.W (ask gInput (activeCount order)) (fun z => row z.1 z.2) :=
    prependField hrem.bits (ExchangeTree.Writer.W.pair hu hw)
  have hrows := ExchangeTree.Writer.W.table hactive row hrow
  let goodWord (x : α) (g : Fin (goods x)) :=
    pack [[decide ((s x).projection.M g ≠ none)], List.replicate ((a x).load g) false,
      ratBits ((a x).risk g), tab (row ⟨x, g⟩)]
  have hflag : ExchangeTree.Writer.W gInput (fun z => [decide ((s z.1).projection.M z.2 ≠ none)]) :=
    flagWord (p := fun z : Index goods => (s z.1).projection.M z.2 ≠ none) hmatched
  have hgword : ExchangeTree.Writer.W gInput (fun z => goodWord z.1 z.2) :=
    prependField hflag (prependField (unaryFalse hload) (ExchangeTree.Writer.W.pair hrisk hrows))
  have htable := ExchangeTree.Writer.W.table hgoods goodWord hgword
  refine (prependField (unaryFalse hgoods) (ExchangeTree.Writer.W.pair (unaryFalse hkappa) htable)).congr ?_
  intro z
  change pack [List.replicate (goods z) false, List.replicate (s z).kappa false, tab (goodWord z)] =
    potentialWordOrder (D z) (a z) (order z)
  unfold potentialWordOrder
  apply congrArg (fun x => pack [List.replicate (goods z) false, List.replicate (s z).kappa false, x])
  apply congrArg tab
  funext g
  let render (u : FlowHistory (s z)) := pack
    [natBits ((a z).remaining u), ratBits (U (D z) u g), ratBits (Submodular.W (D z) u g)]
  have hs := List.map_ofFn (f := fun i : Fin (order z).length => (order z)[i.val]) (g := render)
  rw [List.ofFn_getElem] at hs
  exact congrArg (fun x => pack [[decide ((s z).projection.M g ≠ none)],
    List.replicate ((a z).load g) false, ratBits ((a z).risk g), pack x]) hs.symm

private def activeNodeAt {α : Type} {s : α → SMExchangeInput} {a : ∀ z, ProcessState (s z)}
    (z : Index (activeCount (fun x => activeHistoryOrder (a x)))) : FlowNode (s z.1.1) :=
  ⟨activeAt (fun x => activeHistoryOrder (a x)) z, by
    have hm : activeAt (fun x => activeHistoryOrder (a x)) z ∈ activeHistoryOrder (a z.1.1) :=
      List.getElem_mem _
    change activeAt (fun x => activeHistoryOrder (a x)) z ∈ List.map (fun i => (historyAt (s z.1.1) i).val)
      (activeHistoryIndices (a z.1.1)) at hm
    obtain ⟨j, _, heq⟩ := List.mem_map.mp hm
    rw [← heq]
    exact (historyAt (s z.1.1) j).property⟩

private theorem activeEntryNumber {α : Type} {e : α → Word} {s : α → SMExchangeInput}
    {a : ∀ z, ProcessState (s z)} (h : ReadProcess e s a) :
    N (ask (ask e (goodsCount s)) (activeCount (fun z => activeHistoryOrder (a z))))
      (fun z => ExchangeTree.Layout.number (s z.1.1).projection (activeNodeAt (a := a) z).val) := by
  let order (z : α) := activeHistoryOrder (a z)
  let n (z : α) := (order z).length
  let goodInput := ask e (goodsCount s)
  let entryInput := ask goodInput (activeCount order)
  have hgood := ask_outer e (goodsCount s)
  have hentry := ask_outer goodInput (activeCount order)
  have sourceEntry : ExchangeTree.Writer.W entryInput (fun z => e z.1.1) := hgood.pull Sigma.fst hentry
  have hcode : ExchangeTree.Writer.W entryInput (fun z : Index (activeCount order) => ask e n ⟨z.1.1, z.2⟩) :=
    RoundCode.ask_code (n := n) (fun z : Index (activeCount order) => z.1.1) sourceEntry
      (fun z : Index (activeCount order) => z.2) (ask_inner goodInput (activeCount order))
  exact (activeHistoryOrderReader h).2.pull (fun z : Index (activeCount order) => ⟨z.1.1, z.2⟩) hcode

/-- Read the activation potential from an exact state packet and exact subtree entries. -/
-- uses: activeHistoryOrderReader recordedMetrics potentialPacket evalStepOrder
theorem ReadProcess.evalPotential {α : Type} {e : α → Word} {s : α → SMExchangeInput}
    {t : ∀ z, SMFlow (s z)} {a : ∀ z, ProcessState (s z)} (h : ReadProcess e s a)
    (D : ∀ z, PathData (t z)) (hv : ∀ z, (a z).valid (D z))
    (hu : Q (ask (ask e (goodsCount s)) (activeCount (fun z => activeHistoryOrder (a z))))
      (fun z => U (D z.1.1) (activeAt (fun z => activeHistoryOrder (a z)) z) z.1.2))
    (hw : Q (ask (ask e (goodsCount s)) (activeCount (fun z => activeHistoryOrder (a z))))
      (fun z => Submodular.W (D z.1.1) (activeAt (fun z => activeHistoryOrder (a z)) z) z.1.2)) :
    Q e (fun z => phi (D z) (a z)) := by
  let order (z : α) := activeHistoryOrder (a z)
  let goods := goodsCount s
  let goodInput := ask e goods
  let entryInput := ask goodInput (activeCount order)
  have hgood := ask_outer e goods
  have hentry := ask_outer goodInput (activeCount order)
  have sourceEntry : ExchangeTree.Writer.W entryInput (fun z => e z.1.1) := hgood.pull Sigma.fst hentry
  have hForGood : ReadProcess goodInput (fun z => s z.1) (fun z => a z.1) := h.pull Sigma.fst hgood
  have hForEntry : ReadProcess entryInput (fun z => s z.1.1) (fun z => a z.1.1) :=
    h.pull (fun z : Index (activeCount order) => z.1.1) sourceEntry
  obtain ⟨hload, hrisk⟩ := recordedMetrics hForGood (fun z => z.2) (ask_inner e goods)
  have hn := (activeHistoryOrderReader h).1
  have hrem := hForEntry.remaining (activeNodeAt (a := a)) (activeEntryNumber h)
  have hpacket := potentialPacket D a h.source order hn hload hrisk hrem hu hw
  obtain ⟨packet, hpacketFP, epacket⟩ := hpacket
  obtain ⟨eval, hevalFP, heval⟩ := evalStepOrder
  refine ⟨eval ∘ packet, mem_FP_comp hpacketFP hevalFP, ?_⟩
  intro z
  obtain ⟨hnodup, hcomplete⟩ := activeHistoryOrder_exact (a z) (fun u hmem => ((hv z).1 u hmem).2.1)
  rw [Function.comp_apply, epacket]
  exact heval (D z) (a z) (order z) hnodup hcomplete (hv z)

/-- Evaluate the potential from the cached table of exact subtree amounts. -/
theorem ReadProcess.evalPotentialFromSubtree {α : Type} {e : α → Word} {s : α → SMExchangeInput}
    {t : ∀ z, SMFlow (s z)} {a : ∀ z, ProcessState (s z)} (h : ReadProcess e s a)
    (D : ∀ z, PathData (t z)) (hv : ∀ z, (a z).valid (D z))
    (subtree : ExchangeTree.Writer.W e (fun z => subtreeWord (D z))) :
    Q e (fun z => phi (D z) (a z)) := by
  let order (z : α) := activeHistoryOrder (a z)
  let goods := goodsCount s
  let goodInput := ask e goods
  let entryInput := ask goodInput (activeCount order)
  have hgood := ask_outer e goods
  have hentry := ask_outer goodInput (activeCount order)
  have sourceEntry : ExchangeTree.Writer.W entryInput (fun z => e z.1.1) := hgood.pull Sigma.fst hentry
  have htable := subtree.pull (fun z : Index (activeCount order) => z.1.1) sourceEntry
  have hindex := activeEntryNumber h
  have hgoodIndex := (ask_inner e goods).pull Sigma.fst hentry
  have hpair : ExchangeTree.Writer.W entryInput (fun z => pack
      [ratBits (U (D z.1.1) (activeAt order z) z.1.2), ratBits (Submodular.W (D z.1.1) (activeAt order z) z.1.2)]) := by
    refine ((htable.field hindex).field hgoodIndex).congr ?_
    intro z
    let node := activeNodeAt (a := a) z
    let g : Good (s z.1.1) := z.1.2
    have hnumber : ExchangeTree.Layout.number (s z.1.1).projection node.val =
        (ExchangeTree.Layout.numbering (s z.1.1).projection (s z.1.1).projection.h node).val :=
      (ExchangeTree.Layout.numbering_val _ _ node).symm
    change fieldAt (fieldAt (subtreeWord (D z.1.1))
      (ExchangeTree.Layout.number (s z.1.1).projection node.val)) g.val =
      pack [ratBits (U (D z.1.1) node.val g), ratBits (Submodular.W (D z.1.1) node.val g)]
    rw [subtreeWord, hnumber, fieldAt_tab]
    simp only [Equiv.symm_apply_apply]
    exact fieldAt_tab (fun j => pack [ratBits (U (D z.1.1) node.val j),
      ratBits (Submodular.W (D z.1.1) node.val j)]) g
  have hu : Q entryInput (fun z => U (D z.1.1) (activeAt order z) z.1.2) :=
    (hpair.field (N.const 0)).congr (fun z => by simp [fieldAt_pack])
  have hw : Q entryInput (fun z => Submodular.W (D z.1.1) (activeAt order z) z.1.2) :=
    (hpair.field (N.const 1)).congr (fun z => by simp [fieldAt_pack])
  exact h.evalPotential D hv hu hw

end SantaClaus.Submodular.RoundState
