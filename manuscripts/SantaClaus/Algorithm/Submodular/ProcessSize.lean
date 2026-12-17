import SantaClaus.Algorithm.Submodular.RoundStateWords
import SantaClaus.Algorithm.EstimateHeight
import SantaClaus.Appendix.SamplerSize

/-! Polynomial word bounds that stay fixed throughout the rounding process. -/
noncomputable section
open scoped Classical
namespace SantaClaus.Submodular

def cappedMarginalCap (s : SMExchangeInput) : ℕ :=
  96 * (s.bits + (ratBits s.target).length + 1) + 13

def processCap (s : SMExchangeInput) (pathBytes chargeBytes : ℕ) : ℕ :=
  let histories := ExchangeTree.Layout.count s.projection.I.n s.projection.h
  let recordBytes := 2 * (histories + pathBytes + chargeBytes) + 3
  2 * (PermutationLoop.rowBound histories 1 + PermutationLoop.rowBound histories s.projection.I.m +
    PermutationLoop.rowBound s.projection.I.n 1 +
      PermutationLoop.rowBound (s.projection.I.n * s.projection.I.m) recordBytes) + 4

theorem capped_marginal_bits (s : SMExchangeInput) (i : Agent s) (S : Finset (Good s))
    (g : Good s) : (ratBits ((s.valuation i).marginal S g)).length ≤ cappedMarginalCap s := by
  let bits := s.bits + (ratBits s.target).length + 1
  have bounded (R : Finset (Good s)) : EF1FPO.V5RamSize.Height (12*bits) (s.valuation i R) :=
    SMValuation.height_of_ratBits ((s.raw i).capAt_bits s.target s.target_pos (s.bits_le i) R)
  have word := SMValuation.ratBits_le_of_height ((bounded (insert g S)).sub (bounded S))
  change (ratBits ((s.valuation i) (insert g S) - (s.valuation i) S)).length ≤ 96*bits+13
  omega

theorem processWord_size {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    {a : ProcessState s} (valid : a.valid D)
    (records : a.recorded.length ≤ s.projection.I.n * s.projection.I.m)
    (chargeBytes : ℕ) (charges : ∀ r ∈ a.recorded, (ratBits r.charge).length ≤ chargeBytes) :
    (RoundState.processWord a).length ≤ processCap s (normalizedPathWord D).length chargeBytes := by
  let n := s.projection.I.n
  let m := s.projection.I.m
  let count := ExchangeTree.Layout.count n s.projection.h
  let paths := (normalizedPathWord D).length
  let recordBytes := 2*(count+paths+chargeBytes)+3
  let index := ExchangeTree.Layout.numbering s.projection s.projection.h
  let node (j : Fin count) : FlowHistory s := (index.symm j).val
  have record_size (r : RecordedPath s) (hr : r ∈ a.recorded) :
      (RoundState.recordWord r).length ≤ recordBytes := by
    obtain ⟨active,member,_⟩ := valid.2.2.2 r hr
    have depth := (valid.1 _ active).2.1
    let u : FlowNode s := ⟨r.node,depth⟩
    let j := index u
    have num : ExchangeTree.Layout.number s.projection r.node < count := by
      rw [← ExchangeTree.Layout.numbering_val s.projection s.projection.h u]
      exact j.isLt
    have index_size : (natBits (ExchangeTree.Layout.number s.projection r.node)).length ≤ count :=
      (sampledBits_length _).trans num.le
    obtain ⟨q,hq⟩ := List.mem_iff_get.mp member
    have path_size : (localPathWord r.path).length ≤ paths := by
      rw [← hq]
      have within : (localPathWord ((D.paths r.node).get q)).length ≤
          (pack ((D.paths r.node).map localPathWord)).length := by
        refine (PermutationLoop.tab_entry (fun r' => localPathWord ((D.paths r.node).get r')) q).trans_eq ?_
        change (pack (List.ofFn (localPathWord ∘ (D.paths r.node).get))).length = _
        rw [← List.map_ofFn, List.ofFn_get]
      refine within.trans ?_
      have outer := PermutationLoop.tab_entry
        (fun k : Fin count => pack ((D.paths (node k)).map localPathWord)) j
      simpa [paths, normalizedPathWord, node, j, index] using outer
    have charge_size := charges r hr
    simp only [RoundState.recordWord,pack,List.flatMap_cons,List.flatMap_nil,frame,List.length_replicate,
      List.length_cons,List.length_nil,List.length_append, recordBytes]
    omega
  let activeWord := tab (fun j : Fin count => List.replicate (if node j ∈ a.active then 1 else 0) false)
  let remainingWord := tab (fun j : Fin count => List.replicate (a.remaining (node j)) false)
  let labelsWord := tab (fun i : Agent s => List.replicate (if i ∈ a.labels then 1 else 0) false)
  let recordsWord := pack (a.recorded.map RoundState.recordWord)
  have activeBound : activeWord.length ≤ PermutationLoop.rowBound count 1 :=
    PermutationLoop.tab_bound _ (fun j => by simp only [List.length_replicate]; split <;> decide)
  have remainingBound : remainingWord.length ≤ PermutationLoop.rowBound count m :=
    PermutationLoop.tab_bound _ (fun j => by simpa only [List.length_replicate] using (valid.2.2.1 (node j)).1)
  have labelsBound : labelsWord.length ≤ PermutationLoop.rowBound n 1 :=
    PermutationLoop.tab_bound _ (fun i => by simp only [List.length_replicate]; split <;> decide)
  have recordsBound : recordsWord.length ≤ PermutationLoop.rowBound (n*m) recordBytes := by
    have bound := packed_length_bound (l := a.recorded.map RoundState.recordWord)
      (b := recordBytes) fun w hw => by
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
        exact record_size r hr
    exact bound.trans (Nat.mul_le_mul_right _ (by simpa only [List.length_map] using records))
  change (pack [activeWord,remainingWord,labelsWord,recordsWord]).length ≤
    2 * (PermutationLoop.rowBound count 1 + PermutationLoop.rowBound count m +
      PermutationLoop.rowBound n 1 + PermutationLoop.rowBound (n*m) recordBytes) + 4
  simp only [pack,List.flatMap_cons,List.flatMap_nil,frame,List.length_replicate,List.length_cons,
    List.length_nil,List.length_append]
  omega

end SantaClaus.Submodular
