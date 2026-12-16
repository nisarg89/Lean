import SantaClaus.Appendix.SlotWords
import SantaClaus.Appendix.PermutationLoop
import SantaClaus.Hardness.ScanControl

/-! The bit-machine obligation for sorted-slot rounding. The mathematical
support, marginal and width statements are in FairDivision.SC.Slots. -/
noncomputable section
namespace SantaClaus

namespace SlotWords

open Complexity FairDivision.Optimization UniformLaxProgramFP Capped
open scoped Classical

def inverseIndex (z p : Word) (g : ℕ) :=
  (List.range (width z)).findIdx (fun k => decide (cappedNat (fieldAt p k) (width z) = g))

def recipient (z p : Word) (g : ℕ) :=
  let k := inverseIndex z p g
  if k < total z then owner z k + 1 else 0

def allocation (w : Word) :=
  emit (goodsField ∘ pairFst)
    (fun u => frame (natBits (recipient (pairFst (pairFst u))
      (pairSnd (pairFst u)) (ix u)))) w

def term (u : Word) :=
  let z := pairFst (pairFst u)
  let t := fieldAt (pairSnd (pairFst u)) (ix u)
  pack [fieldAt t 0, allocation (pair z (fieldAt t 1))]

def decode (z p : Word) :=
  emit (packedCount ∘ pairSnd) (fun u => frame (term u)) (pair z p)

set_option maxHeartbeats 700000 in
theorem decode_fp {z p : Word → Word} (hz : z ∈ FP) (hp : p ∈ FP) :
    (fun w => decode (z w) (p w)) ∈ FP := by
  obtain ⟨howner, htotal, hwidth, _⟩ := indices_fp
  have hf := Cobham.fstBlock_mem_FP
  have hs := Cobham.sndBlock_mem_FP
  have hff := mem_FP_comp hf hf
  have hfs := mem_FP_comp hf hs
  have hi : UnaryFn ix := UnaryFn.index
  have hinverse : UnaryFn (fun w => inverseIndex (pairFst (pairFst w))
      (pairSnd (pairFst w)) (ix w)) := by
    have hc := hwidth.comp hff
    have hv := fieldAt_fp (mem_FP_comp hf hfs) hi
    have he := FPPred.eq (cappedNat_fp hv hc.lift) hi.lift
    refine (hc.find he).of_eq ?_
    intro w
    simp only [inverseIndex, Function.comp_apply, pairFst_pair, ix, pairSnd_pair,
      List.length_replicate]
    apply congrArg (fun pred => (List.range (width (pairFst (pairFst w)))).findIdx pred)
    funext k
    apply Bool.eq_iff_iff.mpr
    exact decide_eq_true_iff.trans decide_eq_true_iff.symm
  have hr : UnaryFn (fun w => recipient (pairFst (pairFst w))
      (pairSnd (pairFst w)) (ix w)) :=
    UnaryFn.ite (FPPred.lt hinverse (htotal.comp hff))
      ((howner hff hinverse).add (UnaryFn.const 1)) (UnaryFn.const 0)
  have ha : allocation ∈ FP := by
    have ha := emit_fp (field_dimensions_fp.2.comp hf) (frame_fp (bits_mem_FP hr))
    apply mem_FP_of_eq ha
    intro w
    simp only [allocation, natBits, Function.comp_def]
  have ht := fieldAt_fp hfs hi
  have hout := mem_FP_comp (mem_FP_pair hff (fieldAt_fp ht (UnaryFn.const 1))) ha
  have he : term ∈ FP := by
    have he := pairPack_fp (fieldAt_fp ht (UnaryFn.const 0)) hout
    apply mem_FP_of_eq he
    intro w
    simp only [term, Function.comp_apply]
  have h := mem_FP_comp (mem_FP_pair hz hp) (emit_fp (packedCount_fp.comp hs) (frame_fp he))
  apply mem_FP_of_eq h
  intro w
  simp only [decode, Function.comp_def]

set_option maxHeartbeats 400000 in
theorem allocation_exact (s : SlotInput) (σ : Equiv.Perm (Fin s.width)) :
    allocation (pair (source s) (PermutationLoop.perm σ)) =
      out s.I (s.realize (s.restrict σ)) := by
  obtain ⟨_, hm, hw, _⟩ := access_exact s
  have hidx (σ : Equiv.Perm (Fin s.width)) (g : Fin s.I.m) :
      inverseIndex (source s) (PermutationLoop.perm σ) g =
        (σ.symm (s.colIndex (.inl g))).val := by
    rw [inverseIndex, hw]
    apply (List.findIdx_eq (by simp)).mpr
    have he (j : Fin s.width) :
        cappedNat (fieldAt (PermutationLoop.perm σ) j) s.width = (σ j).val := by
      rw [PermutationLoop.perm, fieldAt_tab, cappedNat_bits (σ j).isLt.le]
    constructor
    · rw [List.getElem_range, decide_eq_true_eq, he, Equiv.apply_symm_apply]
      rfl
    · intro j hj
      let k := σ.symm (s.colIndex (.inl g))
      let r : Fin s.width := ⟨j, hj.trans k.isLt⟩
      rw [List.getElem_range, decide_eq_false_iff_not, he r]
      intro hh
      have h : r = k := σ.injective (by unfold k; rw [Equiv.apply_symm_apply]; exact Fin.ext hh)
      exact hj.ne (congrArg Fin.val h)
  have hinv (σ : Equiv.Perm (Fin s.width)) (g : Fin s.I.m) (r : s.Row) :
      Function.partialInv (s.restrict σ) (.inl g) = some r ↔
        s.rowIndex (.inl r) = σ.symm (s.colIndex (.inl g)) := by
    rw [(s.restrict σ).injective.isPartialInv]
    change s.colIndex.symm (σ (s.rowIndex (.inl r))) = _ ↔ _
    rw [s.colIndex.symm_apply_eq, σ.eq_symm_apply]
  obtain ⟨htotal,howner,_⟩ := indices_exact s
  have hrecip (σ : Equiv.Perm (Fin s.width)) (g : Fin s.I.m) :
      recipient (source s) (PermutationLoop.perm σ) g =
        (s.realize (s.restrict σ) g).elim 0 (fun i => i.val + 1) := by
    simp only [recipient, hidx, htotal, SlotInput.realize]
    obtain ⟨r|r,he⟩ := s.rowIndex.surjective (σ.symm (s.colIndex (.inl g)))
    · have hr : (s.rowIndex (.inl r)).val < s.total := (finSigmaFinEquiv (n:=s.slots) r).isLt
      rw [←he, ite_eq_left hr, howner, (hinv σ g r).mpr he]
      rfl
    · have hnone : Function.partialInv (s.restrict σ) (.inl g) = none := by
        cases h : Function.partialInv (s.restrict σ) (.inl g) with
        | none => rfl
        | some b =>
          have hc := s.rowIndex.injective (((hinv σ g b).mp h).trans he.symm)
          cases hc
      rw [←he, s.rowIndex_dummy, ite_eq_right (by omega), hnone]
      rfl
  refine emit_frames (goodsField ∘ pairFst)
    (fun u => natBits (recipient (pairFst (pairFst u)) (pairSnd (pairFst u)) (ix u)))
    (pair (source s) (PermutationLoop.perm σ))
    (fun g : Fin s.I.m => natBits ((s.realize (s.restrict σ) g).elim 0 fun i => i.val + 1))
    ?_ ?_
  · simp [hm]
  intro g
  simp only [child, ix, pairFst_pair, pairSnd_pair, List.length_replicate, hrecip]

theorem term_exact (z p : Word) (i : ℕ) (a b : Word)
    (h : fieldAt p i = pack [a,b]) :
    term (child (pair z p) i) = pack [a, allocation (pair z b)] := by
  have ha : fieldAt (pack [a,b]) 0 = a := fieldAt_pack [a,b] 0 (by simp)
  have hb : fieldAt (pack [a,b]) 1 = b := fieldAt_pack [a,b] 1 (by simp)
  simp only [term, child, ix, pairFst_pair, pairSnd_pair, List.length_replicate, h, ha, hb]

theorem decode_pack (z : Word) (l : List (Word × Word)) :
    decode z (pack (l.map fun t => pack [t.1,t.2])) =
      pack (l.map fun t => pack [t.1, allocation (pair z t.2)]) := by
  let p := pack (l.map fun t => pack [t.1,t.2])
  have hcount : (packedCount ∘ pairSnd) (pair z p) = l.length := by
    simp only [Function.comp_apply, pairSnd_pair, p, packedCount_pack, List.length_map]
  have ht (i : ℕ) (hi : i < l.length) :
      term (child (pair z p) i) = pack [l[i].1, allocation (pair z l[i].2)] := by
    apply term_exact
    unfold p
    rw [fieldAt_pack _ _ (by simpa using hi), List.getElem_map]
  change decode z p = _
  rw [decode, emit, hcount]
  change _ = (l.map fun t => pack [t.1, allocation (pair z t.2)]).flatMap frame
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hi' : i < l.length := by simpa using hi
  simp only [List.getElem_map, List.getElem_range, ht i hi']

-- uses: decode_pack allocation_exact
theorem decode_exact (s : SlotInput) (l : List (PermutationLoop.Term s.width)) :
    decode (source s) (PermutationLoop.tape l) = mixBits s.I (s.lottery l) := by
  let entries := l.map fun t => (ratBits t.1, PermutationLoop.perm t.2)
  have h : PermutationLoop.tape l = pack (entries.map fun t => pack [t.1,t.2]) := by
    simp only [entries, PermutationLoop.tape, pack, List.flatMap_map]
    rfl
  rw [h, decode_pack]
  simp only [entries, List.map_map, Function.comp_def, allocation_exact, mixBits,
    SlotInput.lottery, SlotInput.decode]

-- uses: PermutationLoop.decomposition_fp indices_fp indices_exact decode_fp decode_exact SlotInput.lottery_of_trace
theorem rounded_fp : ∃ f ∈ FP, ∀ s : SlotInput, ∃ p : Mix s.I,
    f (source s) = mixBits s.I p ∧ distributionSC s.I p ∧ p.length ≤ (s.I.m + s.I.n)^2 ∧
    (∀ i g, (p.map fun t => if t.2 g = some i then t.1 else 0).sum = s.x i g) ∧
    ∀ t ∈ p, ∀ u ∈ p, ∀ i, cappedUtility s.I s.T t.2 i ≤
      cappedUtility s.I s.T u.2 i + s.T := by
  obtain ⟨g,hg,he⟩ := PermutationLoop.decomposition_fp
  have hf := decode_fp id_mem_FP (mem_FP_comp indices_fp.2.2.2 hg)
  refine ⟨_,hf,?_⟩
  intro s
  have hp : 0 < s.width := by
    have h := s.I.hn
    unfold SlotInput.width
    omega
  obtain ⟨l,hl,hlen,hout⟩ := he _ hp s.canonical s.canonical_DS
  refine ⟨s.lottery l, ?_, s.lottery_of_trace l hl hlen⟩
  change decode (source s) (g (square (source s))) = _
  have hm : square (source s) = PermutationLoop.input s.canonical := (indices_exact s).2.2
  rw [hm, hout, decode_exact]

end SlotWords

/-- Sort by capped values and add private dummies to incomplete slots. The width
bound follows by summing adjacent-slot inequalities. -/
-- uses: SlotWords.rounded_fp
theorem sortedSlotLottery :
    Poly (fun s : SlotInput => pack [encode s.I, sharesBits s.I s.x, ratBits s.T])
      (fun s w => ∃ p : Mix s.I, w = mixBits s.I p ∧ distributionSC s.I p ∧
        p.length ≤ (s.I.m + s.I.n)^2 ∧
        (∀ i g, (p.map fun t => if t.2 g = some i then t.1 else 0).sum = s.x i g) ∧
        ∀ t ∈ p, ∀ u ∈ p, ∀ i, cappedUtility s.I s.T t.2 i ≤
          cappedUtility s.I s.T u.2 i + s.T) := by
  obtain ⟨r,hr,h⟩ := SlotWords.rounded_fp
  exact poly_of_fp hr h

end SantaClaus
