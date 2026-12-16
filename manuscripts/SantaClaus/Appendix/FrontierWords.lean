import SantaClaus.Appendix.MaskWords

/-! Framed words for the pending frontier and the per-good ticket tables. -/
noncomputable section
namespace SantaClaus
open Complexity
open scoped Classical

def edgeRecord (j first : ℕ) (live : Word) := pack [natBits j,natBits first,live]

def pendingChildrenWords (n color first : ℕ) (live : Word) :=
  if maskAny live then
    emitList n (fun j => if j = color then [] else frame (edgeRecord j first live))
  else []

def advanceCounts (w live : Word) (i : ℕ) :=
  emitTable (packedCount w) fun g =>
    let v := fieldAt w g
    if live[g]?.getD false = true then tableSet v i ([true] ++ fieldAt v i) else v

def ticketCodes (counts : Word) :=
  frame [] ++ emitList (packedCount counts) fun i =>
    emitList (fieldAt counts i).length fun _ => frame (natBits (i+1))

def zeroTable (n : ℕ) := emitTable n fun _ => []

theorem edgeRecord_fp {i first : Word → ℕ} {live : Word → Word}
    (hi : UnaryFn i) (hf : UnaryFn first) (hl : live ∈ FP) :
    (fun z => edgeRecord (i z) (first z) (live z)) ∈ FP := by
  have h := Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP hi))
    (Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP hf)) (frame_fp hl))
  refine mem_FP_of_eq h fun z => ?_
  simp [edgeRecord,pack,natBits]

-- uses: maskAny_fp emitList_fp edgeRecord_fp
theorem pendingChildrenWords_fp {n c first : Word → ℕ} {live : Word → Word}
    (hn : UnaryFn n) (hc : UnaryFn c) (hf : UnaryFn first) (hl : live ∈ FP) :
    (fun z => pendingChildrenWords (n z) (c z) (first z) (live z)) ∈ FP := by
  unfold pendingChildrenWords
  apply (maskAny_fp hl).ite_mem_FP _ (constFn_mem_FP [])
  apply emitList_fp hn
  exact (FPPred.eq UnaryFn.index hc.lift).ite_mem_FP (constFn_mem_FP [])
    (frame_fp (edgeRecord_fp UnaryFn.index hf.lift (mem_FP_comp pairFst_mem_FP hl)))

-- uses: maskAny_bits emitList_fin
theorem pendingChildrenWords_exact {m n : ℕ} (i : Fin n) (first : ℕ) (S : Finset (Fin m)) :
    pendingChildrenWords n i.val first (bundleBits S) =
      if S = ∅ then [] else pack (((List.finRange n).filter fun j => decide (j ≠ i)).map
        (fun j => edgeRecord j.val first (bundleBits S))) := by
  rw [pendingChildrenWords,maskAny_bits]
  by_cases hs : S = ∅
  · simp [hs]
  rw [ite_eq_left hs,ite_eq_right hs,emitList_fin,pack,List.flatMap_map]
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    by_cases he : j = i
    · simp [he,ih]
    · simp [he,ih,show j.val ≠ i.val from fun h => he (Fin.ext h)]

-- uses: emitTable_fp tableSet_fp
theorem advanceCounts_fp {w live : Word → Word} {i : Word → ℕ} (hw : w ∈ FP)
    (hl : live ∈ FP) (hi : UnaryFn i) :
    (fun z => advanceCounts (w z) (live z) (i z)) ∈ FP := by
  unfold advanceCounts
  apply emitTable_fp (packedCount_fp.comp hw)
  have hrow := fieldAt_fp (mem_FP_comp pairFst_mem_FP hw) UnaryFn.index
  have hcell := fieldAt_fp hrow hi.lift
  exact (FPPred.getBit (mem_FP_comp pairFst_mem_FP hl) UnaryFn.index).ite_mem_FP
    (tableSet_fp hrow hi.lift (Cobham.appendFn_mem_FP (constFn_mem_FP [true]) hcell)) hrow

-- uses: emitTable_exact tableSet_tab
theorem advanceCounts_exact {m n : ℕ} (T : Fin m → Fin n → ℕ)
    (S : Finset (Fin m)) (i : Fin n) :
    advanceCounts (tab fun g => tab fun j => List.replicate (T g j) true) (bundleBits S) i.val =
      tab fun g => tab fun j => List.replicate (T g j + if j = i ∧ g ∈ S then 1 else 0) true := by
  have hp {r : ℕ} (f : Fin r → Word) : packedCount (tab f) = r := by
    rw [tab,packedCount_pack,List.length_ofFn]
  rw [advanceCounts,hp]
  apply emitTable_exact
  intro g
  simp only [fieldAt_tab]
  by_cases hg : g ∈ S
  · have hx : (bundleBits S)[g.val]?.getD false = true := by simp [bundleBits,hg]
    rw [ite_eq_left hx,tableSet_tab]
    apply congrArg tab
    funext j
    by_cases he : j = i
    · simp [he,hg,List.replicate_succ]
    · simp [he]
  · have hx : (bundleBits S)[g.val]?.getD false ≠ true := by simp [bundleBits,hg]
    rw [ite_eq_right hx]
    simp [hg]

-- uses: emitList_fp
theorem ticketCodes_fp : ticketCodes ∈ FP := by
  unfold ticketCodes
  apply Cobham.appendFn_mem_FP (constFn_mem_FP _)
  apply emitList_fp packedCount_fp
  exact emitList_fp (f := fun z _ => frame (natBits ((pairSnd z).length + 1)))
    (UnaryFn.length (fieldAt_fp pairFst_mem_FP UnaryFn.index))
    (frame_fp (bits_mem_FP (UnaryFn.index.lift.add (UnaryFn.const 1))))

theorem emitList_copy (n : ℕ) (w : Word) :
    emitList n (fun _ => frame w) = pack (List.replicate n w) := by
  have he (l : List ℕ) : l.flatMap (fun _ => frame w) = pack (List.replicate l.length w) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.flatMap_cons,ih,List.length_cons,List.replicate_succ]; rfl
  simpa only [List.length_range,emitList] using he (List.range n)

-- uses: emitList_fin emitList_copy
theorem ticketCodes_exact {n : ℕ} (T : Fin n → ℕ) :
    ticketCodes (tab fun j => List.replicate (T j) true) =
      pack ((none :: (List.ofFn fun i => List.replicate (T i) (some i)).flatten).map
        fun j => natBits (j.elim 0 fun i => i.val + 1)) := by
  have hp {r : ℕ} (f : Fin r → Word) : packedCount (tab f) = r := by
    rw [tab,packedCount_pack,List.length_ofFn]
  rw [ticketCodes,hp,emitList_fin,List.map_cons,List.ofFn_eq_map]
  let code := fun j : Option (Fin n) => natBits (j.elim 0 fun i => i.val + 1)
  change _ = frame [] ++ pack (((List.finRange n).map
    (fun i => List.replicate (T i) (some i))).flatten.map code)
  apply congrArg (frame [] ++ ·)
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,fieldAt_tab,List.length_replicate,emitList_copy,ih,
      List.map_cons,List.flatten_cons,List.map_append,List.map_replicate]
    simp only [pack,List.flatMap_append]
    rfl

-- uses: emitTable_fp
theorem zeroTable_fp {n : Word → ℕ} (hn : UnaryFn n) :
    (fun z => zeroTable (n z)) ∈ FP := by
  exact emitTable_fp (f := fun _ _ => []) hn (constFn_mem_FP _)

-- uses: emitTable_exact
theorem zeroTable_exact (n : ℕ) : zeroTable n = tab (fun _ : Fin n => []) := by
  exact emitTable_exact _ _ (fun _ => rfl)

end SantaClaus
