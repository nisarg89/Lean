import SantaClaus.Appendix.MessageWords
import SantaClaus.Appendix.FrontierWords

/-! A single deterministic transducer for initialization and both kinds of reply. -/
noncomputable section
namespace SantaClaus
open Complexity
open scoped Classical

def issueTicket (u r t : Word) (k : ℕ) (a : Word) :=
  if k < Capped.goodsField u then
    queryMessage (natBits (packedCount (ticketCodes (fieldAt t k)) - 1))
      (pack [u,[],r,t,natBits k,a])
  else driverFinish (pack [r,a])

def issueEdge (u q r t : Word) :=
  if 0 < q.length then
    queryMessage (rowCut (recordRow u (frameBody q))) (pack [u,q,r,t])
  else issueTicket u r t 0 (zeroTable (Capped.goodsField u))

def startSampling (u : Word) :=
  let n := Capped.agentsField u
  let m := Capped.goodsField u
  issueEdge u (emitTable n fun j => edgeRecord j 0 (constantMask m true))
    (emitTable n fun _ => constantMask m false) (emitTable m fun _ => zeroTable n)

def acceptTicket (u r t : Word) (k : ℕ) (a j : Word) :=
  let v := ticketCodes (fieldAt t k)
  issueTicket u r t (k+1) (tableSet a k (fieldAt v (cappedNat j (packedCount v))))

def acceptEdge (u q r t j : Word) :=
  let e := frameBody q
  let i := recordColor u e
  let b := recordBranch u e
  let S := recordLabel u e j
  let live := maskBoth (fieldAt e 2) S
  let qs := pendingChildrenWords (Capped.agentsField u) i (b+1) live ++ frameRest q
  let rs := if recordFirst u e = 0 then tableSet r i S else r
  issueEdge u qs rs (advanceCounts t live b)

def sampleProgram (z : Word) :=
  if packedCount z = 2 then startSampling z
  else
    let j := fieldAt z 0
    let u := fieldAt z 1
    let q := fieldAt z 2
    let r := fieldAt z 3
    let t := fieldAt z 4
    if 0 < q.length then acceptEdge u q r t j
    else acceptTicket u r t (cappedNat (fieldAt z 5) (Capped.goodsField u)) (fieldAt z 6) j

set_option maxHeartbeats 800000 in
-- uses: queryMessage_fp ticketCodes_fp frameBefore_fp driverFinish_fp
theorem issueTicket_fp {u r t a : Word → Word} {k : Word → ℕ}
    (hu : u ∈ FP) (hr : r ∈ FP) (ht : t ∈ FP) (hk : UnaryFn k) (ha : a ∈ FP) :
    (fun z => issueTicket (u z) (r z) (t z) (k z) (a z)) ∈ FP := by
  have hv := mem_FP_comp (fieldAt_fp ht hk) ticketCodes_fp
  have hd := bits_mem_FP ((packedCount_fp.comp hv).sub (UnaryFn.const 1))
  have h0 := constFn_mem_FP ([] : Word)
  have htail := frameBefore_fp hu (frameBefore_fp h0 (frameBefore_fp hr
    (frameBefore_fp ht (frameBefore_fp (bits_mem_FP hk) (frameBefore_fp ha h0)))))
  have hanswer := frameBefore_fp hr (frameBefore_fp ha h0)
  have hh := (FPPred.lt hk (Capped.field_dimensions_fp.2.comp hu)).ite_mem_FP
    (queryMessage_fp hd htail) (driverFinish_fp hanswer)
  refine mem_FP_of_eq hh fun z => ?_
  simp only [issueTicket,pack,List.flatMap_cons,List.flatMap_nil,natBits,Function.comp_apply]

-- uses: issueTicket_fp queryMessage_fp recordRow_fp rowCut_fp zeroTable_fp frameBefore_fp
theorem issueEdge_fp {u q r t : Word → Word}
    (hu : u ∈ FP) (hq : q ∈ FP) (hr : r ∈ FP) (ht : t ∈ FP) :
    (fun z => issueEdge (u z) (q z) (r z) (t z)) ∈ FP := by
  have h0 := constFn_mem_FP ([] : Word)
  have hrow := recordRow_fp hu (mem_FP_comp hq frameBody_fp)
  have hd := mem_FP_comp hrow rowCut_fp
  have hy := frameBefore_fp hu (frameBefore_fp hq (frameBefore_fp hr (frameBefore_fp ht h0)))
  have ha := zeroTable_fp (Capped.field_dimensions_fp.2.comp hu)
  have hh := (FPPred.lt (UnaryFn.const 0) (UnaryFn.length hq)).ite_mem_FP
      (queryMessage_fp hd hy) (issueTicket_fp hu hr ht (UnaryFn.const 0) ha)
  refine mem_FP_of_eq hh fun z => ?_
  simp only [issueEdge,pack,List.flatMap_cons,List.flatMap_nil,Function.comp_apply]

-- uses: issueEdge_fp emitTable_fp edgeRecord_fp constantMask_fp zeroTable_fp
theorem startSampling_fp : startSampling ∈ FP := by
  obtain ⟨hn,hm⟩ := Capped.field_dimensions_fp
  have hq := emitTable_fp (f:=fun z j => edgeRecord j 0 (constantMask (Capped.goodsField z) true)) hn
    (edgeRecord_fp UnaryFn.index (UnaryFn.const 0) (constantMask_fp true hm.lift))
  have hr := emitTable_fp (f:=fun z _ => constantMask (Capped.goodsField z) false) hn
    (constantMask_fp false hm.lift)
  have ht := emitTable_fp (f:=fun z _ => zeroTable (Capped.agentsField z)) hm (zeroTable_fp hn.lift)
  exact issueEdge_fp id_mem_FP hq hr ht

-- uses: issueTicket_fp ticketCodes_fp tableSet_fp
theorem acceptTicket_fp {u r t a j : Word → Word} {k : Word → ℕ}
    (hu : u ∈ FP) (hr : r ∈ FP) (ht : t ∈ FP) (hk : UnaryFn k) (ha : a ∈ FP) (hj : j ∈ FP) :
    (fun z => acceptTicket (u z) (r z) (t z) (k z) (a z) (j z)) ∈ FP := by
  have hv := mem_FP_comp (fieldAt_fp ht hk) ticketCodes_fp
  have hs := fieldAt_fp hv (cappedNat_fp hj (packedCount_fp.comp hv))
  have h := issueTicket_fp hu hr ht (hk.add (UnaryFn.const 1)) (tableSet_fp ha hk hs)
  refine mem_FP_of_eq h fun z => ?_
  simp only [acceptTicket,Function.comp_apply]

-- uses: issueEdge_fp recordColor_fp recordBranch_fp recordLabel_fp maskBoth_fp pendingChildrenWords_fp recordFirst_fp tableSet_fp advanceCounts_fp
theorem acceptEdge_fp {u q r t j : Word → Word}
    (hu : u ∈ FP) (hq : q ∈ FP) (hr : r ∈ FP) (ht : t ∈ FP) (hj : j ∈ FP) :
    (fun z => acceptEdge (u z) (q z) (r z) (t z) (j z)) ∈ FP := by
  have he := mem_FP_comp hq frameBody_fp
  have hi := recordColor_fp hu he
  have hb := recordBranch_fp hu he
  have hs := recordLabel_fp hu he hj
  have hl := maskBoth_fp (fieldAt_fp he (UnaryFn.const 2)) hs
  have hqs := Cobham.appendFn_mem_FP
    (pendingChildrenWords_fp (Capped.field_dimensions_fp.1.comp hu) hi (hb.add (UnaryFn.const 1)) hl)
    (mem_FP_comp hq frameRest_fp)
  have hrs := (FPPred.eq (recordFirst_fp hu he) (UnaryFn.const 0)).ite_mem_FP (tableSet_fp hr hi hs) hr
  have hh := issueEdge_fp hu hqs hrs (advanceCounts_fp ht hl hb)
  refine mem_FP_of_eq hh fun z => ?_
  simp only [acceptEdge,Function.comp_apply]

-- uses: startSampling_fp acceptEdge_fp acceptTicket_fp
theorem sampleProgram_fp : sampleProgram ∈ FP := by
  have hf (i : ℕ) : (fun z => fieldAt z i) ∈ FP := fieldAt_fp id_mem_FP (UnaryFn.const i)
  have hk := cappedNat_fp (hf 5) (Capped.field_dimensions_fp.2.comp (hf 1))
  have he := acceptEdge_fp (hf 1) (hf 2) (hf 3) (hf 4) (hf 0)
  have ht := acceptTicket_fp (hf 1) (hf 3) (hf 4) hk (hf 6) (hf 0)
  have h := (FPPred.eq packedCount_fp (UnaryFn.const 2)).ite_mem_FP startSampling_fp
    ((FPPred.lt (UnaryFn.const 0) (UnaryFn.length (hf 2))).ite_mem_FP he ht)
  refine mem_FP_of_eq h fun z => ?_
  simp only [sampleProgram]

end SantaClaus
