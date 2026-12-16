import SantaClaus.Appendix.SamplerProtocol
import SantaClaus.Appendix.RowSelector
import SantaClaus.Appendix.MessageWords
import SantaClaus.Appendix.FrontierWords

/-! Exact field access in the queue and ticket phases. -/
noncomputable section
namespace SantaClaus
open scoped Classical

variable {I : Inst} (D : RequestLaw I) (e : PendingEdge I)

def rowEntries (D : RequestLaw I) (i : Fin I.n) :=
  (D.rows i).map fun x => (bundleBits x.1,x.2)

-- uses: requestDimensions
theorem pending_fields :
    recordColor (requestLawBits I D) (pendingWord e) = e.color.val ∧
    recordFirst (requestLawBits I D) (pendingWord e) = e.first.elim 0 (fun i => i.val + 1) ∧
    fieldAt (pendingWord e) 2 = bundleBits e.live := by
  have h0 : fieldAt (pendingWord e) 0 = natBits e.color.val := by
    rw [pendingWord,fieldAt_pack _ _ (by simp)]
    rfl
  have h1 : fieldAt (pendingWord e) 1 = natBits (e.first.elim 0 (fun i => i.val + 1)) := by
    rw [pendingWord,fieldAt_pack _ _ (by simp)]
    rfl
  have hb : e.first.elim 0 (fun i => i.val + 1) ≤ I.n := by
    cases e.first with
    | none => exact Nat.zero_le _
    | some i => exact i.isLt
  rw [recordColor,recordFirst,h0,h1,(requestDimensions D).1,cappedNat_bits e.color.isLt.le,
    cappedNat_bits hb]
  refine ⟨rfl,rfl,?_⟩
  rw [pendingWord,fieldAt_pack _ _ (by simp)]
  rfl

-- uses: pending_fields
theorem pending_branch :
    recordBranch (requestLawBits I D) (pendingWord e) = e.branch.val := by
  rw [recordBranch,(pending_fields D e).1,(pending_fields D e).2.1,PendingEdge.branch]
  cases e.first <;> simp

-- uses: pending_fields
theorem recordRow_exact :
    recordRow (requestLawBits I D) (pendingWord e) = weightedRow (rowEntries D e.color) := by
  rw [recordRow,(pending_fields D e).1,requestLawBits,fieldAt_pack _ _ (by simp)]
  simp only [List.getElem_cons_succ,List.getElem_cons_zero,fieldAt_tab,rowEntries,
    weightedRow,List.map_map,Function.comp_def]

-- uses: rowCut_exact rowDenominator_spec recordRow_exact
theorem recordCut_exact :
    rowCut (recordRow (requestLawBits I D) (pendingWord e)) =
      natBits (rowDenominator (D.rows e.color) - 1) := by
  have hd : ((rowEntries D e.color).map fun x => x.2.den).prod = rowDenominator (D.rows e.color) := by
    simp [rowEntries,List.map_map,rowDenominator,Function.comp_def]
  rw [recordRow_exact,rowCut_exact _ (hd.symm ▸ (rowDenominator_spec _).1),hd]

-- uses: requestedIndex selectRowWord_exact recordRow_exact
theorem recordLabel_exact {j : ℕ} (hj : j < rowDenominator (D.rows e.color)) :
    recordLabel (requestLawBits I D) (pendingWord e) (natBits j) =
      bundleBits (rowLabel D e.color j) := by
  let l := rowEntries D e.color
  have ha (i : ℕ) (hi : i < (D.rows e.color).length) :
      entryWeight l i = (D.rows e.color)[i].2 := by
    have hi' : i < l.length := by simpa [l,rowEntries] using hi
    rw [entryWeight,List.getElem?_eq_getElem hi']
    simp [l,rowEntries]
  obtain ⟨i,hi,hB,hu,hl⟩ := requestedIndex D e.color hj (entryWeight l) ha
  have hd : (l.map fun x => x.2.den).prod = rowDenominator (D.rows e.color) := by
    simp [l,rowEntries,List.map_map,rowDenominator,Function.comp_def]
  have hi' : i < l.length := by simpa [l,rowEntries] using hi
  rw [recordLabel,recordRow_exact,selectRowWord_exact l (j:=j) hi' hd hu hl]
  simp only [l,rowEntries,List.getElem_map,hB]

-- uses: pendingChildrenWords_exact
theorem childrenWords_exact (B : Finset (Fin I.m)) :
    pendingChildrenWords I.n e.color.val (e.branch.val+1) (bundleBits (e.survivors B)) =
      pack ((e.children B).map pendingWord) := by
  rw [pendingChildrenWords_exact,PendingEdge.children]
  split
  · rfl
  · rw [List.map_map]
    rfl

-- uses: tableSet_tab
theorem saveWord_exact (R : Requested I) (B : Finset (Fin I.m)) :
    (if e.first.elim 0 (fun i => i.val+1) = 0
      then tableSet (rootsWord R) e.color.val (bundleBits B) else rootsWord R) =
        rootsWord (e.save R B) := by
  rw [PendingEdge.save]
  cases e.first with
  | some j => simp
  | none =>
    simp only [Option.elim_none,ite_true,rootsWord,tableSet_tab]
    apply congrArg tab
    funext i
    by_cases hi : i = e.color
    · simp [hi]
    · simp [hi]

-- uses: ticketCodes_exact
theorem ticketWords_exact (T : TicketTable I) (g : Fin I.m) :
    ticketCodes (fieldAt (countsWord T) g.val) = pack ((ticketOptions T g).map
      fun j => natBits (j.elim 0 fun i => i.val + 1)) := by
  rw [countsWord,fieldAt_tab]
  exact ticketCodes_exact _

-- uses: ticketWords_exact
theorem readTicket_exact (T : TicketTable I) (g : Fin I.m) {j : ℕ}
    (hj : j < (ticketOptions T g).length) :
    let v := ticketCodes (fieldAt (countsWord T) g.val)
    fieldAt v (cappedNat (natBits j) (packedCount v)) =
      natBits ((ticketWinner T g j).elim 0 fun i => i.val + 1) := by
  dsimp only
  rw [ticketWords_exact,packedCount_pack,List.length_map,cappedNat_bits hj.le,
    fieldAt_pack _ _ (by simpa using hj),List.getElem_map,ticketWinner,dite_eq_left hj]
  rfl

-- uses: tableSet_tab
theorem awardWord_exact (a : Alloc I) (g : Fin I.m) (j : Option (Fin I.n)) :
    tableSet (out I a) g.val (natBits (j.elim 0 fun i => i.val+1)) =
      out I (Function.update a g j) := by
  rw [out,out,tableSet_tab]
  apply congrArg tab
  funext i
  by_cases hi : i = g
  · simp [hi]
  · simp [hi]

end SantaClaus
