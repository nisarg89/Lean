import SantaClaus.Appendix.MessageExact
import SantaClaus.Appendix.ProgramWords
import SantaClaus.Appendix.SamplerImplementation

/-! Correctness of every reachable call of the single deterministic transducer. -/
noncomputable section
namespace SantaClaus

variable {I : Inst} (D : RequestLaw I) (R : Requested I) (T : TicketTable I)

-- uses: requestDimensions ticketWords_exact
theorem issueTicket_exact (k : ℕ) (a : Alloc I) :
    issueTicket (requestLawBits I D) (rootsWord R) (countsWord T) k (out I a) =
      (ticketStage D R T k a).bits := by
  unfold issueTicket
  rw [(requestDimensions D).2.1,ticketStage]
  by_cases hk : k < I.m
  · rw [ite_eq_left hk,dite_eq_left hk]
    have he := ticketWords_exact T ⟨k,hk⟩
    change ticketCodes (fieldAt (countsWord T) k) = _ at he
    rw [he,packedCount_pack,List.length_map]
    rfl
  · rw [ite_eq_right hk,dite_eq_right hk]
    rfl

-- uses: issueTicket_exact requestDimensions recordCut_exact zeroTable_exact
theorem issueEdge_exact (q : List (PendingEdge I)) :
    issueEdge (requestLawBits I D) (pack (q.map pendingWord)) (rootsWord R) (countsWord T) =
      (edgeStage D q R T).bits := by
  cases q with
  | nil =>
    have ha : zeroTable I.m = out I (fun _ => none) := by
      rw [zeroTable_exact]
      rfl
    simp only [issueEdge,List.map_nil,show pack [] = [] from rfl,List.length_nil,
      lt_self_iff_false,ite_false,edgeStage,(requestDimensions D).2.1,ha]
    exact issueTicket_exact D R T 0 (fun _ => none)
  | cons e q =>
    have hlen : 0 < (pack ((e::q).map pendingWord)).length := by simp [pack,frame]
    rw [issueEdge,ite_eq_left hlen,List.map_cons,frameBody_pack,recordCut_exact,edgeStage]
    rfl

-- uses: issueEdge_exact requestDimensions emitTable_exact zeroTable_exact constantMask_bits
theorem startSampling_exact :
    startSampling (requestLawBits I D) =
      (edgeStage D (initialQueue I) (fun _ => ∅) 0).bits := by
  have hq : emitTable I.n (fun j => edgeRecord j 0 (constantMask I.m true)) =
      pack ((initialQueue I).map pendingWord) := by
    rw [initialQueue,List.map_map,← List.ofFn_eq_map]
    apply emitTable_exact
    intro i
    rw [constantMask_bits]
    rfl
  have hr : emitTable I.n (fun _ => constantMask I.m false) = rootsWord (I:=I) (fun _ => ∅) := by
    apply emitTable_exact
    intro i
    rw [constantMask_bits]
    rfl
  have ht : emitTable I.m (fun _ => zeroTable I.n) = countsWord (I:=I) 0 := by
    apply emitTable_exact
    intro g
    rw [zeroTable_exact]
    rfl
  simp only [startSampling,(requestDimensions D).1,(requestDimensions D).2.1,hq,hr,ht]
  exact issueEdge_exact D _ _ _

-- uses: issueTicket_exact readTicket_exact awardWord_exact
theorem acceptTicket_exact (g : Fin I.m) (a : Alloc I) {j : ℕ} (hj : j < (ticketOptions T g).length) :
    acceptTicket (requestLawBits I D) (rootsWord R) (countsWord T) g.val (out I a) (natBits j) =
      (ticketStage D R T (g.val+1) (Function.update a g (ticketWinner T g j))).bits := by
  simp only [acceptTicket,readTicket_exact T g hj,awardWord_exact]
  exact issueTicket_exact D R T _ _

-- uses: issueEdge_exact pending_fields pending_branch recordLabel_exact requestDimensions maskBoth_bits childrenWords_exact saveWord_exact advanceCounts_exact
theorem acceptEdge_exact (e : PendingEdge I) (q : List (PendingEdge I))
    {j : ℕ} (hj : j < rowDenominator (D.rows e.color)) :
    let B := rowLabel D e.color j
    acceptEdge (requestLawBits I D) (pack ((e :: q).map pendingWord))
      (rootsWord R) (countsWord T) (natBits j) =
      (edgeStage D (e.children B ++ q) (e.save R B) (T + e.earned B)).bits := by
  let B := rowLabel D e.color j
  obtain ⟨h1,h2,h3⟩ := pending_fields D e
  have hl : maskBoth (bundleBits e.live) (bundleBits B) = bundleBits (e.survivors B) :=
    maskBoth_bits _ _
  have ht : advanceCounts (countsWord T) (bundleBits (e.survivors B)) e.branch.val =
      countsWord (T + e.earned B) := advanceCounts_exact T (e.survivors B) e.branch
  have hq : pack ((e.children B).map pendingWord) ++ pack (q.map pendingWord) =
      pack ((e.children B ++ q).map pendingWord) := by simp [pack]
  simp only [acceptEdge,List.map_cons,frameBody_pack,frameRest_pack,
    recordLabel_exact D e hj,pending_branch D e,h1,h2,h3,(requestDimensions D).1]
  rw [hl,childrenWords_exact,saveWord_exact,ht,hq]
  exact issueEdge_exact D _ _ _

-- uses: requestDimensions startSampling_exact acceptEdge_exact acceptTicket_exact
theorem sampleProgram_exact : ImplementsSampler sampleProgram D := by
  refine ⟨(requestDimensions D).2.2,?_,?_,?_⟩
  · have h : packedCount (requestLawBits I D) = 2 := by
      rw [requestLawBits,packedCount_pack]
      rfl
    rw [sampleProgram,h,ite_eq_left rfl,startSampling_exact]
  · intro e q R T j hj
    have hlen : 0 < (pack ((e::q).map pendingWord)).length := by simp [pack,frame]
    change sampleProgram (pack [natBits j,requestLawBits I D,pack ((e::q).map pendingWord),
      rootsWord R,countsWord T]) = _
    rw [sampleProgram,packedCount_pack,ite_eq_right (by simp)]
    simp (disch := simp) only [fieldAt_pack,List.getElem_cons_succ,List.getElem_cons_zero]
    rw [ite_eq_left hlen]
    exact acceptEdge_exact D R T e q hj
  · intro R T g a j hj
    change sampleProgram (pack [natBits j,requestLawBits I D,[],rootsWord R,
      countsWord T,natBits g.val,out I a]) = _
    rw [sampleProgram,packedCount_pack,ite_eq_right (by simp)]
    simp (disch := simp) only [fieldAt_pack,List.getElem_cons_succ,List.getElem_cons_zero,
      List.length_nil,lt_self_iff_false,ite_false,(requestDimensions D).2.1,cappedNat_bits g.isLt.le]
    exact acceptTicket_exact D R T g a hj

end SantaClaus
