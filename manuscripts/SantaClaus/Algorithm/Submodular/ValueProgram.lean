import SantaClaus.Algorithm.Submodular.Contracts
import FairDivision.SC.SupportingWeights
import Algorithms.SC.Oracle.Compile
import Algorithms.SC.Padding
import Algorithms.SC.Scale
import Algorithms.SC.SupportPermutation
import SantaClaus.Appendix.MaskWords
import SantaClaus.Hardness.ListMeter
import SantaClaus.Hardness.ScanControl
import Mathlib.Data.List.Forall2

/-! Implement the elementary requests as charged value-only dialogues. -/
noncomputable section
open scoped Classical
namespace SantaClaus.Submodular

open Complexity

/-- Resource bounds of a stage whose input may contain framed intermediate state. -/
def StageRuns (P : OracleProgram) (I : SMInst) (input output : Word)
    (maxQueries : ℕ) (time : ℝ) : Prop :=
  ∃ q ≤ maxQueries, OracleRuns P (valueOracle I) input output q time

def wordBudget (C d n m B w : ℕ) : ℝ :=
  (C : ℝ) * ((n : ℝ) + m + B + w + 1) ^ d

def gainWord {m : ℕ} (f : SMValuation m) (S : Finset (Fin m)) : Word :=
  pack [ratBits (f S), tab (fun g : Fin m => ratBits (f.marginal S g))]

def orderWord {m : ℕ} (order : List (Fin m)) : Word :=
  pack (order.map (fun g => natBits g.val))

-- uses: valueOracle_reply
theorem querySet :
    ∃ (P : OracleProgram) (C d : ℕ), ∀ (I : SMInst) (i : Fin I.n) (S : Finset (Fin I.m)),
      let w := pack [natBits I.n, natBits I.m, valuePacket i S]
      OracleRuns P (valueOracle I) w (ratBits (I.v i S)) 1
        (wordBudget C d I.n I.m I.B w.length) := by
  let packet (w : Word) := fieldAt w 2
  let finish (w : Word) := fieldAt w 1
  have hpacket : packet ∈ FP := fieldAt_fp id_mem_FP (UnaryFn.const 2)
  have hfinish : finish ∈ FP := fieldAt_fp id_mem_FP (UnaryFn.const 1)
  obtain ⟨P, C, d, hP⟩ := OracleProgram.implementQuery hpacket (constFn_mem_FP []) hfinish
  refine ⟨P, C, d, ?_⟩
  intro I i S
  let w := pack [natBits I.n, natBits I.m, valuePacket i S]
  change OracleRuns P (valueOracle I) w (ratBits (I.v i S)) 1
    (wordBudget C d I.n I.m I.B w.length)
  have hquery : valueOracle I (packet w) = some (ratBits (I.v i S)) := by
    have hw : packet w = valuePacket i S := by simp [packet, w, fieldAt_pack]
    rw [hw]
    exact valueOracle_reply I i S
  have h := hP (valueOracle I) w (ratBits (I.v i S)) hquery
  have he : finish (OracleProgram.resumeInput [] (ratBits (I.v i S))) =
      ratBits (I.v i S) := by
    simp [finish, OracleProgram.resumeInput, fieldAt_pack]
  rw [he] at h
  apply h.mono
  unfold wordBudget
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d) (by positivity)
  have hB : ((ratBits (I.v i S)).length : ℝ) ≤ I.B := by exact_mod_cast I.bits_le i S
  linarith [Nat.cast_nonneg (α := ℝ) I.n, Nat.cast_nonneg (α := ℝ) I.m]

private def batchState (pending replies : List Word) : Word := pack [pack pending, pack replies]

private def batchPacket (w : Word) : Word := fieldAt (fieldAt w 0) 0

private def batchTail (w : Word) : Word := frameRest (fieldAt (frameBody w) 0)

private def batchReplies (w : Word) : Word := fieldAt (frameBody w) 1 ++ frame (fieldAt w 1)

private def batchFinish (w : Word) : Word :=
  if (batchTail w).length = 0 then oracleLoopDone (batchReplies w)
  else oracleLoopNext (pack [batchTail w, batchReplies w])

private theorem packTwo_fp {f g : Word → Word} (hf : f ∈ FP) (hg : g ∈ FP) :
    (fun w => pack [f w, g w]) ∈ FP := by
  simpa [pack] using (Cobham.appendFn_mem_FP (frame_fp hf) (frame_fp hg))

private theorem batchPacket_fp : batchPacket ∈ FP :=
  fieldAt_fp (fieldAt_fp id_mem_FP (UnaryFn.const 0)) (UnaryFn.const 0)

private theorem batchFinish_fp : batchFinish ∈ FP := by
  have htail : batchTail ∈ FP :=
    mem_FP_comp (f := fun w => fieldAt (frameBody w) 0) (g := frameRest)
      (fieldAt_fp frameBody_fp (UnaryFn.const 0)) frameRest_fp
  have hreply : batchReplies ∈ FP := Cobham.appendFn_mem_FP
    (fieldAt_fp frameBody_fp (UnaryFn.const 1)) (frame_fp (fieldAt_fp id_mem_FP (UnaryFn.const 1)))
  exact (FPPred.eq (UnaryFn.length htail) (UnaryFn.const 0)).ite_mem_FP
    (packTwo_fp (constFn_mem_FP [false]) hreply)
    (packTwo_fp (constFn_mem_FP [true]) (packTwo_fp htail hreply))

private theorem batchFinish_exact (p answer : Word) (pending replies : List Word) :
    batchFinish (OracleProgram.resumeInput (batchState (p :: pending) replies) answer) =
      if pending = [] then oracleLoopDone (pack (replies ++ [answer]))
      else oracleLoopNext (batchState pending (replies ++ [answer])) := by
  have ht : batchTail (OracleProgram.resumeInput (batchState (p :: pending) replies) answer) =
      pack pending := by
    simp [batchTail, OracleProgram.resumeInput, batchState, frameBody_pack, fieldAt_pack, frameRest_pack]
  have hr : batchReplies (OracleProgram.resumeInput (batchState (p :: pending) replies) answer) =
      pack (replies ++ [answer]) := by
    change fieldAt (frameBody (pack [batchState (p :: pending) replies, answer])) 1 ++
      frame (fieldAt (pack [batchState (p :: pending) replies, answer]) 1) = _
    rw [frameBody_pack]
    have hfirst : fieldAt (batchState (p :: pending) replies) 1 = pack replies := by
      simp [batchState, fieldAt_pack]
    have hsecond : fieldAt (pack [batchState (p :: pending) replies, answer]) 1 = answer := by
      simp [fieldAt_pack]
    rw [hfirst, hsecond]
    simp [pack]
  rw [batchFinish, ht, hr]
  cases pending with
  | nil => simp [pack]
  | cons q qs => simp [batchState, pack, frame]

private theorem batchState_length (pending replies : List Word) :
    (batchState pending replies).length = 2 * (pack pending).length + 2 * (pack replies).length + 2 := by
  simp [batchState, pack, frame]
  omega

private theorem pack_list_length (ps : List Word) : ps.length ≤ (pack ps).length := by
  simpa [tab, List.ofFn_getElem] using table_width (fun i : Fin ps.length => ps[i])

private theorem pack_length_bound (words : List Word) (B : ℕ) (h : ∀ w ∈ words, w.length ≤ B) :
    (pack words).length ≤ words.length * (2 * B + 1) := by
  induction words with
  | nil => simp [pack]
  | cons w rest ih =>
    have hw := h w (List.mem_cons_self ..)
    have hr : ∀ w ∈ rest, w.length ≤ B := fun w hw => h w (List.mem_cons_of_mem _ hw)
    have hh := ih hr
    change (frame w ++ pack rest).length ≤ (rest.length + 1) * (2 * B + 1)
    rw [Nat.add_mul, one_mul]
    simp only [frame, List.length_append, List.length_replicate, List.length_cons]
    omega

private theorem tab_reply_length {n : ℕ} (f : Fin n → Word) (B : ℕ) (h : ∀ i, (f i).length ≤ B) :
    (tab f).length ≤ n * (2 * B + 1) := by
  have hp := pack_length_bound (List.ofFn f) B (by
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact h i)
  simpa [tab] using hp

private theorem batchTrace {P : OracleProgram} {C d : ℕ}
    (hP : ∀ (oracle : WordOracle) input reply,
      oracle (batchPacket input) = some reply →
      OracleRuns P oracle input (batchFinish (OracleProgram.resumeInput input reply)) 1
        ((C : ℝ) * (input.length + reply.length + 1 : ℝ) ^ d))
    {oracle : WordOracle} {pending answers : List Word}
    (hanswers : List.Forall₂ (fun p r => oracle p = some r) pending answers)
    (hne : pending ≠ []) (already : List Word) (L : ℝ) (hL : 1 ≤ L)
    (hsize : (pack pending).length + (pack answers).length + (pack already).length ≤ L) :
    OracleLoopTrace P oracle pending.length (batchState pending already) (pack (already ++ answers))
      pending.length ((pending.length : ℝ) * ((C : ℝ) * (5 * L) ^ d)) := by
  induction hanswers generalizing already with
  | nil => exact False.elim (hne rfl)
  | @cons p reply pending answers hab htail ih =>
    let bound := (C : ℝ) * (5 * L) ^ d
    have hpacket : batchPacket (batchState (p :: pending) already) = p := by
      simp [batchPacket, batchState, fieldAt_pack]
    have hcall := hP oracle (batchState (p :: pending) already) reply (by rw [hpacket]; exact hab)
    rw [batchFinish_exact] at hcall
    have hrep : (reply.length : ℝ) ≤ (pack (reply :: answers)).length := by
      have hh : reply.length ≤ (pack (reply :: answers)).length := by simp [pack, frame]
      exact_mod_cast hh
    have hwidth : ((batchState (p :: pending) already).length : ℝ) + reply.length + 1 ≤ 5 * L := by
      rw [batchState_length]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (pack (p :: pending)).length,
        Nat.cast_nonneg (α := ℝ) (pack already).length]
    have hcall' := hcall.mono (show (C : ℝ) *
        ((batchState (p :: pending) already).length + reply.length + 1 : ℝ) ^ d ≤ bound from
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hwidth d) (by positivity))
    by_cases hz : pending = []
    · subst pending
      cases htail
      simpa using (OracleLoopTrace.done (fuel := 0) (by simpa using hcall'))
    · simp only [hz, ite_false] at hcall'
      have hsize' : (pack pending).length + (pack answers).length + (pack (already ++ [reply])).length ≤ L := by
        have hpa : (pack pending).length ≤ (pack (p :: pending)).length := by simp [pack]
        have hr : (pack answers).length + (pack (already ++ [reply])).length =
            (pack (reply :: answers)).length + (pack already).length := by
          simp [pack]
          omega
        have hpa' : ((pack pending).length : ℝ) ≤ (pack (p :: pending)).length := by exact_mod_cast hpa
        have hr' : ((pack answers).length : ℝ) + (pack (already ++ [reply])).length =
            ((pack (reply :: answers)).length : ℝ) + (pack already).length := by exact_mod_cast hr
        linarith
      have hnext := OracleLoopTrace.next hcall' (ih hz (already ++ [reply]) hsize')
      have hout : (already ++ [reply]) ++ answers = already ++ reply :: answers := by simp
      rw [hout] at hnext
      convert hnext using 1 <;> simp only [List.length_cons, Nat.cast_add, Nat.cast_one] <;> ring

/-- Execute the encoded list of legal requests in order, keeping each reply in its own frame. -/
-- uses: OracleProgram.implementQuery OracleProgram.boundedLoop OracleProgram.branch packedCount_fp
theorem queryBatch :
    ∃ (P : OracleProgram) (C d : ℕ), ∀ (oracle : WordOracle) (packets answers : List Word),
      packets ≠ [] → List.Forall₂ (fun p r => oracle p = some r) packets answers →
      OracleRuns P oracle (pack packets) (pack answers) packets.length
        ((C : ℝ) * ((pack packets).length + (pack answers).length + 1 : ℝ) ^ d) := by
  obtain ⟨Body, B, b, hBody⟩ := OracleProgram.implementQuery batchPacket_fp id_mem_FP batchFinish_fp
  obtain ⟨Loop, F, f, hLoop⟩ := OracleProgram.boundedLoop Body
  let seedWord (w : Word) := pack [natBits (packedCount w), pack [w, []]]
  have hInit : seedWord ∈ FP := packTwo_fp (bits_mem_FP packedCount_fp)
    (packTwo_fp id_mem_FP (constFn_mem_FP []))
  let prepare (w : Word) := branchInput false (seedWord w)
  have hPrepare : prepare ∈ FP := packTwo_fp (constFn_mem_FP [false]) hInit
  obtain ⟨Prep, A, a, hPrep⟩ := runs_of_fp hPrepare
  obtain ⟨P, C, d, hP⟩ := OracleProgram.branch Prep Loop Loop
  let T : Scale (List Word × List Word) := ⟨fun z => (pack z.1).length + (pack z.2).length + 1,
    fun z => by linarith [Nat.cast_nonneg (α := ℝ) (pack z.1).length,
      Nat.cast_nonneg (α := ℝ) (pack z.2).length]⟩
  let input (z : List Word × List Word) := pack z.1
  let init (z : List Word × List Word) := oracleLoopInput z.1.length (batchState z.1 [])
  let prepTime (z : List Word × List Word) := (A : ℝ) * ((input z).length + 1 : ℝ) ^ a
  let bodyTime (z : List Word × List Word) := (B : ℝ) * (5 * T.bound z) ^ b
  let loopTime (z : List Word × List Word) := (z.1.length : ℝ) * bodyTime z
  let runTime (z : List Word × List Word) := (F : ℝ) * (loopTime z + (init z).length + 1) ^ f
  have hpreRun (z : List Word × List Word) :
      Runs Prep (input z) (branchInput false (init z)) (prepTime z) := by
    have hp := hPrep (input z)
    change Runs Prep (input z) (branchInput false (seedWord (pack z.1))) (prepTime z) at hp
    have hnil : pack ([] : List Word) = [] := rfl
    simpa only [seedWord, packedCount_pack, init, oracleLoopInput, batchState, hnil] using hp
  have hpre : T.Small prepTime :=
    (T.self.mono (q := fun z => ((input z).length : ℝ)) (fun z => by
      dsimp only [input, T]
      linarith [Nat.cast_nonneg (α := ℝ) (pack z.2).length])).poly
      (fun _ => by positivity) A a
  have hinit : T.Small (fun z => ((init z).length : ℝ)) := by
    apply hpre.mono
    intro z
    have hh := (hpreRun z).length_le
    have hs : (init z).length ≤ (branchInput false (init z)).length := by
      simp [branchInput, pack, frame]
      omega
    exact (by exact_mod_cast hs : ((init z).length : ℝ) ≤ _).trans hh
  have hbody : T.Small bodyTime := by
    refine ⟨B * 5 ^ b, b, fun z => ?_⟩
    dsimp only [bodyTime]
    push_cast
    rw [mul_pow, mul_assoc]
  have hcount : T.Small (fun z => (z.1.length : ℝ)) := by
    apply T.self.mono
    intro z
    have hh : (z.1.length : ℝ) ≤ (pack z.1).length := by exact_mod_cast pack_list_length z.1
    dsimp only [T]
    linarith [Nat.cast_nonneg (α := ℝ) (pack z.2).length]
  have hloop : T.Small loopTime := hcount.mul hbody (fun _ => by positivity)
    (fun _ => by dsimp [bodyTime]; positivity)
  have hrun : T.Small runTime := (hloop.add hinit).poly
    (fun _ => by dsimp only [loopTime, bodyTime]; positivity) F f
  obtain ⟨K, e, hK⟩ := (hpre.add hrun).poly
    (fun _ => by dsimp only [prepTime, runTime, loopTime, bodyTime]; positivity) C d
  refine ⟨P, K, e, ?_⟩
  intro oracle packets answers hne hlegal
  let z := (packets, answers)
  have htrace : OracleLoopTrace Body oracle packets.length (batchState packets []) (pack answers)
      packets.length (loopTime z) := by
    have hw : (pack packets).length + (pack answers).length + (pack ([] : List Word)).length ≤ T.bound z := by
      simp [T, z, pack]
    simpa using batchTrace hBody hlegal hne [] (T.bound z) (T.one z) hw
  have hr : OracleRuns Loop oracle (init z) (pack answers) packets.length (runTime z) :=
    hLoop oracle _ _ _ _ _ htrace
  exact (hP oracle (input z) (init z) (pack answers) false _ _ _ (hpreRun z) hr).mono (hK z)

private theorem batchPipe {packets finish : Word → Word} (hpackets : packets ∈ FP) (hfinish : finish ∈ FP) :
    ∃ (P : OracleProgram) (C d : ℕ), ∀ (oracle : WordOracle) (input : Word) (qs rs : List Word),
      packets input = pack qs → List.Forall₂ (fun p r => oracle p = some r) qs rs →
      OracleRuns P oracle input (finish (pack [input, pack rs])) qs.length
        ((C : ℝ) * (input.length + (pack rs).length + 1 : ℝ) ^ d) := by
  obtain ⟨Batch, A, a, hA⟩ := queryBatch
  obtain ⟨Keep, B, b, hB⟩ := OracleProgram.retain Batch
  obtain ⟨Finish, C, c, hC⟩ := OracleProgram.implementPure hfinish
  obtain ⟨Go, D, d, hD⟩ := OracleProgram.seq Keep Finish
  let framed (w : Word) := pack [w, packets w]
  let selector (w : Word) := branchInput (decide ((packets w).length = 0)) (framed w)
  have hframed : framed ∈ FP := packTwo_fp id_mem_FP hpackets
  have hselector : selector ∈ FP := by
    apply mem_FP_of_eq ((FPPred.eq (UnaryFn.length hpackets) (UnaryFn.const 0)).ite_mem_FP
      (packTwo_fp (constFn_mem_FP [true]) hframed) (packTwo_fp (constFn_mem_FP [false]) hframed))
    intro w
    by_cases h : packets w = [] <;> simp [selector, branchInput, h]
  obtain ⟨Prep, E, e, hE⟩ := runs_of_fp hselector
  obtain ⟨P, F, f, hF⟩ := OracleProgram.branch Prep Finish Go
  let T : Scale (Word × Word) := ⟨fun x => (x.1.length : ℝ) + x.2.length + 1, fun x => by
    linarith [Nat.cast_nonneg (α := ℝ) x.1.length, Nat.cast_nonneg (α := ℝ) x.2.length]⟩
  let batchTime (x : Word × Word) := (A : ℝ) * ((packets x.1).length + x.2.length + 1 : ℝ) ^ a
  let retainedTime (x : Word × Word) := (B : ℝ) * (batchTime x + x.1.length + (packets x.1).length + 1 : ℝ) ^ b
  let postTime (x : Word × Word) := (C : ℝ) * ((pack [x.1, x.2]).length + 1 : ℝ) ^ c
  let goTime (x : Word × Word) := (D : ℝ) * (retainedTime x + postTime x + 1) ^ d
  let prepTime (x : Word × Word) := (E : ℝ) * (x.1.length + 1 : ℝ) ^ e
  have hinput : T.Small (fun x => (x.1.length : ℝ)) := T.self.mono fun x => by
    dsimp only [T]
    linarith [Nat.cast_nonneg (α := ℝ) x.2.length]
  have hanswers : T.Small (fun x => (x.2.length : ℝ)) := T.self.mono fun x => by
    dsimp only [T]
    linarith [Nat.cast_nonneg (α := ℝ) x.1.length]
  have hp : T.Small (fun x => ((packets x.1).length : ℝ)) := (Scale.fp hinput hpackets (fun _ => rfl)).size
  have hbatch : T.Small batchTime := (hp.add hanswers).poly (fun _ => by positivity) A a
  have hretain : T.Small retainedTime := ((hbatch.add hinput).add hp).poly
    (fun _ => by dsimp [batchTime]; positivity) B b
  have hpostLen : T.Small (fun x => ((pack [x.1, x.2]).length : ℝ)) := by
    apply ((T.const 2).mul T.self (fun _ => by norm_num) (fun x => zero_le_one.trans (T.one x))).mono
    intro x
    simp [pack, frame, T]
    linarith
  have hpost : T.Small postTime := hpostLen.poly (fun _ => by positivity) C c
  have hgo : T.Small goTime := (hretain.add hpost).poly (fun _ => by dsimp [retainedTime, postTime]; positivity) D d
  have hprep : T.Small prepTime := hinput.poly (fun _ => by positivity) E e
  obtain ⟨K, k, hK⟩ := ((hprep.add hgo).add hpost).poly (fun _ => by dsimp [prepTime, goTime, postTime]; positivity) F f
  refine ⟨P, K, k, ?_⟩
  intro oracle input qs rs hpq hlegal
  let x := (input, pack rs)
  have hsel := hE input
  change Runs Prep input (branchInput (decide ((packets input).length = 0)) (pack [input, packets input]))
    (prepTime x) at hsel
  rw [hpq] at hsel
  cases qs with
  | nil =>
    cases hlegal
    have h := hF oracle input (pack [input, pack []]) (finish (pack [input, pack []])) true 0 _ _
      (by simpa [pack] using hsel) (hC oracle _)
    apply h.mono
    refine le_trans ?_ (hK x)
    apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp [prepTime, postTime]; positivity) ?_ _) (by positivity)
    have hnon : 0 ≤ goTime x := by dsimp [goTime]; positivity
    change prepTime x + postTime x + 1 ≤ _
    linarith
  | cons q qs =>
    have hne : (pack (q :: qs)).length ≠ 0 := by simp [pack, frame]
    simp only [hne, decide_false] at hsel
    have hrun : OracleRuns Batch oracle (pack (q :: qs)) (pack rs) (q :: qs).length (batchTime x) := by
      simpa only [batchTime, x, hpq] using hA oracle (q :: qs) rs (by simp) hlegal
    have hkept : OracleRuns Keep oracle (pack [input, pack (q :: qs)]) (pack [input, pack rs]) (q :: qs).length
        (retainedTime x) := by
      simpa only [retainedTime, x, hpq] using hB oracle input (pack (q :: qs)) (pack rs) _ _ hrun
    have hgoRun : OracleRuns Go oracle (pack [input, pack (q :: qs)]) (finish (pack [input, pack rs]))
        (q :: qs).length (goTime x) := by
      simpa only [goTime, postTime, x, Nat.add_zero] using
        hD oracle _ _ _ _ 0 _ _ hkept (hC oracle (pack [input, pack rs]))
    have h := hF oracle input _ _ false _ _ _ hsel hgoRun
    apply h.mono
    refine le_trans ?_ (hK x)
    apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp [prepTime, goTime]; positivity) ?_ _) (by positivity)
    have hnon : 0 ≤ postTime x := by dsimp [postTime]; positivity
    change prepTime x + goTime x + 1 ≤ _
    linarith

private theorem expandDimension (k : ℕ) :
    ∃ (M : Machine) (C d : ℕ), ∀ (w : Word) (n : ℕ), fieldAt w k = natBits n →
      Runs M w (branchInput false (pack [List.replicate n true, w]))
        ((C : ℝ) * (w.length + n + 1 : ℝ) ^ d) := by
  let X := { x : Word × ℕ // fieldAt x.1 k = natBits x.2 }
  let input (x : X) := x.val.1
  let digit (x : X) := natBits x.val.2
  let unary (x : X) := List.replicate x.val.2 true
  let T : Scale X := ⟨fun x => (x.val.1.length : ℝ) + x.val.2 + 1, fun x => by
    linarith [Nat.cast_nonneg (α := ℝ) x.val.1.length, Nat.cast_nonneg (α := ℝ) x.val.2]⟩
  have hinput : T.Small (fun x => (input x).length) := T.self.mono fun x => by
    dsimp only [T, input]
    linarith [Nat.cast_nonneg (α := ℝ) x.val.2]
  have hn : T.Small (fun x => (x.val.2 : ℝ)) := T.self.mono fun x => by
    dsimp only [T]
    linarith [Nat.cast_nonneg (α := ℝ) x.val.1.length]
  have hf : Scale.Call T input digit := Scale.fp hinput (fieldAt_fp id_mem_FP (UnaryFn.const k))
    (fun (x : X) => x.property)
  have hlen : T.Small (fun x => (digit x).length) := hf.size
  have hdecode : Scale.Call T digit unary := by
    refine ⟨decodeUnary, fun x => 5 * (x.val.2 : ℝ) + 4 * (digit x).length + 3, ?_, ?_⟩
    · have h₁ := (T.const 5).mul hn (fun _ => by norm_num) (fun _ => by positivity)
      have h₂ := (T.const 4).mul hlen (fun _ => by norm_num) (fun _ => by positivity)
      exact (h₁.add h₂).add (T.const 3)
    · intro x
      exact decodeUnary_bits x.val.2
  let finish (s : Word) := branchInput false (pack [frameRest s, frameBody s])
  have hfinish : finish ∈ FP :=
    packTwo_fp (constFn_mem_FP [false]) (packTwo_fp frameRest_fp frameBody_fp)
  have hdone : Scale.Call T input (fun x => branchInput false (pack [unary x, input x])) := by
    apply ((hf.trans hdecode).retain hinput).map hfinish
    intro x
    change branchInput false (pack [frameRest (frame (input x) ++ unary x),
      frameBody (frame (input x) ++ unary x)]) = _
    rw [(frame_split _ _).1, (frame_split _ _).2]
  obtain ⟨M, C, d, hM⟩ := hdone.time
  exact ⟨M, C, d, fun w n hw => hM ⟨(w, n), hw⟩⟩

private theorem paddedBatch (index : ℕ) {packets finish : Word → Word}
    (hpackets : packets ∈ FP) (hfinish : finish ∈ FP) :
    ∃ (P : OracleProgram) (C d : ℕ), ∀ (oracle : WordOracle) (w : Word) (n : ℕ) (qs rs : List Word),
      fieldAt w index = natBits n → packets (pack [List.replicate n true, w]) = pack qs →
      List.Forall₂ (fun p r => oracle p = some r) qs rs →
      OracleRuns P oracle w (finish (pack [pack [List.replicate n true, w], pack rs])) qs.length
        ((C : ℝ) * (w.length + n + (pack rs).length + 1 : ℝ) ^ d) := by
  obtain ⟨Prep, A, a, hPrep⟩ := expandDimension index
  obtain ⟨Compute, B, b, hCompute⟩ := batchPipe hpackets hfinish
  obtain ⟨P, C, d, hP⟩ := OracleProgram.branch Prep Compute Compute
  let K := A + B * 4 ^ b + 1
  let e := a + b + 1
  refine ⟨P, C * K ^ d, e * d, ?_⟩
  intro oracle w n qs rs hindex hqs hlegal
  let pad := pack [List.replicate n true, w]
  let L : ℝ := w.length + n + (pack rs).length + 1
  have hL : 1 ≤ L := by
    dsimp only [L]
    linarith [Nat.cast_nonneg (α := ℝ) w.length, Nat.cast_nonneg (α := ℝ) n,
      Nat.cast_nonneg (α := ℝ) (pack rs).length]
  have hw : (w.length + n + 1 : ℝ) ≤ L := by dsimp only [L]; linarith [Nat.cast_nonneg (α := ℝ) (pack rs).length]
  have hpair : pad.length = 2 * n + 2 * w.length + 2 := by
    simp [pad, pack, frame]
    omega
  have hpad : (pad.length + (pack rs).length + 1 : ℝ) ≤ 4 * L := by
    rw [hpair]
    dsimp only [L]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) w.length, Nat.cast_nonneg (α := ℝ) n,
      Nat.cast_nonneg (α := ℝ) (pack rs).length]
  have hA : (A : ℝ) * (w.length + n + 1 : ℝ) ^ a ≤ (A : ℝ) * L ^ e :=
    mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) hw a).trans
      (pow_le_pow_right₀ hL (show a ≤ e by dsimp [e]; omega))) (by positivity)
  have hB : (B : ℝ) * (pad.length + (pack rs).length + 1 : ℝ) ^ b ≤ ((B * 4 ^ b : ℕ) : ℝ) * L ^ e := by
    calc
      _ ≤ (B : ℝ) * (4 * L) ^ b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpad b) (by positivity)
      _ = ((B * 4 ^ b : ℕ) : ℝ) * L ^ b := by push_cast; rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show b ≤ e by dsimp [e]; omega)) (by positivity)
  have hOne : 1 ≤ L ^ e := one_le_pow₀ hL
  have h := hP oracle w pad _ false _ _ _ (hPrep w n hindex) (hCompute oracle pad qs rs hqs hlegal)
  apply h.mono
  calc
    _ ≤ (C : ℝ) * ((K : ℝ) * L ^ e) ^ d := by
      apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d) (by positivity)
      dsimp only [K]
      push_cast at hB ⊢
      linarith only [hA, hB, hOne]
    _ = _ := by push_cast; rw [mul_pow, ← pow_mul, mul_assoc]

private theorem batch_budget (C d n m B k : ℕ) (w r : Word)
    (hk : k ≤ n + m + 1) (hr : r.length ≤ k * (2 * B + 1)) :
    (C : ℝ) * (w.length + (n + m : ℕ) + r.length + 1 : ℝ) ^ d ≤
      wordBudget (C * 4 ^ d) (2 * d) n m B w.length := by
  let L : ℝ := (n : ℝ) + m + B + w.length + 1
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hB : 0 ≤ (B : ℝ) := Nat.cast_nonneg _
  have hw : 0 ≤ (w.length : ℝ) := Nat.cast_nonneg _
  have hL : 1 ≤ L := by dsimp only [L]; linarith
  have hK : (k : ℝ) ≤ L := by
    have hh : (k : ℝ) ≤ (n : ℝ) + m + 1 := by exact_mod_cast hk
    dsimp only [L]
    linarith
  have hOther : (2 * (B : ℝ) + 1) ≤ 3 * L := by dsimp only [L]; linarith
  have hR : (r.length : ℝ) ≤ 3 * L ^ 2 := by
    have hh : (r.length : ℝ) ≤ (k : ℝ) * (2 * (B : ℝ) + 1) := by exact_mod_cast hr
    exact hh.trans ((mul_le_mul hK hOther (by positivity) (zero_le_one.trans hL)).trans_eq (by ring))
  have hrest : (w.length + (n + m : ℕ) + 1 : ℝ) ≤ L := by dsimp only [L]; push_cast; linarith
  have hsq : L ≤ L ^ 2 := le_self_pow₀ hL (by decide)
  unfold wordBudget
  change _ ≤ ((C * 4 ^ d : ℕ) : ℝ) * L ^ (2 * d)
  calc
    _ ≤ (C : ℝ) * (4 * L ^ 2) ^ d := by
      apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d) (by positivity)
      linarith
    _ = _ := by push_cast; rw [mul_pow, ← pow_mul, mul_assoc]

private def marginalPacket (w : Word) := fieldAt w 2

private def marginalBits (w : Word) := fieldAt (marginalPacket w) 1

private def addToMask (mask : Word) (j : ℕ) : Word :=
  emitList mask.length fun g => [decide (g = j ∨ mask[g]?.getD false = true)]

private def marginalPackets (w : Word) : Word :=
  frame (marginalPacket w) ++ emitTable (marginalBits w).length fun j =>
    pack [frameBody (marginalPacket w), addToMask (marginalBits w) j]

private theorem marginalPacket_fp : marginalPacket ∈ FP := fieldAt_fp id_mem_FP (UnaryFn.const 2)

private theorem marginalBits_fp : marginalBits ∈ FP := fieldAt_fp marginalPacket_fp (UnaryFn.const 1)

private theorem addToMask_fp {mask : Word → Word} {j : Word → ℕ} (hm : mask ∈ FP) (hj : UnaryFn j) :
    (fun w => addToMask (mask w) (j w)) ∈ FP := by
  unfold addToMask
  apply emitList_fp (UnaryFn.length hm)
  have test := (FPPred.eq UnaryFn.index hj.lift).or
    (FPPred.getBit (mem_FP_comp Cobham.fstBlock_mem_FP hm) UnaryFn.index)
  exact mem_FP_of_eq (test.ite_mem_FP (constFn_mem_FP [true]) (constFn_mem_FP [false])) (fun _ => by
    split <;> simp_all)

set_option maxHeartbeats 1200000 in
private theorem marginalPackets_fp : marginalPackets ∈ FP := by
  unfold marginalPackets
  apply Cobham.appendFn_mem_FP (frame_fp marginalPacket_fp)
  apply emitTable_fp (UnaryFn.length marginalBits_fp)
  have hp : (marginalPacket ∘ pairFst) ∈ FP := mem_FP_comp Cobham.fstBlock_mem_FP marginalPacket_fp
  have hm : (marginalBits ∘ pairFst) ∈ FP := mem_FP_comp Cobham.fstBlock_mem_FP marginalBits_fp
  exact packTwo_fp (mem_FP_comp hp frameBody_fp) (addToMask_fp hm UnaryFn.index)

private def marginalInput (I : SMInst) (i : Fin I.n) (S : Finset (Fin I.m)) : Word :=
  pack [natBits I.n, natBits I.m, valuePacket i S]

private theorem addToMask_exact {m : ℕ} (S : Finset (Fin m)) (j : Fin m) :
    addToMask (List.ofFn (fun g : Fin m => decide (g ∈ S))) j.val =
      List.ofFn (fun g : Fin m => decide (g ∈ insert j S)) := by
  rw [addToMask, List.length_ofFn, emitList_fin]
  conv_rhs => rw [List.ofFn_eq_map, ← List.flatMap_singleton' ((List.finRange m).map _), List.flatMap_map]
  apply List.flatMap_congr
  intro g _
  rw [List.getElem?_ofFn, dite_eq_left g.isLt]
  simp [Finset.mem_insert, Fin.ext_iff]

set_option maxHeartbeats 1200000 in
private theorem marginalPackets_exact (I : SMInst) (i : Fin I.n) (S : Finset (Fin I.m)) :
    marginalPackets (marginalInput I i S) =
      pack (valuePacket i S :: List.ofFn (fun g : Fin I.m => valuePacket i (insert g S))) := by
  have hp : marginalPacket (marginalInput I i S) = valuePacket i S := by
    simp [marginalPacket, marginalInput, fieldAt_pack]
  have hm : marginalBits (marginalInput I i S) = List.ofFn (fun g : Fin I.m => decide (g ∈ S)) := by
    rw [marginalBits, hp]
    simp [valuePacket, fieldAt_pack]
  have hb : frameBody (valuePacket i S) = natBits i.val := by simp [valuePacket, frameBody_pack]
  have htail : emitTable I.m (fun j => pack [natBits i.val,
      addToMask (List.ofFn (fun g : Fin I.m => decide (g ∈ S))) j]) =
      tab (fun g : Fin I.m => valuePacket i (insert g S)) := by
    apply emitTable_exact
    intro g
    rw [addToMask_exact S g]
    rfl
  rw [marginalPackets, hp, hm, hb, List.length_ofFn, htail]
  rfl

private def marginalFinish (w : Word) : Word :=
  let replies := fieldAt w 1
  let base := fieldAt replies 0
  pack [base, emitTable (packedCount replies - 1) fun g => ratOp .sub (fieldAt replies (g + 1)) base]

private theorem marginalFinish_fp : marginalFinish ∈ FP := by
  let replies (w : Word) := fieldAt w 1
  have hr : replies ∈ FP := fieldAt_fp id_mem_FP (UnaryFn.const 1)
  have hb : (fun w => fieldAt (replies w) 0) ∈ FP := fieldAt_fp hr (UnaryFn.const 0)
  have hr' : (replies ∘ pairFst) ∈ FP := mem_FP_comp Cobham.fstBlock_mem_FP hr
  exact packTwo_fp hb (emitTable_fp ((packedCount_fp.comp hr).sub (UnaryFn.const 1))
    (ratOp_fp .sub (fieldAt_fp hr' (UnaryFn.index.add (UnaryFn.const 1)))
      (fieldAt_fp hr' (UnaryFn.const 0))))

private theorem marginalFinish_exact (I : SMInst) (i : Fin I.n) (S : Finset (Fin I.m)) :
    let base := ratBits (I.v i S)
    let entries := List.ofFn (fun g : Fin I.m => ratBits (I.v i (insert g S)))
    marginalFinish (pack [marginalInput I i S, pack (base :: entries)]) = gainWord (I.valuation i) S := by
  intro base entries
  have hr : fieldAt (pack [marginalInput I i S, pack (base :: entries)]) 1 = pack (base :: entries) := by
    simp [fieldAt_pack]
  have hb : fieldAt (pack (base :: entries)) 0 = base := frameBody_pack _ _
  have hn : (base :: entries).length - 1 = I.m := by simp [entries]
  rw [marginalFinish, hr, hb, packedCount_pack, hn, gainWord]
  change pack [base, _] = pack [base, _]
  apply congrArg (fun x => pack [base, x])
  apply emitTable_exact
  intro g
  have hg : fieldAt (pack (base :: entries)) (g.val + 1) = ratBits (I.v i (insert g S)) := by
    rw [fieldAt_pack _ _ (by simp [entries]), List.getElem_cons_succ]
    simp [entries]
  rw [hg, show base = ratBits (I.v i S) from rfl, ratOp_exact]
  rfl

-- uses: querySet
theorem queryMarginals :
    ∃ (P : OracleProgram) (C d : ℕ), ∀ (I : SMInst) (i : Fin I.n) (S : Finset (Fin I.m)),
      let w := pack [natBits I.n, natBits I.m, valuePacket i S]
      StageRuns P I w (gainWord (I.valuation i) S) (I.m + 1)
        (wordBudget C d I.n I.m I.B w.length) := by
  obtain ⟨P, C, d, hP⟩ := batchPipe marginalPackets_fp marginalFinish_fp
  refine ⟨P, C * 4 ^ d, 2 * d, ?_⟩
  intro I i S
  let w := marginalInput I i S
  let qs := valuePacket i S :: List.ofFn (fun g : Fin I.m => valuePacket i (insert g S))
  let rs := ratBits (I.v i S) :: List.ofFn (fun g : Fin I.m => ratBits (I.v i (insert g S)))
  have hq : qs.length = I.m + 1 := by simp [qs]
  have hlegal : List.Forall₂ (fun p r => valueOracle I p = some r) qs rs := by
    refine List.Forall₂.cons (R := fun p r => valueOracle I p = some r) (valueOracle_reply I i S) ?_
    apply List.forall₂_of_length_eq_of_get (by simp)
    intro j hj hk
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact valueOracle_reply I i _
  have hresult := hP (valueOracle I) w qs rs (marginalPackets_exact I i S) hlegal
  rw [marginalFinish_exact I i S, hq] at hresult
  have hr : (pack rs).length ≤ (I.m + 1) * (2 * I.B + 1) := by
    apply (pack_length_bound rs I.B ?_).trans (by simp [rs])
    intro word hword
    rcases List.mem_cons.mp hword with rfl | h
    · exact I.bits_le i S
    · obtain ⟨g, rfl⟩ := List.mem_ofFn.mp h
      exact I.bits_le i (insert g S)
  have hl : (C : ℝ) * (w.length + (pack rs).length + 1 : ℝ) ^ d ≤
      (C : ℝ) * (w.length + (I.n + I.m : ℕ) + (pack rs).length + 1 : ℝ) ^ d := by
    apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d) (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) (I.n + I.m)]
  exact ⟨I.m + 1, le_rfl, hresult.mono (hl.trans (batch_budget C d I.n I.m I.B (I.m + 1) w _ (by omega) hr))⟩


private def supportPublic (w : Word) := fieldAt w 1

private def supportOrder (w : Word) := fieldAt (supportPublic w) 4

private def supportGoods (w : Word) := (fieldAt w 0).length

private def supportCard (w : Word) := packedCount (supportOrder w)

private def listedBefore (order : Word) (count good : ℕ) : Prop :=
  ∃ j < count, fieldAt order j = natBits good

private def supportMask (w : Word) (count : ℕ) : Word :=
  emitList (supportGoods w) fun g => [decide (listedBefore (supportOrder w) count g)]

/-- Generate the requests on a support-order input with the unary goods count prepended. -/
def supportPackets (w : Word) : Word :=
  emitTable (supportCard w) fun j => pack [fieldAt (supportPublic w) 2, supportMask w (j + 1)]

private theorem supportPublic_fp : supportPublic ∈ FP := fieldAt_fp id_mem_FP (UnaryFn.const 1)

private theorem supportOrder_fp : supportOrder ∈ FP := fieldAt_fp supportPublic_fp (UnaryFn.const 4)

private theorem supportGoods_fp : UnaryFn supportGoods := UnaryFn.length (fieldAt_fp id_mem_FP (UnaryFn.const 0))

private theorem supportCard_fp : UnaryFn supportCard := packedCount_fp.comp supportOrder_fp

private theorem listedBefore_fp {ord : Word → Word} {n g : Word → ℕ} (ho : ord ∈ FP)
    (hn : UnaryFn n) (hg : UnaryFn g) : FPPred (fun w => listedBefore (ord w) (n w) (g w)) := by
  have hEq := FairDivision.Optimization.FPWordPredicates.wordEq
    (fieldAt_fp (mem_FP_comp Cobham.fstBlock_mem_FP ho) UnaryFn.index) (bits_mem_FP hg.lift)
  apply (FPPred.exists_lt hn hEq).of_iff
  intro w
  simp [listedBefore, pairFst_pair, pairSnd_pair, List.length_replicate, natBits]

private theorem supportMask_fp {w : Word → Word} {n : Word → ℕ} (hw : w ∈ FP) (hn : UnaryFn n) :
    (fun z => supportMask (w z) (n z)) ∈ FP := by
  unfold supportMask
  apply emitList_fp (supportGoods_fp.comp hw)
  have h := listedBefore_fp (mem_FP_comp (mem_FP_comp Cobham.fstBlock_mem_FP hw) supportOrder_fp)
    hn.lift UnaryFn.index
  exact mem_FP_of_eq (h.ite_mem_FP (constFn_mem_FP [true]) (constFn_mem_FP [false])) (fun _ => by
    split <;> simp_all)

-- uses: emitTable_fp emitList_fp
theorem supportPackets_fp : supportPackets ∈ FP := by
  unfold supportPackets
  apply emitTable_fp supportCard_fp
  have hpub : (fun w => supportPublic (pairFst w)) ∈ FP :=
    mem_FP_comp (f := pairFst) (g := supportPublic) Cobham.fstBlock_mem_FP supportPublic_fp
  have hagent : (fun w => fieldAt (supportPublic (pairFst w)) 2) ∈ FP :=
    fieldAt_fp hpub (UnaryFn.const 2)
  exact packTwo_fp hagent (supportMask_fp Cobham.fstBlock_mem_FP (UnaryFn.index.add (UnaryFn.const 1)))

def paddedSupportInput (I : SMInst) (i : Fin I.n) (T : ℚ) (order : List (Fin I.m)) : Word :=
  pack [List.replicate I.m true,
    pack [natBits I.n, natBits I.m, natBits i.val, ratBits T, orderWord order]]

private theorem supportOrder_exact (I : SMInst) (i : Fin I.n) (T : ℚ) (order : List (Fin I.m)) :
    supportOrder (paddedSupportInput I i T order) = orderWord order := by
  simp [supportOrder, supportPublic, paddedSupportInput, fieldAt_pack]

private theorem supportGoods_exact (I : SMInst) (i : Fin I.n) (T : ℚ) (order : List (Fin I.m)) :
    supportGoods (paddedSupportInput I i T order) = I.m := by
  simp [supportGoods, paddedSupportInput, fieldAt_pack]

private theorem supportCard_exact (I : SMInst) (i : Fin I.n) (T : ℚ) (order : List (Fin I.m)) :
    supportCard (paddedSupportInput I i T order) = order.length := by
  simp [supportCard, supportOrder_exact, orderWord, packedCount_pack]

private theorem supportOrder_at {m : ℕ} (order : List (Fin m)) (j : ℕ) (hj : j < order.length) :
    fieldAt (orderWord order) j = natBits (order[j]).val := by
  rw [orderWord, fieldAt_pack _ _ (by simpa using hj), List.getElem_map]

private theorem listedBefore_exact {m : ℕ} (order : List (Fin m)) (count : ℕ)
    (hc : count ≤ order.length) (g : Fin m) :
    listedBefore (orderWord order) count g.val ↔ g ∈ (order.take count).toFinset := by
  rw [List.mem_toFinset, List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, he⟩
    have hj' : j < order.length := hj.trans_le hc
    rw [supportOrder_at order j hj'] at he
    refine ⟨j, by simpa [List.length_take, min_eq_left hc] using hj, ?_⟩
    rw [List.getElem_take]
    exact Fin.ext (natBits_injective he)
  · rintro ⟨j, hj, he⟩
    have hj' : j < count := by simpa [List.length_take, min_eq_left hc] using hj
    rw [List.getElem_take] at he
    refine ⟨j, hj', ?_⟩
    rw [supportOrder_at order j (hj'.trans_le hc), he]

private theorem supportMask_exact (I : SMInst) (i : Fin I.n) (T : ℚ) (order : List (Fin I.m))
    (k : ℕ) (hk : k ≤ order.length) :
    supportMask (paddedSupportInput I i T order) k =
      List.ofFn (fun g : Fin I.m => decide (g ∈ (order.take k).toFinset)) := by
  rw [supportMask, supportGoods_exact, supportOrder_exact, emitList_fin]
  rw [List.ofFn_eq_map, ← List.flatMap_singleton' ((List.finRange I.m).map _), List.flatMap_map]
  apply List.flatMap_congr
  intro g _
  by_cases h : listedBefore (orderWord order) k g.val
  · simp [h, (listedBefore_exact order k hk g).mp h]
  · have hg : g ∉ order.take k := fun hm => h ((listedBefore_exact order k hk g).mpr (by simpa using hm))
    simp [h, hg]

-- uses: emitTable_exact
theorem supportPackets_exact (I : SMInst) (i : Fin I.n) (T : ℚ) (order : List (Fin I.m)) :
    supportPackets (paddedSupportInput I i T order) =
      tab (fun j : Fin order.length => valuePacket i (order.take (j.val + 1)).toFinset) := by
  rw [supportPackets, supportCard_exact]
  apply emitTable_exact
  intro j
  rw [supportMask_exact _ _ _ _ _ j.isLt]
  simp [supportPublic, paddedSupportInput, valuePacket, fieldAt_pack]

private def framedSearch (source target : Word) : ℕ :=
  (List.range (packedCount source)).findIdx fun j => decide (fieldAt source j = target)

private theorem framedSearch_fp {source target : Word → Word} (hs : source ∈ FP) (ht : target ∈ FP) :
    UnaryFn (fun w => framedSearch (source w) (target w)) := by
  let pred (w : Word) := fieldAt (source (pairFst w)) (pairSnd w).length = target (pairFst w)
  have hp : FPPred pred := FairDivision.Optimization.FPWordPredicates.wordEq
    (fieldAt_fp (mem_FP_comp Cobham.fstBlock_mem_FP hs) UnaryFn.index)
    (mem_FP_comp Cobham.fstBlock_mem_FP ht)
  apply ((packedCount_fp.comp hs).find hp).of_eq
  intro w
  simp only [framedSearch, pred, pairFst_pair, pairSnd_pair, List.length_replicate]

private def supportIndex (w : Word) (g : ℕ) : ℕ := framedSearch (supportOrder w) (natBits g)

set_option maxHeartbeats 3500000 in
private theorem supportIndex_fp {w : Word → Word} {g : Word → ℕ} (hw : w ∈ FP) (hg : UnaryFn g) :
    UnaryFn fun z => supportIndex (w z) (g z) := by
  unfold supportIndex
  let source := supportOrder ∘ w
  let target (z : Word) := natBits (g z)
  have hs : source ∈ FP := mem_FP_comp (f := w) (g := supportOrder) hw supportOrder_fp
  have ht : target ∈ FP := bits_mem_FP hg
  exact framedSearch_fp (source := source) (target := target) hs ht

private theorem supportIndex_exact (I : SMInst) (i : Fin I.n) (T : ℚ) (order : List (Fin I.m))
    (g : Fin I.m) : supportIndex (paddedSupportInput I i T order) g.val = order.idxOf g := by
  change (List.range (supportCard (paddedSupportInput I i T order))).findIdx
    (fun j => decide (fieldAt (supportOrder (paddedSupportInput I i T order)) j = natBits g.val)) = _
  rw [supportCard_exact, supportOrder_exact]
  by_cases hg : g ∈ order
  · have hj := List.idxOf_lt_length_of_mem hg
    have hj' : order.idxOf g < (List.range order.length).length := by simpa using hj
    apply (List.findIdx_eq hj').mpr
    constructor
    · simp [supportOrder_at order _ hj, List.getElem_idxOf hj]
    · intro j hjj
      have hjt := hjj.trans hj
      simp only [List.getElem_range, supportOrder_at order j hjt, decide_eq_false_iff_not,
        natBits_injective.eq_iff]
      intro he
      have hb := List.not_of_lt_findIdx (p := fun x : Fin I.m => x == g) hjj
      change (order[j] == g) = false at hb
      have hh : order[j] = g := Fin.ext he
      simp [hh] at hb
  · rw [List.idxOf_eq_length hg]
    have hnone : ∀ j ∈ List.range order.length,
        (decide (fieldAt (orderWord order) j = natBits g.val)) = false := by
      intro j hj
      have hj' := List.mem_range.mp hj
      simp only [supportOrder_at order j hj', decide_eq_false_iff_not, natBits_injective.eq_iff]
      exact fun he => hg (Fin.ext he ▸ List.getElem_mem hj')
    simpa using List.findIdx_eq_length_of_false hnone

private def positiveInverse (w : Word) : Word := pack [[false], fieldAt w 2, fieldAt w 1]

private theorem positiveInverse_fp {w : Word → Word} (hw : w ∈ FP) :
    (fun z => positiveInverse (w z)) ∈ FP := by
  exact Cobham.appendFn_mem_FP (constFn_mem_FP (frame [false]))
    (packTwo_fp (fieldAt_fp hw (UnaryFn.const 2)) (fieldAt_fp hw (UnaryFn.const 1)))

private theorem positiveInverse_exact (T : ℚ) (hT : 0 < T) :
    positiveInverse (ratBits T) = ratBits T⁻¹ := by
  have hn := Rat.num_pos.mpr hT
  have hi : 0 < T⁻¹ := inv_pos.mpr hT
  rw [positiveInverse, ratBits, ratBits, Rat.num_inv, Rat.den_inv]
  simp [hT.not_gt, hi.not_gt, Int.sign_eq_one_iff_pos.mpr hn, hn.ne', fieldAt_pack]

private def supportCapped (input value : Word) : Word :=
  ratMin (ratBits 1) (ratOp .mul value (positiveInverse (fieldAt (supportPublic input) 3)))

private theorem supportCapped_fp {input value : Word → Word} (hi : input ∈ FP) (hv : value ∈ FP) :
    (fun z => supportCapped (input z) (value z)) ∈ FP := by
  have hpub : (fun z => supportPublic (input z)) ∈ FP :=
    mem_FP_comp (f := input) (g := supportPublic) hi supportPublic_fp
  have ht : (fun z => fieldAt (supportPublic (input z)) 3) ∈ FP := fieldAt_fp hpub (UnaryFn.const 3)
  exact ratMin_fp (constFn_mem_FP (ratBits 1)) (ratOp_fp .mul hv (positiveInverse_fp ht))

private theorem supportCapped_exact (I : SMInst) (i : Fin I.n) (T : ℚ) (order : List (Fin I.m))
    (hT : 0 < T) (v : ℚ) :
    supportCapped (paddedSupportInput I i T order) (ratBits v) = ratBits (min 1 (v / T)) := by
  have ht : fieldAt (supportPublic (paddedSupportInput I i T order)) 3 = ratBits T := by
    simp [supportPublic, paddedSupportInput, fieldAt_pack]
  rw [supportCapped, ht, positiveInverse_exact T hT, ratOp_exact, ratMin_exact]
  rfl

private def supportCoordinate (input replies : Word) (g : ℕ) : Word :=
  let j := supportIndex input g
  if j < supportCard input then
    ratOp .sub (supportCapped input (fieldAt replies j))
      (if j = 0 then ratBits 0 else supportCapped input (fieldAt replies (j - 1)))
  else ratBits 0

/-- Convert the exact prefix replies into the capped support coefficients. -/
def supportFinish (w : Word) : Word :=
  emitTable (supportGoods (frameBody w)) fun g => supportCoordinate (frameBody w) (fieldAt w 1) g

private theorem supportCoordinate_fp {input replies : Word → Word} {g : Word → ℕ}
    (hi : input ∈ FP) (hr : replies ∈ FP) (hg : UnaryFn g) :
    (fun w => supportCoordinate (input w) (replies w) (g w)) ∈ FP := by
  have hj := supportIndex_fp hi hg
  have hcurrent := supportCapped_fp hi (fieldAt_fp hr hj)
  have hprev := supportCapped_fp hi (fieldAt_fp hr (hj.sub (UnaryFn.const 1)))
  exact (FPPred.lt hj (supportCard_fp.comp hi)).ite_mem_FP
    (ratOp_fp .sub hcurrent ((FPPred.eq hj (UnaryFn.const 0)).ite_mem_FP (constFn_mem_FP (ratBits 0)) hprev))
    (constFn_mem_FP (ratBits 0))

theorem supportFinish_fp : supportFinish ∈ FP := by
  unfold supportFinish
  exact emitTable_fp (supportGoods_fp.comp frameBody_fp)
    (supportCoordinate_fp (mem_FP_comp Cobham.fstBlock_mem_FP frameBody_fp)
      (fieldAt_fp Cobham.fstBlock_mem_FP (UnaryFn.const 1)) UnaryFn.index)

def supportReplies (I : SMInst) (i : Fin I.n) (order : List (Fin I.m)) : Word :=
  tab (fun j : Fin order.length => ratBits (I.v i (order.take (j.val + 1)).toFinset))

theorem supportFinish_exact (I : SMInst) (i : Fin I.n) (T : ℚ) (order : List (Fin I.m))
    (hT : 0 < T) :
    supportFinish (pack [paddedSupportInput I i T order, supportReplies I i order]) =
      tab (fun g => ratBits (((I.valuation i).capAt T hT).supportWeights order g)) := by
  have hbody : frameBody (pack [paddedSupportInput I i T order, supportReplies I i order]) =
      paddedSupportInput I i T order := frameBody_pack _ _
  have hreply : fieldAt (pack [paddedSupportInput I i T order, supportReplies I i order]) 1 =
      supportReplies I i order := by simp [fieldAt_pack]
  rw [supportFinish, hbody, hreply, supportGoods_exact]
  apply emitTable_exact
  intro g
  rw [supportCoordinate, supportIndex_exact, supportCard_exact, SMValuation.supportWeights]
  by_cases hg : g ∈ order
  · have hj := List.idxOf_lt_length_of_mem hg
    rw [ite_eq_left hg, ite_eq_left hj]
    have hnext : (order.take (order.idxOf g + 1)).toFinset = insert g (order.take (order.idxOf g)).toFinset := by
      simp [List.take_succ_eq_append_getElem hj, List.getElem_idxOf hj]
    have hcur : fieldAt (supportReplies I i order) (order.idxOf g) =
        ratBits (I.v i (insert g (order.take (order.idxOf g)).toFinset)) := by
      rw [supportReplies, fieldAt_tab (i := ⟨order.idxOf g, hj⟩), hnext]
    have hpast : (if order.idxOf g = 0 then ratBits 0 else
          supportCapped (paddedSupportInput I i T order) (fieldAt (supportReplies I i order) (order.idxOf g - 1))) =
        ratBits (((I.valuation i).capAt T hT) (order.take (order.idxOf g)).toFinset) := by
      split
      · rename_i hzero
        simp [hzero, SMValuation.empty]
      · rename_i hzero
        have hprev : order.idxOf g - 1 < order.length := by omega
        have hread : fieldAt (supportReplies I i order) (order.idxOf g - 1) =
            ratBits (I.v i (order.take ((order.idxOf g - 1) + 1)).toFinset) :=
          fieldAt_tab _ ⟨_, hprev⟩
        rw [hread, supportCapped_exact _ _ _ _ hT, show order.idxOf g - 1 + 1 = order.idxOf g by omega]
        rfl
    rw [hcur, hpast, supportCapped_exact _ _ _ _ hT, ratOp_exact]
    rfl
  · simp [hg]

-- uses: querySet
theorem querySupport :
    ∃ (P : OracleProgram) (C d : ℕ), ∀ (I : SMInst) (i : Fin I.n) (T : ℚ)
      (hT : 0 < T) (order : List (Fin I.m)), order.Nodup →
      let w := pack [natBits I.n, natBits I.m, natBits i.val, ratBits T, orderWord order]
      let f := (I.valuation i).capAt T hT
      StageRuns P I w (tab (fun g : Fin I.m => ratBits (f.supportWeights order g)))
        order.length (wordBudget C d I.n I.m I.B w.length) := by
  obtain ⟨P, C, d, hP⟩ := paddedBatch 1 supportPackets_fp supportFinish_fp
  refine ⟨P, C * 4 ^ d, 2 * d, ?_⟩
  intro I i T hT order hn
  let w := pack [natBits I.n, natBits I.m, natBits i.val, ratBits T, orderWord order]
  let qs := List.ofFn (fun j : Fin order.length => valuePacket i (order.take (j.val + 1)).toFinset)
  let rs := List.ofFn (fun j : Fin order.length => ratBits (I.v i (order.take (j.val + 1)).toFinset))
  have hq : qs.length = order.length := List.length_ofFn
  have hlegal : List.Forall₂ (fun p r => valueOracle I p = some r) qs rs := by
    apply List.forall₂_of_length_eq_of_get (by simp [qs, rs])
    intro j hj hk
    simp only [qs, rs, List.get_eq_getElem, List.getElem_ofFn]
    exact valueOracle_reply I i _
  have hrun := hP (valueOracle I) w I.m qs rs (by simp [w, fieldAt_pack])
    (supportPackets_exact I i T order) hlegal
  change OracleRuns P (valueOracle I) w (supportFinish (pack [paddedSupportInput I i T order,
    supportReplies I i order])) qs.length _ at hrun
  rw [supportFinish_exact I i T order hT, hq] at hrun
  have hc : order.length ≤ I.m := by
    simpa [List.toFinset_card_of_nodup hn] using Finset.card_le_univ order.toFinset
  have hr : (pack rs).length ≤ order.length * (2 * I.B + 1) :=
    tab_reply_length _ _ (fun j => I.bits_le i (order.take (j.val + 1)).toFinset)
  have hl : (C : ℝ) * (w.length + I.m + (pack rs).length + 1 : ℝ) ^ d ≤
      (C : ℝ) * (w.length + (I.n + I.m : ℕ) + (pack rs).length + 1 : ℝ) ^ d := by
    apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d) (by positivity)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) I.n]
  exact ⟨order.length, le_rfl, hrun.mono (hl.trans (batch_budget C d I.n I.m I.B order.length w _ (by omega) hr))⟩


private def allocationRows (w : Word) := fieldAt (fieldAt w 1) 2

private def allocationMask (rows : Word) (i : ℕ) : Word :=
  emitList (packedCount rows) fun g => [decide (fieldAt rows g = natBits (i + 1))]

private def allocationPackets (w : Word) : Word :=
  emitTable (frameBody w).length fun i => pack [natBits i, allocationMask (allocationRows w) i]

set_option maxHeartbeats 1000000 in
private theorem allocationMask_fp {rows : Word → Word} {i : Word → ℕ} (hr : rows ∈ FP) (hi : UnaryFn i) :
    (fun w => allocationMask (rows w) (i w)) ∈ FP := by
  unfold allocationMask
  apply emitList_fp (packedCount_fp.comp hr)
  have eq := FairDivision.Optimization.FPWordPredicates.wordEq
    (fieldAt_fp (mem_FP_comp Cobham.fstBlock_mem_FP hr) UnaryFn.index)
    (bits_mem_FP (hi.lift.add (UnaryFn.const 1)))
  exact mem_FP_of_eq (eq.ite_mem_FP (constFn_mem_FP [true]) (constFn_mem_FP [false])) (fun _ => by
    split <;> simp_all [natBits])

private theorem allocationPackets_fp : allocationPackets ∈ FP := by
  unfold allocationPackets
  apply emitTable_fp (UnaryFn.length frameBody_fp)
  have hr : (allocationRows ∘ pairFst) ∈ FP :=
    fieldAt_fp (fieldAt_fp Cobham.fstBlock_mem_FP (UnaryFn.const 1)) (UnaryFn.const 2)
  exact packTwo_fp (bits_mem_FP UnaryFn.index) (allocationMask_fp hr UnaryFn.index)

private def allocationInput (I : SMInst) (a : SMAlloc I) := pack [natBits I.n, natBits I.m, smOut I a]

private theorem allocationMask_exact (I : SMInst) (a : SMAlloc I) (i : Fin I.n) :
    allocationMask (smOut I a) i.val = List.ofFn (fun g : Fin I.m => decide (g ∈ smBundle I a i)) := by
  have hn : packedCount (smOut I a) = I.m := by simp [smOut, tab, packedCount_pack]
  rw [allocationMask, hn, emitList_fin]
  conv_rhs => rw [List.ofFn_eq_map, ← List.flatMap_singleton' ((List.finRange I.m).map _), List.flatMap_map]
  apply List.flatMap_congr
  intro g _
  rw [smOut, fieldAt_tab]
  simp only [smBundle, Finset.mem_filter, Finset.mem_univ, true_and, natBits_injective.eq_iff]
  cases a g <;> simp [Fin.ext_iff]

private theorem allocationPackets_exact (I : SMInst) (a : SMAlloc I) :
    allocationPackets (pack [List.replicate I.n true, allocationInput I a]) =
      tab (fun i : Fin I.n => valuePacket i (smBundle I a i)) := by
  let w := pack [List.replicate I.n true, allocationInput I a]
  have hbody : frameBody w = List.replicate I.n true := frameBody_pack _ _
  have hr : allocationRows w = smOut I a := by simp [w, allocationRows, allocationInput, fieldAt_pack]
  change allocationPackets w = _
  rw [allocationPackets, hbody, List.length_replicate, hr]
  apply emitTable_exact
  intro i
  rw [allocationMask_exact I a i]
  rfl

private def smallestReply (replies : Word) (i : ℕ) : Prop :=
  ∀ j < packedCount replies, ratLE (fieldAt replies i) (fieldAt replies j)

private def minimumIndex (replies : Word) : ℕ :=
  (List.range (packedCount replies)).findIdx fun i => decide (smallestReply replies i)

private def allocationFinish (w : Word) : Word := fieldAt (fieldAt w 1) (minimumIndex (fieldAt w 1))

set_option maxHeartbeats 1000000 in
private theorem smallestReply_fp {replies : Word → Word} {i : Word → ℕ} (hr : replies ∈ FP) (hi : UnaryFn i) :
    FPPred (fun w => smallestReply (replies w) (i w)) := by
  have hr' : (replies ∘ pairFst) ∈ FP := mem_FP_comp Cobham.fstBlock_mem_FP hr
  have hc := FPPred.forall_lt (packedCount_fp.comp hr)
    (ratLE_fp (fieldAt_fp hr' hi.lift) (fieldAt_fp hr' UnaryFn.index))
  apply hc.of_iff
  intro w
  simp only [smallestReply, Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

set_option maxHeartbeats 1000000 in
private theorem allocationFinish_fp : allocationFinish ∈ FP := by
  let replies (w : Word) := fieldAt w 1
  have hr : replies ∈ FP := fieldAt_fp id_mem_FP (UnaryFn.const 1)
  have hr' : (replies ∘ pairFst) ∈ FP := mem_FP_comp Cobham.fstBlock_mem_FP hr
  have hi : UnaryFn (fun w => minimumIndex (replies w)) := by
    apply ((packedCount_fp.comp hr).find (smallestReply_fp hr' UnaryFn.index)).of_eq
    intro w
    simp only [minimumIndex, Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]
  exact fieldAt_fp hr hi

private theorem allocationFinish_exact (I : SMInst) (a : SMAlloc I) (context : Word) :
    allocationFinish (pack [context, tab (fun i => ratBits (I.v i (smBundle I a i)))]) = ratBits (smScore I a) := by
  let values (i : Fin I.n) := I.v i (smBundle I a i)
  let replies := tab (fun i => ratBits (values i))
  have hr : fieldAt (pack [context, replies]) 1 = replies := by simp [fieldAt_pack]
  have hn : packedCount replies = I.n := by simp [replies, tab, packedCount_pack]
  have read (j : ℕ) (hj : j < I.n) : fieldAt replies j = ratBits (values ⟨j, hj⟩) :=
    fieldAt_tab (fun i : Fin I.n => ratBits (values i)) ⟨j, hj⟩
  obtain ⟨best, _, hbest⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) ⟨⟨0, I.hn⟩, Finset.mem_univ _⟩ values
  change smScore I a = values best at hbest
  have hp : smallestReply replies best.val := by
    intro j hj
    rw [hn] at hj
    rw [read best.val best.isLt, read j hj, ratLE_exact, ← hbest]
    exact smScore_le I a _
  have hidx : minimumIndex replies < I.n := by
    unfold minimumIndex
    rw [hn]
    simpa using (List.findIdx_lt_length_of_exists (xs := List.range I.n) (p := fun i => decide (smallestReply replies i))
      ⟨best.val, List.mem_range.mpr best.isLt, by simpa using hp⟩)
  have hmin : smallestReply replies (minimumIndex replies) := by
    have hidx' : (List.range I.n).findIdx (fun i => decide (smallestReply replies i)) <
        (List.range I.n).length := by simpa [minimumIndex, hn] using hidx
    have h := List.findIdx_getElem (w := hidx')
    simpa [minimumIndex, hn] using h
  have heq : values ⟨minimumIndex replies, hidx⟩ = smScore I a := by
    refine le_antisymm ?_ (smScore_le I a _)
    have h := hmin best.val (by simpa [hn] using best.isLt)
    rw [read _ hidx, read _ best.isLt, ratLE_exact, ← hbest] at h
    exact h
  change allocationFinish (pack [context, replies]) = _
  rw [allocationFinish, hr, read _ hidx, heq]

-- uses: querySet
theorem verifyAllocation :
    ∃ (P : OracleProgram) (C d : ℕ), ∀ (I : SMInst) (a : SMAlloc I),
      let w := pack [natBits I.n, natBits I.m, smOut I a]
      OracleRuns P (valueOracle I) w (ratBits (smScore I a)) I.n
        (wordBudget C d I.n I.m I.B w.length) := by
  obtain ⟨P, C, d, hP⟩ := paddedBatch 0 allocationPackets_fp allocationFinish_fp
  refine ⟨P, C * 4 ^ d, 2 * d, ?_⟩
  intro I a
  let w := allocationInput I a
  let qs := List.ofFn (fun i : Fin I.n => valuePacket i (smBundle I a i))
  let rs := List.ofFn (fun i : Fin I.n => ratBits (I.v i (smBundle I a i)))
  have hq : qs.length = I.n := List.length_ofFn
  have hlegal : List.Forall₂ (fun p r => valueOracle I p = some r) qs rs := by
    apply List.forall₂_of_length_eq_of_get (by simp [qs, rs])
    intro j hj hk
    simp only [qs, rs, List.get_eq_getElem, List.getElem_ofFn]
    exact valueOracle_reply I _ _
  have hrun := hP (valueOracle I) w I.n qs rs (by simp [w, allocationInput, fieldAt_pack])
    (allocationPackets_exact I a) hlegal
  rw [show pack rs = tab (fun i => ratBits (I.v i (smBundle I a i))) from rfl,
    allocationFinish_exact I a, hq] at hrun
  have hr : (pack rs).length ≤ I.n * (2 * I.B + 1) := tab_reply_length _ _ (fun i => I.bits_le i (smBundle I a i))
  have hl : (C : ℝ) * (w.length + I.n + (pack rs).length + 1 : ℝ) ^ d ≤
      (C : ℝ) * (w.length + (I.n + I.m : ℕ) + (pack rs).length + 1 : ℝ) ^ d := by
    apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d) (by positivity)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) I.m]
  exact hrun.mono (hl.trans (batch_budget C d I.n I.m I.B I.n w _ (by omega) hr))


end SantaClaus.Submodular
