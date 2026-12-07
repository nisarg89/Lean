import ArithmeticPrograms.RAM.Allocation.Bridge
import ArithmeticPrograms.Oracle.DyadicContraction

/-! Native tape and controller adapters for calls to the short-cost trial solver. -/

namespace EF1FPO.V5NativeCallback

open OAI.Optimization.LinearProgramming OracleSpec RAM RAM.Tape RAM.Callable BitRAM

structure Layout where
  dataLo : ℕ
  send : ℕ
  recv : ℕ
  low : 3 ≤ dataLo
  inputRoom : dataLo ≤ send
  ordered : send ≤ recv
  saved : ℕ → Prop
  savedStable : ∀ i, saved i →
    (43 ≤ i ∧ i < 65 ∧ i ≠ recvLenReg) ∨ (64 ≤ i ∧ i % 2 = 0)

def Persistent (L : Layout) (reference m : RAM.Memory ℚ) : Prop :=
  m.index sendBaseReg = L.send ∧ m.index recvBaseReg = L.recv ∧
  (∀ i, L.saved i → m.index i = reference.index i) ∧
  ∀ i, L.dataLo ≤ i → i < L.send → m.data i = reference.data i

def ports : Block :=
  .seq (.op (.addrCopy sendBaseReg 66)) (.op (.addrCopy recvBaseReg 68))

def loadRequest : Block :=
  .seq (.op (.addrCopy 16 sendBaseReg))
    (.seq (.op (.addrCopy 18 bufferLenReg)) (.op (.addrCopy 20 recvBaseReg)))

def commitReply : Block := .op (.addrCopy recvLenReg 22)

def handler (body : Fragment) : Fragment :=
  .seq (.ofBlock loadRequest) (.seq body (.ofBlock commitReply))

def Ready (L : Layout) (m : RAM.Memory ℚ) (query : Word) : Prop :=
  m.index 16 = L.send ∧ m.index 18 = query.length ∧ m.index 20 = L.recv ∧
  ScalarPacket m L.send query

abbrev GridReply (n : ℕ) := ℕ → ℕ → GridNumerator n → GridNumerator n

def response {n : ℕ} (R : GridReply n) (p s : ℕ)
    (a : GridNumerator n) : Word := encodeGrid (R p s a)

structure Body {n : ℕ} (R : GridReply n) (body : Fragment)
    (P : ℚ → Prop) (L : Layout) (reference : RAM.Memory ℚ) (factor : ℕ) : Prop where
  run : ∀ p s (a : GridNumerator n), unitCube (dyadicPoint p a) → ∀ m,
    Persistent L reference m → Ready L m (dyadicQuery p s a) → Good P m →
    ∃ t, body.Run P m (factor * (1 + (dyadicQuery p s a).length + (response R p s a).length)) t ∧
      Persistent L reference t ∧ t.index 22 = (response R p s a).length ∧
      ScalarPacket t L.recv (response R p s a) ∧
      ∀ i, 31 ≤ i → i % 2 = 1 → t.index i = m.index i

def Query (n : ℕ) (bits : Word) : Prop :=
  ∃ (p s : ℕ) (a : GridNumerator n), unitCube (dyadicPoint p a) ∧ bits = dyadicQuery p s a

def ValidHistory (n : ℕ) (hist : Transcript) : Prop := ∀ ex ∈ hist, Query n ex.1

def Allowed (n : ℕ) (p : BitProgram) (c : p.Config) (_ : Fin p.states) : Prop :=
  Query n c.bufferRev.reverse

def loadInitial (p : BitProgram) : Block :=
  .seq (.op (.addrCopy recvLenReg 24))
    (.seq (loadChainFromScalars p (some p.inputStack))
      (.seq (.op (.addrConst bufferLenReg 0))
        (.seq (.op (.addrConst stateReg p.start.val)) (.op (.addrConst askReg 0)))))

def fragment (p : BitProgram) (body : Fragment) : Fragment :=
  .seq (.ofBlock (loadInitial p)) (NativeService.linkedOutput p (handler body))

private theorem saved_ge {L : Layout} {i : ℕ} (hi : L.saved i) : 43 ≤ i := by
  rcases L.savedStable i hi with h | h <;> omega

private theorem saved_ne_length {L : Layout} {i : ℕ} (hi : L.saved i) : i ≠ recvLenReg := by
  rcases L.savedStable i hi with h | h
  · exact h.2.2
  · unfold recvLenReg; omega

private theorem Persistent.move {L : Layout} {r m t : RAM.Memory ℚ}
    (h : Persistent L r m) (hs : t.index sendBaseReg = m.index sendBaseReg)
    (hr : t.index recvBaseReg = m.index recvBaseReg)
    (hi : ∀ i, L.saved i → t.index i = m.index i)
    (hd : ∀ i, L.dataLo ≤ i → i < L.send → t.data i = m.data i) : Persistent L r t :=
  ⟨hs.trans h.1, hr.trans h.2.1, fun i s => (hi i s).trans (h.2.2.1 i s),
    fun i lo lt => (hd i lo lt).trans (h.2.2.2 i lo lt)⟩

theorem ports_correct (P : ℚ → Prop) (m : RAM.Memory ℚ) (safe : Good P m) :
    ∃ t, Block.Eval (Good P) ports m 2 t ∧ t.data = m.data ∧
      t.index sendBaseReg = m.index 66 ∧ t.index recvBaseReg = m.index 68 ∧
      ∀ i, i ≠ sendBaseReg → i ≠ recvBaseReg → t.index i = m.index i := by
  let u := m.putIndex sendBaseReg (m.index 66)
  let t := u.putIndex recvBaseReg (u.index 68)
  have e₁ : Block.Eval (Good P) (.op (.addrCopy sendBaseReg 66)) m 1 u :=
    Block.Eval.op_addrCopy m _ _ safe safe
  have e₂ : Block.Eval (Good P) (.op (.addrCopy recvBaseReg 68)) u 1 t :=
    Block.Eval.op_addrCopy u _ _ safe safe
  exact ⟨t, e₁.seq e₂, rfl, by simp [t, u, sendBaseReg, recvBaseReg],
    by simp [t, u, sendBaseReg], fun i hs hr => by simp [t, u, hs, hr]⟩

theorem contraction_length (n b k : ℕ) : (contractionInput n b k).length = n + b + k + 3 := by
  simp [contractionInput, encodeUnary]
  omega

private theorem init_contents (p : BitProgram) (bits : Word) :
    Function.update (fun _ : Slot p => ([] : Word)) (some p.inputStack) bits =
      contents (p.initial bits) := by
  funext i
  cases i with
  | none => simp [contents, BitProgram.initial]
  | some s => by_cases h : s = p.inputStack <;> simp [contents, BitProgram.initial, h]

theorem initializes (p : BitProgram) (bits : Word) (P : ℚ → Prop) (L : Layout)
    (reference m : RAM.Memory ℚ) (persist : Persistent L reference m)
    (empty : HeapRep p (fun _ => []) m) (safe : Good P m) (zero : P 0)
    (len : m.index 24 = bits.length) (packet : ScalarPacket m L.recv bits) :
    ∃ t, Block.Eval (Good P) (loadInitial p) m (18 * bits.length + 10) t ∧
      Rep p (p.initial bits) t ∧ Persistent L reference t := by
  let u := m.putIndex recvLenReg (m.index 24)
  have e₁ : Block.Eval (Good P) (.op (.addrCopy recvLenReg 24)) m 1 u :=
    Block.Eval.op_addrCopy m _ _ safe safe
  have hu : HeapRep p (fun _ => []) u := empty.putHeader (by decide) (by decide) _
  have pu : Persistent L reference u := persist.move
    (by simp [u, sendBaseReg, recvLenReg]) (by simp [u, recvBaseReg, recvLenReg])
    (fun i hi => by simp [u, saved_ne_length hi]) (fun _ _ _ => rfl)
  have hrecv : 3 ≤ L.recv := L.low.trans (L.inputRoom.trans L.ordered)
  have packet' : ScalarPacket u (u.index recvBaseReg) bits := by rw [pu.2.1]; exact packet
  obtain ⟨v, load, heap, frame, _⟩ := loadChainFromScalars_correct (some p.inputStack) bits
    hu e₁.safe_end zero (pu.2.1.symm ▸ hrecv) (by simpa [u] using len) packet'
  let a := v.putIndex bufferLenReg 0
  let b := a.putIndex stateReg p.start.val
  let t := b.putIndex askReg 0
  have clear : Block.Eval (Good P) (.op (.addrConst bufferLenReg 0)) v 1 a :=
    Block.Eval.op_addrConst v _ _ load.safe_end load.safe_end
  have setPC : Block.Eval (Good P) (.op (.addrConst stateReg p.start.val)) a 1 b :=
    Block.Eval.op_addrConst a _ _ load.safe_end load.safe_end
  have reset : Block.Eval (Good P) (.op (.addrConst askReg 0)) b 1 t :=
    Block.Eval.op_addrConst b _ _ load.safe_end load.safe_end
  have ev : Block.Eval (Good P) (loadInitial p) m (18 * bits.length + 10) t := by
    rw [show 18 * bits.length + 10 = 1 + (18 * bits.length + 6 + (1 + (1 + 1))) by omega]
    exact e₁.seq (load.seq (clear.seq (setPC.seq reset)))
  rw [init_contents] at heap
  have hterm : HeapRep p (contents (p.initial bits)) t :=
    ((heap.putHeader (i := bufferLenReg) (by decide) (by decide) 0).putHeader
      (i := stateReg) (by decide) (by decide) p.start.val).putHeader (i := askReg) (by decide) (by decide) 0
  have stays (i : ℕ) (lo : 43 ≤ i) : t.index i = v.index i := by
    have ha : i ≠ askReg := by unfold askReg; omega
    have hs : i ≠ stateReg := by unfold stateReg; omega
    have hl : i ≠ bufferLenReg := by unfold bufferLenReg; omega
    simp [t, b, a, ha, hs, hl]
  have keeps (i : ℕ) (lo : 43 ≤ i) (h : ReceiveKeep (some p.inputStack) u i) :
      t.index i = u.index i := (stays i lo).trans (frame.index i h)
  refine ⟨t, ev, ⟨hterm, ?_, ?_, by simp [t]⟩, ?_⟩
  · simp [t, b, a, askReg, stateReg, bufferLenReg, BitProgram.initial]
  · simp [t, b, a, askReg, stateReg, pcCode, BitProgram.initial]
  · refine pu.move (keeps _ (by decide) (ReceiveKeep.header hu _ (by decide) (by decide)))
      (keeps _ (by decide) (ReceiveKeep.header hu _ (by decide) (by decide))) ?_ ?_
    · intro i hi
      rcases L.savedStable i hi with hh | he
      · exact keeps i hh.1 (ReceiveKeep.header hu _ (by omega) hh.2.1)
      · apply keeps i (by omega)
        have hhead := (headReg_range p (some p.inputStack)).2.2
        refine ⟨by omega, by omega, by omega, ?_, by omega, Or.inr he.2⟩
        unfold freeReg; omega
    · intro i lo _
      exact frame.data i (by have := L.low; omega) (by have := L.low; omega)

private theorem request_ready {L : Layout} {r m : RAM.Memory ℚ} {bits : Word} {P : ℚ → Prop}
    (hm : Persistent L r m) (safe : Good P m) (hlen : m.index bufferLenReg = bits.length)
    (packet : ScalarPacket m L.send bits) :
    ∃ u, Block.Eval (Good P) loadRequest m 3 u ∧ Persistent L r u ∧ Ready L u bits ∧
      ∀ i, 31 ≤ i → u.index i = m.index i := by
  let a := m.putIndex 16 (m.index sendBaseReg)
  let b := a.putIndex 18 (a.index bufferLenReg)
  let u := b.putIndex 20 (b.index recvBaseReg)
  have e₁ : Block.Eval (Good P) (.op (.addrCopy 16 sendBaseReg)) m 1 a :=
    Block.Eval.op_addrCopy _ _ _ safe safe
  have e₂ : Block.Eval (Good P) (.op (.addrCopy 18 bufferLenReg)) a 1 b :=
    Block.Eval.op_addrCopy _ _ _ safe safe
  have e₃ : Block.Eval (Good P) (.op (.addrCopy 20 recvBaseReg)) b 1 u :=
    Block.Eval.op_addrCopy _ _ _ safe safe
  have hf (i : ℕ) (hi : 31 ≤ i) : u.index i = m.index i := by
    have h16 : i ≠ 16 := by omega
    have h18 : i ≠ 18 := by omega
    have h20 : i ≠ 20 := by omega
    simp [u, b, a, h16, h18, h20]
  refine ⟨u, e₁.seq (e₂.seq e₃), ?_, ⟨?_, ?_, ?_, packet⟩, hf⟩
  · exact hm.move (hf _ (by decide)) (hf _ (by decide))
      (fun i h => hf i (by have := saved_ge h; omega)) (fun _ _ _ => rfl)
  · simpa [u, b, a] using hm.1
  · simpa [u, b, a, bufferLenReg] using hlen
  · simpa [u, b, a, recvBaseReg] using hm.2.1

theorem implements {n : ℕ} {R : GridReply n}
    {body : Fragment} {P : ℚ → Prop} {L : Layout} {reference : RAM.Memory ℚ} {factor : ℕ}
    (bodyOK : Body R body P L reference factor) (p : BitProgram) (oracle : WordOracle)
    (wire : ∀ hist x s (a : GridNumerator n), unitCube (dyadicPoint x a) →
      oracle hist (dyadicQuery x s a) = response R x s a) :
    NativeService.Implements p oracle (handler body) P
      (fun _ => Persistent L reference) (Allowed n p) (factor + 4) := by
  have hs : 3 ≤ L.send := L.low.trans L.inputRoom
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ hm
    exact ⟨hm.1.symm ▸ hs, hm.2.1.symm ▸ hs.trans L.ordered⟩
  · intro _ _ _ hd headers even hm
    refine hm.move (headers _ (by decide) (by decide)) (headers _ (by decide) (by decide)) ?_
      (fun i _ _ => congrFun hd i)
    intro i hi
    rcases L.savedStable i hi with hh | he
    · exact headers i hh.1 hh.2.1
    · exact even i he.1 he.2
  · intro c m t hm hf
    exact hm.move (hf.index _ (by decide)) (hf.index _ (by decide))
      (fun i hi => hf.index i (by have := saved_ge hi; omega))
      (fun i lo lt => hf.data i (L.low.trans lo) (Or.inl (hm.1.symm ▸ lt)))
  · intro _ _ _ hm hf
    refine hm.move (hf.headers _ (by decide) (by decide)) (hf.headers _ (by decide) (by decide)) ?_ ?_
    · intro i hi
      rcases L.savedStable i hi with hh | he
      · exact hf.headers i hh.1 hh.2.1
      · exact hf.even i he.1 he.2
    · intro i lo _
      have hb := L.low.trans lo
      exact hf.data i (by omega) (by omega)
  · intro c q m allowed wait safe hm packet
    obtain ⟨x, s, a, ha, hquery⟩ := allowed
    have hlen : m.index bufferLenReg = (dyadicQuery x s a).length := by
      simpa only [← hquery, List.length_reverse] using wait.bufferLength
    have hpacket : ScalarPacket m L.send (dyadicQuery x s a) := by
      simpa only [hm.1, hquery] using packet
    obtain ⟨u, setup, hu, hready, before⟩ := request_ready hm safe hlen hpacket
    obtain ⟨v, run, hv, llen, out, after⟩ := bodyOK.run x s a ha u hu hready setup.safe_end
    let t := v.putIndex recvLenReg (v.index 22)
    have commit : Block.Eval (Good P) commitReply v 1 t :=
      Block.Eval.op_addrCopy v _ _ run.safe_end run.safe_end
    have vt : Persistent L reference t := hv.move
      (by simp [t, sendBaseReg, recvLenReg]) (by simp [t, recvBaseReg, recvLenReg])
      (fun i hi => by simp [t, saved_ne_length hi]) (fun _ _ _ => rfl)
    have hreply : oracle c.transcript c.bufferRev.reverse = response R x s a := by
      rw [hquery]; exact wire _ _ _ _ ha
    have cost : 1 + (dyadicQuery x s a).length + (response R x s a).length =
        Dispatch.chargedAsk oracle c := by
      unfold Dispatch.chargedAsk
      rw [hreply, hquery]
    have ample : 4 ≤ 4 * Dispatch.chargedAsk oracle c := by
      have positive : 1 ≤ Dispatch.chargedAsk oracle c := by unfold Dispatch.chargedAsk; omega
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left 4 positive
    rw [cost] at run
    refine ⟨t, ⟨?_, ?_, ?_, ?_⟩, vt⟩
    · apply ((Fragment.Run.ofBlock setup).seq (run.seq (.ofBlock commit))).mono
      rw [Nat.add_mul]
      omega
    · rw [vt.2.1, hreply]; exact out
    · simpa [t, hreply] using llen
    · intro i lo odd _ hlen'
      exact (Memory.putIndex_ne v hlen' _).trans ((after i lo odd).trans (before i lo))

private theorem tick_mem {p : BitProgram} {oracle : WordOracle} {s t : p.Config} {k : ℕ}
    (edge : p.tick oracle s = some (k, t)) {ex : Word × Word} (h : ex ∈ s.transcript) :
    ex ∈ t.transcript := by
  cases pc : s.pc with
  | none => simp [BitProgram.tick, pc] at edge
  | some q =>
    cases instr : p.instruction q (s.store (p.scan q)).head? <;>
      simp [BitProgram.tick, pc, instr] at edge <;> rw [← edge.2] <;> simp [h]

private theorem run_mem {p : BitProgram} {oracle : WordOracle} {s t : p.Config} {k : ℕ}
    (run : p.Run oracle s k t) {ex : Word × Word} (h : ex ∈ s.transcript) : ex ∈ t.transcript := by
  induction run with
  | refl => exact h
  | step edge _ ih => exact ih (tick_mem edge h)

private theorem ask_in_finish {p : BitProgram} {oracle : WordOracle} {c d u : p.Config}
    {steps width : ℕ} (run : p.Run oracle c steps d) (halt : d.pc = none)
    (reach : p.Run oracle c width u) {q next : Fin p.states} (pc : u.pc = some q)
    (ask : p.instruction q (u.store (p.scan q)).head? = .ask next) :
    (u.bufferRev.reverse, oracle u.transcript u.bufferRev.reverse) ∈ d.transcript := by
  induction run generalizing width with
  | refl c =>
    cases reach with
    | refl => simp [halt] at pc
    | step edge _ => simp [BitProgram.tick, halt] at edge
  | step edge tail ih =>
    cases reach with
    | refl =>
      rw [Dispatch.tick_ask pc ask] at edge
      have he := congrArg Prod.snd (Option.some.inj edge)
      dsimp only at he
      rw [← he] at tail
      exact run_mem tail (by simp [Dispatch.answered])
    | step other rest =>
      rw [edge] at other
      have he := congrArg Prod.snd (Option.some.inj other)
      dsimp only at he
      rw [← he] at rest
      exact ih halt rest

theorem permitted {n : ℕ} {p : BitProgram} {oracle : WordOracle} {c d : p.Config} {steps : ℕ}
    (run : p.Run oracle c steps d) (halt : d.pc = none) (valid : ValidHistory n d.transcript) :
    Dispatch.PermittedAsksFrom p oracle (Allowed n p) c := by
  intro u width q next reach pc ask
  exact valid _ (ask_in_finish run halt reach pc ask)

private instance handler_fixed (body : Fragment) [Fragment.FixedAccess body] :
    Fragment.FixedAccess (handler body) := by
  unfold handler
  infer_instance

instance fragment_fixedAccess (p : BitProgram) (body : Fragment) [Fragment.FixedAccess body] :
    Fragment.FixedAccess (fragment p body) := by
  unfold fragment
  infer_instance

theorem fragment_correct {n : ℕ} {R : GridReply n} {b : ℕ}
    {body : Fragment} {P : ℚ → Prop} {L : Layout} {reference : RAM.Memory ℚ} {factor : ℕ}
    (bodyOK : Body R body P L reference factor) (p : BitProgram) (oracle : WordOracle)
    (wire : ∀ hist x s (a : GridNumerator n), unitCube (dyadicPoint x a) →
      oracle hist (dyadicQuery x s a) = response R x s a)
    (k budget outputBudget : ℕ) (post : Transcript → Word → Prop)
    (source : p.ComputesWithin oracle (contractionInput n b k) budget
      (fun h w => ValidHistory n h ∧ post h w))
    (outputLength : ∀ h w, post h w → w.length ≤ outputBudget)
    (m : RAM.Memory ℚ) (persist : Persistent L reference m)
    (empty : HeapRep p (fun _ => []) m) (safe : Good P m) (zero : P 0) (one : P 1)
    (len : m.index 24 = (contractionInput n b k).length)
    (packet : ScalarPacket m L.recv (contractionInput n b k)) :
    ∃ (out : RAM.Memory ℚ) (hist : Transcript) (bits : Word),
      (fragment p body).Run P m
        ((18 * (n + b + k + 3) + 10) +
          (((2 * p.states + 64 + (factor + 4)) * budget + 2) + (13 * outputBudget + 7))) out ∧
      Persistent L reference out ∧ post hist bits ∧ out.index bufferLenReg = bits.length ∧
      (List.range (out.index bufferLenReg)).map (fun i => out.data (L.send + i)) =
        bits.map bitScalar := by
  obtain ⟨u, init, rep, hu⟩ := initializes p _ P L reference m persist empty safe zero len packet
  obtain ⟨steps, d, run, elapsed, halt, valid, done⟩ := source
  have reach := permitted run halt valid
  have src : p.ComputesWithin oracle (contractionInput n b k) budget post :=
    ⟨steps, d, run, elapsed, halt, done⟩
  obtain ⟨last, out, execute, _, hf, postOK, width, bits⟩ :=
    V5RamBridge.native_deploy (implements bodyOK p oracle wire) zero one src outputLength
      reach rep init.safe_end hu
  rw [contraction_length] at init
  exact ⟨out, last.transcript, last.bufferRev.reverse, (Fragment.Run.ofBlock init).seq execute,
    hf, postOK, width, by simpa only [hf.1] using bits⟩

/-- Append one unary field at the write cursor (14), increasing the packet length (24). -/
def writeUnary (width : ℕ) : Block :=
  .seq (fillBlock 1 14 12 10 width)
    (.seq (.op (.store 12 0)) (.seq (.op (.incr 14 12))
      (.seq (seekBlock 24 24 10 width) (.op (.incr 24 24)))))

/-- Start the contraction controller from `n`, bias bits, and accuracy bits in
address registers 26/28/30; no initial scalar bit packet is required. -/
def stageInput : Block :=
  .seq (.op (.addrCopy 14 recvBaseReg)) (.seq (.op (.addrConst 24 0))
    (.seq (.op (.const 0 0)) (.seq (.op (.const 1 1))
      (.seq (writeUnary 26) (.seq (writeUnary 28) (writeUnary 30))))))

private theorem unary_correct (P : ℚ → Prop) (m : RAM.Memory ℚ) (size n : ℕ)
    (safe : Good P m) (hsz : m.index size = n) (base : 3 ≤ m.index 14)
    (h0 : m.data 0 = 0) (h1 : m.data 1 = 1)
    (s10 : size ≠ 10) (s12 : size ≠ 12) (s14 : size ≠ 14) (s24 : size ≠ 24) :
    ∃ t, Block.Eval (Good P) (writeUnary size) m (9*n+9) t ∧
      ScalarPacket t (m.index 14) (encodeUnary n) ∧
      t.index 14 = m.index 14 + n + 1 ∧ t.index 24 = m.index 24 + n + 1 ∧
      (∀ i, i < m.index 14 → t.data i = m.data i) ∧
      ∀ i, i ≠ 10 → i ≠ 12 → i ≠ 14 → i ≠ 24 → t.index i = m.index i := by
  obtain ⟨v, fill, ones, before, _, ptr, keep⟩ := fillBlock_correct P m 1 14 12 10 size n
    (by decide) s12.symm s10.symm hsz (by omega) safe
  let x := v.putData (v.index 12) (v.data 0)
  let y := x.putIndex 14 (x.index 12 + 1)
  have sx : x.AllData P := (show v.AllData P from fill.safe_end).putData _ (fill.safe_end 0)
  have store : Block.Eval (Good P) (.op (.store 12 0)) v 1 x :=
    Block.Eval.op_store v _ _ fill.safe_end sx
  have bump : Block.Eval (Good P) (.op (.incr 14 12)) x 1 y :=
    Block.Eval.op_incr x _ _ sx sx
  have ysize : y.index size = n := by simp [y, x, s14, keep _ s10 s12, hsz]
  obtain ⟨u, seek, scalarEq, _, len, frame⟩ := seekBlock_correct P y 24 24 10 size n
    (by decide) s24.symm s10.symm ysize bump.safe_end
  let t := u.putIndex 24 (u.index 24 + 1)
  have inc : Block.Eval (Good P) (.op (.incr 24 24)) u 1 t :=
    Block.Eval.op_incr u _ _ seek.safe_end seek.safe_end
  have full : Block.Eval (Good P) (writeUnary size) m (9*n+9) t := by
    rw [show 9*n+9 = (5*n+3)+(1+(1+((4*n+3)+1))) by omega]
    exact fill.seq (store.seq (bump.seq (seek.seq inc)))
  have tdata (i : ℕ) : t.data i = x.data i := congrFun scalarEq i
  have tv (i : ℕ) (hi : i ≠ m.index 14+n) : t.data i = v.data i := by
    rw [tdata]; simp [x, ptr, hi]
  refine ⟨t, full, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases il : i < n
    · have bit : (encodeUnary n)[i] = true := by
        have inPrefix : i < (List.replicate n true).length := by simpa using il
        have eq : (List.replicate n true ++ [false])[i]'(by simpa [encodeUnary] using hi) =
            (List.replicate n true)[i] := List.getElem_append_left inPrefix
        exact eq.trans (by simp)
      rw [bit, tv _ (by omega), ones _ il, h1]
      rfl
    · have ie : i = n := by simp [encodeUnary] at hi; omega
      subst i
      have v0 := (before 0 (Or.inl (by omega))).trans h0
      rw [tdata]
      simp [x, ptr, v0, encodeUnary, List.getElem_append_right, bitScalar]
  · simp [t, frame 14 (by decide) (by decide), y, x, ptr]
  · simp [t, len, y, x, keep 24 (by decide) (by decide)]
  · intro i hi
    exact (tv i (by omega)).trans (before i (Or.inl hi))
  · intro i h10 h12 h14 h24
    simp [t, h24, frame i h10 h24, y, x, h14, keep i h10 h12]

private theorem packet_append {m : RAM.Memory ℚ} {base : ℕ} {a b : Word}
    (fst : ScalarPacket m base a) (snd : ScalarPacket m (base+a.length) b) :
    ScalarPacket m base (a ++ b) := by
  intro i hi
  by_cases left : i < a.length
  · rw [List.getElem_append_left left]; exact fst i left
  · rw [List.getElem_append_right (by omega : a.length ≤ i)]
    have j : i-a.length < b.length := by simp at hi; omega
    have addr : base+i = base+a.length+(i-a.length) := by omega
    simpa only [addr] using snd (i-a.length) j

theorem stageInput_correct (n b k : ℕ) (P : ℚ → Prop) (L : Layout)
    (reference m : RAM.Memory ℚ) (persist : Persistent L reference m)
    (safe : Good P m) (zero : P 0) (one : P 1)
    (hn : m.index 26 = n) (hb : m.index 28 = b) (hk : m.index 30 = k) :
    ∃ t, Block.Eval (Good P) stageInput m (9 * (n + b + k) + 31) t ∧
      Persistent L reference t ∧ t.index 24 = (contractionInput n b k).length ∧
      ScalarPacket t L.recv (contractionInput n b k) ∧
      ∀ i, 31 ≤ i → t.index i = m.index i := by
  let v := m.putIndex 14 (m.index recvBaseReg)
  let w := v.putIndex 24 0
  let x := w.putData 0 0
  let y := x.putData 1 1
  have e₁ : Block.Eval (Good P) (.op (.addrCopy 14 recvBaseReg)) m 1 v :=
    Block.Eval.op_addrCopy _ _ _ safe safe
  have e₂ : Block.Eval (Good P) (.op (.addrConst 24 0)) v 1 w :=
    Block.Eval.op_addrConst _ _ _ safe safe
  have sx : x.AllData P := (show w.AllData P from safe).putData 0 zero
  have sy : y.AllData P := sx.putData 1 one
  have e₃ : Block.Eval (Good P) (.op (.const 0 0)) w 1 x :=
    Block.Eval.op_const w 0 0 safe (show Good P x from sx)
  have e₄ : Block.Eval (Good P) (.op (.const 1 1)) x 1 y :=
    Block.Eval.op_const x 1 1 sx (show Good P y from sy)
  have base : y.index 14 = L.recv := by simp [y, x, w, v, persist.2.1]
  have room : 3 ≤ L.recv := L.low.trans (L.inputRoom.trans L.ordered)
  have ey (i : ℕ) (a : i ≠ 14) (c : i ≠ 24) : y.index i = m.index i := by
    simp [y, x, w, v, a, c]
  obtain ⟨a, first, pktA, ptrA, lenA, datA, frmA⟩ := unary_correct P y 26 n sy
    ((ey 26 (by decide) (by decide)).trans hn) (base.symm ▸ room)
    (by simp [y, x]) (by simp [y]) (by decide) (by decide) (by decide) (by decide)
  rw [base] at ptrA pktA datA
  have asafe : 3 ≤ a.index 14 := by omega
  obtain ⟨z, second, pktB, ptrB, lenB, datB, frmB⟩ := unary_correct P a 28 b first.safe_end
    ((frmA 28 (by decide) (by decide) (by decide) (by decide)).trans
      ((ey 28 (by decide) (by decide)).trans hb)) asafe
    ((datA 0 (by omega)).trans (by simp [y, x]))
    ((datA 1 (by omega)).trans (by simp [y])) (by decide) (by decide) (by decide) (by decide)
  have zsafe : 3 ≤ z.index 14 := by omega
  obtain ⟨t, third, pktK, _, lenK, datK, frmK⟩ := unary_correct P z 30 k second.safe_end
    ((frmB 30 (by decide) (by decide) (by decide) (by decide)).trans
      ((frmA 30 (by decide) (by decide) (by decide) (by decide)).trans
        ((ey 30 (by decide) (by decide)).trans hk))) zsafe
    ((datB 0 (by omega)).trans ((datA 0 (by omega)).trans (by simp [y, x])))
    ((datB 1 (by omega)).trans ((datA 1 (by omega)).trans (by simp [y])))
    (by decide) (by decide) (by decide) (by decide)
  have ifrm (i : ℕ) (hi : 31 ≤ i) : t.index i = m.index i := by
    have h10 : i ≠ 10 := by omega
    have h12 : i ≠ 12 := by omega
    have h14 : i ≠ 14 := by omega
    have h24 : i ≠ 24 := by omega
    exact (frmK i h10 h12 h14 h24).trans ((frmB i h10 h12 h14 h24).trans
      ((frmA i h10 h12 h14 h24).trans (ey i h14 h24)))
  have keep (i : ℕ) (lo : L.dataLo ≤ i) (hi : i < L.send) : t.data i = m.data i := by
    have il : i < L.recv := hi.trans_le L.ordered
    have h0 : i ≠ 0 := by have := L.low; omega
    have h1 : i ≠ 1 := by have := L.low; omega
    exact (datK i (by omega)).trans ((datB i (by omega)).trans
      ((datA i il).trans (by simp [y, x, w, v, h0, h1])))
  have e : Block.Eval (Good P) stageInput m (9 * (n + b + k) + 31) t := by
    rw [show 9*(n+b+k)+31 = 1+(1+(1+(1+((9*n+9)+((9*b+9)+(9*k+9)))))) by omega]
    exact e₁.seq (e₂.seq (e₃.seq (e₄.seq (first.seq (second.seq third)))))
  have pa := pktA.congr (t := t) (fun i hi =>
    (datK _ (by simp [encodeUnary] at hi; omega)).trans
      (datB _ (by simp [encodeUnary] at hi; omega)))
  have pb := pktB.congr (t := t) (fun i hi => datK _ (by simp [encodeUnary] at hi; omega))
  have pb' : ScalarPacket t (L.recv + (encodeUnary n).length) (encodeUnary b) := by
    simpa [ptrA, encodeUnary, Nat.add_assoc] using pb
  have pc' : ScalarPacket t (L.recv + (encodeUnary n ++ encodeUnary b).length) (encodeUnary k) := by
    simpa [ptrB, ptrA, encodeUnary, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using pktK
  refine ⟨t, e, persist.move (ifrm _ (by decide)) (ifrm _ (by decide))
    (fun i h => ifrm i (by have := saved_ge h; omega)) keep, ?_, packet_append (packet_append pa pb') pc', ifrm⟩
  rw [contraction_length, lenK, lenB, lenA]
  simp [y, x, w, v]
  omega

def headCells (p : BitProgram) : List ℕ := bufferReg :: List.ofFn (fun i : Fin p.stackCount => headReg (some i))

def freshHeap (p : BitProgram) : Block :=
  .seq (.op (.addrConst nilReg 0)) (.seq (.op (.addrConst freeReg (heapStart p)))
    (.straight ((headCells p).map (fun i => .addrConst i 0))))

/-- The fixed cold runner synthesizes the bit header and its fresh heap before
calling the typed row service. RAM ports should already be installed. -/
def coldFragment (p : BitProgram) (body : Fragment) : Fragment :=
  .seq (.ofBlock stageInput) (.seq (.ofBlock (freshHeap p)) (fragment p body))

private theorem clear_indices (P : ℚ → Prop) (m : RAM.Memory ℚ) (xs : List ℕ) (safe : Good P m) :
    ∃ t, Block.Eval (Good P) (.straight (xs.map (fun i => .addrConst i 0))) m xs.length t ∧
      t.data = m.data ∧ ∀ i, t.index i = if i ∈ xs then 0 else m.index i := by
  classical
  induction xs generalizing m with
  | nil => exact ⟨m, .skip safe, rfl, by simp⟩
  | cons a as ih =>
    let u := m.putIndex a 0
    have e : Block.Eval (Good P) (.op (.addrConst a 0)) m 1 u :=
      Block.Eval.op_addrConst m a 0 safe safe
    obtain ⟨t, et, hd, hi⟩ := ih u e.safe_end
    refine ⟨t, ?_, hd, ?_⟩
    · simpa [Block.straight, Nat.one_add] using e.seq et
    · intro i
      rw [hi i]
      by_cases h : i ∈ as
      · simp [List.mem_cons, h]
      · by_cases ha : i = a <;> simp [List.mem_cons, h, ha, u]

private theorem headCells_cases {p : BitProgram} {i : ℕ} (h : i ∈ headCells p) :
    i = bufferReg ∨ (65 ≤ i ∧ i % 2 = 1) := by
  rcases List.mem_cons.mp h with eq | tail
  · exact Or.inl eq
  · obtain ⟨j, he⟩ := List.mem_ofFn.mp tail
    rw [← he, headReg]
    omega

private theorem headCells_mem (p : BitProgram) (s : Slot p) : headReg s ∈ headCells p := by
  cases s with
  | none => simp [headReg, headCells]
  | some s => exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨s, rfl⟩)

theorem freshHeap_correct (p : BitProgram) (P : ℚ → Prop) (L : Layout)
    (reference m : RAM.Memory ℚ) (persist : Persistent L reference m) (safe : Good P m) :
    ∃ t, Block.Eval (Good P) (freshHeap p) m (p.stackCount + 3) t ∧
      HeapRep p (fun _ => []) t ∧ Persistent L reference t ∧ t.data = m.data ∧
      t.index 24 = m.index 24 := by
  let v := m.putIndex nilReg 0
  let w := v.putIndex freeReg (heapStart p)
  have e₁ : Block.Eval (Good P) (.op (.addrConst nilReg 0)) m 1 v :=
    Block.Eval.op_addrConst _ _ _ safe safe
  have e₂ : Block.Eval (Good P) (.op (.addrConst freeReg (heapStart p))) v 1 w :=
    Block.Eval.op_addrConst _ _ _ safe safe
  obtain ⟨t, ec, data, idx⟩ := clear_indices P w (headCells p) e₂.safe_end
  have nh (i : ℕ) (he : i ≠ bufferReg) (bound : i < 65 ∨ i % 2 = 0) : i ∉ headCells p := by
    intro hm
    rcases headCells_cases hm with e | h
    · exact he e
    · omega
  have frozen (i : ℕ) (hn : i ≠ nilReg) (hf : i ≠ freeReg) (head : i ∉ headCells p) :
      t.index i = m.index i := by simp [idx i, head, w, v, hn, hf]
  have nil : t.index nilReg = 0 := by
    rw [idx]
    simp [nh nilReg (by decide) (Or.inl (by decide)), w, v, show nilReg ≠ freeReg by decide]
  have space : t.index freeReg = heapStart p := by
    simp [idx freeReg, nh freeReg (by decide) (Or.inl (by decide)), w]
  have heap : HeapRep p (fun _ => []) t := by
    refine ⟨nil, space.ge, by rw [space]; unfold heapStart; omega, ?_⟩
    intro s
    rw [idx (headReg s), ite_eq_left (headCells_mem p s)]
    exact .nil
  refine ⟨t, ?_, heap, ?_, data, frozen 24 (by decide) (by decide) (nh 24 (by decide) (Or.inl (by decide)))⟩
  · simpa [freshHeap, headCells, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using e₁.seq (e₂.seq ec)
  · refine persist.move
      (frozen _ (by decide) (by decide) (nh _ (by decide) (Or.inl (by decide))))
      (frozen _ (by decide) (by decide) (nh _ (by decide) (Or.inl (by decide)))) ?_
      (fun i _ _ => congrFun data i)
    intro i hi
    have lo := saved_ge hi
    apply frozen i (by unfold nilReg; omega) (by unfold freeReg; omega)
    apply nh i (by unfold bufferReg; omega)
    rcases L.savedStable i hi with hh | he
    · exact Or.inl hh.2.1
    · exact Or.inr he.2

instance coldFragment_fixedAccess (p : BitProgram) (body : Fragment) [Fragment.FixedAccess body] :
    Fragment.FixedAccess (coldFragment p body) := by
  unfold coldFragment
  infer_instance

theorem coldFragment_correct {n : ℕ} {R : GridReply n} {b : ℕ}
    {body : Fragment} {P : ℚ → Prop} {L : Layout} {reference : RAM.Memory ℚ} {factor : ℕ}
    (bodyOK : Body R body P L reference factor) (p : BitProgram) (oracle : WordOracle)
    (wire : ∀ hist x s (a : GridNumerator n), unitCube (dyadicPoint x a) →
      oracle hist (dyadicQuery x s a) = response R x s a)
    (k budget outputBudget : ℕ) (post : Transcript → Word → Prop)
    (source : p.ComputesWithin oracle (contractionInput n b k) budget
      (fun h w => ValidHistory n h ∧ post h w))
    (outputLength : ∀ h w, post h w → w.length ≤ outputBudget)
    (m : RAM.Memory ℚ) (persist : Persistent L reference m) (safe : Good P m) (zero : P 0) (one : P 1)
    (hn : m.index 26 = n) (hb : m.index 28 = b) (hk : m.index 30 = k) :
    ∃ (out : RAM.Memory ℚ) (hist : Transcript) (bits : Word),
      (coldFragment p body).Run P m
        ((9 * (n + b + k) + 31) + ((p.stackCount + 3) +
          ((18 * (n + b + k + 3) + 10) +
            (((2 * p.states + 64 + (factor + 4)) * budget + 2) + (13 * outputBudget + 7))))) out ∧
      Persistent L reference out ∧ post hist bits ∧ out.index bufferLenReg = bits.length ∧
      (List.range (out.index bufferLenReg)).map (fun i => out.data (L.send + i)) =
        bits.map bitScalar := by
  obtain ⟨u, stage, pu, size, packet, _⟩ := stageInput_correct n b k P L reference m persist safe zero one hn hb hk
  obtain ⟨v, fresh, empty, pv, data, len⟩ := freshHeap_correct p P L reference u pu stage.safe_end
  obtain ⟨out, hist, bits, run, persisted, postOK, width, output⟩ :=
    fragment_correct bodyOK p oracle wire k budget outputBudget post source outputLength v pv empty
      fresh.safe_end zero one (len.trans size) (packet.congr (fun i _ => congrFun data (L.recv+i)))
  exact ⟨out, hist, bits, (Fragment.Run.ofBlock stage).seq ((Fragment.Run.ofBlock fresh).seq run),
    persisted, postOK, width, output⟩

private theorem tick_buffer {p : BitProgram} {oracle : WordOracle} {s t : p.Config} {k : ℕ}
    (edge : p.tick oracle s = some (k, t)) : t.bufferRev.length ≤ s.bufferRev.length + k := by
  cases pc : s.pc with
  | none => simp [BitProgram.tick, pc] at edge
  | some q =>
    cases instr : p.instruction q (s.store (p.scan q)).head? <;>
      simp [BitProgram.tick, pc, instr] at edge <;> rw [← edge.1, ← edge.2] <;> simp

private theorem run_buffer {p : BitProgram} {oracle : WordOracle} {s t : p.Config} {k : ℕ}
    (run : p.Run oracle s k t) : t.bufferRev.length ≤ s.bufferRev.length + k := by
  induction run with
  | refl => simp
  | step edge _ ih =>
    have hop := tick_buffer edge
    omega

/-- No separate output width hypothesis is needed: the charged controller clock
also covers every output bit. Use the returned postcondition in `coldFragment_correct`. -/
theorem source_outputBound (p : BitProgram) (oracle : WordOracle) (input : Word) (budget : ℕ)
    (post : Transcript → Word → Prop) (source : p.ComputesWithin oracle input budget post) :
    p.ComputesWithin oracle input budget (fun h w => post h w ∧ w.length ≤ budget) := by
  obtain ⟨steps, last, run, cost, halt, done⟩ := source
  have length : last.bufferRev.length ≤ steps := by
    simpa [BitProgram.initial] using run_buffer run
  exact ⟨steps, last, run, cost, halt, done, by simpa using length.trans cost⟩

end EF1FPO.V5NativeCallback
