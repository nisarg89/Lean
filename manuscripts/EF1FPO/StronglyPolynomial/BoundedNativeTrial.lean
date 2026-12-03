import EF1FPO.StronglyPolynomial.NativeGridCodec
import EF1FPO.Core.ContractionDriver
import EF1FPO.StronglyPolynomial.TrialDriver
import EF1FPO.Core.ClosedOracle
import Mathlib.Data.Nat.Size

/-! Reuse gate: published `monotone_contraction_approximation` supplies the one
finite controller, advertised clock, completed query history and accuracy;
`ClosedApproximation.encodeGrid_injective` supplies grid uniqueness.
`V5NativeCallback.permitted` and `source_outputBound` already certify query
shape and final word width. `V5NativeGridCodec.bounded_body` handles one
admissible query. Missing: exact stateless reply on canonical packets, charge
of a reachable edge versus the actual full clock, and bounded cold assembly.
The physical Body was intentionally not changed. Dependency graph: wire
uniqueness + dyadic floor → mathematical oracle; completed clock + canonical
history → permitted widths; width + RowService → native cold trial and readout. -/

namespace EF1FPO.V5BoundedNativeTrial

open OAI.Optimization.LinearProgramming OracleSpec RAM RAM.Tape RAM.Callable BitRAM
open V5NativeCallback (Persistent Allowed ValidHistory response)
open V5NativeGridCodec (CodecLayout WidthPredicate)

noncomputable def replyGrid {n : ℕ} (f : Vector n → Vector n) : V5NativeCallback.GridReply n :=
  fun p s a i => ⌊f (dyadicPoint p a) i * (2 : ℝ)^s⌋

abbrev Request (n : ℕ) := ℕ × ℕ × GridNumerator n

def requestWord {n : ℕ} (r : Request n) : Word := dyadicQuery r.1 r.2.1 r.2.2

noncomputable def oracle {n : ℕ} (R : V5NativeCallback.GridReply n) : WordOracle := by
  classical
  exact fun _ w => if h : ∃ r : Request n, requestWord r = w then
    let r := Classical.choose h
    response R r.1 r.2.1 r.2.2
    else []

def AllowedWithin (n B : ℕ) (p : BitProgram) (o : WordOracle) (c : p.Config) (q : Fin p.states) : Prop :=
  Allowed n p c q ∧ Dispatch.chargedAsk o c ≤ B

structure BoundedRows {n : ℕ} (R : V5NativeCallback.GridReply n) (row : Fragment) (B W : ℕ)
    (L : V5NativeCallback.Layout) (ref : Memory ℚ) (factor : ℕ) : Prop where
  run : ∀ p s (a : GridNumerator n), unitCube (dyadicPoint p a) →
    1 + (dyadicQuery p s a).length + (response R p s a).length ≤ B → ∀ m,
    Persistent L ref m → Good (WidthPredicate W) m → m.index 26 = p → m.index 28 = s →
    (∀ i : Fin n, m.data (ref.index 72+i.val) = (a i : ℚ)) →
    ∃ t, row.Run (WidthPredicate W) m
      (factor*(1+(dyadicQuery p s a).length+(response R p s a).length)) t ∧
      Persistent L ref t ∧
      (∀ i : Fin n, t.data (ref.index 74+i.val) = (R p s a i : ℚ)) ∧
      ∀ i, 31 ≤ i → i%2=1 → t.index i=m.index i

def fragment (p : BitProgram) (row : Fragment) : Fragment :=
  V5NativeCallback.coldFragment p (V5NativeGridCodec.fragment row)

def nativeClock (p : BitProgram) (factor n b k B : ℕ) : ℕ :=
  (9*(n+b+k)+31) + ((p.stackCount+3) + ((18*(n+b+k+3)+10) +
    (((2*p.states+64+(V5NativeGridCodec.charge B factor+4))*B+2) + (13*B+7))))

def Accuracy {n : ℕ} (k : ℕ) (z : Vector n) (bits : Word) : Prop :=
  ∃ (s : ℕ) (a : GridNumerator n), unitCube (dyadicPoint s a) ∧
    dist (dyadicPoint s a) z ≤ precisionError k ∧ bits = encodeUnary s ++ encodeGrid a

private theorem unary_split (p q : ℕ) (u v : Word) (h : encodeUnary p ++ u = encodeUnary q ++ v) :
    p=q ∧ u=v := by
  induction p generalizing q with
  | zero =>
    cases q with
    | zero => simpa [encodeUnary] using h
    | succ q => simp [encodeUnary,List.replicate_succ] at h
  | succ p ih =>
    cases q with
    | zero => simp [encodeUnary,List.replicate_succ] at h
    | succ q =>
      have step : encodeUnary p ++ u = encodeUnary q ++ v := by
        simpa [encodeUnary,List.replicate_succ] using h
      obtain ⟨rfl,rfl⟩ := ih q step
      exact ⟨rfl,rfl⟩

theorem requestWord_injective (n : ℕ) : Function.Injective (requestWord (n := n)) := by
  rintro ⟨p,s,a⟩ ⟨q,t,c⟩ h
  have packets : encodeUnary p ++ (encodeUnary s ++ encodeGrid a) =
      encodeUnary q ++ (encodeUnary t ++ encodeGrid c) := by
    simpa only [requestWord,dyadicQuery,List.append_assoc] using h
  obtain ⟨rfl,rest⟩ := unary_split p q _ _ packets
  obtain ⟨rfl,grid⟩ := unary_split s t _ _ rest
  cases EF1FPO.ClosedApproximation.encodeGrid_injective n grid
  rfl

theorem oracle_agrees {n : ℕ} (R : V5NativeCallback.GridReply n) (hist : Transcript)
    (p s : ℕ) (a : GridNumerator n) : oracle R hist (dyadicQuery p s a) = response R p s a := by
  classical
  let r : Request n := (p,s,a)
  have h : ∃ q : Request n, requestWord q = dyadicQuery p s a := ⟨r,rfl⟩
  have chosen : requestWord (Classical.choose h) = requestWord r := by
    change requestWord (Classical.choose h) = dyadicQuery p s a
    exact Classical.choose_spec h
  have eq := requestWord_injective n chosen
  unfold oracle
  rw [dite_eq_left h, eq]

private theorem floor_grid {n : ℕ} (t : Vector n) (safe : unitCube t) (s : ℕ) :
    let a : GridNumerator n := fun i => ⌊t i * (2 : ℝ)^s⌋
    unitCube (dyadicPoint s a) ∧ dist (dyadicPoint s a) t ≤ precisionError s := by
  let N : ℝ := (2:ℝ)^s
  let a : GridNumerator n := fun i => ⌊t i*N⌋
  have pos : 0 < N := by dsimp [N]; positivity
  have grid (i : Fin n) : dyadicPoint s a i = (a i : ℝ)/N := by
    simp [dyadicPoint,precisionError,N,div_eq_mul_inv]
  have leq (i : Fin n) : dyadicPoint s a i ≤ t i := by
    rw [grid]
    exact (div_le_iff₀ pos).2 (Int.floor_le _)
  refine ⟨fun i => ⟨?_,(leq i).trans (safe i).2⟩,
    (dist_pi_le_iff (inv_nonneg.mpr pos.le)).2 (fun i => ?_)⟩
  · have scaled : ((-((2:ℤ)^s) : ℤ) : ℝ) ≤ t i*N := by
      push_cast
      simpa only [N, neg_one_mul] using mul_le_mul_of_nonneg_right (safe i).1 pos.le
    have lo : -((2:ℤ)^s) ≤ a i := Int.le_floor.mpr scaled
    have real : -(2:ℝ)^s ≤ (a i : ℝ) := by exact_mod_cast lo
    rw [grid]
    exact (le_div_iff₀ pos).2 (by simpa only [neg_one_mul,N] using real)
  · rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (leq i)),grid]
    have hi : t i < ((a i : ℝ)+1)/N := (lt_div_iff₀ pos).2 (Int.lt_floor_add_one (t i*N))
    have spread : ((a i : ℝ)+1)/N = (a i : ℝ)/N+N⁻¹ := by rw [add_div,one_div]
    linarith only [hi,spread]

private theorem reply_good {n b : ℕ} {f : Vector n → Vector n} (hf : MonotoneContraction f b)
    (p s : ℕ) (a : GridNumerator n) (ha : unitCube (dyadicPoint p a)) :
    unitCube (dyadicPoint s (replyGrid f p s a)) ∧
      dist (dyadicPoint s (replyGrid f p s a)) (f (dyadicPoint p a)) ≤ precisionError s :=
  floor_grid _ (hf.1 _ ha) s

theorem oracle_correct {n b : ℕ} (f : Vector n → Vector n) (hf : MonotoneContraction f b) :
    ApproximationOracle f (oracle (replyGrid f)) := by
  intro history p s a ha
  obtain ⟨cube,dist⟩ := reply_good hf p s a ha
  exact ⟨replyGrid f p s a,cube,dist,oracle_agrees _ _ _ _ _⟩

private theorem future_charge {p : BitProgram} {o : WordOracle} {c d u v : p.Config} {steps width cost : ℕ}
    (run : p.Run o c steps d) (halt : d.pc = none) (reach : p.Run o c width u)
    (edge : p.tick o u = some (cost,v)) : cost ≤ steps := by
  induction run generalizing width with
  | refl c =>
    cases reach with
    | refl => simp [BitProgram.tick,halt] at edge
    | step other _ => simp [BitProgram.tick,halt] at other
  | step first tail ih =>
    cases reach with
    | refl =>
      rw [first] at edge
      have he := congrArg Prod.fst (Option.some.inj edge)
      dsimp only at he
      omega
    | step other rest =>
      rw [first] at other
      have he := congrArg Prod.snd (Option.some.inj other)
      dsimp only at he
      rw [← he] at rest
      exact (ih halt rest).trans (Nat.le_add_left _ _)

theorem reachable_packet {n B : ℕ} {p : BitProgram} {o : WordOracle}
    {c d : p.Config} {steps : ℕ} (run : p.Run o c steps d) (halt : d.pc = none)
    (clock : steps ≤ B) (queries : ValidHistory n d.transcript) :
    Dispatch.PermittedAsksFrom p o (AllowedWithin n B p o) c := by
  have shape := V5NativeCallback.permitted run halt queries
  intro u width q next reach pc ask
  exact ⟨shape u width q next reach pc ask,(future_charge run halt reach (Dispatch.tick_ask pc ask)).trans clock⟩

theorem cube_width {n : ℕ} (p : ℕ) (a : GridNumerator n) (h : unitCube (dyadicPoint p a)) :
    ∀ i, (a i).natAbs ≤ 2^p := by
  intro i
  have hi := abs_le.mpr (h i)
  have pos : 0 < (2:ℝ)^p := by positivity
  have w : |(a i : ℝ)| ≤ (2:ℝ)^p := by
    rw [dyadicPoint,precisionError,abs_mul,abs_of_nonneg (inv_nonneg.mpr pos.le),← div_eq_mul_inv] at hi
    simpa using (div_le_iff₀ pos).1 hi
  have aa : ((a i).natAbs : ℝ) ≤ (2:ℝ)^p := by
    simpa only [Nat.cast_natAbs,Int.cast_abs] using w
  exact_mod_cast aa

private theorem fits_of_width {n B p : ℕ} (a : GridNumerator n) (cube : unitCube (dyadicPoint p a))
    (hp : p ≤ B) : V5NativeGridCodec.Fits (2^(B+1)) (List.ofFn a) := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  have hval := (cube_width p a cube i).trans (Nat.pow_le_pow_right (by decide) hp)
  have hsize : (a i).natAbs.bits.length ≤ B+1 := by
    rw [Nat.size_eq_bits_len,← Nat.size_pow (n := B)]
    exact Nat.size_le_size hval
  exact ⟨hval.trans (Nat.pow_le_pow_right (by decide) (by omega)),Nat.pow_le_pow_right (by decide) hsize⟩

theorem packet_widths {n b B : ℕ} {f : Vector n → Vector n}
    (hf : MonotoneContraction f b) {p : BitProgram} (c : p.Config) (next : Fin p.states)
    (allowed : AllowedWithin n B p (oracle (replyGrid f)) c next) :
    ∃ (x s : ℕ) (a : GridNumerator n), unitCube (dyadicPoint x a) ∧
      c.bufferRev.reverse = dyadicQuery x s a ∧
      oracle (replyGrid f) c.transcript c.bufferRev.reverse = response (replyGrid f) x s a ∧
      1+(dyadicQuery x s a).length+(response (replyGrid f) x s a).length ≤ B ∧
      x ≤ B ∧ s ≤ B ∧ (dyadicQuery x s a).length ≤ B ∧ (response (replyGrid f) x s a).length ≤ B ∧
      V5NativeGridCodec.Fits (2^(B+1)) (List.ofFn a) ∧ ∀ i, (replyGrid f x s a i).natAbs ≤ 2^B := by
  obtain ⟨⟨x,s,a,cube,hquery⟩,hclock⟩ := allowed
  have hreply : oracle (replyGrid f) c.transcript c.bufferRev.reverse = response (replyGrid f) x s a := by
    rw [hquery]
    exact oracle_agrees _ _ _ _ _
  have cost : 1+(dyadicQuery x s a).length+(response (replyGrid f) x s a).length =
      Dispatch.chargedAsk (oracle (replyGrid f)) c := by
    unfold Dispatch.chargedAsk
    rw [hreply,hquery]
  have total := cost.le.trans hclock
  have unary : (dyadicQuery x s a).length = x+s+2+(encodeGrid a).length := by
    simp [dyadicQuery,encodeUnary]; omega
  have px : x ≤ B := by omega
  have ps : s ≤ B := by omega
  exact ⟨x,s,a,cube,hquery,hreply,total,px,ps,by omega,by omega,fits_of_width a cube px,
    fun i => (cube_width s _ (reply_good hf x s a cube).1 i).trans (Nat.pow_le_pow_right (by decide) ps)⟩

instance fragment_fixedAccess (p : BitProgram) (row : Fragment) [Fragment.FixedAccess row] :
    Fragment.FixedAccess (fragment p row) := by
  unfold fragment
  infer_instance

open V5NativeCallback (Layout Ready loadRequest commitReply handler)


private theorem saved_ge {L : Layout} {i : ℕ} (hi : L.saved i) : 43 ≤ i := by
  rcases L.savedStable i hi with h | h <;> omega

private theorem saved_ne_length {L : Layout} {i : ℕ} (hi : L.saved i) : i ≠ recvLenReg := by
  rcases L.savedStable i hi with h | h
  · exact h.2.2
  · unfold recvLenReg; omega

private theorem move_context {L : Layout} {r m t : RAM.Memory ℚ}
    (h : Persistent L r m) (hs : t.index sendBaseReg = m.index sendBaseReg)
    (hr : t.index recvBaseReg = m.index recvBaseReg)
    (hi : ∀ i, L.saved i → t.index i = m.index i)
    (hd : ∀ i, L.dataLo ≤ i → i < L.send → t.data i = m.data i) : Persistent L r t :=
  ⟨hs.trans h.1, hr.trans h.2.1, fun i s => (hi i s).trans (h.2.2.1 i s),
    fun i lo lt => (hd i lo lt).trans (h.2.2.2 i lo lt)⟩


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
  · exact move_context hm (hf _ (by decide)) (hf _ (by decide))
      (fun i h => hf i (by have := saved_ge h; omega)) (fun _ _ _ => rfl)
  · simpa [u, b, a] using hm.1
  · simpa [u, b, a, bufferLenReg] using hlen
  · simpa [u, b, a, recvBaseReg] using hm.2.1


open V5NativeGridCodec (QMem CodecSafe IntSafe EncodingBound Fits decode_correct encode_correct charge)

private theorem keep_context {L : V5NativeCallback.Layout} {r m t : QMem}
    (hm : V5NativeCallback.Persistent L r m) (index : ∀ i, 31 ≤ i → t.index i=m.index i)
    (data : ∀ i, L.dataLo ≤ i → i < L.send → t.data i=m.data i) :
    V5NativeCallback.Persistent L r t := by
  refine ⟨(index _ (by decide)).trans hm.1, (index _ (by decide)).trans hm.2.1, ?_, ?_⟩
  · intro i hi
    have h : 31 ≤ i := by rcases L.savedStable i hi with h | h <;> omega
    exact (index i h).trans (hm.2.2.1 i hi)
  · intro i lo lt
    exact (data i lo lt).trans (hm.2.2.2 i lo lt)

/-- A native service on a published reachable query, including signed codec on
both sides. Arbitrary malformed or over-width packets are outside this contract. -/
theorem bounded_codec {n b W U factor B : ℕ} {R : V5NativeCallback.GridReply n} {row : Fragment}
    {L : V5NativeCallback.Layout} {ref : QMem} (layout : CodecLayout L ref n b)
    (numeric : IntSafe (WidthPredicate W) U) (limits : EncodingBound b W)
    (service : BoundedRows R row B W L ref factor) (p s : ℕ) (a : GridNumerator n)
    (cube : unitCube (dyadicPoint p a))
    (clock : 1+(dyadicQuery p s a).length+(response R p s a).length ≤ B) (requestRoom : L.send+(dyadicQuery p s a).length ≤ ref.index 72)
    (fit : Fits U (List.ofFn a)) (replyFit : ∀ i, (R p s a i).natAbs ≤ 2^b)
    (m : QMem) (safe : CodecSafe W m) (ctx : V5NativeCallback.Persistent L ref m)
    (ready : V5NativeCallback.Ready L m (dyadicQuery p s a)) :
    ∃ t, (V5NativeGridCodec.fragment row).Run (WidthPredicate W) m
      (charge b factor*(1+(dyadicQuery p s a).length+(V5NativeCallback.response R p s a).length)) t ∧
      V5NativeCallback.Persistent L ref t ∧ t.index 22=(V5NativeCallback.response R p s a).length ∧
      ScalarPacket t L.recv (V5NativeCallback.response R p s a) ∧
      ∀ i, 31 ≤ i → i%2=1 → t.index i=m.index i := by
  have zero : WidthPredicate W 0 := (show ratBits (0:ℚ) ≤ 4 by decide).trans
    ((le_max_left _ _).trans limits.floor)
  have sendLo : 16 ≤ L.send := layout.dataLo.trans L.inputRoom
  have addr := ctx.2.2.1 72 layout.decodeSaved
  have count := (ctx.2.2.1 76 layout.countSaved).trans layout.count
  obtain ⟨u,kd,hd,dec,up,us,ua,ud,ui⟩ := decode_correct p s a (WidthPredicate W) numeric zero m safe
    (ready.1.symm ▸ sendLo) count (by simpa only [ready.1,addr] using requestRoom) fit
    (ready.1.symm ▸ ready.2.2.2)
  have pu := keep_context ctx ui (fun i lo lt => ud i (layout.dataLo.trans lo) (Or.inl (by omega)))
  obtain ⟨v,run,pv,va,vi⟩ := service.run p s a cube clock u pu dec.safe_end up us (by simpa only [addr] using ua)
  have recv := pv.2.1
  have replyBase := pv.2.2.1 74 layout.replySaved
  obtain ⟨t,ke,he,enc,packet,len,td,ti⟩ := encode_correct (R p s a) b W limits v run.safe_end
    ((pv.2.2.1 76 layout.countSaved).trans layout.count) ((pv.2.2.1 78 layout.boundSaved).trans layout.bound)
    (replyBase.symm ▸ layout.replyLo) (by simpa only [replyBase,recv] using layout.replyRoom) replyFit
    (by simpa only [replyBase] using va)
  have pt := keep_context pv ti (fun i lo lt => td i (layout.dataLo.trans lo) (Or.inl (by
    rw [recv]; exact lt.trans_le L.ordered)))
  let req := (dyadicQuery p s a).length
  let res := (V5NativeCallback.response R p s a).length
  let total := 1+req+res
  have hd' : kd ≤ 5*req+3 := hd
  have he' : ke ≤ (7*(b+1)+25)*res+4*b+12 := he
  have pc := Nat.mul_le_mul_left 5 (show req ≤ total by dsimp [total]; omega)
  have pe := Nat.mul_le_mul_left (7*(b+1)+25) (show res ≤ total by dsimp [total]; omega)
  have pp := Nat.mul_le_mul_left (4*b+15) (show 1 ≤ total by dsimp [total]; omega)
  have bound : kd+(factor*total+ke) ≤ charge b factor*total := by
    rw [show charge b factor*total = factor*total + (5*total+(7*(b+1)+25)*total + (4*b+15)*total) by
      unfold charge; ring]
    simp only [Nat.mul_one] at pp
    omega
  refine ⟨t, ((Fragment.Run.ofBlock dec).seq (run.seq (.ofBlock enc))).mono bound,pt,len,?_,?_⟩
  · simpa only [recv, V5NativeCallback.response] using packet
  · intro i lo odd
    exact (ti i lo).trans ((vi i lo odd).trans (ui i lo))

private theorem bounded_implements {n b B W factor : ℕ} {f : Vector n → Vector n}
    (hf : MonotoneContraction f b) (p : BitProgram) {row : Fragment}
    {L : Layout} {ref : Memory ℚ} (layout : CodecLayout L ref n B)
    (room : L.send+B ≤ ref.index 72) (wide : 4+B ≤ W)
    (service : BoundedRows (replyGrid f) row B W L ref factor) :
    NativeService.Implements p (oracle (replyGrid f)) (handler (V5NativeGridCodec.fragment row))
      (WidthPredicate W) (fun _ => Persistent L ref)
      (AllowedWithin n B p (oracle (replyGrid f))) (V5NativeGridCodec.charge B factor+4) := by
  have hs : 3 ≤ L.send := L.low.trans L.inputRoom
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ hm
    exact ⟨hm.1.symm ▸ hs, hm.2.1.symm ▸ hs.trans L.ordered⟩
  · intro _ _ _ hd headers even hm
    refine move_context hm (headers _ (by decide) (by decide)) (headers _ (by decide) (by decide)) ?_
      (fun i _ _ => congrFun hd i)
    intro i hi
    rcases L.savedStable i hi with hh | he
    · exact headers i hh.1 hh.2.1
    · exact even i he.1 he.2
  · intro _ _ _ hm hf
    exact move_context hm (hf.index _ (by decide)) (hf.index _ (by decide))
      (fun i hi => hf.index i (by have := saved_ge hi; omega))
      (fun i lo lt => hf.data i (L.low.trans lo) (Or.inl (hm.1.symm ▸ lt)))
  · intro _ _ _ hm hf
    refine move_context hm (hf.headers _ (by decide) (by decide)) (hf.headers _ (by decide) (by decide)) ?_ ?_
    · intro i hi
      rcases L.savedStable i hi with hh | he
      · exact hf.headers i hh.1 hh.2.1
      · exact hf.even i he.1 he.2
    · intro i lo _
      have hb := L.low.trans lo
      exact hf.data i (by omega) (by omega)
  · intro c q m allowed wait safe hm packet
    obtain ⟨x,s,a,ha,hquery,hreply,wires,_,_,qwidth,_,fit,output⟩ := packet_widths hf c q allowed
    have cost : 1+(dyadicQuery x s a).length+(response (replyGrid f) x s a).length =
        Dispatch.chargedAsk (oracle (replyGrid f)) c := by
      unfold Dispatch.chargedAsk
      rw [hreply,hquery]
    have hlen : m.index bufferLenReg = (dyadicQuery x s a).length := by
      simpa only [← hquery, List.length_reverse] using wait.bufferLength
    have hpacket : ScalarPacket m L.send (dyadicQuery x s a) := by
      simpa only [hm.1, hquery] using packet
    obtain ⟨u, setup, hu, hready, before⟩ := request_ready hm safe hlen hpacket
    obtain ⟨v, run, hv, llen, out, after⟩ := bounded_codec layout
      (V5NativeGridCodec.intSafe_width (B+1) W (by omega)) (V5NativeGridCodec.encodingBound B W wide)
      service x s a ha wires (by omega) fit output u setup.safe_end hu hready
    let t := v.putIndex recvLenReg (v.index 22)
    have commit : Block.Eval (Good (WidthPredicate W)) commitReply v 1 t :=
      Block.Eval.op_addrCopy v _ _ run.safe_end run.safe_end
    have vt : Persistent L ref t := move_context hv
      (by simp [t, sendBaseReg, recvLenReg]) (by simp [t, recvBaseReg, recvLenReg])
      (fun i hi => by simp [t, saved_ne_length hi]) (fun _ _ _ => rfl)
    have ample : 4 ≤ 4 * Dispatch.chargedAsk (oracle (replyGrid f)) c := by
      have positive : 1 ≤ Dispatch.chargedAsk (oracle (replyGrid f)) c := by unfold Dispatch.chargedAsk; omega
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

theorem native_of_source {n b W factor : ℕ} {f : Vector n → Vector n} (hf : MonotoneContraction f b)
    {row : Fragment} (p : BitProgram) (k B : ℕ) (post : Transcript → Word → Prop)
    (source : p.ComputesWithin (oracle (replyGrid f)) (contractionInput n b k) B
      (fun h w => ValidHistory n h ∧ post h w))
    {L : V5NativeCallback.Layout} {ref : Memory ℚ} (layout : CodecLayout L ref n B)
    (room : L.send+B ≤ ref.index 72) (wide : 4+B ≤ W)
    (service : BoundedRows (replyGrid f) row B W L ref factor)
    (m : Memory ℚ) (ctx : Persistent L ref m) (safe : Good (WidthPredicate W) m)
    (hn : m.index 26 = n) (hb : m.index 28 = b) (hk : m.index 30 = k) :
    ∃ (t : Memory ℚ) (hist : Transcript) (bits : Word),
      (fragment p row).Run (WidthPredicate W) m (nativeClock p factor n b k B) t ∧
      Persistent L ref t ∧ post hist bits ∧ bits.length ≤ B ∧
      t.index bufferLenReg = bits.length ∧ ScalarPacket t L.send bits := by
  let P := WidthPredicate W
  have zero : P 0 := (show ratBits (0:ℚ) ≤ 4 by decide).trans (by omega)
  have one : P 1 := (show ratBits (1:ℚ) ≤ 4 by decide).trans (by omega)
  obtain ⟨a,stage,pa,size,packet,_⟩ := V5NativeCallback.stageInput_correct n b k P L ref m ctx safe zero one hn hb hk
  obtain ⟨v,fresh,empty,pv,data,len⟩ := V5NativeCallback.freshHeap_correct p P L ref a pa stage.safe_end
  obtain ⟨u,init,rep,pu⟩ := V5NativeCallback.initializes p _ P L ref v pv empty fresh.safe_end zero
    (len.trans size) (packet.congr (fun i _ => congrFun data (L.recv+i)))
  have source' := V5NativeCallback.source_outputBound _ _ _ _ _ source
  obtain ⟨steps,last,run,clock,halt,⟨queries,result⟩,width⟩ := source'
  have valid := reachable_packet run halt clock queries
  obtain ⟨t,execute,_,persist,length,out⟩ := NativeService.run_output
    (bounded_implements hf p layout room wide service) zero one run halt valid rep init.safe_end pu
  have lw : last.bufferRev.length ≤ B := by simpa using width
  let multiplier := 2*p.states+64+(V5NativeGridCodec.charge B factor+4)
  have first := Nat.mul_le_mul_left multiplier clock
  have second := Nat.mul_le_mul_left 13 lw
  have ex := execute.mono (show ((multiplier*steps+2)+(13*last.bufferRev.length+7)) ≤
    ((multiplier*B+2)+(13*B+7)) by omega)
  rw [V5NativeCallback.contraction_length] at init
  refine ⟨t,last.transcript,last.bufferRev.reverse,?_,persist,result,width,length,?_⟩
  · exact (Fragment.Run.ofBlock stage).seq ((Fragment.Run.ofBlock fresh).seq ((Fragment.Run.ofBlock init).seq ex))
  · rwa [persist.1] at out

theorem driver : ∃ (p : BitProgram) (A d : ℕ),
    ∀ {n b W factor : ℕ} {f : Vector n → Vector n} (z : Vector n)
      (k : ℕ) (hn : 0 < n) (hf : MonotoneContraction f b) (hz : unitCube z) (fixed : f z = z)
      {row : Fragment} {L : V5NativeCallback.Layout} {ref : Memory ℚ},
      let B := A*(n+b+k+1)^d
      ∀ (layout : CodecLayout L ref n B) (room : L.send+B ≤ ref.index 72) (wide : 4+B ≤ W)
        (service : BoundedRows (replyGrid f) row B W L ref factor) (m : Memory ℚ)
        (ctx : Persistent L ref m) (safe : Good (WidthPredicate W) m),
        m.index 26 = n → m.index 28 = b → m.index 30 = k →
        ∃ (t : Memory ℚ) (bits : Word),
          (fragment p row).Run (WidthPredicate W) m (nativeClock p factor n b k B) t ∧
          Persistent L ref t ∧ Accuracy k z bits ∧ bits.length ≤ B ∧
          t.index bufferLenReg = bits.length ∧ ScalarPacket t L.send bits := by
  obtain ⟨p,A,d,hp⟩ := monotone_contraction_approximation
  refine ⟨p,A,d,?_⟩
  intro n b W factor f z k hn hf hz fixed row L ref B layout room wide service m ctx safe hdrN hdrB hdrK
  have src := hp n b k hn f z (oracle (replyGrid f)) hf hz fixed (oracle_correct f hf)
  obtain ⟨t,_,bits,run,persist,accurate,width,len,packet⟩ := native_of_source hf p k B
    (fun _ bits => Accuracy k z bits) src layout room wide service m ctx safe hdrN hdrB hdrK
  exact ⟨t,bits,run,persist,accurate,width,len,packet⟩


/-- The returned wire is the original dyadic packet; the checked mathematical
recovery identifies its coordinatewise rounding with the integral greatest point. -/
def Recovered {n : ℕ} (C : ℕ) (y : GridNumerator n) (bits : Word) : Prop :=
  ∃ (s : ℕ) (a : GridNumerator n), unitCube (dyadicPoint s a) ∧
    (fun i => ⌊(C : ℝ)*dyadicPoint s a i + 1/2⌋) = y ∧ bits = encodeUnary s ++ encodeGrid a

theorem reply_cast {n : ℕ} (G : Vector n → Vector n) (H : (Fin n → ℚ) → Fin n → ℚ)
    (C b p s : ℕ) (a : GridNumerator n) (cube : unitCube (dyadicPoint p a))
    (agree : V5TrialDriver.EvalAgreement G H C) :
    V5TrialDriver.replyGrid H C b p s a = replyGrid (V5TrialDriver.biased G C b) p s a := by
  funext i
  unfold V5TrialDriver.replyGrid
  rw [← Rat.floor_cast (α := ℝ)]
  push_cast
  rw [agree p a cube i]
  rfl

private theorem rows_cast {n b B W factor : ℕ} {row : Fragment}
    {L : Layout} {ref : Memory ℚ} {G : Vector n → Vector n}
    {H : (Fin n → ℚ) → Fin n → ℚ} {C : ℕ} (agree : V5TrialDriver.EvalAgreement G H C)
    (service : BoundedRows (V5TrialDriver.replyGrid H C b) row B W L ref factor) :
    BoundedRows (replyGrid (V5TrialDriver.biased G C b)) row B W L ref factor := by
  refine ⟨?_⟩
  intro p s a cube clock m ctx safe hp hs data
  have eq := reply_cast G H C b p s a cube agree
  have wire : response (V5TrialDriver.replyGrid H C b) p s a =
      response (replyGrid (V5TrialDriver.biased G C b)) p s a := congrArg encodeGrid eq
  have out := service.run p s a cube (by simpa only [wire] using clock) m ctx safe hp hs data
  simpa only [wire,eq] using out

theorem exact_driver : ∃ (p : BitProgram) (A d : ℕ),
    ∀ {n W factor : ℕ} (G : Vector n → Vector n) (H : (Fin n → ℚ) → Fin n → ℚ) (C : ℕ)
      (y : GridNumerator n), 0 < n → 0 < C →
      (∀ x i, -(C : ℝ) ≤ G x i ∧ G x i ≤ C) → Monotone G →
      (∀ x y, dist (G x) (G y) ≤ dist x y) → V5TrialDriver.Greatest G y → V5TrialDriver.Repair G →
      V5TrialDriver.EvalAgreement G H C →
      ∀ {row : Fragment} {L : V5NativeCallback.Layout} {ref : Memory ℚ},
        let b := V5TrialDriver.biasBits n C
        let k := V5TrialDriver.outputBits C
        let B := A*(n+b+k+1)^d
        CodecLayout L ref n B → L.send+B ≤ ref.index 72 → 4+B ≤ W →
        BoundedRows (V5TrialDriver.replyGrid H C b) row B W L ref factor →
        ∀ m : Memory ℚ, Persistent L ref m → Good (WidthPredicate W) m →
          m.index 26 = n → m.index 28 = b → m.index 30 = k →
          ∃ (t : Memory ℚ) (bits : Word),
            (fragment p row).Run (WidthPredicate W) m (nativeClock p factor n b k B) t ∧
            Persistent L ref t ∧ Recovered C y bits ∧ bits.length ≤ B ∧
            t.index bufferLenReg = bits.length ∧ ScalarPacket t L.send bits := by
  obtain ⟨p,A,d,hp⟩ := V5TrialDriver.driver
  refine ⟨p,A,d,?_⟩
  intro n W factor G H C y hn hc box mono lipschitz greatest repair agree row L ref b k B
    layout room wide service m ctx safe hdrN hdrB hdrK
  have Cpos : (0:ℝ) < (C:ℝ) := by exact_mod_cast hc
  have hf := V5TrialDriver.biased_contracts G (C : ℝ) b Cpos box mono lipschitz
  have src := hp G C y hn hc box mono lipschitz greatest repair (oracle (replyGrid _)) (oracle_correct _ hf)
  obtain ⟨t,_,bits,run,persist,exactY,width,len,packet⟩ := native_of_source hf p k B
    (fun _ bits => Recovered C y bits) src layout room wide (rows_cast agree service)
    m ctx safe hdrN hdrB hdrK
  exact ⟨t,bits,run,persist,exactY,width,len,packet⟩

namespace Trajectory

def extend {n : ℕ} (R : V5NativeCallback.GridReply n) (h : Transcript)
    (p s : ℕ) (a : GridNumerator n) : Transcript :=
  (dyadicQuery p s a, response R p s a) :: h

structure TrackedRows {n : ℕ} (R : V5NativeCallback.GridReply n) (row : Fragment)
    (B W : ℕ) (L : V5NativeCallback.Layout) (ref : Transcript → Memory ℚ) (factor : ℕ) : Prop where
  run : ∀ h p s (a : GridNumerator n), unitCube (dyadicPoint p a) →
    1 + (dyadicQuery p s a).length + (response R p s a).length ≤ B → ∀ m,
    Persistent L (ref h) m → Good (WidthPredicate W) m → m.index 26 = p → m.index 28 = s →
    (∀ i : Fin n, m.data ((ref h).index 72+i.val) = (a i : ℚ)) →
    ∃ t, row.Run (WidthPredicate W) m
      (factor*(1+(dyadicQuery p s a).length+(response R p s a).length)) t ∧
      Persistent L (ref (extend R h p s a)) t ∧
      (∀ i : Fin n, t.data ((ref (extend R h p s a)).index 74+i.val) = (R p s a i : ℚ)) ∧
      ∀ i, 31 ≤ i → i%2=1 → t.index i=m.index i

private theorem codec {n b W U factor B : ℕ} {R : V5NativeCallback.GridReply n} {row : Fragment}
    {L : V5NativeCallback.Layout} {ref : Transcript → QMem} (h : Transcript) (layout : CodecLayout L (ref h) n b)
    (numeric : IntSafe (WidthPredicate W) U) (limits : EncodingBound b W)
    (service : TrackedRows R row B W L ref factor) (p s : ℕ) (a : GridNumerator n)
    (after : CodecLayout L (ref (extend R h p s a)) n b)
    (cube : unitCube (dyadicPoint p a))
    (clock : 1+(dyadicQuery p s a).length+(response R p s a).length ≤ B) (requestRoom : L.send+(dyadicQuery p s a).length ≤ (ref h).index 72)
    (fit : Fits U (List.ofFn a)) (replyFit : ∀ i, (R p s a i).natAbs ≤ 2^b)
    (m : QMem) (safe : CodecSafe W m) (ctx : V5NativeCallback.Persistent L (ref h) m)
    (ready : V5NativeCallback.Ready L m (dyadicQuery p s a)) :
    ∃ t, (V5NativeGridCodec.fragment row).Run (WidthPredicate W) m
      (charge b factor*(1+(dyadicQuery p s a).length+(V5NativeCallback.response R p s a).length)) t ∧
      V5NativeCallback.Persistent L (ref (extend R h p s a)) t ∧ t.index 22=(V5NativeCallback.response R p s a).length ∧
      ScalarPacket t L.recv (V5NativeCallback.response R p s a) ∧
      ∀ i, 31 ≤ i → i%2=1 → t.index i=m.index i := by
  have zero : WidthPredicate W 0 := (show ratBits (0:ℚ) ≤ 4 by decide).trans
    ((le_max_left _ _).trans limits.floor)
  have sendLo : 16 ≤ L.send := layout.dataLo.trans L.inputRoom
  have addr := ctx.2.2.1 72 layout.decodeSaved
  have count := (ctx.2.2.1 76 layout.countSaved).trans layout.count
  obtain ⟨u,kd,hd,dec,up,us,ua,ud,ui⟩ := decode_correct p s a (WidthPredicate W) numeric zero m safe
    (ready.1.symm ▸ sendLo) count (by simpa only [ready.1,addr] using requestRoom) fit
    (ready.1.symm ▸ ready.2.2.2)
  have pu := keep_context ctx ui (fun i lo lt => ud i (layout.dataLo.trans lo) (Or.inl (by omega)))
  obtain ⟨v,run,pv,va,vi⟩ := service.run h p s a cube clock u pu dec.safe_end up us (by simpa only [addr] using ua)
  have recv := pv.2.1
  have replyBase := pv.2.2.1 74 after.replySaved
  obtain ⟨t,ke,he,enc,packet,len,td,ti⟩ := encode_correct (R p s a) b W limits v run.safe_end
    ((pv.2.2.1 76 after.countSaved).trans after.count) ((pv.2.2.1 78 after.boundSaved).trans after.bound)
    (replyBase.symm ▸ after.replyLo) (by simpa only [replyBase,recv] using after.replyRoom) replyFit
    (by simpa only [replyBase] using va)
  have pt := keep_context pv ti (fun i lo lt => td i (layout.dataLo.trans lo) (Or.inl (by
    rw [recv]; exact lt.trans_le L.ordered)))
  let req := (dyadicQuery p s a).length
  let res := (V5NativeCallback.response R p s a).length
  let total := 1+req+res
  have hd' : kd ≤ 5*req+3 := hd
  have he' : ke ≤ (7*(b+1)+25)*res+4*b+12 := he
  have pc := Nat.mul_le_mul_left 5 (show req ≤ total by dsimp [total]; omega)
  have pe := Nat.mul_le_mul_left (7*(b+1)+25) (show res ≤ total by dsimp [total]; omega)
  have pp := Nat.mul_le_mul_left (4*b+15) (show 1 ≤ total by dsimp [total]; omega)
  have bound : kd+(factor*total+ke) ≤ charge b factor*total := by
    rw [show charge b factor*total = factor*total + (5*total+(7*(b+1)+25)*total + (4*b+15)*total) by
      unfold charge; ring]
    simp only [Nat.mul_one] at pp
    omega
  refine ⟨t, ((Fragment.Run.ofBlock dec).seq (run.seq (.ofBlock enc))).mono bound,pt,len,?_,?_⟩
  · simpa only [recv, V5NativeCallback.response] using packet
  · intro i lo odd
    exact (ti i lo).trans ((vi i lo odd).trans (ui i lo))

private theorem implements {n b B W factor : ℕ} {f : Vector n → Vector n}
    (hf : MonotoneContraction f b) (p : BitProgram) {row : Fragment}
    {L : Layout} {ref : Transcript → Memory ℚ} (layout : ∀ h, CodecLayout L (ref h) n B)
    (room : ∀ h, L.send+B ≤ (ref h).index 72) (wide : 4+B ≤ W)
    (service : TrackedRows (replyGrid f) row B W L ref factor) :
    NativeService.Implements p (oracle (replyGrid f)) (handler (V5NativeGridCodec.fragment row))
      (WidthPredicate W) (fun h => Persistent L (ref h))
      (AllowedWithin n B p (oracle (replyGrid f))) (V5NativeGridCodec.charge B factor+4) := by
  have hs : 3 ≤ L.send := L.low.trans L.inputRoom
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ hm
    exact ⟨hm.1.symm ▸ hs, hm.2.1.symm ▸ hs.trans L.ordered⟩
  · intro _ _ _ hd headers even hm
    refine move_context hm (headers _ (by decide) (by decide)) (headers _ (by decide) (by decide)) ?_
      (fun i _ _ => congrFun hd i)
    intro i hi
    rcases L.savedStable i hi with hh | he
    · exact headers i hh.1 hh.2.1
    · exact even i he.1 he.2
  · intro _ _ _ hm hf
    exact move_context hm (hf.index _ (by decide)) (hf.index _ (by decide))
      (fun i hi => hf.index i (by have := saved_ge hi; omega))
      (fun i lo lt => hf.data i (L.low.trans lo) (Or.inl (hm.1.symm ▸ lt)))
  · intro _ _ _ hm hf
    refine move_context hm (hf.headers _ (by decide) (by decide)) (hf.headers _ (by decide) (by decide)) ?_ ?_
    · intro i hi
      rcases L.savedStable i hi with hh | he
      · exact hf.headers i hh.1 hh.2.1
      · exact hf.even i he.1 he.2
    · intro i lo _
      have hb := L.low.trans lo
      exact hf.data i (by omega) (by omega)
  · intro c q m allowed wait safe hm packet
    obtain ⟨x,s,a,ha,hquery,hreply,wires,_,_,qwidth,_,fit,output⟩ := packet_widths hf c q allowed
    have cost : 1+(dyadicQuery x s a).length+(response (replyGrid f) x s a).length =
        Dispatch.chargedAsk (oracle (replyGrid f)) c := by
      unfold Dispatch.chargedAsk
      rw [hreply,hquery]
    have hlen : m.index bufferLenReg = (dyadicQuery x s a).length := by
      simpa only [← hquery, List.length_reverse] using wait.bufferLength
    have hpacket : ScalarPacket m L.send (dyadicQuery x s a) := by
      simpa only [hm.1, hquery] using packet
    obtain ⟨u, setup, hu, hready, before⟩ := request_ready hm safe hlen hpacket
    have roomNow := room c.transcript
    obtain ⟨v, run, hv, llen, out, after⟩ := codec c.transcript (layout c.transcript)
      (V5NativeGridCodec.intSafe_width (B+1) W (by omega)) (V5NativeGridCodec.encodingBound B W wide)
      service x s a (layout (extend (replyGrid f) c.transcript x s a)) ha wires (by omega) fit output u setup.safe_end hu hready
    let t := v.putIndex recvLenReg (v.index 22)
    have commit : Block.Eval (Good (WidthPredicate W)) commitReply v 1 t :=
      Block.Eval.op_addrCopy v _ _ run.safe_end run.safe_end
    have vt : Persistent L (ref (extend (replyGrid f) c.transcript x s a)) t := move_context hv
      (by simp [t, sendBaseReg, recvLenReg]) (by simp [t, recvBaseReg, recvLenReg])
      (fun i hi => by simp [t, saved_ne_length hi]) (fun _ _ _ => rfl)
    have ample : 4 ≤ 4 * Dispatch.chargedAsk (oracle (replyGrid f)) c := by
      have positive : 1 ≤ Dispatch.chargedAsk (oracle (replyGrid f)) c := by unfold Dispatch.chargedAsk; omega
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left 4 positive
    rw [cost] at run
    have transcript : (Dispatch.answered (oracle (replyGrid f)) c q).transcript =
        extend (replyGrid f) c.transcript x s a := by
      unfold Dispatch.answered extend
      dsimp only
      rw [hreply,hquery]
    refine ⟨t, ⟨?_, ?_, ?_, ?_⟩, transcript.symm ▸ vt⟩
    · apply ((Fragment.Run.ofBlock setup).seq (run.seq (.ofBlock commit))).mono
      rw [Nat.add_mul]
      omega
    · rw [vt.2.1, hreply]; exact out
    · simpa [t, hreply] using llen
    · intro i lo odd _ hlen'
      exact (Memory.putIndex_ne v hlen' _).trans ((after i lo odd).trans (before i lo))

theorem native_of_source {n b W factor : ℕ} {f : Vector n → Vector n} (hf : MonotoneContraction f b)
    {row : Fragment} (p : BitProgram) (k B : ℕ) (post : Transcript → Word → Prop)
    (source : p.ComputesWithin (oracle (replyGrid f)) (contractionInput n b k) B
      (fun h w => ValidHistory n h ∧ post h w))
    {L : V5NativeCallback.Layout} {ref : Transcript → Memory ℚ} (layout : ∀ h, CodecLayout L (ref h) n B)
    (room : ∀ h, L.send+B ≤ (ref h).index 72) (wide : 4+B ≤ W)
    (service : TrackedRows (replyGrid f) row B W L ref factor)
    (m : Memory ℚ) (ctx : Persistent L (ref []) m) (safe : Good (WidthPredicate W) m)
    (hn : m.index 26 = n) (hb : m.index 28 = b) (hk : m.index 30 = k) :
    ∃ (t : Memory ℚ) (hist : Transcript) (bits : Word),
      (fragment p row).Run (WidthPredicate W) m (nativeClock p factor n b k B) t ∧
      Persistent L (ref hist) t ∧ post hist bits ∧ bits.length ≤ B ∧
      t.index bufferLenReg = bits.length ∧ ScalarPacket t L.send bits := by
  let P := WidthPredicate W
  have zero : P 0 := (show ratBits (0:ℚ) ≤ 4 by decide).trans (by omega)
  have one : P 1 := (show ratBits (1:ℚ) ≤ 4 by decide).trans (by omega)
  obtain ⟨a,stage,pa,size,packet,_⟩ := V5NativeCallback.stageInput_correct n b k P L (ref []) m ctx safe zero one hn hb hk
  obtain ⟨v,fresh,empty,pv,data,len⟩ := V5NativeCallback.freshHeap_correct p P L (ref []) a pa stage.safe_end
  obtain ⟨u,init,rep,pu⟩ := V5NativeCallback.initializes p _ P L (ref []) v pv empty fresh.safe_end zero
    (len.trans size) (packet.congr (fun i _ => congrFun data (L.recv+i)))
  have source' := V5NativeCallback.source_outputBound _ _ _ _ _ source
  obtain ⟨steps,last,run,clock,halt,⟨queries,result⟩,width⟩ := source'
  have valid := reachable_packet run halt clock queries
  obtain ⟨t,execute,_,persist,length,out⟩ := NativeService.run_output
    (implements hf p layout room wide service) zero one run halt valid rep init.safe_end pu
  have lw : last.bufferRev.length ≤ B := by simpa using width
  let multiplier := 2*p.states+64+(V5NativeGridCodec.charge B factor+4)
  have first := Nat.mul_le_mul_left multiplier clock
  have second := Nat.mul_le_mul_left 13 lw
  have ex := execute.mono (show ((multiplier*steps+2)+(13*last.bufferRev.length+7)) ≤
    ((multiplier*B+2)+(13*B+7)) by omega)
  rw [V5NativeCallback.contraction_length] at init
  refine ⟨t,last.transcript,last.bufferRev.reverse,?_,persist,result,width,length,?_⟩
  · exact (Fragment.Run.ofBlock stage).seq ((Fragment.Run.ofBlock fresh).seq ((Fragment.Run.ofBlock init).seq ex))
  · rwa [persist.1] at out

end Trajectory

end EF1FPO.V5BoundedNativeTrial
