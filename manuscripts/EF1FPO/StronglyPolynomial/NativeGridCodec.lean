import EF1FPO.StronglyPolynomial.NativeCallback
import EF1FPO.StronglyPolynomial.EllipsoidRAM

/-! The grid codec uses `OracleSpec.frame`, `encodeNat`,
`encodeRat`, `EF1FPO.encodeGrid`, and `dyadicQuery`.
`RAM.Block.Eval` and the pinned array/fragment combinators supply execution
and framing. No pinned RAM routine reads the framed little-endian numerator.
Proof order: packet window transport → unary and natural reads → signed cells
and row vectors → signed writer → native Body assembly. -/

namespace EF1FPO.V5NativeGridCodec

open OAI.Optimization.LinearProgramming OracleSpec RAM RAM.Tape BitRAM

abbrev QMem := RAM.Memory ℚ

def unsigned : Word → ℕ
  | [] => 0
  | b :: bs => bitNat b + 2 * unsigned bs

def NatSafe (P : ℚ → Prop) (U : ℕ) : Prop := ∀ x : ℕ, x ≤ U → P (x : ℚ)

def ReadFrame (m t : QMem) : Prop :=
  (∀ i, 16 ≤ i → t.data i = m.data i) ∧
    (∀ i, i ≠ 16 → t.index i = m.index i) ∧ t.data 0 = m.data 0

def frameStep : Block := .straight
  [.incr 16 16, .load 3 16, .mul 3 3 5, .add 4 4 3, .add 5 5 5,
   .incr 16 16, .load 2 16]

def frameLoop : Block := .loop (.scalarLT 0 2) frameStep

def readUnsigned : Block := .seq (.op (.const 4 0)) (.seq (.op (.const 5 1))
  (.seq (.op (.load 2 16)) (.seq frameLoop (.op (.incr 16 16)))))

theorem unsigned_bits (x : ℕ) : unsigned x.bits = x := by
  induction x using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    cases b <;> simp [unsigned, bitNat, Nat.bit, ih, Nat.add_comm]

namespace ReadFrame

private theorem refl (m : QMem) : ReadFrame m m := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩

private theorem trans {m u t : QMem} (a : ReadFrame m u) (b : ReadFrame u t) : ReadFrame m t :=
  ⟨fun i h => (b.1 i h).trans (a.1 i h), fun i h => (b.2.1 i h).trans (a.2.1 i h), b.2.2.trans a.2.2⟩

private theorem packet {m t : QMem} (h : ReadFrame m t) {base : ℕ} (hb : 16 ≤ base)
    {w : Word} (hw : ScalarPacket m base w) : ScalarPacket t base w :=
  hw.congr (fun i _ => h.1 _ (by omega))

end ReadFrame

private theorem packet_tail {m : QMem} {base : ℕ} {b : Bool} {bs : Word}
    (h : ScalarPacket m base (b :: bs)) : ScalarPacket m (base+1) bs := by
  intro i hi
  have e := h (Nat.succ i) (by simpa using Nat.succ_lt_succ hi)
  change m.data (base + (i+1)) = bitScalar bs[i] at e
  simpa only [Nat.add_assoc, Nat.add_comm 1 i] using e

private def marker (bs : Word) : Bool := !bs.isEmpty

private theorem read_marker {m : QMem} {base : ℕ} {bs tail : Word}
    (p : ScalarPacket m base (frame bs ++ tail)) : m.data base = bitScalar (marker bs) := by
  cases bs with
  | nil =>
    change ScalarPacket m base (false :: tail) at p
    have h := p 0 (by simp)
    change m.data (base+0) = bitScalar false at h
    change m.data base = bitScalar false
    simpa only [Nat.add_zero] using h
  | cons a as =>
    change ScalarPacket m base (true :: a :: (frame as ++ tail)) at p
    simpa [marker] using p 0 (by simp)

private theorem frame_len (bs : Word) : (frame bs).length = 2*bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons a as ih =>
    change (true :: a :: frame as).length = _
    simp only [List.length_cons, ih]
    omega

private theorem bit_cast (b : Bool) : ((bitNat b : ℕ) : ℚ) = bitScalar b := by cases b <;> rfl

private theorem put_safe {P : ℚ → Prop} {m : QMem} (h : Good P m) (d : ℕ) {x : ℚ} (hx : P x) :
    Good P (m.putData d x) := (show m.AllData P from h).putData d hx

private theorem load_value {P : ℚ → Prop} (m : QMem) (d a : ℕ) {x : ℚ}
    (value : m.data (m.index a) = x) (safe : Good P m) :
    Block.Eval (Good P) (.op (.load d a)) m 1 (m.putData d x) := by
  subst x
  exact Block.Eval.op_load m d a safe (put_safe safe d (safe _))

private theorem frame_step {P : ℚ → Prop} {U w a : ℕ} (small : NatSafe P U)
    (m : QMem) (b : Bool) (bs tail : Word) (safe : Good P m) (base : 16 ≤ m.index 16)
    (acc : m.data 4 = (a : ℚ)) (weight : m.data 5 = (w : ℚ))
    (fit : a+w*bitNat b ≤ U) (pw : 2*w ≤ U)
    (packet : ScalarPacket m (m.index 16) (frame (b::bs) ++ tail)) :
    ∃ t, Block.Eval (Good P) frameStep m 7 t ∧
      t.data 4 = ((a+w*bitNat b : ℕ) : ℚ) ∧ t.data 5 = ((2*w : ℕ) : ℚ) ∧
      t.index 16 = m.index 16 + 2 ∧ t.data 2 = bitScalar (marker bs) ∧ ReadFrame m t := by
  change ScalarPacket m (m.index 16) (true :: b :: (frame bs ++ tail)) at packet
  have inp := packet_tail packet
  have dig : m.data (m.index 16+1) = bitScalar b := by simpa using inp 0 (by simp)
  have more : ScalarPacket m (m.index 16+2) (frame bs ++ tail) := by
    simpa [Nat.add_assoc] using packet_tail inp
  let m₁ := m.putIndex 16 (m.index 16+1)
  let m₂ := m₁.putData 3 (bitScalar b)
  let m₃ := m₂.putData 3 ((w*bitNat b : ℕ) : ℚ)
  let m₄ := m₃.putData 4 ((a+w*bitNat b : ℕ) : ℚ)
  let m₅ := m₄.putData 5 ((2*w : ℕ) : ℚ)
  let m₆ := m₅.putIndex 16 (m.index 16+2)
  let t := m₆.putData 2 (bitScalar (marker bs))
  have r₁ : Block.Eval (Good P) (.op (.incr 16 16)) m 1 m₁ :=
    Block.Eval.op_incr m _ _ safe safe
  have r₂ : Block.Eval (Good P) (.op (.load 3 16)) m₁ 1 m₂ :=
    load_value m₁ _ _ (by simpa [m₁] using dig) r₁.safe_end
  have r₃ : Block.Eval (Good P) (.op (.mul 3 3 5)) m₂ 1 m₃ := by
    have v : m₂.data 3 * m₂.data 5 = ((w*bitNat b : ℕ) : ℚ) := by
      simp [m₂, m₁, weight, bit_cast, mul_comm]
    have hs : Good P m₃ := put_safe r₂.safe_end _ (small _ (by omega))
    simpa only [v] using Block.Eval.op_mul m₂ 3 3 5 r₂.safe_end (by rw [v]; exact hs)
  have r₄ : Block.Eval (Good P) (.op (.add 4 4 3)) m₃ 1 m₄ := by
    have v : m₃.data 4 + m₃.data 3 = ((a+w*bitNat b : ℕ) : ℚ) := by
      simp [m₃, m₂, m₁, acc]
    have hs : Good P m₄ := put_safe r₃.safe_end _ (small _ fit)
    simpa only [v] using Block.Eval.op_add m₃ 4 4 3 r₃.safe_end (by rw [v]; exact hs)
  have r₅ : Block.Eval (Good P) (.op (.add 5 5 5)) m₄ 1 m₅ := by
    have v : m₄.data 5 + m₄.data 5 = ((2*w : ℕ) : ℚ) := by
      simp [m₄, m₃, m₂, m₁, weight, two_mul]
    have hs : Good P m₅ := put_safe r₄.safe_end _ (small _ pw)
    simpa only [v] using Block.Eval.op_add m₄ 5 5 5 r₄.safe_end (by rw [v]; exact hs)
  have ptr : m₅.index 16 + 1 = m.index 16 + 2 := by simp [m₅, m₄, m₃, m₂, m₁, Nat.add_assoc]
  have r₆ : Block.Eval (Good P) (.op (.incr 16 16)) m₅ 1 m₆ := by
    simpa only [ptr] using Block.Eval.op_incr m₅ 16 16 r₅.safe_end r₅.safe_end
  have mr : ReadFrame m m₆ := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have h3 : i ≠ 3 := by omega
      have h4 : i ≠ 4 := by omega
      have h5 : i ≠ 5 := by omega
      simp [m₆, m₅, m₄, m₃, m₂, m₁, h3, h4, h5]
    · intro i hi; simp [m₆, m₅, m₄, m₃, m₂, m₁, hi]
    · simp [m₆, m₅, m₄, m₃, m₂, m₁]
  have pkt : ScalarPacket m₆ (m₆.index 16) (frame bs ++ tail) := by
    simpa only [m₆, Memory.putIndex_same] using mr.packet (by omega) more
  have r₇ : Block.Eval (Good P) (.op (.load 2 16)) m₆ 1 t :=
    load_value _ _ _ (read_marker pkt) r₆.safe_end
  have tr : ReadFrame m₆ t :=
    ⟨fun i hi => by
      have h : i ≠ 2 := by omega
      simp [t,h], fun _ _ => rfl, by simp [t]⟩
  refine ⟨t, ?_, ?_, ?_, by simp [t,m₆], by simp [t], mr.trans tr⟩
  · exact r₁.seq (r₂.seq (r₃.seq (r₄.seq (r₅.seq (r₆.seq (r₇.seq (.skip r₇.safe_end)))))))
  · simp [t, m₆, m₅, m₄]
  · simp [t, m₆, m₅]

private theorem read_loop {P : ℚ → Prop} {U : ℕ} (small : NatSafe P U)
    (bs tail : Word) (m : QMem) (a w : ℕ) (safe : Good P m) (base : 16 ≤ m.index 16)
    (zero : m.data 0 = 0) (flag : m.data 2 = bitScalar (marker bs))
    (acc : m.data 4 = (a : ℚ)) (weight : m.data 5 = (w : ℚ))
    (fit : a + w*unsigned bs ≤ U) (pw : w*2^bs.length ≤ U)
    (packet : ScalarPacket m (m.index 16) (frame bs ++ tail)) :
    ∃ t, Block.Eval (Good P) frameLoop m (9*bs.length+1) t ∧
      t.data 4 = ((a+w*unsigned bs : ℕ) : ℚ) ∧
      t.index 16 = m.index 16 + 2*bs.length ∧ ReadFrame m t := by
  induction bs generalizing m a w with
  | nil =>
    have test : (Cond.scalarLT 0 2).test m = false := by simp [Cond.test, zero, flag, marker, bitScalar]
    exact ⟨m, .loopFalse test safe, by simp [unsigned,acc], by simp, ReadFrame.refl m⟩
  | cons b bs ih =>
    have test : (Cond.scalarLT 0 2).test m = true := by simp [Cond.test, zero, flag, marker, bitScalar]
    have exactVal : (a + w*bitNat b) + (2*w)*unsigned bs = a + w*unsigned (b::bs) := by
      rw [unsigned]
      ring
    have exactPow : (2*w)*2^bs.length = w*2^(b::bs).length := by
      simp only [List.length_cons, pow_succ]
      ring
    have pw' : (2*w)*2^bs.length ≤ U := exactPow.symm ▸ pw
    have bound : 2*w ≤ U := by
      have one := Nat.one_le_pow bs.length 2 (by decide)
      have mul := (Nat.mul_le_mul_left (2*w) one).trans pw'
      simpa only [Nat.mul_one] using mul
    have sum : (a + w*bitNat b) + (2*w)*unsigned bs ≤ U := exactVal.symm ▸ fit
    obtain ⟨u, step, ua, uw, uptr, uflag, uf⟩ := frame_step small m b bs tail safe base acc weight
      (by omega) bound packet
    have next : ScalarPacket u (u.index 16) (frame bs ++ tail) := by
      change ScalarPacket m (m.index 16) (true :: b :: (frame bs ++ tail)) at packet
      rw [uptr]
      apply uf.packet (by omega)
      simpa [Nat.add_assoc] using packet_tail (packet_tail packet)
    obtain ⟨t, later, ta, tp, tf⟩ := ih u _ _ step.safe_end (by omega) (uf.2.2.trans zero) uflag ua uw sum pw' next
    have total : Block.Eval (Good P) frameLoop m (9*(b::bs).length+1) t := by
      rw [show 9*(b::bs).length+1 = 1+7+1+(9*bs.length+1) by simp only [List.length_cons]; omega]
      exact .loopTrue test step later
    exact ⟨t, total, by simpa only [exactVal] using ta, by simp only [List.length_cons]; omega, uf.trans tf⟩

theorem readUnsigned_correct (P : ℚ → Prop) {U : ℕ} (small : NatSafe P U) (m : QMem)
    (bs tail : Word) (safe : Good P m) (base : 16 ≤ m.index 16) (zero : m.data 0 = 0)
    (fit : unsigned bs ≤ U) (powers : 2 ^ bs.length ≤ U)
    (packet : ScalarPacket m (m.index 16) (frame bs ++ tail)) :
    ∃ t, Block.Eval (Good P) readUnsigned m (9 * bs.length + 5) t ∧
      t.data 4 = (unsigned bs : ℚ) ∧ t.index 16 = m.index 16 + (frame bs).length ∧
      ReadFrame m t ∧ ScalarPacket t (t.index 16) tail := by
  let u := m.putData 4 0
  let v := u.putData 5 1
  let w := v.putData 2 (bitScalar (marker bs))
  have h1 : 1 ≤ U := (Nat.one_le_pow bs.length 2 (by decide)).trans powers
  have e₁ : Block.Eval (Good P) (.op (.const 4 0)) m 1 u :=
    Block.Eval.op_const m _ _ safe (put_safe safe _ (by simpa using small 0 (by omega)))
  have e₂ : Block.Eval (Good P) (.op (.const 5 1)) u 1 v :=
    Block.Eval.op_const u _ _ e₁.safe_end (put_safe e₁.safe_end _ (by simpa using small 1 h1))
  have vf : ReadFrame m v := by
    refine ⟨?_, fun _ _ => rfl, by simp [u,v]⟩
    intro i hi
    have h4 : i ≠ 4 := by omega
    have h5 : i ≠ 5 := by omega
    simp [u,v,h4,h5]
  have vp : ScalarPacket v (v.index 16) (frame bs ++ tail) := vf.packet base packet
  have e₃ : Block.Eval (Good P) (.op (.load 2 16)) v 1 w :=
    load_value v _ _ (read_marker vp) e₂.safe_end
  have wf : ReadFrame m w := vf.trans
    ⟨fun i hi => by
        have h : i ≠ 2 := by omega
        simp [w,h], fun _ _ => rfl, by simp [w]⟩
  obtain ⟨x, er, out, ptr, rf⟩ := read_loop small bs tail w 0 1 e₃.safe_end base
    (wf.2.2.trans zero) (by simp [w]) (by simp [w,v,u]) (by simp [w,v])
    (by simpa using fit) (by simpa using powers) (wf.packet base packet)
  let t := x.putIndex 16 (x.index 16+1)
  have et : Block.Eval (Good P) (.op (.incr 16 16)) x 1 t :=
    Block.Eval.op_incr x _ _ er.safe_end er.safe_end
  have tf : ReadFrame m t := (wf.trans rf).trans
    ⟨fun _ _ => rfl, fun i hi => by simp [t,hi], rfl⟩
  have tp : t.index 16 = m.index 16 + (frame bs).length := by
    simp [t,ptr,frame_len,Nat.add_assoc,w,v,u]
  refine ⟨t, ?_, by simpa [t] using out, tp, tf, ?_⟩
  · rw [show 9*bs.length+5 = 1+(1+(1+((9*bs.length+1)+1))) by omega]
    exact e₁.seq (e₂.seq (e₃.seq (er.seq et)))
  · rw [tp]
    apply tf.packet (by omega)
    intro i hi
    have idx : (frame bs).length+i < (frame bs ++ tail).length := by simp [hi]
    simpa [List.getElem_append_right, Nat.add_assoc] using packet ((frame bs).length+i) idx


def unaryStep (dst : ℕ) : Block := .straight [.incr dst dst, .incr 16 16, .load 2 16]

def unaryLoop (dst : ℕ) : Block := .loop (.scalarLT 0 2) (unaryStep dst)

def readUnary (dst : ℕ) : Block := .seq (.op (.addrConst dst 0))
  (.seq (.op (.load 2 16)) (.seq (unaryLoop dst) (.op (.incr 16 16))))

private theorem unary_marker {m : QMem} {base n : ℕ} {tail : Word}
    (h : ScalarPacket m base (encodeUnary n ++ tail)) : m.data base = bitScalar (decide (0 < n)) := by
  cases n with
  | zero =>
    change ScalarPacket m base (false :: tail) at h
    have eq := h 0 (by simp)
    change m.data (base+0) = bitScalar false at eq
    change m.data base = bitScalar false
    simpa only [Nat.add_zero] using eq
  | succ n =>
    change ScalarPacket m base (true :: (encodeUnary n ++ tail)) at h
    simpa using h 0 (by simp)

private theorem unary_loop {P : ℚ → Prop} (dst n : ℕ) (tail : Word) (m : QMem)
    (separate : dst ≠ 16) (safe : Good P m) (base : 16 ≤ m.index 16) (zero : m.data 0 = 0)
    (flag : m.data 2 = bitScalar (decide (0 < n)))
    (packet : ScalarPacket m (m.index 16) (encodeUnary n ++ tail)) :
    ∃ t, Block.Eval (Good P) (unaryLoop dst) m (5*n+1) t ∧
      t.index dst = m.index dst+n ∧ t.index 16 = m.index 16+n ∧
      (∀ i, 16 ≤ i → t.data i = m.data i) ∧ t.data 0 = 0 ∧
      ∀ i, i ≠ 16 → i ≠ dst → t.index i = m.index i := by
  induction n generalizing m with
  | zero =>
    have test : (Cond.scalarLT 0 2).test m = false := by simp [Cond.test, zero, flag, bitScalar]
    exact ⟨m, .loopFalse test safe, by simp, by simp, fun _ _ => rfl, zero, fun _ _ _ => rfl⟩
  | succ n ih =>
    have test : (Cond.scalarLT 0 2).test m = true := by simp [Cond.test, zero, flag, bitScalar]
    change ScalarPacket m (m.index 16) (true :: (encodeUnary n ++ tail)) at packet
    have rest := packet_tail packet
    let a := m.putIndex dst (m.index dst+1)
    let b := a.putIndex 16 (m.index 16+1)
    let c := b.putData 2 (bitScalar (decide (0<n)))
    have ea : Block.Eval (Good P) (.op (.incr dst dst)) m 1 a := .op_incr m _ _ safe safe
    have ep : a.index 16+1 = m.index 16+1 := by simp [a,separate.symm]
    have eb : Block.Eval (Good P) (.op (.incr 16 16)) a 1 b := by
      simpa only [ep] using Block.Eval.op_incr a 16 16 safe safe
    have mark : b.data (b.index 16) = bitScalar (decide (0<n)) := by
      simpa [b,a] using unary_marker rest
    have ec : Block.Eval (Good P) (.op (.load 2 16)) b 1 c := load_value b _ _ mark safe
    have run : Block.Eval (Good P) (unaryStep dst) m 3 c :=
      ea.seq (eb.seq (ec.seq (.skip ec.safe_end)))
    have data (i : ℕ) (hi : 16 ≤ i) : c.data i = m.data i := by
      have h : i ≠ 2 := by omega
      simp [c,b,a,h]
    have ptr : c.index 16 = m.index 16+1 := by simp [c,b]
    have cnt : c.index dst = m.index dst+1 := by simp [c,b,a,separate]
    have cz : c.data 0 = 0 := by simp [c,b,a,zero]
    have next : ScalarPacket c (c.index 16) (encodeUnary n ++ tail) := by
      rw [ptr]
      exact rest.congr (fun i _ => data _ (by omega))
    obtain ⟨t, loop, tc, tp, td, tz, ti⟩ := ih c run.safe_end (by omega) cz (by simp [c]) next
    have total : Block.Eval (Good P) (unaryLoop dst) m (5*(n+1)+1) t := by
      rw [show 5*(n+1)+1 = 1+3+1+(5*n+1) by omega]
      exact .loopTrue test run loop
    exact ⟨t,total,by omega,by omega,fun i hi => (td i hi).trans (data i hi),tz,
      fun i h16 hd => (ti i h16 hd).trans (by simp [c,b,a,h16,hd])⟩

theorem readUnary_correct (P : ℚ → Prop) (m : QMem) (dst n : ℕ) (tail : Word)
    (separate : dst ≠ 16) (safe : Good P m) (base : 16 ≤ m.index 16) (zero : m.data 0 = 0)
    (packet : ScalarPacket m (m.index 16) (encodeUnary n ++ tail)) :
    ∃ t, Block.Eval (Good P) (readUnary dst) m (5*n+4) t ∧
      t.index dst = n ∧ t.index 16 = m.index 16 + n + 1 ∧
      (∀ i, 16 ≤ i → t.data i = m.data i) ∧ t.data 0 = 0 ∧
      (∀ i, i ≠ 16 → i ≠ dst → t.index i = m.index i) ∧ ScalarPacket t (t.index 16) tail := by
  let u := m.putIndex dst 0
  let v := u.putData 2 (bitScalar (decide (0<n)))
  have eu : Block.Eval (Good P) (.op (.addrConst dst 0)) m 1 u := .op_addrConst m _ _ safe safe
  have up : u.index 16 = m.index 16 := by simp [u,separate.symm]
  have ev : Block.Eval (Good P) (.op (.load 2 16)) u 1 v :=
    load_value u _ _ (by rw [up]; exact unary_marker packet) safe
  have vd (i : ℕ) (hi : 16 ≤ i) : v.data i = m.data i := by
    have hi' : i ≠ 2 := by omega
    simp [v,u,hi']
  have vp : v.index 16 = m.index 16 := up
  have pkt : ScalarPacket v (v.index 16) (encodeUnary n ++ tail) := by
    rw [vp]
    exact packet.congr (fun i _ => vd _ (by omega))
  obtain ⟨a,loop,c,p,d,z,f⟩ := unary_loop dst n tail v separate ev.safe_end (by omega)
    (by simp [v,u,zero]) (by simp [v]) pkt
  let t := a.putIndex 16 (a.index 16+1)
  have et : Block.Eval (Good P) (.op (.incr 16 16)) a 1 t := .op_incr a _ _ loop.safe_end loop.safe_end
  have tp : t.index 16 = m.index 16+n+1 := by simp [t,p,vp]
  have td (i : ℕ) (hi : 16 ≤ i) : t.data i = m.data i := (d i hi).trans (vd i hi)
  refine ⟨t,?_,by simpa [t,v,u,separate] using c,tp,td,z,?_,?_⟩
  · rw [show 5*n+4 = 1+(1+((5*n+1)+1)) by omega]
    exact eu.seq (ev.seq (loop.seq et))
  · intro i h16 hd
    simpa [t,h16,v,u,hd] using f i h16 hd
  · rw [tp]
    have length : (encodeUnary n).length = n+1 := by simp [encodeUnary]
    intro i hi
    have ix : (encodeUnary n).length+i < (encodeUnary n ++ tail).length := by simp [hi]
    rw [td _ (by omega)]
    have eq := packet ((encodeUnary n).length+i) ix
    rw [List.getElem_append_right (by omega)] at eq
    simp only [Nat.add_sub_cancel_left] at eq
    simpa only [length, Nat.add_assoc] using eq

def intWord (z : ℤ) : Word := decide (z < 0) :: (encodeNat z.natAbs ++ encodeNat 1)

theorem intWord_eq (z : ℤ) : intWord z = encodeRat (z : ℚ) := by
  simp [intWord, encodeRat]
  by_cases h : z < 0 <;> simp [h]

def IntSafe (P : ℚ → Prop) (U : ℕ) : Prop := ∀ z : ℤ, z.natAbs ≤ U → P (z : ℚ)

def installSign : Block := .seq (.op (.load 2 16)) (.seq (.op (.incr 16 16))
  (.seq (.op (.addrConst 0 0))
    (.branch (.scalarLT 0 2) (.op (.addrConst 25 1))
      (.straight [.addrConst 25 0, .addrCopy 25 25]))))

def applySign : Block := .branch (.addrLT 0 25) (.op (.sub 4 0 4))
  (.straight [.copy 4 4, .copy 4 4])

def readSigned : Block := .seq installSign (.seq readUnsigned
  (.seq applySign (.straight [.incr 16 16, .incr 16 16, .incr 16 16])))

private def SignFrame (m t : QMem) : Prop :=
  (∀ i, 16 ≤ i → t.data i = m.data i) ∧ t.data 0 = m.data 0 ∧
    ∀ i, i ≠ 0 → i ≠ 16 → i ≠ 25 → t.index i = m.index i

private theorem SignFrame.trans {a b c : QMem} (ab : SignFrame a b) (bc : SignFrame b c) : SignFrame a c :=
  ⟨fun i hi => (bc.1 i hi).trans (ab.1 i hi), bc.2.1.trans ab.2.1,
    fun i h0 h16 h25 => (bc.2.2 i h0 h16 h25).trans (ab.2.2 i h0 h16 h25)⟩

private theorem read_sign {P : ℚ → Prop} (m : QMem) (b : Bool) (tail : Word)
    (safe : Good P m) (base : 16 ≤ m.index 16) (zero : m.data 0 = 0)
    (packet : ScalarPacket m (m.index 16) (b :: tail)) :
    ∃ t, Block.Eval (Good P) installSign m 6 t ∧ t.index 16 = m.index 16+1 ∧
      t.index 0 = 0 ∧ t.index 25 = bitNat b ∧ SignFrame m t ∧ ScalarPacket t (t.index 16) tail := by
  let x := m.putData 2 (bitScalar b)
  let y := x.putIndex 16 (m.index 16+1)
  let u := y.putIndex 0 0
  let t := u.putIndex 25 (bitNat b)
  have rd : m.data (m.index 16) = bitScalar b := by
    have e := packet 0 (by simp)
    change m.data (m.index 16+0) = bitScalar b at e
    simpa only [Nat.add_zero] using e
  have r₁ : Block.Eval (Good P) (.op (.load 2 16)) m 1 x := load_value m _ _ rd safe
  have r₂ : Block.Eval (Good P) (.op (.incr 16 16)) x 1 y := .op_incr x _ _ r₁.safe_end r₁.safe_end
  have r₃ : Block.Eval (Good P) (.op (.addrConst 0 0)) y 1 u := .op_addrConst y _ _ r₂.safe_end r₂.safe_end
  have flag : (Cond.scalarLT 0 2).test u = b := by
    cases b <;> simp [u,y,x,zero,Cond.test,bitScalar]
  have branch : Block.Eval (Good P)
      (.branch (.scalarLT 0 2) (.op (.addrConst 25 1))
        (.straight [.addrConst 25 0, .addrCopy 25 25])) u 3 t := by
    cases b with
    | true => exact .branchTrue flag (.op_addrConst u 25 1 r₃.safe_end r₃.safe_end)
    | false =>
      have e₁ : Block.Eval (Good P) (.op (.addrConst 25 0)) u 1 t :=
        .op_addrConst u 25 0 r₃.safe_end r₃.safe_end
      have keep : t.putIndex 25 (t.index 25) = t := by
        cases t
        simp [Memory.putIndex]
      have e₂ : Block.Eval (Good P) (.op (.addrCopy 25 25)) t 1 t := by
        simpa only [keep] using Block.Eval.op_addrCopy t 25 25 e₁.safe_end e₁.safe_end
      exact .branchFalse flag (e₁.seq (e₂.seq (.skip e₂.safe_end)))
  have df (i : ℕ) (hi : 16 ≤ i) : t.data i = m.data i := by
    have h : i ≠ 2 := by omega
    simp [t,u,y,x,h]
  have tp : t.index 16 = m.index 16+1 := by simp [t,u,y]
  exact ⟨t, r₁.seq (r₂.seq (r₃.seq branch)), tp, by simp [t,u], by simp [t],
    ⟨df, by simp [t,u,y,x], fun i h0 h16 h25 => by simp [t,u,y,x,h0,h16,h25]⟩,
    tp.symm ▸ (packet_tail packet).congr (fun i _ => df _ (by omega))⟩

private theorem signed_correct {P : ℚ → Prop} {U : ℕ} (small : IntSafe P U)
    (m : QMem) (z : ℤ) (safe : Good P m) (fit : z.natAbs ≤ U) (zero : m.data 0 = 0)
    (mag : m.data 4 = (z.natAbs : ℚ)) (az : m.index 0 = 0)
    (sign : m.index 25 = bitNat (decide (z<0))) :
    ∃ t, Block.Eval (Good P) applySign m 3 t ∧ t.data 4 = (z : ℚ) ∧ t.index = m.index ∧
      ∀ i, i ≠ 4 → t.data i = m.data i := by
  by_cases neg : z < 0
  · let t := m.putData 4 (z : ℚ)
    have hval : m.data 0 - m.data 4 = (z : ℚ) := by
      have he : -(z.natAbs : ℤ) = z := (Int.eq_neg_natAbs_of_nonpos neg.le).symm
      rw [zero, mag, zero_sub]
      exact_mod_cast he
    have run : Block.Eval (Good P) (.op (.sub 4 0 4)) m 1 t := by
      simpa only [hval] using Block.Eval.op_sub m 4 0 4 safe (by rw [hval]; exact put_safe safe 4 (small z fit))
    have test : (Cond.addrLT 0 25).test m = true := by simp [Cond.test,az,sign,neg,bitNat]
    exact ⟨t,.branchTrue test run,by simp [t],rfl,fun i hi => by simp [t,hi]⟩
  · have keep : m.putData 4 (m.data 4) = m := by cases m; simp [Memory.putData]
    have ins : Block.Eval (Good P) (.op (.copy 4 4)) m 1 m := by
      simpa only [keep] using Block.Eval.op_copy m 4 4 safe (put_safe safe 4 (safe 4))
    have test : (Cond.addrLT 0 25).test m = false := by simp [Cond.test,az,sign,neg,bitNat]
    exact ⟨m,.branchFalse test (ins.seq (ins.seq (.skip safe))),
      mag.trans ((Int.cast_natCast _).symm.trans
        (congrArg (fun x : ℤ => (x : ℚ)) (Int.natAbs_of_nonneg (Int.le_of_not_gt neg)))),rfl,fun _ _ => rfl⟩

private theorem skip_denom {P : ℚ → Prop} (m : QMem) (safe : Good P m) :
    Block.Eval (Good P) (.straight [.incr 16 16, .incr 16 16, .incr 16 16]) m 3
      (m.putIndex 16 (m.index 16+3)) := by
  let u := m.putIndex 16 (m.index 16+1)
  let v := u.putIndex 16 (u.index 16+1)
  let t := v.putIndex 16 (v.index 16+1)
  have e₁ : Block.Eval (Good P) (.op (.incr 16 16)) m 1 u := .op_incr m _ _ safe safe
  have e₂ : Block.Eval (Good P) (.op (.incr 16 16)) u 1 v := .op_incr u _ _ safe safe
  have e₃ : Block.Eval (Good P) (.op (.incr 16 16)) v 1 t := .op_incr v _ _ safe safe
  have tt : t = m.putIndex 16 (m.index 16+3) := by
    simp [t,v,u,Memory.putIndex,Function.update_idem,Nat.add_assoc]
  rw [← tt]
  exact e₁.seq (e₂.seq (e₃.seq (.skip safe)))

theorem readSigned_correct (P : ℚ → Prop) {U : ℕ} (small : IntSafe P U) (m : QMem)
    (z : ℤ) (tail : Word) (safe : Good P m) (base : 16 ≤ m.index 16) (zero : m.data 0 = 0)
    (fit : z.natAbs ≤ U) (powers : 2 ^ z.natAbs.bits.length ≤ U)
    (packet : ScalarPacket m (m.index 16) (intWord z ++ tail)) :
    ∃ t, Block.Eval (Good P) readSigned m (9*z.natAbs.bits.length+17) t ∧
      t.data 4 = (z : ℚ) ∧ t.index 16 = m.index 16 + (intWord z).length ∧
      (∀ i, 16 ≤ i → t.data i = m.data i) ∧ t.data 0 = 0 ∧
      (∀ i, i ≠ 0 → i ≠ 16 → i ≠ 25 → t.index i = m.index i) ∧
      ScalarPacket t (t.index 16) tail := by
  have pkt : ScalarPacket m (m.index 16)
      (decide (z<0) :: (frame z.natAbs.bits ++ (encodeNat 1 ++ tail))) := by
    simpa [intWord,encodeNat,List.append_assoc] using packet
  obtain ⟨a, first, ap, az, sign, af, rest⟩ := read_sign m (decide (z<0)) _ safe base zero pkt
  have sn : NatSafe P U := fun x hx => by simpa using small (x : ℤ) hx
  obtain ⟨b, parse, mag, bp, bf, bt⟩ := readUnsigned_correct P sn a z.natAbs.bits (encodeNat 1 ++ tail)
    first.safe_end (by omega) (af.2.1.trans zero) (by rwa [unsigned_bits]) powers rest
  rw [unsigned_bits] at mag
  have bz := bf.2.2.trans (af.2.1.trans zero)
  obtain ⟨v, signed, val, vi, vd⟩ := signed_correct small b z parse.safe_end fit bz mag
    ((bf.2.1 0 (by decide)).trans az) ((bf.2.1 25 (by decide)).trans sign)
  let t := v.putIndex 16 (v.index 16+3)
  have finish := skip_denom v signed.safe_end
  have fld : (encodeNat 1).length = 3 := by decide
  have vp : v.index 16 = a.index 16+(frame z.natAbs.bits).length := (congrFun vi 16).trans bp
  have tp : t.index 16 = m.index 16+(intWord z).length := by
    rw [show t.index 16 = v.index 16+3 by simp [t], vp, ap]
    simp only [intWord, List.length_cons, List.length_append, encodeNat] at fld ⊢
    omega
  have fr : SignFrame m t := by
    refine af.trans ⟨?_, ?_, ?_⟩
    · intro i hi
      exact (vd i (by omega)).trans (bf.1 i hi)
    · exact (vd 0 (by decide)).trans bf.2.2
    · intro i _ h16 _
      exact (Memory.putIndex_ne v h16 _).trans ((congrFun vi i).trans (bf.2.1 i h16))
  refine ⟨t,?_,val,tp,fr.1,fr.2.1.trans zero,fr.2.2,?_⟩
  · rw [show 9*z.natAbs.bits.length+17 = 6+((9*z.natAbs.bits.length+5)+(3+3)) by omega]
    exact first.seq (parse.seq (signed.seq finish))
  · intro i hi
    have idx : (encodeNat 1).length+i < (encodeNat 1 ++ tail).length := by simp [hi]
    have equ : t.index 16+i = b.index 16+((encodeNat 1).length+i) := by
      simp [t,vi,fld,Nat.add_assoc]
    have safeAddr : 16 ≤ t.index 16+i := by omega
    rw [show t.data (t.index 16+i) = b.data (t.index 16+i) from vd _ (by omega), equ]
    simpa [List.getElem_append_right] using bt ((encodeNat 1).length+i) idx


abbrev CodecSafe (W : ℕ) := V5EllipsoidRAM.Safe W

structure EncodingBound (b W : ℕ) : Prop where
  floor : max 4 (3+b) ≤ W
  magnitude : ∀ x : ℕ, x ≤ 2^b → RAM.ratBits (x : ℚ) ≤ W
  half : ∀ x : ℕ, x ≤ 2^b → RAM.ratBits ((x : ℚ) / 2) ≤ W

def writeCell (src : ℕ) : Block := .straight [.store 20 src, .incr 20 20, .incr 22 22]

def writeStep : Block := .seq
  (.seq (.straight [.const 10 2, .copy 6 8, .div 8 8 10])
    (.seq (V5EllipsoidRAM.binaryFloor 8 12 18) (.straight [.copy 8 11, .add 7 8 8, .sub 7 6 7])))
  (.seq (writeCell 1) (writeCell 7))

def writeLoop : Block := .loop (.scalarLT 0 8) writeStep

def writeUnsigned : Block := .seq writeLoop (writeCell 0)

private theorem write_cell {P : ℚ → Prop} (m : QMem) (src : ℕ) (bit : Bool)
    (safe : Good P m) (value : m.data src = bitScalar bit) :
    ∃ t, Block.Eval (Good P) (writeCell src) m 3 t ∧
      t.data (m.index 20) = bitScalar bit ∧ t.index 20 = m.index 20+1 ∧ t.index 22 = m.index 22+1 ∧
      (∀ i, i ≠ m.index 20 → t.data i = m.data i) ∧
      ∀ i, i ≠ 20 → i ≠ 22 → t.index i = m.index i := by
  let a := m.putData (m.index 20) (m.data src)
  let b := a.putIndex 20 (a.index 20+1)
  let t := b.putIndex 22 (b.index 22+1)
  have ha := put_safe safe (m.index 20) (safe src)
  have ea : Block.Eval (Good P) (.op (.store 20 src)) m 1 a := .op_store m _ _ safe ha
  have eb : Block.Eval (Good P) (.op (.incr 20 20)) a 1 b := .op_incr a _ _ ha ha
  have et : Block.Eval (Good P) (.op (.incr 22 22)) b 1 t := .op_incr b _ _ ha ha
  exact ⟨t,ea.seq (eb.seq (et.seq (.skip ha))),by simp [t,b,a,value],by simp [t,b,a],
    by simp [t,b,a],fun i h => by simp [t,b,a,h],fun i h20 h22 => by simp [t,b,a,h20,h22]⟩

private theorem append_packet {m : QMem} {base : ℕ} {x y : Word}
    (hx : ScalarPacket m base x) (hy : ScalarPacket m (base+x.length) y) :
    ScalarPacket m base (x ++ y) := by
  intro i hi
  by_cases h : i < x.length
  · rw [List.getElem_append_left h]; exact hx i h
  · rw [List.getElem_append_right (by omega : x.length ≤ i)]
    have h' : i-x.length < y.length := by simp only [List.length_append] at hi; omega
    have a : base+i = base+x.length+(i-x.length) := by omega
    simpa only [a] using hy (i-x.length) h'

private theorem bit_eq (a : Bool) (n : ℕ) : Nat.bit a n = 2*n + bitNat a := by
  cases a <;> simp [Nat.bit,bitNat]

abbrev WidthPredicate (W : ℕ) (x : ℚ) : Prop := RAM.ratBits x ≤ W

private theorem encode_arithmetic (b W n : ℕ) (bit : Bool) (limits : EncodingBound b W) (m : QMem)
    (safe : CodecSafe W m) (bound : Nat.bit bit n ≤ 2^b)
    (mag : m.data 8 = (Nat.bit bit n : ℚ)) (power : m.data 9 = (2 : ℚ)^b) (size : m.index 18 = b+1) :
    ∃ t, Block.Eval (CodecSafe W)
      (.seq (.straight [.const 10 2, .copy 6 8, .div 8 8 10])
        (.seq (V5EllipsoidRAM.binaryFloor 8 12 18)
          (.straight [.copy 8 11, .add 7 8 8, .sub 7 6 7]))) m (7*(b+1)+12) t ∧
      t.data 8 = (n : ℚ) ∧ t.data 7 = bitScalar bit ∧
      (∀ i, i < 6 ∨ 13 < i → t.data i = m.data i) ∧ t.data 9 = m.data 9 ∧
      ∀ i, i ≠ 12 → t.index i = m.index i := by
  let x := m.putData 10 2
  let y := x.putData 6 (x.data 8)
  let z := y.putData 8 ((Nat.bit bit n : ℚ)/2)
  have hw : 4 ≤ W := (le_max_left _ _).trans limits.floor
  have s₁ : Good (WidthPredicate W) x := put_safe (show Good (WidthPredicate W) m from safe) 10
    ((show RAM.ratBits (2:ℚ) ≤ 4 by decide).trans hw)
  have s₂ : Good (WidthPredicate W) y := put_safe s₁ 6 (s₁ 8)
  have s₃ : Good (WidthPredicate W) z := put_safe s₂ 8 (limits.half _ bound)
  have e₁ : Block.Eval (CodecSafe W) (.op (.const 10 2)) m 1 x := .op_const m _ _ safe s₁
  have e₂ : Block.Eval (CodecSafe W) (.op (.copy 6 8)) x 1 y := .op_copy x _ _ s₁ s₂
  have dy : y.data 8 / y.data 10 = (Nat.bit bit n : ℚ)/2 := by simp [y,x,mag]
  have e₃ : Block.Eval (CodecSafe W) (.op (.div 8 8 10)) y 1 z := by
    simpa only [dy] using Block.Eval.op_div (safe := CodecSafe W) y 8 8 10
      (by simp [y,x]) s₂ (by rw [dy]; exact s₃)
  have v : (Nat.bit bit n : ℚ) ≤ (2:ℚ)^b := by exact_mod_cast bound
  have pos : (0:ℚ) < (2:ℚ)^b := by positivity
  have nonneg : (0:ℚ) ≤ (Nat.bit bit n : ℚ) := Nat.cast_nonneg _
  obtain ⟨u,fl,quot,df,fi⟩ := V5EllipsoidRAM.binaryFloor_correct 8 12 18 b W z s₃ (by decide)
    (by simpa [z,y,x] using size) (by simpa [z,y,x] using power)
    (by simp [z]; linarith) (by simp [z]; linarith) limits.floor
  have rounded : ⌊z.data 8⌋ = (n : ℤ) := by
    rw [show z.data 8 = ((Nat.bit bit n : ℕ) : ℚ)/((2 : ℕ) : ℚ) by simp [z],
      Rat.floor_natCast_div_natCast]
    change ((Nat.bit bit n / 2 : ℕ) : ℤ) = (n : ℤ)
    rw [← Nat.div2_val, Nat.div2_bit]
  rw [rounded] at quot
  change u.data 11 = (n : ℤ) at quot
  let v := u.putData 8 (n : ℚ)
  let w := v.putData 7 ((2*n : ℕ) : ℚ)
  let t := w.putData 7 (bitScalar bit)
  have bEq := bit_eq bit n
  have dn : 2*n ≤ 2^b := by omega
  have vn : Good (WidthPredicate W) v := put_safe (show Good (WidthPredicate W) u from fl.safe_end) 8 (limits.magnitude _ (by omega))
  have wn : Good (WidthPredicate W) w := put_safe vn 7 (limits.magnitude _ dn)
  have digitSafe : WidthPredicate W (bitScalar bit) := by
    cases bit
    · exact (show ratBits (0:ℚ) ≤ 4 by decide).trans hw
    · exact (show ratBits (1:ℚ) ≤ 4 by decide).trans hw
  have tn : Good (WidthPredicate W) t := put_safe wn 7 digitSafe
  have p₁ : Block.Eval (CodecSafe W) (.op (.copy 8 11)) u 1 v := by
    have eq : u.data 11 = (n : ℚ) := by simpa using quot
    simpa only [eq] using Block.Eval.op_copy (safe := CodecSafe W) u 8 11 fl.safe_end
      (by rw [eq]; exact vn)
  have twice : v.data 8 + v.data 8 = ((2*n : ℕ) : ℚ) := by simp [v,two_mul]
  have p₂ : Block.Eval (CodecSafe W) (.op (.add 7 8 8)) v 1 w := by
    simpa only [twice] using Block.Eval.op_add (safe := CodecSafe W) v 7 8 8 vn (by rw [twice]; exact wn)
  have orig : w.data 6 = (Nat.bit bit n : ℚ) := by
    simp [w,v,df 6 (Or.inl (by decide)),z,y,x,mag]
  have digit : w.data 6 - w.data 7 = bitScalar bit := by
    rw [orig, show w.data 7 = ((2*n : ℕ) : ℚ) by simp [w], bEq, ← bit_cast]
    push_cast
    ring
  have p₃ : Block.Eval (CodecSafe W) (.op (.sub 7 6 7)) w 1 t := by
    simpa only [digit] using Block.Eval.op_sub (safe := CodecSafe W) w 7 6 7 wn (by rw [digit]; exact tn)
  refine ⟨t,?_,by simp [t,w,v],by simp [t],?_,?_,?_⟩
  · rw [show 7*(b+1)+12 = 3+((7*(b+1)+6)+3) by omega]
    exact (e₁.seq (e₂.seq (e₃.seq (.skip s₃)))).seq
      (fl.seq (p₁.seq (p₂.seq (p₃.seq (.skip tn)))))
  · intro i hi
    have h6 : i ≠ 6 := by omega
    have h7 : i ≠ 7 := by omega
    have h8 : i ≠ 8 := by omega
    have h10 : i ≠ 10 := by omega
    simp [t,w,v,h6,h7,h8,df i (by omega),z,y,x,h10]
  · simp [t,w,v,df 9 (Or.inl (by decide)),z,y,x]
  · intro i hi
    exact fi i hi

private theorem step_bits (b W n : ℕ) (bit : Bool) (limits : EncodingBound b W) (m : QMem)
    (safe : CodecSafe W m) (bound : Nat.bit bit n ≤ 2^b) (base : 16 ≤ m.index 20)
    (mag : m.data 8 = (Nat.bit bit n : ℚ)) (power : m.data 9 = (2 : ℚ)^b)
    (size : m.index 18 = b+1) (one : m.data 1 = 1) :
    ∃ t, Block.Eval (CodecSafe W) writeStep m (7*(b+1)+18) t ∧
      ScalarPacket t (m.index 20) [true,bit] ∧ t.data 8 = (n : ℚ) ∧
      t.index 20 = m.index 20+2 ∧ t.index 22 = m.index 22+2 ∧
      t.data 0 = m.data 0 ∧ t.data 1 = m.data 1 ∧ t.data 9 = m.data 9 ∧
      (∀ i, 16 ≤ i → i < m.index 20 ∨ t.index 20 ≤ i → t.data i = m.data i) ∧
      ∀ i, i ≠ 12 → i ≠ 20 → i ≠ 22 → t.index i = m.index i := by
  obtain ⟨a,calcRun,an,digit,df,dp,idx⟩ := encode_arithmetic b W n bit limits m safe bound mag power size
  have a20 := idx 20 (by decide)
  have a22 := idx 22 (by decide)
  obtain ⟨u,write1,hfirst,u20,u22,ud,ui⟩ := write_cell (P := WidthPredicate W) a 1 true calcRun.safe_end
    ((df 1 (Or.inl (by decide))).trans one)
  obtain ⟨t,write2,hsecond,t20,t22,td,ti⟩ := write_cell (P := WidthPredicate W) u 7 bit write1.safe_end
    ((ud 7 (by omega)).trans digit)
  have ptr : t.index 20 = m.index 20+2 := by omega
  have keep (i : ℕ) (hi : 16 ≤ i) (hx : i < m.index 20 ∨ t.index 20 ≤ i) : t.data i = m.data i := by
    rcases hx with hx | hx <;> exact (td i (by omega)).trans ((ud i (by omega)).trans (df i (by omega)))
  have const (i : ℕ) (hi : i < 16) : t.data i = a.data i := (td i (by omega)).trans (ud i (by omega))
  have bits : ScalarPacket t (m.index 20) [true,bit] := by
    intro i hi
    have r : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases r with r | r
    · subst i
      change t.data (m.index 20 + 0) = bitScalar true
      simpa [← a20] using (td (a.index 20) (by omega)).trans hfirst
    · subst i
      change t.data (m.index 20+1) = bitScalar bit
      simpa [u20,a20] using hsecond
  refine ⟨t,?_,bits,(const 8 (by decide)).trans an,ptr,by omega,
    (const 0 (by decide)).trans (df 0 (Or.inl (by decide))),
    (const 1 (by decide)).trans (df 1 (Or.inl (by decide))),
    (const 9 (by decide)).trans dp,keep,?_⟩
  · have r := calcRun.seq (write1.seq write2)
    rw [show 7*(b+1)+18 = (7*(b+1)+12)+(3+3) by omega]
    simpa [writeStep] using r
  · intro i h12 h20 h22
    exact (ti i h20 h22).trans ((ui i h20 h22).trans (idx i h12))

private def framedPairs (bits : Word) : Word := bits.flatMap fun b => [true,b]

private theorem frame_pairs (bits : Word) : frame bits = framedPairs bits ++ [false] := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    change true :: b :: frame bs = true :: b :: (framedPairs bs ++ [false])
    rw [ih]

private theorem pairs_len (bits : Word) : (framedPairs bits).length = 2*bits.length := by
  induction bits with
  | nil => rfl
  | cons b bs ih => simp [framedPairs,List.flatMap_cons] at *; omega

private theorem write_loop (b W n : ℕ) (limits : EncodingBound b W) (m : QMem)
    (safe : CodecSafe W m) (bound : n ≤ 2^b) (base : 16 ≤ m.index 20)
    (mag : m.data 8 = (n : ℚ)) (power : m.data 9 = (2 : ℚ)^b) (size : m.index 18 = b+1)
    (zero : m.data 0 = 0) (one : m.data 1 = 1) :
    ∃ t, Block.Eval (CodecSafe W) writeLoop m ((7*(b+1)+20)*n.bits.length+1) t ∧
      ScalarPacket t (m.index 20) (framedPairs n.bits) ∧
      t.index 20 = m.index 20+2*n.bits.length ∧ t.index 22 = m.index 22+2*n.bits.length ∧
      t.data 0 = 0 ∧ t.data 1 = 1 ∧ t.data 9 = m.data 9 ∧
      (∀ i, 16 ≤ i → i < m.index 20 ∨ t.index 20 ≤ i → t.data i = m.data i) ∧
      ∀ i, i ≠ 12 → i ≠ 20 → i ≠ 22 → t.index i = m.index i := by
  induction n using Nat.binaryRec' generalizing m with
  | zero =>
    have c : (Cond.scalarLT 0 8).test m = false := by simp [Cond.test,mag,zero]
    refine ⟨m,.loopFalse c safe,?_,rfl,rfl,zero,one,rfl,fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩
    intro i h
    simp [framedPairs] at h
  | bit bit n h ih =>
    have val := bit_eq bit n
    have positive : 0 < Nat.bit bit n := by
      by_cases hn : n = 0
      · simp [hn,h hn]
      · omega
    have c : (Cond.scalarLT 0 8).test m = true := by
      simp [Cond.test,mag,zero,positive]
    have hbits := Nat.bits_append_bit n bit h
    obtain ⟨a,first,pair,an,a20,a22,z,o,p,ad,ai⟩ := step_bits b W n bit limits m safe bound base mag power size one
    obtain ⟨t,tail,pkt,t20,t22,tz,tone,tp,td,ti⟩ := ih a first.safe_end (by omega) (by omega) an
      (p.trans power) ((ai 18 (by decide) (by decide) (by decide)).trans size) (z.trans zero) (o.trans one)
    have end20 : t.index 20 = m.index 20+2*(Nat.bit bit n).bits.length := by
      simp only [hbits,List.length_cons]; omega
    have end22 : t.index 22 = m.index 22+2*(Nat.bit bit n).bits.length := by
      simp only [hbits,List.length_cons]; omega
    have run : Block.Eval (CodecSafe W) writeLoop m ((7*(b+1)+20)*(Nat.bit bit n).bits.length+1) t := by
      rw [hbits,List.length_cons]
      rw [show (7*(b+1)+20)*(n.bits.length+1)+1 =
        1+(7*(b+1)+18)+1+((7*(b+1)+20)*n.bits.length+1) by ring]
      exact .loopTrue c first tail
    have prior : ScalarPacket t (m.index 20) [true,bit] :=
      pair.congr (fun i hi => td _ (by omega) (Or.inl (by simp at hi; omega)))
    have pkt' : ScalarPacket t (m.index 20+[true,bit].length) (framedPairs n.bits) := by simpa [a20] using pkt
    refine ⟨t,run,?_,end20,end22,tz,tone,tp.trans p,?_,fun i h12 h20 h22 =>
      (ti i h12 h20 h22).trans (ai i h12 h20 h22)⟩
    · rw [hbits]
      exact append_packet prior pkt'
    · intro i lo hi
      rcases hi with h | h
      · exact (td i lo (Or.inl (by omega))).trans (ad i lo (Or.inl h))
      · exact (td i lo (Or.inr h)).trans (ad i lo (Or.inr (by omega)))

theorem writeUnsigned_correct (b W n : ℕ) (limits : EncodingBound b W) (m : QMem)
    (safe : CodecSafe W m) (bound : n ≤ 2^b) (base : 16 ≤ m.index 20)
    (mag : m.data 8 = (n : ℚ)) (power : m.data 9 = (2 : ℚ)^b) (size : m.index 18 = b+1)
    (zero : m.data 0 = 0) (one : m.data 1 = 1) :
    ∃ t, Block.Eval (CodecSafe W) writeUnsigned m ((7*(b+1)+20)*n.bits.length+4) t ∧
      ScalarPacket t (m.index 20) (encodeNat n) ∧ t.index 20 = m.index 20+(encodeNat n).length ∧
      t.index 22 = m.index 22+(encodeNat n).length ∧
      t.data 0 = 0 ∧ t.data 1 = 1 ∧ t.data 9 = m.data 9 ∧
      (∀ i, 16 ≤ i → i < m.index 20 ∨ t.index 20 ≤ i → t.data i = m.data i) ∧
      ∀ i, i ≠ 12 → i ≠ 20 → i ≠ 22 → t.index i = m.index i := by
  obtain ⟨a,loop,pkt,a20,a22,z,o,p,ad,ai⟩ := write_loop b W n limits m safe bound base mag power size zero one
  obtain ⟨t,fin,bit,t20,t22,td,ti⟩ := write_cell (P := WidthPredicate W) a 0 false loop.safe_end z
  have old : ScalarPacket t (m.index 20) (framedPairs n.bits) :=
    pkt.congr (fun j hj => td _ (by rw [pairs_len] at hj; omega))
  have last : t.data (m.index 20+(framedPairs n.bits).length) = bitScalar false := by
    simpa [pairs_len,a20] using bit
  have run : Block.Eval (CodecSafe W) writeUnsigned m ((7*(b+1)+20)*n.bits.length+4) t := by
    rw [show (7*(b+1)+20)*n.bits.length+4 = ((7*(b+1)+20)*n.bits.length+1)+3 by omega]
    exact loop.seq fin
  refine ⟨t,run,?_,?_,?_,(td 0 (by omega)).trans z, (td 1 (by omega)).trans o,
    (td 9 (by omega)).trans p,?_,fun i h12 h20 h22 => (ti i h20 h22).trans (ai i h12 h20 h22)⟩
  · simpa [encodeNat,frame_pairs] using old.snoc false last
  · simp only [encodeNat,frame_len]; omega
  · simp only [encodeNat,frame_len]; omega
  · intro i hi interval
    rcases interval with h | h
    · exact (td i (by omega)).trans (ad i hi (Or.inl h))
    · exact (td i (by omega)).trans (ad i hi (Or.inr (by omega)))


def prepareSigned : Block := .branch (.scalarLT 8 0)
  (.straight [.const 7 1, .sub 8 0 8]) (.straight [.const 7 0, .copy 8 8, .copy 8 8])

def writeLiteral (bs : Word) : Block := bs.foldr (fun bit body => .seq (writeCell (bitNat bit)) body) .skip

def writeSigned : Block := .seq prepareSigned (.seq (writeCell 7)
  (.seq writeUnsigned (writeLiteral (encodeNat 1))))

private theorem prepare_signed (b W : ℕ) (limits : EncodingBound b W) (m : QMem) (z : ℤ)
    (safe : CodecSafe W m) (bound : z.natAbs ≤ 2^b) (mag : m.data 8 = (z : ℚ)) (zero : m.data 0 = 0) :
    ∃ t, Block.Eval (CodecSafe W) prepareSigned m 4 t ∧ t.data 8 = (z.natAbs : ℚ) ∧
      t.data 7 = bitScalar (decide (z<0)) ∧ t.index=m.index ∧
      ∀ i, i ≠ 7 → i ≠ 8 → t.data i = m.data i := by
  have safe' : Good (WidthPredicate W) m := safe
  have w4 : 4 ≤ W := (le_max_left _ _).trans limits.floor
  by_cases h : z < 0
  · let u := m.putData 7 1
    let t := u.putData 8 (z.natAbs : ℚ)
    have hu := put_safe safe' 7 ((show ratBits (1:ℚ) ≤ 4 by decide).trans w4)
    have ht := put_safe hu 8 (limits.magnitude _ bound)
    have e₁ : Block.Eval (CodecSafe W) (.op (.const 7 1)) m 1 u := .op_const m _ _ safe hu
    have step : u.data 0-u.data 8 = (z.natAbs : ℚ) := by
      have eq := congrArg (fun x : ℤ => (x : ℚ)) (Int.ofNat_natAbs_of_nonpos h.le)
      rw [show u.data 0 = m.data 0 by simp [u], show u.data 8 = m.data 8 by simp [u], zero, mag, zero_sub]
      simpa only [Int.cast_natCast, Int.cast_neg] using eq.symm
    have e₂ : Block.Eval (CodecSafe W) (.op (.sub 8 0 8)) u 1 t := by
      simpa only [step] using Block.Eval.op_sub (safe := CodecSafe W) u 8 0 8 hu (by rw [step]; exact ht)
    have test : (Cond.scalarLT 8 0).test m = true := by
      have hz : (z:ℚ) < 0 := by exact_mod_cast h
      simp [Cond.test,mag,zero,hz]
    exact ⟨t,.branchTrue test (e₁.seq (e₂.seq (.skip ht))),by simp [t],by simp [t,u,h,bitScalar],rfl,
      fun i i7 i8 => by simp [t,u,i7,i8]⟩
  · let t := m.putData 7 0
    have ht := put_safe safe' 7 ((show ratBits (0:ℚ) ≤ 4 by decide).trans w4)
    have e₁ : Block.Eval (CodecSafe W) (.op (.const 7 0)) m 1 t := .op_const m _ _ safe ht
    have id : t.putData 8 (t.data 8) = t := by cases t; simp [Memory.putData]
    have e₂ : Block.Eval (CodecSafe W) (.op (.copy 8 8)) t 1 t := by
      simpa only [id] using Block.Eval.op_copy (safe := CodecSafe W) t 8 8 ht (put_safe ht 8 (ht 8))
    have eq := congrArg (fun x : ℤ => (x : ℚ)) (Int.natAbs_of_nonneg (Int.le_of_not_gt h))
    have test : (Cond.scalarLT 8 0).test m = false := by
      have hz : ¬ (z:ℚ) < 0 := by exact_mod_cast h
      simp [Cond.test,mag,zero,hz]
    refine ⟨t,.branchFalse test (e₁.seq (e₂.seq (e₂.seq (.skip ht)))),?_,by simp [t,h,bitScalar],rfl,
      fun i i7 _ => by simp [t,i7]⟩
    simpa [t,mag] using eq.symm

private theorem write_literal {P : ℚ → Prop} (m : QMem) (bits : Word) (safe : Good P m)
    (base : 16 ≤ m.index 20) (zero : m.data 0 = 0) (one : m.data 1 = 1) :
    ∃ t, Block.Eval (Good P) (writeLiteral bits) m (3*bits.length) t ∧
      ScalarPacket t (m.index 20) bits ∧ t.index 20=m.index 20+bits.length ∧
      t.index 22=m.index 22+bits.length ∧
      (∀ i, i < m.index 20 ∨ t.index 20 ≤ i → t.data i = m.data i) ∧
      ∀ i, i ≠ 20 → i ≠ 22 → t.index i=m.index i := by
  induction bits generalizing m with
  | nil =>
    refine ⟨m,.skip safe,?_,by simp,by simp,fun _ _ => rfl,fun _ _ _ => rfl⟩
    intro i h; simp at h
  | cons b bs ih =>
    have get : m.data (bitNat b) = bitScalar b := by cases b <;> simp [bitNat,bitScalar,zero,one]
    obtain ⟨u,cell,bit,up,ul,ud,ui⟩ := write_cell m (bitNat b) b safe get
    obtain ⟨t,rest,pkt,tp,tl,td,ti⟩ := ih u cell.safe_end (by omega)
      ((ud 0 (by omega)).trans zero) ((ud 1 (by omega)).trans one)
    have eq : 3*(b::bs).length = 3+3*bs.length := by simp; omega
    refine ⟨t,?_,?_,by simp only [List.length_cons]; omega,by simp only [List.length_cons]; omega,?_,?_⟩
    · rw [eq]; exact cell.seq rest
    · have first : ScalarPacket t (m.index 20) [b] := by
        intro i hi
        have e : i = 0 := by simpa using hi
        subst i
        change t.data (m.index 20+0) = bitScalar b
        simpa using (td _ (Or.inl (by omega))).trans bit
      exact append_packet first (by simpa [up] using pkt)
    · intro i h
      rcases h with l | r
      · exact (td i (Or.inl (by omega))).trans (ud _ (by omega))
      · exact (td i (Or.inr r)).trans (ud _ (by omega))
    · intro i h20 h22
      exact (ti i h20 h22).trans (ui i h20 h22)

theorem writeSigned_correct (b W : ℕ) (z : ℤ) (limits : EncodingBound b W) (m : QMem)
    (safe : CodecSafe W m) (bound : z.natAbs ≤ 2^b) (base : 16 ≤ m.index 20)
    (mag : m.data 8 = (z : ℚ)) (power : m.data 9 = (2 : ℚ)^b) (size : m.index 18 = b+1)
    (zero : m.data 0 = 0) (one : m.data 1 = 1) :
    ∃ t, Block.Eval (CodecSafe W) writeSigned m ((7*(b+1)+20)*z.natAbs.bits.length+20) t ∧
      ScalarPacket t (m.index 20) (intWord z) ∧ t.index 20 = m.index 20+(intWord z).length ∧
      t.index 22 = m.index 22+(intWord z).length ∧
      t.data 0 = 0 ∧ t.data 1 = 1 ∧ t.data 9 = m.data 9 ∧
      (∀ i, 16 ≤ i → i < m.index 20 ∨ t.index 20 ≤ i → t.data i = m.data i) ∧
      ∀ i, i ≠ 12 → i ≠ 20 → i ≠ 22 → t.index i = m.index i := by
  obtain ⟨a,pr,ma,sg,ai,ad⟩ := prepare_signed b W limits m z safe bound mag zero
  have at20 : a.index 20 = m.index 20 := congrFun ai 20
  have at22 : a.index 22 = m.index 22 := congrFun ai 22
  obtain ⟨u,cell,bit,u20,u22,ud,ui⟩ := write_cell (P := WidthPredicate W) a 7 _ pr.safe_end sg
  have low (i : ℕ) (hi : i < 16) (h7 : i ≠ 7) (h8 : i ≠ 8) : u.data i = m.data i :=
    (ud i (by omega)).trans (ad i h7 h8)
  obtain ⟨v,num,pkt,v20,v22,vz,vo,vp,vd,vi⟩ := writeUnsigned_correct b W z.natAbs limits u cell.safe_end
    bound (by omega) ((ud 8 (by omega)).trans ma) ((low 9 (by decide) (by decide) (by decide)).trans power)
    ((ui 18 (by decide) (by decide)).trans ((congrFun ai 18).trans size))
    ((low 0 (by decide) (by decide) (by decide)).trans zero) ((low 1 (by decide) (by decide) (by decide)).trans one)
  obtain ⟨t,den,pkd,t20,t22,td,ti⟩ := write_literal (P := WidthPredicate W) v (encodeNat 1) num.safe_end
    (by omega) vz vo
  have denLen : (encodeNat 1).length = 3 := by decide
  have intLen : (intWord z).length = 1+(encodeNat z.natAbs).length+(encodeNat 1).length := by
    simp only [intWord,List.length_cons,List.length_append]; omega
  have first : ScalarPacket t (m.index 20) [decide (z<0)] := by
    intro i hi
    have eq : i = 0 := by simpa using hi
    subst i
    change t.data (m.index 20+0) = bitScalar (decide (z<0))
    simpa only [Nat.add_zero, ← at20] using
      (td _ (Or.inl (by omega))).trans ((vd _ (by omega) (Or.inl (by omega))).trans bit)
  have second : ScalarPacket t (m.index 20+[decide (z<0)].length) (encodeNat z.natAbs) := by
    have hd := pkt.congr (t := t) (fun i hi => td _ (Or.inl (by omega)))
    simpa [u20,at20] using hd
  have third : ScalarPacket t (m.index 20+([decide (z<0)] ++ encodeNat z.natAbs).length) (encodeNat 1) := by
    have addr : m.index 20+([decide (z<0)] ++ encodeNat z.natAbs).length = v.index 20 := by
      simp [v20,u20,at20] <;> omega
    rw [addr]; exact pkd
  refine ⟨t,?_,?_,by omega,by omega,(td 0 (Or.inl (by omega))).trans vz,
    (td 1 (Or.inl (by omega))).trans vo,(td 9 (Or.inl (by omega))).trans (vp.trans (low 9 (by decide) (by decide) (by decide))),?_,?_⟩
  · rw [show (7*(b+1)+20)*z.natAbs.bits.length+20 =
      4+(3+(((7*(b+1)+20)*z.natAbs.bits.length+4)+3*(encodeNat 1).length)) by rw [denLen]; ring]
    exact pr.seq (cell.seq (num.seq den))
  · simpa [intWord,List.append_assoc] using append_packet (append_packet first second) third
  · intro i lo hi
    have A : i < a.index 20 ∨ t.index 20 ≤ i := by omega
    have diff : i ≠ a.index 20 := by omega
    rcases A with l | r
    · exact (td i (Or.inl (by omega))).trans ((vd i lo (Or.inl (by omega))).trans
        ((ud i diff).trans (ad i (by omega) (by omega))))
    · exact (td i (Or.inr r)).trans ((vd i lo (Or.inr (by omega))).trans
        ((ud i diff).trans (ad i (by omega) (by omega))))
  · intro i h12 h20 h22
    exact (ti i h20 h22).trans ((vi i h12 h20 h22).trans ((ui i h20 h22).trans (congrFun ai i)))


/-- The existing contraction wire represents each signed grid integer as a rational with denominator one. -/
def words (xs : List ℤ) : Word := xs.flatMap intWord

def Fits (U : ℕ) (xs : List ℤ) : Prop := ∀ z ∈ xs, z.natAbs ≤ U ∧ 2^z.natAbs.bits.length ≤ U

def readVectorStep : Block := .seq readSigned (.straight [.store 17 4, .incr 17 17, .decr 23 23])

def readVectorLoop : Block := .loop (.addrLT 22 23) readVectorStep

def decode : Block := .seq (.op (.const 0 0)) (.seq (readUnary 26) (.seq (readUnary 28)
  (.seq (.straight [.addrCopy 17 72, .addrCopy 23 76, .addrConst 22 0]) readVectorLoop)))

theorem words_grid {n : ℕ} (a : GridNumerator n) : words (List.ofFn a) = encodeGrid a := by
  unfold words encodeGrid
  have h : (List.ofFn a).map (fun z : ℤ => (z : ℚ)) = List.ofFn (fun i => (a i : ℚ)) := List.map_ofFn
  rw [← h, List.flatMap_map]
  congr 1

private theorem intWord_length (z : ℤ) : (intWord z).length = 2*z.natAbs.bits.length+5 := by
  have d : (encodeNat 1).length = 3 := by decide
  simp only [intWord, List.length_cons, List.length_append, d]
  change (frame z.natAbs.bits).length + 3 + 1 = _
  rw [frame_len]

private def DIndex (m t : QMem) : Prop :=
  ∀ i, i ≠ 0 → i ≠ 16 → i ≠ 17 → i ≠ 23 → i ≠ 25 → t.index i = m.index i

private theorem read_vector {P : ℚ → Prop} {U : ℕ} (small : IntSafe P U) (m : QMem)
    (xs : List ℤ) (safe : Good P m) (base : 16 ≤ m.index 16) (zero : m.data 0 = 0)
    (left : m.index 23 = xs.length) (zreg : m.index 22 = 0)
    (room : m.index 16 + (words xs).length ≤ m.index 17)
    (fit : Fits U xs) (wire : ScalarPacket m (m.index 16) (words xs)) :
    ∃ t k, k ≤ 5*(words xs).length+1 ∧ Block.Eval (Good P) readVectorLoop m k t ∧
      (∀ i (hi : i<xs.length), t.data (m.index 17+i) = (xs[i] : ℚ)) ∧
      (∀ i, 16 ≤ i → i < m.index 17 ∨ m.index 17+xs.length ≤ i → t.data i = m.data i) ∧
      DIndex m t := by
  induction xs generalizing m with
  | nil =>
    have test : (Cond.addrLT 22 23).test m = false := by simp [Cond.test,left,zreg]
    exact ⟨m,1,by omega,.loopFalse test safe,fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
  | cons x xs ih =>
    have test : (Cond.addrLT 22 23).test m = true := by simp [Cond.test,left,zreg]
    have input : ScalarPacket m (m.index 16) (intWord x ++ words xs) := wire
    have hx := fit x (by simp)
    obtain ⟨v,rd,val,v16,vd,vz,vi,vt⟩ := readSigned_correct P small m x (words xs) safe base zero hx.1 hx.2 input
    have v17 := vi 17 (by decide) (by decide) (by decide)
    have v23 := vi 23 (by decide) (by decide) (by decide)
    have v22 := vi 22 (by decide) (by decide) (by decide)
    let a := v.putData (v.index 17) (v.data 4)
    let b := a.putIndex 17 (a.index 17+1)
    let u := b.putIndex 23 (b.index 23-1)
    have sa : Good P a := put_safe rd.safe_end _ (rd.safe_end 4)
    have ea : Block.Eval (Good P) (.op (.store 17 4)) v 1 a := .op_store v _ _ rd.safe_end sa
    have eb : Block.Eval (Good P) (.op (.incr 17 17)) a 1 b := .op_incr a _ _ sa sa
    have eu : Block.Eval (Good P) (.op (.decr 23 23)) b 1 u := .op_decr b _ _ sa sa
    have u16 : u.index 16 = v.index 16 := by simp [u,b,a]
    have u17 : u.index 17 = m.index 17+1 := by simp [u,b,a,v17]
    have u23 : u.index 23 = xs.length := by simp [u,b,a,v23,left]
    have u22 : u.index 22 = 0 := by simp [u,b,a,v22,zreg]
    have ub (i : ℕ) (h : i ≠ m.index 17) (lo : 16 ≤ i) : u.data i = m.data i := by
      exact (show u.data i = v.data i by simp [u,b,a,v17,h]).trans (vd i lo)
    have len : (words (x::xs)).length = (intWord x).length+(words xs).length := by simp [words]
    have tail : ScalarPacket u (u.index 16) (words xs) := by
      rw [u16]
      apply vt.congr
      intro i hi
      have below : v.index 16+i < v.index 17 := by omega
      simp [u,b,a,below.ne]
    obtain ⟨t,k,hk,rest,output,df,idx⟩ := ih u sa (by omega)
      (by rw [show u.data 0 = v.data 0 by simp [u,b,a,v17,show 0 ≠ m.index 17 by omega]]; exact vz)
      u23 u22 (by omega) (fun z hz => fit z (List.mem_cons_of_mem _ hz)) tail
    have one : Block.Eval (Good P) readVectorStep m (9*x.natAbs.bits.length+20) u := by
      rw [show 9*x.natAbs.bits.length+20 = (9*x.natAbs.bits.length+17)+3 by omega]
      exact rd.seq (ea.seq (eb.seq (eu.seq (.skip sa))))
    have run := Block.Eval.loopTrue test one rest
    refine ⟨t,_,?_,run,?_,?_,?_⟩
    · rw [len,intWord_length]
      omega
    · intro i hi
      cases i with
      | zero =>
        change t.data (m.index 17+0) = (x : ℚ)
        rw [Nat.add_zero, df _ (by omega) (Or.inl (by omega))]
        simpa [u,b,a,v17] using val
      | succ i =>
        rw [show m.index 17+i.succ = u.index 17+i by omega]
        exact output i (by simpa using hi)
    · intro i lo h
      have ihf : i < u.index 17 ∨ u.index 17+xs.length ≤ i := by simp only [List.length_cons] at h; omega
      exact (df i lo ihf).trans (ub i (by simp only [List.length_cons] at h; omega) lo)
    · intro i h0 h16 h17 h23 h25
      exact (idx i h0 h16 h17 h23 h25).trans (by simpa [u,b,a,h17,h23] using vi i h0 h16 h25)

theorem decode_correct {n : ℕ} (p s : ℕ) (a : GridNumerator n) (P : ℚ → Prop) {U : ℕ}
    (small : IntSafe P U) (zero : P 0) (m : QMem) (safe : Good P m)
    (base : 16 ≤ m.index 16) (width : m.index 76 = n)
    (room : m.index 16+(dyadicQuery p s a).length ≤ m.index 72)
    (fit : Fits U (List.ofFn a)) (packet : ScalarPacket m (m.index 16) (dyadicQuery p s a)) :
    ∃ t k, k ≤ 5*(dyadicQuery p s a).length+3 ∧ Block.Eval (Good P) decode m k t ∧
      t.index 26 = p ∧ t.index 28 = s ∧ (∀ i : Fin n, t.data (m.index 72+i.val) = (a i : ℚ)) ∧
      (∀ i, 16 ≤ i → i < m.index 72 ∨ m.index 72+n ≤ i → t.data i = m.data i) ∧
      ∀ i, 31 ≤ i → t.index i = m.index i := by
  let q := m.putData 0 0
  have sq : Good P q := put_safe safe _ zero
  have init : Block.Eval (Good P) (.op (.const 0 0)) m 1 q := .op_const m _ _ safe sq
  have pkt : ScalarPacket q (q.index 16) (encodeUnary p ++ (encodeUnary s ++ words (List.ofFn a))) := by
    rw [words_grid,← List.append_assoc,← dyadicQuery]
    apply packet.congr
    intro i hi
    exact Memory.putData_ne m (by omega) 0
  have q16 : q.index 16 = m.index 16 := rfl
  obtain ⟨v,rp,vp,vc,vd,vz,vi,vr⟩ := readUnary_correct P q 26 p _ (by decide) sq base (by simp [q]) pkt
  obtain ⟨w,rs,wp,wc,wd,wz,wi,wr⟩ := readUnary_correct P v 28 s _ (by decide) rp.safe_end (by omega) vz vr
  let x := w.putIndex 17 (w.index 72)
  let y := x.putIndex 23 (x.index 76)
  let u := y.putIndex 22 0
  have e₁ : Block.Eval (Good P) (.op (.addrCopy 17 72)) w 1 x := .op_addrCopy w _ _ rs.safe_end rs.safe_end
  have e₂ : Block.Eval (Good P) (.op (.addrCopy 23 76)) x 1 y := .op_addrCopy x _ _ rs.safe_end rs.safe_end
  have e₃ : Block.Eval (Good P) (.op (.addrConst 22 0)) y 1 u := .op_addrConst y _ _ rs.safe_end rs.safe_end
  have u16 : u.index 16 = w.index 16 := by simp [u,y,x]
  have u17 : u.index 17 = m.index 72 := by simp [u,y,x,wi 72 (by decide) (by decide),vi 72 (by decide) (by decide),q]
  have u23 : u.index 23 = n := by simp [u,y,x,wi 76 (by decide) (by decide),vi 76 (by decide) (by decide),q,width]
  have u26 : u.index 26 = p := by simp [u,y,x,wi 26 (by decide) (by decide),vp]
  have u28 : u.index 28 = s := by simp [u,y,x,wp]
  have wlen : (dyadicQuery p s a).length = p+s+2+(words (List.ofFn a)).length := by
    simp [dyadicQuery, encodeUnary, words_grid]; omega
  obtain ⟨t,k,hk,run,data,keep,idx⟩ := read_vector small u (List.ofFn a) e₃.safe_end (by omega) wz
    (by simpa using u23) (by simp [u]) (by omega) fit (u16.symm ▸ wr)
  have setup : Block.Eval (Good P) (.straight [.addrCopy 17 72, .addrCopy 23 76, .addrConst 22 0]) w 3 u :=
    e₁.seq (e₂.seq (e₃.seq (.skip e₃.safe_end)))
  refine ⟨t,_,?_,init.seq (rp.seq (rs.seq (setup.seq run))),
    (idx 26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans u26,
    (idx 28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans u28,?_,?_,?_⟩
  · omega
  · intro i
    simpa [u17] using data i.val (by simp)
  · intro i lo hi
    have h : i ≠ 0 := by omega
    exact (keep i lo (by simpa [u17] using hi)).trans ((wd i lo).trans ((vd i lo).trans (by simp [q,h])))
  · intro i hi
    have h0 : i ≠ 0 := by omega
    have h16 : i ≠ 16 := by omega
    have h17 : i ≠ 17 := by omega
    have h22 : i ≠ 22 := by omega
    have h23 : i ≠ 23 := by omega
    have h25 : i ≠ 25 := by omega
    have h26 : i ≠ 26 := by omega
    have h28 : i ≠ 28 := by omega
    exact (idx i h0 h16 h17 h23 h25).trans (by simp [u,y,x,h17,h22,h23,wi i h16 h28,vi i h16 h26,q])


private theorem bits_width {x : ℚ} {p q : ℕ} (hnum : x.num.natAbs ≤ 2^p) (hden : x.den ≤ 2^q) :
    ratBits x ≤ 3+p+q := by
  have log {n k : ℕ} (h : n ≤ 2^k) : n.log2 ≤ k := by
    simpa only [← Nat.log2_eq_log_two, Nat.log2_two_pow] using Nat.log_mono_right (b := 2) h
  have a := log hnum
  have b := log hden
  unfold ratBits
  omega

theorem intSafe_width (b W : ℕ) (width : 3+b ≤ W) :
    IntSafe (fun q => RAM.ratBits q ≤ W) (2^b) := by
  intro z hz
  have tr : ratBits (z : ℚ) ≤ 3+b+0 := bits_width (by simpa using hz) (by simp)
  exact tr.trans (by omega)

theorem encodingBound (b W : ℕ) (width : 4+b ≤ W) : EncodingBound b W := by
  refine ⟨max_le (by omega) (by omega), ?_, ?_⟩
  · intro x hx
    simpa using intSafe_width b W (by omega) (x : ℤ) hx
  · intro x hx
    have mid : ((x : ℚ)/2) = mkRat (x : ℤ) 2 := by rw [Rat.mkRat_eq_div]; norm_num
    rw [mid]
    apply (bits_width (p := b) (q := 1) ?_ ?_).trans (by omega)
    · rw [Rat.num_mkRat, ite_eq_right (by decide : (2:ℕ) ≠ 0)]
      exact (Int.natAbs_ediv_le_natAbs _ _).trans (by simpa using hx)
    · rw [Rat.den_mkRat, ite_eq_right (by decide : (2:ℕ) ≠ 0)]
      exact Nat.div_le_self _ _

def writeVectorStep : Block := .seq (.op (.load 8 17))
  (.seq writeSigned (.straight [.incr 17 17, .decr 23 23]))

def writeVectorLoop : Block := .loop (.addrLT 0 23) writeVectorStep

def encodeSetup : Block := .straight
  [.addrCopy 17 74, .addrCopy 23 76, .addrConst 22 0, .addrConst 0 0,
   .const 0 0, .const 1 1, .incr 18 78, .addrCopy 20 recvBaseReg]

def encode : Block := .seq encodeSetup (.seq (V5EllipsoidRAM.pow2 9 12 78) writeVectorLoop)

private def EIndex (m t : QMem) : Prop :=
  ∀ i, i ≠ 12 → i ≠ 17 → i ≠ 20 → i ≠ 22 → i ≠ 23 → t.index i = m.index i

private theorem write_vector (b W : ℕ) (limits : EncodingBound b W) (m : QMem) (xs : List ℤ)
    (safe : CodecSafe W m) (count : m.index 23 = xs.length) (guard : m.index 0 = 0)
    (zero : m.data 0 = 0) (one : m.data 1 = 1) (power : m.data 9 = (2 : ℚ)^b)
    (size : m.index 18 = b+1) (sourceBase : 16 ≤ m.index 17) (room : m.index 17+xs.length ≤ m.index 20)
    (fit : ∀ z ∈ xs, z.natAbs ≤ 2^b)
    (source : ∀ i (hi : i < xs.length), m.data (m.index 17+i) = (xs[i] : ℚ)) :
    ∃ t k, k ≤ (7*(b+1)+25)*(words xs).length+1 ∧ Block.Eval (CodecSafe W) writeVectorLoop m k t ∧
      ScalarPacket t (m.index 20) (words xs) ∧ t.index 20=m.index 20+(words xs).length ∧
      t.index 22=m.index 22+(words xs).length ∧
      (∀ i, 16 ≤ i → i < m.index 20 ∨ t.index 20 ≤ i → t.data i = m.data i) ∧ EIndex m t := by
  induction xs generalizing m with
  | nil =>
    have finish : (Cond.addrLT 0 23).test m = false := by simp [Cond.test,count,guard]
    refine ⟨m,1,by omega,.loopFalse finish safe,?_,rfl,rfl,fun _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
    intro i hi; simp [words] at hi
  | cons z zs ih =>
    have test : (Cond.addrLT 0 23).test m = true := by simp [Cond.test,count,guard]
    let v := m.putData 8 (z : ℚ)
    have v20 : v.index 20 = m.index 20 := rfl
    have rd : m.data (m.index 17) = (z : ℚ) := by
      have eq := source 0 (by simp)
      change m.data (m.index 17+0) = (z : ℚ) at eq
      simpa only [Nat.add_zero] using eq
    have read : Block.Eval (CodecSafe W) (.op (.load 8 17)) m 1 v :=
      load_value (P := WidthPredicate W) m _ _ rd safe
    obtain ⟨a,emit,pa,a20,a22,az,ao,ap,ad,ai⟩ := writeSigned_correct b W z limits v read.safe_end
      (fit _ (by simp)) (by omega) (by simp [v]) (by simp [v,power]) size (by simp [v,zero]) (by simp [v,one])
    have a17 := ai 17 (by decide) (by decide) (by decide)
    have a23 := ai 23 (by decide) (by decide) (by decide)
    let x := a.putIndex 17 (a.index 17+1)
    let u := x.putIndex 23 (x.index 23-1)
    have move : Block.Eval (CodecSafe W) (.op (.incr 17 17)) a 1 x := .op_incr a _ _ emit.safe_end emit.safe_end
    have dec : Block.Eval (CodecSafe W) (.op (.decr 23 23)) x 1 u := .op_decr x _ _ emit.safe_end emit.safe_end
    have u17 : u.index 17 = m.index 17+1 := by simp [u,x,a17,v]
    have u20 : u.index 20 = m.index 20+(intWord z).length := a20
    have u22 : u.index 22 = m.index 22+(intWord z).length := a22
    have u23 : u.index 23 = zs.length := by simp [u,x,a23,v,count]
    have ua (i : ℕ) (hi : 16 ≤ i) (port : i < m.index 20 ∨ u.index 20 ≤ i) : u.data i = m.data i :=
      (ad i hi port).trans (Memory.putData_ne m (by omega) _)
    have zsInput (i : ℕ) (hi : i < zs.length) : u.data (u.index 17+i) = (zs[i] : ℚ) := by
      rw [u17]
      have e := source (Nat.succ i) (by simpa using Nat.succ_lt_succ hi)
      change m.data (m.index 17+(i+1)) = (zs[i] : ℚ) at e
      simpa only [Nat.add_assoc, Nat.add_comm 1 i] using
        (ua (m.index 17+1+i) (by omega) (Or.inl (by simp only [List.length_cons] at room; omega))).trans
          (by simpa only [Nat.add_assoc, Nat.add_comm 1 i] using e)
    have KEEP (i : ℕ) (h12 : i ≠ 12) (h17 : i ≠ 17) (h20 : i ≠ 20) (h22 : i ≠ 22) (h23 : i ≠ 23) :
        u.index i = m.index i := by simpa [u,x,h17,h23,v] using ai i h12 h20 h22
    obtain ⟨t,k,hk,tail,pt,t20,t22,td,ti⟩ := ih u dec.safe_end u23
      ((KEEP 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans guard)
      az ao (ap.trans power) ((KEEP 18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans size)
      (by omega) (by simp only [List.length_cons] at room; omega)
      (fun q hq => fit q (List.mem_cons_of_mem _ hq)) zsInput
    have len : (words (z::zs)).length = (intWord z).length+(words zs).length := by simp [words]
    have costOne : 1 + (((7*(b+1)+20)*z.natAbs.bits.length+20)+2) + 2 ≤
        (7*(b+1)+25)*(intWord z).length := by
      rw [intWord_length]
      nlinarith [Nat.zero_le (b*z.natAbs.bits.length)]
    have run : Block.Eval (CodecSafe W) writeVectorStep m (1+(((7*(b+1)+20)*z.natAbs.bits.length+20)+2)) u :=
      read.seq (emit.seq (move.seq (dec.seq (.skip dec.safe_end))))
    refine ⟨t,_,?_,.loopTrue test run tail,?_,by omega,by omega,?_,?_⟩
    · rw [len, Nat.mul_add (7*(b+1)+25) (intWord z).length (words zs).length]
      omega
    · have front : ScalarPacket t (m.index 20) (intWord z) :=
        pa.congr (fun i hi => td _ (by omega) (Or.inl (by omega)))
      change ScalarPacket t (m.index 20) (intWord z ++ words zs)
      exact append_packet front (by simpa only [u20] using pt)
    · intro i lo hi
      rcases hi with l | r
      · exact (td i lo (Or.inl (by omega))).trans (ua i lo (Or.inl l))
      · exact (td i lo (Or.inr r)).trans (ua i lo (Or.inr (by omega)))
    · intro i h12 h17 h20 h22 h23
      exact (ti i h12 h17 h20 h22 h23).trans (KEEP i h12 h17 h20 h22 h23)

private theorem encode_prepare (W : ℕ) (width : 4 ≤ W) (m : QMem) (safe : CodecSafe W m) :
    ∃ t, Block.Eval (CodecSafe W) encodeSetup m 8 t ∧
      t.index 17=m.index 74 ∧ t.index 23=m.index 76 ∧ t.index 22=0 ∧ t.index 0=0 ∧
      t.data 0=0 ∧ t.data 1=1 ∧ t.index 18=m.index 78+1 ∧ t.index 20=m.index recvBaseReg ∧
      (∀ i, 16 ≤ i → t.data i=m.data i) ∧ ∀ i, 31 ≤ i → t.index i=m.index i := by
  let a := m.putIndex 17 (m.index 74)
  let b := a.putIndex 23 (a.index 76)
  let c := b.putIndex 22 0
  let d := c.putIndex 0 0
  let e := d.putData 0 0
  let f := e.putData 1 1
  let g := f.putIndex 18 (f.index 78+1)
  let t := g.putIndex 20 (g.index recvBaseReg)
  have s₀ : Good (WidthPredicate W) d := safe
  have se := put_safe s₀ 0 ((show ratBits (0:ℚ) ≤ 4 by decide).trans width)
  have sf := put_safe se 1 ((show ratBits (1:ℚ) ≤ 4 by decide).trans width)
  have r₁ : Block.Eval (CodecSafe W) (.op (.addrCopy 17 74)) m 1 a := .op_addrCopy m _ _ safe safe
  have r₂ : Block.Eval (CodecSafe W) (.op (.addrCopy 23 76)) a 1 b := .op_addrCopy a _ _ safe safe
  have r₃ : Block.Eval (CodecSafe W) (.op (.addrConst 22 0)) b 1 c := .op_addrConst b _ _ safe safe
  have r₄ : Block.Eval (CodecSafe W) (.op (.addrConst 0 0)) c 1 d := .op_addrConst c _ _ safe safe
  have r₅ : Block.Eval (CodecSafe W) (.op (.const 0 0)) d 1 e := .op_const d _ _ safe se
  have r₆ : Block.Eval (CodecSafe W) (.op (.const 1 1)) e 1 f := .op_const e _ _ se sf
  have r₇ : Block.Eval (CodecSafe W) (.op (.incr 18 78)) f 1 g := .op_incr f _ _ sf sf
  have r₈ : Block.Eval (CodecSafe W) (.op (.addrCopy 20 recvBaseReg)) g 1 t := .op_addrCopy g _ _ sf sf
  refine ⟨t,r₁.seq (r₂.seq (r₃.seq (r₄.seq (r₅.seq (r₆.seq (r₇.seq (r₈.seq (.skip sf)))))))),
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp [t,g,f,e,d,c,b,a,recvBaseReg]
  · intro i hi
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    simp [t,g,f,e,d,c,b,a,h0,h1]
  · intro i hi
    have h0 : i ≠ 0 := by omega
    have h17 : i ≠ 17 := by omega
    have h18 : i ≠ 18 := by omega
    have h20 : i ≠ 20 := by omega
    have h22 : i ≠ 22 := by omega
    have h23 : i ≠ 23 := by omega
    simp [t,g,f,e,d,c,b,a,h0,h17,h18,h20,h22,h23]

theorem encode_correct {n : ℕ} (a : GridNumerator n) (b W : ℕ) (limits : EncodingBound b W)
    (m : QMem) (safe : CodecSafe W m)
    (dim : m.index 76 = n) (bits : m.index 78 = b) (sourceBase : 16 ≤ m.index 74)
    (room : m.index 74+n ≤ m.index recvBaseReg) (fit : ∀ i, (a i).natAbs ≤ 2^b)
    (source : ∀ i : Fin n, m.data (m.index 74+i.val) = (a i : ℚ)) :
    ∃ t k, k ≤ (7*(b+1)+25)*(encodeGrid a).length+4*b+12 ∧
      Block.Eval (CodecSafe W) encode m k t ∧
      ScalarPacket t (m.index recvBaseReg) (encodeGrid a) ∧ t.index 22 = (encodeGrid a).length ∧
      (∀ i, 16 ≤ i → i < m.index recvBaseReg ∨ m.index recvBaseReg+(encodeGrid a).length ≤ i →
        t.data i = m.data i) ∧ (∀ i, 31 ≤ i → t.index i = m.index i) := by
  have wide : 4 ≤ W := (le_max_left _ _).trans limits.floor
  obtain ⟨u,start,u17,u23,u22,u0,uz,uo,u18,u20,ud,ui⟩ := encode_prepare W wide m safe
  obtain ⟨v,build,vpow,vdf,vif⟩ := V5EllipsoidRAM.pow2_correct 9 12 78 b W u start.safe_end
    (by decide) ((ui _ (by decide)).trans bits) ((le_max_right _ _).trans limits.floor)
  have v17 := (vif 17 (by decide)).trans u17
  have v23 := ((vif 23 (by decide)).trans u23).trans dim
  have v20 := (vif 20 (by decide)).trans u20
  have vs (i : ℕ) (hi : i < (List.ofFn a).length) : v.data (v.index 17+i) = ((List.ofFn a)[i] : ℚ) := by
    rw [v17, vdf _ (by omega), ud _ (by omega)]
    simpa using source ⟨i, by simpa using hi⟩
  obtain ⟨t,k,hk,last,pkt,t20,t22,td,ti⟩ := write_vector b W limits v (List.ofFn a) build.safe_end
    (by simpa using v23) ((vif _ (by decide)).trans u0) ((vdf _ (by decide)).trans uz)
    ((vdf _ (by decide)).trans uo) vpow ((vif _ (by decide)).trans (u18.trans (by rw [bits])))
    (v17.symm ▸ sourceBase) (by simp [v17,v20,room]) (by simpa [List.mem_ofFn] using fit) vs
  rw [words_grid] at hk pkt t20 t22
  have count : v.index 22 = 0 := (vif _ (by decide)).trans u22
  refine ⟨t,_,?_,start.seq (build.seq last),by simpa only [v20] using pkt,
    by simpa only [count,Nat.zero_add] using t22,?_,?_⟩
  · omega
  · intro i lo hi
    exact (td i lo (by simpa only [v20,t20] using hi)).trans ((vdf i (by omega)).trans (ud i lo))
  · intro i hi
    exact (ti i (by omega) (by omega) (by omega) (by omega) (by omega)).trans ((vif i (by omega)).trans (ui i hi))


open RAM.Callable

structure CodecLayout (L : V5NativeCallback.Layout) (ref : QMem) (n b : ℕ) : Prop where
  dataLo : 16 ≤ L.dataLo
  decodeSaved : L.saved 72
  replySaved : L.saved 74
  countSaved : L.saved 76
  boundSaved : L.saved 78
  replyLo : 16 ≤ ref.index 74
  replyRoom : ref.index 74+n ≤ L.recv
  count : ref.index 76 = n
  bound : ref.index 78 = b

/-- The only executable subroutine not provided by the codec. The two vector
windows hold raw signed numerators; scaling, row evaluation, and rounding live here. -/
structure RowService {n : ℕ} (R : V5NativeCallback.GridReply n) (row : Fragment) (W : ℕ)
    (L : V5NativeCallback.Layout) (ref : QMem) (factor : ℕ) : Prop where
  run : ∀ p s (a : GridNumerator n), unitCube (dyadicPoint p a) → ∀ m,
    V5NativeCallback.Persistent L ref m → CodecSafe W m → m.index 26=p → m.index 28=s →
    (∀ i : Fin n, m.data (ref.index 72+i.val) = (a i : ℚ)) →
    ∃ t, row.Run (WidthPredicate W) m
      (factor*(1+(dyadicQuery p s a).length+(V5NativeCallback.response R p s a).length)) t ∧
      V5NativeCallback.Persistent L ref t ∧
      (∀ i : Fin n, t.data (ref.index 74+i.val) = (R p s a i : ℚ)) ∧
      ∀ i, 31 ≤ i → i%2=1 → t.index i=m.index i

def fragment (row : Fragment) : Fragment := .seq (.ofBlock decode) (.seq row (.ofBlock encode))

def charge (b factor : ℕ) : ℕ := factor + (5+(7*(b+1)+25)+(4*b+15))

instance fragment_fixedAccess (row : Fragment) [Fragment.FixedAccess row] : Fragment.FixedAccess (fragment row) := by
  unfold fragment
  infer_instance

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
theorem bounded_body {n b W U factor : ℕ} {R : V5NativeCallback.GridReply n} {row : Fragment}
    {L : V5NativeCallback.Layout} {ref : QMem} (layout : CodecLayout L ref n b)
    (numeric : IntSafe (WidthPredicate W) U) (limits : EncodingBound b W)
    (service : RowService R row W L ref factor) (p s : ℕ) (a : GridNumerator n)
    (cube : unitCube (dyadicPoint p a)) (requestRoom : L.send+(dyadicQuery p s a).length ≤ ref.index 72)
    (fit : Fits U (List.ofFn a)) (replyFit : ∀ i, (R p s a i).natAbs ≤ 2^b)
    (m : QMem) (safe : CodecSafe W m) (ctx : V5NativeCallback.Persistent L ref m)
    (ready : V5NativeCallback.Ready L m (dyadicQuery p s a)) :
    ∃ t, (fragment row).Run (WidthPredicate W) m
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
  obtain ⟨v,run,pv,va,vi⟩ := service.run p s a cube u pu dec.safe_end up us (by simpa only [addr] using ua)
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

end EF1FPO.V5NativeGridCodec
