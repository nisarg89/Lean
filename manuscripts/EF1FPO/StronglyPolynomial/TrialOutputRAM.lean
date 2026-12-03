import EF1FPO.StronglyPolynomial.BoundedNativeTrial
import EF1FPO.StronglyPolynomial.RamSize
import OAI.Optimization.LinearProgramming.RAM.StrideCopy

/-! Reuse gate: `V5BoundedNativeTrial.Recovered` identifies the final one-unary
wire and exact rounding. `V5NativeGridCodec.decode_correct` reads two unary
fields; prepend a zero field in a disjoint working tape using pinned
`StrideCopy.block_correct`. `V5EllipsoidRAM.pow2_correct` and
`binaryFloor_correct` implement signed floor, and `V5RamSize.Height` supplies
width closure. Gap: the final-wire adapter, native rounding loop and contiguous
tight-path ABI. Dependencies: wire staging → decode; numeric width/range →
rounding cell → counted rounding; both stage chains → exact output. -/

namespace EF1FPO.V5TrialOutputRAM

open OAI.Optimization.LinearProgramming OracleSpec RAM RAM.Callable RAM.Tape BitRAM
open V5NativeGridCodec (CodecSafe WidthPredicate)

abbrev Mem := Memory ℚ

def width (B b : ℕ) : ℕ := 3 + 2 * (b + 2*B + 2)

def clock (n B b : ℕ) : ℕ := 16*B + 4*b + 33 + n*(7*(b+2)+16)

def scalar (C s : ℕ) (a : ℤ) : ℚ := (C : ℚ) * (a : ℚ) / (2 : ℚ)^s + 1/2

structure Layout (m : Mem) (n C B b : ℕ) : Prop where
  sendLo : 16 ≤ m.index sendBaseReg
  workLo : 65 ≤ m.index 70
  workRoom : m.index sendBaseReg+B ≤ m.index 70
  decodeRoom : m.index 70+B+1 ≤ m.index 72
  resultRoom : m.index 72+n ≤ m.index 74
  dim : m.index 76 = n
  scale : m.data 64 = (C : ℚ)
  exponent : m.index 84 = b
  scaleBound : C ≤ 2^b

def Outside (m : Mem) (n B i : ℕ) : Prop :=
  (i < m.index 70 ∨ m.index 70+B+1 ≤ i) ∧
    (i < m.index 72 ∨ m.index 72+n ≤ i) ∧ (i < m.index 74 ∨ m.index 74+n ≤ i)

def TightInput {n : ℕ} (m : Mem) (y : GridNumerator n) : Prop :=
  m.index 76 = n ∧ ∀ i : Fin n, m.data (m.index 74+i.val) = (y i : ℚ)

def stage : Block := .seq
  (.straight [.const 0 0, .addrCopy 16 sendBaseReg, .addrCopy 17 70, .store 17 0, .incr 17 17])
  (.seq (StrideCopy.block false 16 17 18 bufferLenReg 1 1 1) (.op (.addrCopy 16 70)))

def roundSetup : Block := .seq (.straight [.addrCopy 17 72, .addrCopy 20 74, .const 1 (1/2), .incr 18 84])
  (.seq (V5EllipsoidRAM.pow2 2 12 28)
    (.seq (V5EllipsoidRAM.pow2 5 12 18) (.op (.incr 18 18))))

def roundOne : Block := .seq (.straight [.load 4 17, .mul 4 4 64, .div 4 4 2, .add 4 4 1])
  (.seq (V5EllipsoidRAM.binaryFloor 4 12 18) (.straight [.store 20 7, .incr 17 17, .incr 20 20]))

def round : Block := .seq roundSetup (.forRange 23 76 roundOne)

def fragment : Fragment := .ofBlock (.seq stage (.seq V5NativeGridCodec.decode round))

open V5RamSize (Height)

private theorem safe_put {W : ℕ} {m : Mem} (safe : CodecSafe W m) (dst : ℕ)
    {q : ℚ} (hq : ratBits q ≤ W) : CodecSafe W (m.putData dst q) :=
  (show m.AllData (WidthPredicate W) from safe).putData dst hq

private theorem load_value {W : ℕ} (m : Mem) (d a : ℕ) {q : ℚ}
    (val : m.data (m.index a) = q) (safe : CodecSafe W m) :
    Block.Eval (CodecSafe W) (.op (.load d a)) m 1 (m.putData d q) := by
  subst q
  exact Block.Eval.op_load m d a safe (safe_put safe d (safe _))

theorem stage_correct (W B : ℕ) (m : Mem) (bits : Word)
    (safe : CodecSafe W m) (wide : 3 ≤ W) (cap : bits.length ≤ B)
    (send : 16 ≤ m.index sendBaseReg) (space : m.index sendBaseReg+B ≤ m.index 70)
    (len : m.index bufferLenReg = bits.length) (packet : ScalarPacket m (m.index sendBaseReg) bits) :
    ∃ t, Block.Eval (CodecSafe W) stage m (7*bits.length+8) t ∧ t.index 16 = m.index 70 ∧
      ScalarPacket t (t.index 16) (false :: bits) ∧
      (∀ i, 16 ≤ i → i < m.index 70 ∨ m.index 70+B+1 ≤ i → t.data i = m.data i) ∧
      ∀ i, 31 ≤ i → t.index i=m.index i := by
  let a := m.putData 0 0
  let b := a.putIndex 16 (a.index sendBaseReg)
  let c := b.putIndex 17 (b.index 70)
  let d := c.putData (c.index 17) (c.data 0)
  let u := d.putIndex 17 (d.index 17+1)
  have sa := safe_put safe 0 ((show ratBits (0:ℚ) ≤ 3 by decide).trans wide)
  have sd := safe_put (show CodecSafe W c from sa) (c.index 17) (sa 0)
  have e₁ : Block.Eval (CodecSafe W) (.op (.const 0 0)) m 1 a := .op_const m _ _ safe sa
  have e₂ : Block.Eval (CodecSafe W) (.op (.addrCopy 16 sendBaseReg)) a 1 b := .op_addrCopy a _ _ sa sa
  have e₃ : Block.Eval (CodecSafe W) (.op (.addrCopy 17 70)) b 1 c := .op_addrCopy b _ _ sa sa
  have e₄ : Block.Eval (CodecSafe W) (.op (.store 17 0)) c 1 d := .op_store c _ _ sa sd
  have e₅ : Block.Eval (CodecSafe W) (.op (.incr 17 17)) d 1 u := .op_incr d _ _ sd sd
  have u16 : u.index 16 = m.index sendBaseReg := by simp [u,d,c,b,a]
  have u17 : u.index 17 = m.index 70+1 := by simp [u,d,c,b,a]
  have ul : u.index bufferLenReg = bits.length := by
    have eq : u.index bufferLenReg = m.index bufferLenReg := by simp [u,d,c,b,a,bufferLenReg]
    exact eq.trans len
  have uKeep (i : ℕ) (lo : 31 ≤ i) : u.index i = m.index i := by
    have h16 : i ≠ 16 := by omega
    have h17 : i ≠ 17 := by omega
    simp [u,d,c,b,a,h16,h17]
  have udata (i : ℕ) (hi : i ≠ m.index 70) (h0 : i ≠ 0) : u.data i = m.data i := by
    simp [u,d,c,b,a,hi,h0]
  have uzero : u.data (m.index 70) = 0 := by simp [u,d,c,b,a]
  obtain ⟨v,cpy,vals,df,_,_,_,vf⟩ := StrideCopy.block_correct (WidthPredicate W) u false 16 17 18 bufferLenReg 1 1 1
    bits.length sd ul (by decide) (by decide) (by simp)
    (fun j _ => by simp [StrideCopy.address,StrideCopy.move,u16]; omega)
    (fun j _ => by simp [StrideCopy.address,StrideCopy.move,u17]; omega)
    (fun i j _ _ => by simp [StrideCopy.address,StrideCopy.move,u16,u17]; omega)
  let t := v.putIndex 16 (v.index 70)
  have endcopy : Block.Eval (CodecSafe W) (.op (.addrCopy 16 70)) v 1 t := .op_addrCopy v _ _ cpy.safe_end cpy.safe_end
  have t16 : t.index 16 = m.index 70 := by
    simp [t,vf 70 (by decide) (by decide) (by decide),uKeep 70 (by decide)]
  have run : Block.Eval (CodecSafe W) stage m (7*bits.length+8) t := by
    rw [show 7*bits.length+8 = 5+((bits.length*(1+1+5)+2)+1) by omega]
    exact (e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (.skip sd)))))).seq (cpy.seq endcopy)
  refine ⟨t,run,t16,?_,?_,?_⟩
  · rw [t16]
    intro i hi
    cases i with
    | zero =>
      change v.data (m.index 70+0) = 0
      rw [Nat.add_zero]
      exact (df _ (by omega) (fun j _ => by simp [StrideCopy.address,StrideCopy.move,u17]; omega)).trans uzero
    | succ j =>
      have hj : j < bits.length := by simpa using hi
      have e := vals j hj
      simp [StrideCopy.address,StrideCopy.move,u16,u17] at e
      change v.data (m.index 70+j.succ) = bitScalar bits[j]
      have source := udata (m.index sendBaseReg+j) (by omega) (by omega)
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 j] using
        e.trans (source.trans (packet j hj))
  · intro i hlo hi
    have diff : i ≠ m.index 70 := by omega
    exact (df i (by omega) (fun j hj => by simp [StrideCopy.address,StrideCopy.move,u17]; omega)).trans
      (udata i diff (by omega))
  · intro i hi
    have hd : i ≠ 16 := by omega
    exact (Memory.putIndex_ne _ hd _).trans ((vf i hd (by omega) (by omega)).trans (uKeep i hi))

private theorem int_height {a : ℤ} {s : ℕ} (h : a.natAbs ≤ 2^s) : Height s (a : ℚ) := by
  exact ⟨by simpa using h, by simpa using Nat.one_le_pow s 2 (by decide)⟩

private theorem nat_height {a s : ℕ} (h : a ≤ 2^s) : Height s (a : ℚ) := by
  simpa using int_height (a := (a:ℤ)) h

private theorem power_height (s : ℕ) : Height s ((2:ℚ)^s) := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using nat_height (a := 2^s) (s := s) le_rfl

private theorem half_height : Height 1 (1/2 : ℚ) := by
  rw [show (1/2:ℚ) = mkRat (1:ℤ) 2 by rw [Rat.mkRat_eq_div]; norm_num]
  exact V5RamSize.height_mkRat (by decide) (by decide)

private theorem scalar_range {C s b : ℕ} {a : ℤ} (ha : a.natAbs ≤ 2^s) (hc : C ≤ 2^b) :
    -((2:ℚ)^(b+1)) ≤ scalar C s a ∧ scalar C s a < (2:ℚ)^(b+1) := by
  have pos : (0:ℚ) < (2:ℚ)^s := by positivity
  have scale : (C:ℚ) ≤ (2:ℚ)^b := by exact_mod_cast hc
  have scale0 : (0:ℚ) ≤ C := Nat.cast_nonneg _
  have w : |(a:ℚ)| ≤ (2:ℚ)^s := by
    have rw' : (a.natAbs : ℚ) ≤ (2:ℚ)^s := by exact_mod_cast ha
    simpa only [Nat.cast_natAbs, Int.cast_abs] using rw'
  have inside : |(C:ℚ)*(a:ℚ)/(2:ℚ)^s| ≤ C := by
    rw [abs_div, abs_mul, abs_of_nonneg scale0, abs_of_pos pos]
    apply (div_le_iff₀ pos).2
    exact mul_le_mul_of_nonneg_left w scale0
  have H := abs_le.mp inside
  have top : (1:ℚ) ≤ (2:ℚ)^b := by exact_mod_cast Nat.one_le_pow b 2 (by decide)
  unfold scalar
  rw [pow_succ]
  constructor <;> linarith

private theorem scalar_cast (C s : ℕ) (a : ℤ) :
    ⌊scalar C s a⌋ = ⌊(C:ℝ) * (((a:ℝ) * precisionError s)) + 1/2⌋ := by
  rw [← Rat.floor_cast (α := ℝ)]
  simp [scalar,precisionError,div_eq_mul_inv,mul_assoc]

private structure RoundConfig (m : Mem) (s b : ℕ) : Prop where
  half : m.data 1 = 1/2
  divisor : m.data 2 = (2 : ℚ)^s
  floorPower : m.data 5 = (2 : ℚ)^(b+1)
  floorLimit : m.index 18 = b+2

private theorem count_config {m : Mem} {s b : ℕ} (h : RoundConfig m s b) (k : ℕ) :
    RoundConfig (m.putIndex 23 k) s b :=
  ⟨h.half,h.divisor,h.floorPower,by simpa using h.floorLimit⟩

private theorem setup_correct (s B b W : ℕ) (m : Mem) (safe : CodecSafe W m)
    (wide : width B b ≤ W) (prec : s ≤ B) (hs : m.index 28=s) (hb : m.index 84=b) :
    ∃ t, Block.Eval (CodecSafe W) roundSetup m (4*(s+b)+15) t ∧ RoundConfig t s b ∧
      t.index 17 = m.index 72 ∧ t.index 20 = m.index 74 ∧
      (∀ i, 16 ≤ i → t.data i=m.data i) ∧ ∀ i, 31 ≤ i → t.index i=m.index i := by
  have h5 : 5 ≤ W := by unfold width at wide; omega
  let a := m.putIndex 17 (m.index 72)
  let c := a.putIndex 20 (a.index 74)
  let d := c.putData 1 (1/2)
  let u := d.putIndex 18 (d.index 84+1)
  have sd := safe_put (show CodecSafe W c from safe) 1 (half_height.ratBits.trans h5)
  have e₁ : Block.Eval (CodecSafe W) (.op (.addrCopy 17 72)) m 1 a := .op_addrCopy m _ _ safe safe
  have e₂ : Block.Eval (CodecSafe W) (.op (.addrCopy 20 74)) a 1 c := .op_addrCopy a _ _ safe safe
  have e₃ : Block.Eval (CodecSafe W) (.op (.const 1 (1/2))) c 1 d := .op_const c _ _ safe sd
  have e₄ : Block.Eval (CodecSafe W) (.op (.incr 18 84)) d 1 u := .op_incr d _ _ sd sd
  have h18 : u.index 18=b+1 := by simp [u,d,c,a,hb]
  have h28 : u.index 28=s := by simp [u,d,c,a,hs]
  have e : Block.Eval (CodecSafe W) (.straight [.addrCopy 17 72, .addrCopy 20 74, .const 1 (1/2), .incr 18 84]) m 4 u :=
    e₁.seq (e₂.seq (e₃.seq (e₄.seq (.skip sd))))
  obtain ⟨v,powS,p2,vdata,vidx⟩ := V5EllipsoidRAM.pow2_correct 2 12 28 s W u e.safe_end
    (by decide) h28 (by unfold width at wide; omega)
  obtain ⟨w,powB,p5,wdata,widx⟩ := V5EllipsoidRAM.pow2_correct 5 12 18 (b+1) W v powS.safe_end
    (by decide) ((vidx 18 (by decide)).trans h18) (by unfold width at wide; omega)
  let t := w.putIndex 18 (w.index 18+1)
  have fin : Block.Eval (CodecSafe W) (.op (.incr 18 18)) w 1 t := .op_incr w _ _ powB.safe_end powB.safe_end
  have frame (i : ℕ) (hi : 16 ≤ i) : t.data i = m.data i := by
    have h1 : i ≠ 1 := by omega
    exact (wdata i (by omega)).trans ((vdata i (by omega)).trans (by simp [u,d,c,a,h1]))
  have tkeep (i : ℕ) (h18 : i ≠ 18) (h12 : i ≠ 12) : t.index i = u.index i :=
    (Memory.putIndex_ne _ h18 _).trans ((widx i h12).trans (vidx i h12))
  refine ⟨t,?_,⟨?_,?_,p5,?_⟩,?_,?_,frame,?_⟩
  · rw [show 4*(s+b)+15=4+((4*s+3)+((4*(b+1)+3)+1)) by omega]
    exact e.seq (powS.seq (powB.seq fin))
  · exact (wdata 1 (by decide)).trans ((vdata 1 (by decide)).trans (by simp [u,d]))
  · exact (wdata 2 (by decide)).trans p2
  · simp [t,widx 18 (by decide),vidx 18 (by decide),h18]
  · exact (tkeep 17 (by decide) (by decide)).trans (by simp [u,d,c,a])
  · exact (tkeep 20 (by decide) (by decide)).trans (by simp [u,d,c,a])
  · intro i hi
    have h17 : i ≠ 17 := by omega
    have h18 : i ≠ 18 := by omega
    have h20 : i ≠ 20 := by omega
    exact (tkeep i h18 (by omega)).trans (by simp [u,d,c,a,h17,h18,h20])

private theorem one_correct (C s B b W : ℕ) (a : ℤ) (m : Mem)
    (safe : CodecSafe W m) (wide : width B b ≤ W) (prec : s ≤ B) (scale : C ≤ 2^b)
    (mag : a.natAbs ≤ 2^s) (src : m.data (m.index 17) = (a : ℚ))
    (dst : 65 ≤ m.index 20) (hc : m.data 64 = (C : ℚ)) (cfg : RoundConfig m s b) :
    ∃ t, Block.Eval (CodecSafe W) roundOne m (7*(b+2)+13) t ∧
      t.data (m.index 20) = (⌊scalar C s a⌋ : ℚ) ∧
      t.index 17=m.index 17+1 ∧ t.index 20=m.index 20+1 ∧ RoundConfig t s b ∧
      (∀ i, 16 ≤ i → i ≠ m.index 20 → t.data i=m.data i) ∧
      ∀ i, i ≠ 12 → i ≠ 17 → i ≠ 20 → t.index i=m.index i := by
  let prod : ℚ := (C:ℚ)*(a:ℚ)
  let quot : ℚ := prod/(2:ℚ)^s
  have hprod : Height (b+s) prod := (nat_height scale).mul (int_height mag)
  have hquot : Height ((b+s)+s) quot := hprod.div (power_height s)
  have hhalf : Height 1 (1/2:ℚ) := half_height
  have hshift : Height ((b+s+s)+1+1) (scalar C s a) := hquot.add hhalf
  have p1 : ratBits prod ≤ W := hprod.ratBits.trans (by unfold width at wide; omega)
  have p2 : ratBits quot ≤ W := hquot.ratBits.trans (by unfold width at wide; omega)
  have p3 : ratBits (scalar C s a) ≤ W := hshift.ratBits.trans (by unfold width at wide; omega)
  let x := m.putData 4 (a : ℚ)
  let y := x.putData 4 prod
  let z := y.putData 4 quot
  let u := z.putData 4 (scalar C s a)
  have e₁ : Block.Eval (CodecSafe W) (.op (.load 4 17)) m 1 x := load_value m _ _ src safe
  have dy : x.data 4*x.data 64 = prod := by simp [x,hc,prod,mul_comm]
  have e₂ : Block.Eval (CodecSafe W) (.op (.mul 4 4 64)) x 1 y := by
    simpa only [dy] using Block.Eval.op_mul (safe := CodecSafe W) x 4 4 64 e₁.safe_end
      (by rw [dy]; exact safe_put e₁.safe_end 4 p1)
  have dz : y.data 4/y.data 2 = quot := by simp [y,x,cfg.divisor,quot]
  have denominator : y.data 2 ≠ 0 := by simp [y,x,cfg.divisor]
  have e₃ : Block.Eval (CodecSafe W) (.op (.div 4 4 2)) y 1 z := by
    simpa only [dz] using Block.Eval.op_div (safe := CodecSafe W) y 4 4 2 denominator e₂.safe_end
      (by rw [dz]; exact safe_put e₂.safe_end 4 p2)
  have du : z.data 4+z.data 1 = scalar C s a := by simp [z,y,x,quot,prod,scalar,cfg.half]
  have e₄ : Block.Eval (CodecSafe W) (.op (.add 4 4 1)) z 1 u := by
    simpa only [du] using Block.Eval.op_add (safe := CodecSafe W) z 4 4 1 e₃.safe_end
      (by rw [du]; exact safe_put e₃.safe_end 4 p3)
  have prefixRun : Block.Eval (CodecSafe W) (.straight [.load 4 17, .mul 4 4 64, .div 4 4 2, .add 4 4 1]) m 4 u :=
    e₁.seq (e₂.seq (e₃.seq (e₄.seq (.skip e₄.safe_end))))
  have range := scalar_range mag scale
  obtain ⟨v,floor,digit,fr,ix⟩ := V5EllipsoidRAM.binaryFloor_correct 4 12 18 (b+1) W u
    e₄.safe_end (by decide) (by simpa [u,z,y,x] using cfg.floorLimit)
    (by simp [u,z,y,x,cfg.floorPower])
    (by simpa [u] using range.1) (by simpa [u] using range.2)
    (by unfold width at wide; omega)
  let w := v.putData (v.index 20) (v.data 7)
  let j := w.putIndex 17 (w.index 17+1)
  let t := j.putIndex 20 (j.index 20+1)
  have sw := safe_put floor.safe_end (v.index 20) (floor.safe_end 7)
  have store : Block.Eval (CodecSafe W) (.op (.store 20 7)) v 1 w := .op_store v _ _ floor.safe_end sw
  have incr₁ : Block.Eval (CodecSafe W) (.op (.incr 17 17)) w 1 j := .op_incr w _ _ sw sw
  have incr₂ : Block.Eval (CodecSafe W) (.op (.incr 20 20)) j 1 t := .op_incr j _ _ sw sw
  have i17 : v.index 17 = m.index 17 := ix 17 (by decide)
  have i20 : v.index 20 = m.index 20 := ix 20 (by decide)
  have val : t.data (m.index 20) = (⌊scalar C s a⌋ : ℚ) := by simp [t,j,w,i20,digit,u]
  have kept (i : ℕ) (h12 : i ≠ 12) (h17 : i ≠ 17) (h20 : i ≠ 20) : t.index i = m.index i :=
    (Memory.putIndex_ne _ h20 _).trans ((Memory.putIndex_ne _ h17 _).trans (ix i h12))
  have small (i : ℕ) (hi : i < 6) (h4 : i ≠ 4) : t.data i = m.data i :=
    (show t.data i = v.data i by simp [t,j,w,i20,show i ≠ m.index 20 by omega]).trans
      ((fr i (Or.inl hi)).trans (by simp [u,z,y,x,h4]))
  refine ⟨t,?_,val,by simp [t,j,w,i17],by simp [t,j,w,i20],⟨?_,?_,?_,?_⟩,?_,kept⟩
  · rw [show 7*(b+2)+13 = 4+((7*(b+1+1)+6)+3) by omega]
    exact prefixRun.seq (floor.seq (store.seq (incr₁.seq (incr₂.seq (.skip sw)))))
  · exact (small 1 (by decide) (by decide)).trans cfg.half
  · exact (small 2 (by decide) (by decide)).trans cfg.divisor
  · exact (small 5 (by decide) (by decide)).trans cfg.floorPower
  · exact (kept 18 (by decide) (by decide) (by decide)).trans cfg.floorLimit
  · intro i lo h
    have h4 : i ≠ 4 := by omega
    exact (show t.data i = v.data i by simp [t,j,w,i20,h]).trans
      ((fr i (Or.inr (by omega))).trans (by simp [u,z,y,x,h4]))

private structure Inv {n : ℕ} (a : GridNumerator n) (C s b W : ℕ)
    (m : Mem) (j : ℕ) (t : Mem) : Prop where
  safe : CodecSafe W t
  cfg : RoundConfig t s b
  count : t.index 23 = j
  cursor : t.index 17 = m.index 72+j
  dst : t.index 20 = m.index 74+j
  indexFrame : ∀ i, 31 ≤ i → t.index i=m.index i
  result : ∀ (i : Fin n), i.val < j → t.data (m.index 74+i.val) = (⌊scalar C s (a i)⌋ : ℚ)
  dataFrame : ∀ i, 16 ≤ i → i < m.index 74 ∨ m.index 74+j ≤ i → t.data i=m.data i

theorem round_correct {n : ℕ} (a : GridNumerator n) (C s B b W : ℕ) (m : Mem)
    (safe : CodecSafe W m) (wide : width B b ≤ W) (prec : s ≤ B) (scale : C ≤ 2^b)
    (bound : ∀ i, (a i).natAbs ≤ 2^s) (grid : ∀ i : Fin n, m.data (m.index 72+i.val) = (a i : ℚ))
    (lo : 65 ≤ m.index 72) (room : m.index 72+n ≤ m.index 74)
    (hn : m.index 76=n) (hs : m.index 28=s) (hb : m.index 84=b) (hc : m.data 64=(C:ℚ)) :
    ∃ t, Block.Eval (CodecSafe W) round m (4*(s+b)+17+n*(7*(b+2)+16)) t ∧
      TightInput t (fun i => ⌊scalar C s (a i)⌋) ∧
      (∀ i, 16 ≤ i → i < m.index 74 ∨ m.index 74+n ≤ i → t.data i=m.data i) ∧
      ∀ i, 31 ≤ i → t.index i=m.index i := by
  obtain ⟨u,init,cfg,p17,p20,df,ix⟩ := setup_correct s B b W m safe wide prec hs hb
  have ini : Inv a C s b W m 0 (u.putIndex 23 0) := by
    refine ⟨init.safe_end,count_config cfg 0,by simp,by simpa using p17,by simpa using p20,?_,?_,fun i lo _ => df i lo⟩
    · intro i hi; simpa [show i ≠ 23 by omega] using ix i hi
    · intro i hi; omega
  obtain ⟨t,run,done⟩ := Block.Eval.forRange_invariant_exact 23 76 n (7*(b+2)+13)
      (Inv a C s b W m) u init.safe_end ini
      (fun j v h => ⟨h.safe,h.count,(h.indexFrame _ (by decide)).trans hn⟩) (by
    intro k hk v hv
    let i : Fin n := ⟨k,hk⟩
    have source : v.data (v.index 17) = (a i : ℚ) := by
      rw [hv.cursor, hv.dataFrame _ (by omega) (Or.inl (by omega))]
      exact grid i
    have scaleAt : v.data 64 = (C:ℚ) := (hv.dataFrame _ (by decide) (Or.inl (by omega))).trans hc
    obtain ⟨w,e,value,cursor,out,cfg',df',ix'⟩ := one_correct C s B b W (a i) v hv.safe
      wide prec scale (bound i) source (by rw [hv.dst]; omega) scaleAt hv.cfg
    have dst : v.index 20 = m.index 74+k := hv.dst
    let t := w.putIndex 23 (w.index 23+1)
    have g23 : w.index 23 = k := (ix' 23 (by decide) (by decide) (by decide)).trans hv.count
    refine ⟨w,e,⟨e.safe_end,count_config cfg' _,by simp [g23],?_,?_,?_,?_,?_⟩⟩
    · change t.index 17 = _; simp [t,cursor,hv.cursor,Nat.add_assoc]
    · change t.index 20 = _; simp [t,out,dst,Nat.add_assoc]
    · intro j hj
      have ne : j ≠ 23 := by omega
      exact (Memory.putIndex_ne _ ne _).trans ((ix' j (by omega) (by omega) (by omega)).trans (hv.indexFrame j hj))
    · intro j hj
      by_cases eq : j.val = k
      · have ji : j=i := Fin.ext eq
        subst j
        simpa only [Memory.putIndex_data,dst] using value
      · exact (df' _ (by omega) (by omega)).trans (hv.result j (by omega))
    · intro j lo' outside
      exact (df' j lo' (by omega)).trans (hv.dataFrame j lo' (by omega)))
  have cost : 4*(s+b)+17+n*(7*(b+2)+16) =
      (4*(s+b)+15)+(n*((7*(b+2)+13)+3)+2) := by ring
  refine ⟨t,?_,⟨(done.indexFrame _ (by decide)).trans hn,?_⟩,done.dataFrame,done.indexFrame⟩
  · rw [cost]; exact init.seq run
  · intro i
    rw [done.indexFrame 74 (by decide)]
    exact done.result i i.isLt

private theorem cube_bound {n : ℕ} (s : ℕ) (a : GridNumerator n) (cube : unitCube (dyadicPoint s a)) :
    ∀ i, (a i).natAbs ≤ 2^s := by
  intro i
  have h := abs_le.mpr (cube i)
  have pos : (0:ℝ) < (2:ℝ)^s := by positivity
  have w : |(a i:ℝ)| ≤ (2:ℝ)^s := by
    rw [dyadicPoint,precisionError,abs_mul,abs_of_nonneg (inv_nonneg.mpr pos.le),← div_eq_mul_inv] at h
    simpa using (div_le_iff₀ pos).1 h
  have cast : ((a i).natAbs:ℝ) ≤ (2:ℝ)^s := by
    simpa only [Nat.cast_natAbs,Int.cast_abs] using w
  exact_mod_cast cast

instance fragment_fixedAccess : Fragment.FixedAccess fragment := by
  unfold fragment
  infer_instance

theorem readout {n : ℕ} (C B b W : ℕ) (y : GridNumerator n) (m : Mem) (bits : Word)
    (layout : Layout m n C B b) (safe : CodecSafe W m) (wide : width B b ≤ W)
    (len : m.index bufferLenReg=bits.length) (cap : bits.length ≤ B)
    (packet : ScalarPacket m (m.index sendBaseReg) bits) (correct : V5BoundedNativeTrial.Recovered C y bits) :
    ∃ t, fragment.Run (WidthPredicate W) m (clock n B b) t ∧ TightInput t y ∧
      (∀ i, 16 ≤ i → Outside m n B i → t.data i=m.data i) ∧
      ∀ i, 31 ≤ i → t.index i=m.index i := by
  obtain ⟨s,a,cube,recovered,bits_eq⟩ := correct
  have prec : s ≤ B := by
    have h := cap
    rw [bits_eq] at h
    simp [encodeUnary] at h
    omega
  have bound := cube_bound s a cube
  have fit : V5NativeGridCodec.Fits (2^(B+1)) (List.ofFn a) := by
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    have v := (bound i).trans (Nat.pow_le_pow_right (by decide) prec)
    have sz : (a i).natAbs.bits.length ≤ B+1 := by
      rw [Nat.size_eq_bits_len,← Nat.size_pow (n := B)]
      exact Nat.size_le_size v
    exact ⟨v.trans (Nat.pow_le_pow_right (by decide) (by omega)),Nat.pow_le_pow_right (by decide) sz⟩
  have weak : 3 ≤ W := by unfold width at wide; omega
  obtain ⟨u,init,u16,bitsU,dU,iU⟩ := stage_correct W B m bits safe weak cap layout.sendLo layout.workRoom len packet
  have fmt : false :: bits = dyadicQuery 0 s a := by rw [bits_eq]; simp [dyadicQuery,encodeUnary]
  have qlen : (dyadicQuery 0 s a).length = bits.length+1 := by rw [← fmt]; rfl
  have zero : WidthPredicate W 0 := (show ratBits (0:ℚ) ≤ 3 by decide).trans weak
  have inputSafety := V5NativeGridCodec.intSafe_width (B+1) W (by unfold width at wide; omega)
  obtain ⟨v,k,hk,dec,_,vs,vg,dV,iV⟩ := V5NativeGridCodec.decode_correct 0 s a (WidthPredicate W) inputSafety zero u
    init.safe_end (u16.symm ▸ (show 16 ≤ m.index 70 from by have := layout.workLo; omega))
    ((iU 76 (by decide)).trans layout.dim)
    (by rw [u16,qlen,iU 72 (by decide)]; have := layout.decodeRoom; omega) fit (fmt ▸ bitsU)
  have iv (i : ℕ) (hi : 31 ≤ i) : v.index i=m.index i := (iV i hi).trans (iU i hi)
  have c64 : v.data 64 = (C:ℚ) := (dV 64 (by decide) (Or.inl (by
    rw [iU 72 (by decide)]; have := layout.workLo; have := layout.decodeRoom; omega))).trans
    ((dU 64 (by decide) (Or.inl (by have := layout.workLo; omega))).trans layout.scale)
  obtain ⟨t,run,tight,dT,iT⟩ := round_correct a C s B b W v dec.safe_end wide prec layout.scaleBound bound
    (by simpa only [iv 72 (by decide),iU 72 (by decide)] using vg)
    (by rw [iv 72 (by decide)]; have := layout.workLo; have := layout.decodeRoom; omega)
    (by simpa only [iv 72 (by decide),iv 74 (by decide)] using layout.resultRoom)
    ((iv 76 (by decide)).trans layout.dim) vs ((iv 84 (by decide)).trans layout.exponent) c64
  have exactY : (fun i => ⌊scalar C s (a i)⌋) = y := (funext (fun i => scalar_cast C s (a i))).trans recovered
  have steps : (7*bits.length+8)+(k+(4*(s+b)+17+n*(7*(b+2)+16))) ≤ clock n B b := by
    rw [qlen] at hk
    unfold clock
    omega
  refine ⟨t, (Fragment.Run.ofBlock (init.seq (dec.seq run))).mono steps, exactY ▸ tight, ?_, ?_⟩
  · intro i lo h
    exact (dT i lo (by simpa only [iv 74 (by decide)] using h.2.2)).trans
      ((dV i lo (by simpa only [iU 72 (by decide)] using h.2.1)).trans (dU i lo h.1))
  · intro i hi
    exact (iT i hi).trans (iv i hi)

end EF1FPO.V5TrialOutputRAM
