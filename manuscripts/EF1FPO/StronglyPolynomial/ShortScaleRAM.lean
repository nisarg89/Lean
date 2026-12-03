import EF1FPO.StronglyPolynomial.ShortTrialEnvelope
import EF1FPO.StronglyPolynomial.EllipsoidRAM

/-! Native public dyadic short-scale arithmetic. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
open OAI.Optimization.LinearProgramming RAM RAM.Callable EF1FPO.V5RamSize

namespace EF1FPO.V5ShortScaleRAM

abbrev Mem := Memory ℚ
abbrev Safe (W : ℕ) := V5ScalarEnvelope.Safe W
abbrev Eval (W : ℕ) := Block.Eval (Safe W)

def gridAt (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => (2*j+2)+(2*D+4)+D+3

def OnGrid {D : ℕ} (p : ℕ) (q : Fin D → ℚ) : Prop :=
  ∃ z : Fin D → ℤ, ∀ i, (2 : ℚ)^p * q i = (z i : ℚ)

def height (D j : ℕ) : ℕ := V5EllipsoidSqrtBounds.stateWidth D j
def capExp (D j p : ℕ) : ℕ := p + height D j
def scale (D j p : ℕ) : ℕ := 2 ^ capExp D j p
def bias (n D j p : ℕ) : ℕ := capExp D j p + 4 + Nat.clog 2 n
def outputPrec (D j p : ℕ) : ℕ := capExp D j p + 3
def width (D j p n : ℕ) : ℕ := 3 + 2 * max (capExp D j p) n

def inc (dst count : ℕ) : Block := Block.straight (List.replicate count (.incr dst dst))
def addIndex (dst lim count : ℕ) : Block := .forRange 90 lim (inc dst count)
def exponents : Block := .seq (.op (.addrConst 84 60))
  (.seq (addIndex 84 0 14) (.seq (addIndex 84 86 6) (addIndex 84 80 1)))

def mapCell : Block := Block.straight
  [.load 2 91, .mul 2 1 2, .store 92 2, .incr 91 91, .incr 92 92]
def mapCosts : Block := .seq (Block.straight [.addrCopy 91 6, .addrCopy 92 82]) (.forRange 93 0 mapCell)

def countN : Block := .seq (Block.straight [.const 3 0, .const 4 1]) (.forRange 90 76 (.op (.add 3 3 4)))
def logBody : Block := Block.straight [.add 4 4 4, .incr 28 28]
def controls : Block := .seq countN <| .seq (.op (.addrCopy 28 84)) <| .seq (inc 28 4) <|
  .seq (.loop (.scalarLT 4 3) logBody) <| .seq (.op (.addrCopy 30 84)) <|
  .seq (inc 30 3) (.op (.addrCopy 26 76))

def block : Block := .seq exponents <| .seq (V5EllipsoidRAM.pow2 1 90 80) <|
  .seq (V5EllipsoidRAM.pow2 64 90 84) (.seq mapCosts controls)
def fragment : Fragment := .ofBlock block

def cost (D j p n : ℕ) : ℕ := 25*D + 9*j + 8*p + 4*capExp D j p + 4*n + 4*Nat.clog 2 n + 32

def Outside (a d i : ℕ) : Prop := i < a ∨ a + d ≤ i
def IndexScratch (i : ℕ) : Prop := i = 26 ∨ i = 28 ∨ i = 30 ∨ i = 84 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93

def Entry {D : ℕ} (q : Fin D → ℚ) (m : Mem) (j p n : ℕ) : Prop :=
  m.index 0 = D ∧ m.index 86 = j ∧ m.index 80 = p ∧ m.index 76 = n ∧
  65 ≤ m.index 6 ∧ m.index 6 + D ≤ m.index 82 ∧ ∀ i, m.data (m.index 6+i.val) = q i

def CostPost {D : ℕ} (q : Fin D → ℚ) (m t : Mem) (p : ℕ) : Prop :=
  (∀ i, t.data (m.index 82+i.val) = (2 : ℚ)^p * q i) ∧
  (∀ i, i ≠ 2 → Outside (m.index 82) D i → t.data i = m.data i) ∧
  ∀ i, i ≠ 91 → i ≠ 92 → i ≠ 93 → t.index i = m.index i

def Output {D : ℕ} (z : Fin D → ℤ) (m t : Mem) (j p n : ℕ) : Prop :=
  (∀ i, t.data (m.index 82+i.val) = (z i : ℚ)) ∧
  t.data 64 = (scale D j p : ℚ) ∧ t.index 84 = capExp D j p ∧
  t.index 26 = n ∧ t.index 28 = bias n D j p ∧ t.index 30 = outputPrec D j p ∧
  (∀ i, i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 64 → Outside (m.index 82) D i → t.data i = m.data i) ∧
  ∀ i, ¬ IndexScratch i → t.index i = m.index i

open Block.Eval

private theorem index_over (m : Mem) (i a b : ℕ) :
    (m.putIndex i a).putIndex i b = m.putIndex i b := by
  cases m
  simp [Memory.putIndex, Function.update_idem]

private theorem index_self (m : Mem) (i : ℕ) : m.putIndex i (m.index i) = m := by
  cases m
  simp [Memory.putIndex, Function.update_eq_self]

private theorem index_comm (m : Mem) {i j : ℕ} (h : i ≠ j) (a b : ℕ) :
    (m.putIndex i a).putIndex j b = (m.putIndex j b).putIndex i a := by
  cases m
  simp [Memory.putIndex, Function.update_comm h]

private theorem data_over (m : Mem) (i : ℕ) (a b : ℚ) :
    (m.putData i a).putData i b = m.putData i b := by
  cases m
  simp [Memory.putData, Function.update_idem]

private theorem powH (p : ℕ) : Height p ((2 : ℚ)^p) := by
  simpa using (show Height 1 (2 : ℚ) by unfold Height; decide).pow p

private theorem natH {n x : ℕ} (h : x ≤ 2^n) : Height n (x : ℚ) := by
  exact ⟨by simpa using h, by simpa using Nat.one_le_pow n 2 (by decide)⟩

theorem sign_grid {α : Type*} {D : ℕ} (ask : (Fin D → ℚ) → Sum α (Fin D → ℤ)) (j : ℕ) :
    OnGrid (gridAt D j) (V5SignSearch.searchState ask j).2 := by
  cases j with
  | zero => exact ⟨fun _ => 0, by intro i; simp [gridAt, V5SignSearch.searchState]⟩
  | succ j =>
    let G := Lax109476Proofs.EllipsoidPrecision.gridDenominator (2*j+2) (2*D+4) D
    have hG : (0 : ℚ) < G := by
      exact_mod_cast Lax109476Proofs.EllipsoidPrecision.gridDenominator_pos (2*j+2) (2*D+4) D
    have hGc : (2 : ℚ) ^ gridAt D (j+1) = (G : ℚ) := by
      simp [G, gridAt, Lax109476Proofs.EllipsoidPrecision.gridDenominator]
    have hg (x : ℚ) : (2 : ℚ)^gridAt D (j+1) * Lax109476Proofs.RationalRounding.roundDown x G =
        (⌊x * G⌋ : ℤ) := by
      rw [hGc, Lax109476Proofs.RationalRounding.roundDown, mul_comm]
      exact div_mul_cancel₀ _ hG.ne'
    have generic (A : Matrix (Fin D) (Fin D) ℚ) (a c : Fin D → ℚ) :
        OnGrid (gridAt D (j+1)) (Lax109476Proofs.EllipsoidCenter.roundedCenter D A a c G) :=
      ⟨fun i => ⌊Lax109476Proofs.EllipsoidCenter.approximateCenter D A a c G i * G⌋, fun i => hg _⟩
    exact generic _ _ _

theorem exact_precisions {n D j p : ℕ} (hn : 0 < n) :
    bias n D j p = V5TrialDriver.biasBits n (scale D j p) ∧
      outputPrec D j p = V5TrialDriver.outputBits (scale D j p) := by
  let c := capExp D j p
  have two : 1 < (2 : ℕ) := by decide
  have shift (l : ℕ) : Nat.clog 2 (2^l * n) = l + Nat.clog 2 n := by
    apply le_antisymm
    · apply (Nat.clog_le_iff_le_pow two).mpr
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.le_pow_clog two _)
    · by_contra! h
      let z := Nat.clog 2 (2^l*n)
      have hb : 2^l*n ≤ 2^z := Nat.le_pow_clog two _
      by_cases hz : z < l
      · exact ((Nat.pow_lt_pow_right two hz).trans_le
          (Nat.le_mul_of_pos_right _ hn)).not_ge hb
      · have hsub : z-l < Nat.clog 2 n := by change z < l + _ at h; omega
        have ht : 2^l*2^(z-l) < 2^l*n := Nat.mul_lt_mul_of_pos_left ((Nat.lt_clog_iff_pow_lt two).mp hsub)
          (Nat.pow_pos (show 0 < (2 : ℕ) by decide))
        rw [← pow_add, show l+(z-l)=z by omega] at ht
        exact ht.not_ge hb
  constructor
  · change c + 4 + Nat.clog 2 n = Nat.clog 2 (16*n*2^c)
    have e : 16*n*2^c = 2^(c+4)*n := by rw [pow_add]; norm_num; ring
    rw [e, shift]
  · change c+3 = Nat.clog 2 (8*2^c)
    rw [show 8*2^c = 2^(c+3) by rw [pow_add]; norm_num; ring, Nat.clog_pow _ _ two]

theorem inc_correct {W dst s : ℕ} (m : Mem) (safe : Safe W m) :
    Eval W (inc dst s) m s (m.putIndex dst (m.index dst+s)) := by
  induction s generalizing m with
  | zero => simpa [inc, Block.straight, index_self] using (Block.Eval.skip safe)
  | succ l ih =>
    let u := m.putIndex dst (m.index dst+1)
    have hu : Safe W u := safe
    have hstep := op_incr m dst dst safe hu
    have hrest := ih u hu
    have h := hstep.seq hrest
    simpa [inc, Block.straight, List.replicate_succ, u, index_over, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm, Nat.succ_eq_add_one] using h

theorem addIndex_correct {W dst lim count n : ℕ} (m : Mem) (safe : Safe W m)
    (hd : dst ≠ 90) (hl : lim ≠ 90) (hnd : lim ≠ dst) (hn : m.index lim = n) :
    Eval W (addIndex dst lim count) m (n*(count+3)+2)
      ((m.putIndex dst (m.index dst+count*n)).putIndex 90 n) := by
  let s (j : ℕ) := (m.putIndex dst (m.index dst+count*j)).putIndex 90 j
  have hs (j : ℕ) : Safe W (s j) := safe
  have each (j : ℕ) (hj : j < n) : (.addrLT 90 lim : Cond).test (s j) = true ∧
      Eval W (.seq (inc dst count) (.op (.incr 90 90))) (s j) (count+1) (s (j+1)) := by
    refine ⟨by simpa [s, Cond.test, hl, hnd, hn] using hj, ?_⟩
    let u := (s j).putIndex dst ((s j).index dst+count)
    have hu : Safe W u := safe
    have r := (inc_correct (dst := dst) (s := count) (s j) (hs j)).seq (op_incr u 90 90 hu hu)
    have he : u.putIndex 90 (u.index 90+1) = s (j+1) := by
      have ep : m.index dst + count*j + count = m.index dst+count*(j+1) := by ring
      simp [u, s, hd, ← index_comm _ hd _ _, ep]
    exact he ▸ r
  have stop : (.addrLT 90 lim : Cond).test (s n) = false := by simp [s, Cond.test, hl, hnd, hn]
  have r := loop_fixed (safe := Safe W) s n (count+1) each stop (hs _)
  have hs0 : s 0 = m.putIndex 90 0 := by simp [s, index_self]
  have init := op_addrConst m 90 0 safe (show Safe W (m.putIndex 90 0) from safe)
  rw [hs0] at r
  have hcost : 1 + (n * (count+1+2)+1) = n*(count+3)+2 := by ring
  simpa only [addIndex, Block.forRange, hcost, s] using init.seq r

theorem exponents_correct {W D j p : ℕ} (m : Mem) (safe : Safe W m)
    (hD : m.index 0 = D) (hj : m.index 86 = j) (hp : m.index 80 = p) :
    ∃ t, Eval W exponents m (17*D+9*j+4*p+7) t ∧ t.index 84 = capExp D j p ∧
      t.data = m.data ∧ ∀ i, i ≠ 84 → i ≠ 90 → t.index i = m.index i := by
  let x := m.putIndex 84 60
  let y := (x.putIndex 84 (60+14*D)).putIndex 90 D
  let z := (y.putIndex 84 (60+14*D+6*j)).putIndex 90 j
  let t := (z.putIndex 84 (60+14*D+6*j+p)).putIndex 90 p
  have i₀ := op_addrConst m 84 60 safe (show Safe W x from safe)
  have i₁ : Eval W (addIndex 84 0 14) x (D*(14+3)+2) y := by
    simpa [y, x] using addIndex_correct (dst := 84) (lim := 0) (count := 14) x
      (show Safe W x from safe) (by decide) (by decide) (by decide) (by simpa [x] using hD)
  have i₂ : Eval W (addIndex 84 86 6) y (j*(6+3)+2) z := by
    simpa [z, y, x] using addIndex_correct (dst := 84) (lim := 86) (count := 6) y
      (show Safe W y from safe) (by decide) (by decide) (by decide) (by simpa [y,x] using hj)
  have i₃ : Eval W (addIndex 84 80 1) z (p*(1+3)+2) t := by
    simpa [t, z, y, x] using addIndex_correct (dst := 84) (lim := 80) (count := 1) z
      (show Safe W z from safe) (by decide) (by decide) (by decide) (by simpa [z,y,x] using hp)
  refine ⟨t, ?_, ?_, rfl, ?_⟩
  · unfold exponents
    convert i₀.seq (i₁.seq (i₂.seq i₃)) using 1
    omega
  · simp [t, capExp, height, V5EllipsoidSqrtBounds.stateWidth]; ring
  · intro i ha hb
    simp [t,z,y,x,ha,hb]

theorem map_correct {W D p S : ℕ} (q : Fin D → ℚ) (m : Mem) (safe : Safe W m)
    (hD : m.index 0 = D) (lo : 65 ≤ m.index 6) (sep : m.index 6 + D ≤ m.index 82)
    (scaleAt : m.data 1 = (2 : ℚ)^p) (source : ∀ i, m.data (m.index 6+i.val) = q i)
    (short : ∀ i, Height S (q i)) (wide : 3 + 2*(p+S) ≤ W) :
    ∃ t, Eval W mapCosts m (8*D+4) t ∧ CostPost q m t p := by
  let a := m.index 6
  let b := m.index 82
  let I (j : ℕ) (s : Mem) := Safe W s ∧ s.index 93 = j ∧ s.index 91 = a+j ∧ s.index 92 = b+j ∧
    (∀ i : Fin D, i.val < j → s.data (b+i.val) = (2 : ℚ)^p * q i) ∧
    (∀ i, i ≠ 2 → Outside b j i → s.data i = m.data i) ∧
    ∀ i, i ≠ 91 → i ≠ 92 → i ≠ 93 → s.index i = m.index i
  let f := m.putIndex 91 a
  let s₀ := f.putIndex 92 b
  have iset : Eval W (Block.straight [.addrCopy 91 6, .addrCopy 92 82]) m 2 s₀ :=
    (op_addrCopy m 91 6 safe (show Safe W f from safe)).seq
      ((op_addrCopy f 92 82 (show Safe W f from safe) (show Safe W s₀ from safe)).seq (.skip safe))
  have hi : I 0 (s₀.putIndex 93 0) := by
    refine ⟨safe, by simp, by simp [s₀,f], by simp [s₀], ?_, ?_, ?_⟩
    · intro i h; omega
    · intro _ _ _; rfl
    · intro i h1 h2 h3; simp [s₀,f,h1,h2,h3]
  have ih (j : ℕ) (s : Mem) (hs : I j s) : Safe W s ∧ s.index 93 = j ∧ s.index 0 = D :=
    ⟨hs.1, hs.2.1, (hs.2.2.2.2.2.2 _ (by decide) (by decide) (by decide)).trans hD⟩
  have one (j : ℕ) (hj : j < D) (s : Mem) (hs : I j s) :
      ∃ t, Eval W mapCell s 5 t ∧ I (j+1) (t.putIndex 93 (t.index 93+1)) := by
    obtain ⟨hs, i93, i91, i92, wr, df, idf⟩ := hs
    let i : Fin D := ⟨j,hj⟩
    have src : s.data (s.index 91) = q i := by
      rw [i91, df _ (by dsimp [a]; omega) (.inl (by dsimp [a,b] at sep ⊢; omega))]
      exact source i
    have gp : s.data 1 = (2 : ℚ)^p :=
      (df 1 (by decide) (.inl (by dsimp [a,b] at sep ⊢; omega))).trans scaleAt
    let x := s.putData 2 (q i)
    let val : ℚ := (2 : ℚ)^p * q i
    let y := x.putData 2 val
    let z := y.putData (b+j) val
    let f₁ := z.putIndex 91 (a+j+1)
    let t := f₁.putIndex 92 (b+j+1)
    have hx : Safe W x := hs.putData 2 (src ▸ hs (s.index 91))
    have hval : ratBits val ≤ W := (((powH p).mul (short i)).ratBits).trans wide
    have hy : Safe W y := hx.putData _ hval
    have hz : Safe W z := hy.putData _ hval
    have hload : Eval W (.op (.load 2 91)) s 1 x := by
      simpa only [x, src] using op_load s 2 91 hs (show Safe W (s.putData 2 (s.data (s.index 91))) by rw [src]; exact hx)
    have hmul : Eval W (.op (.mul 2 1 2)) x 1 y := by
      have eq : x.putData 2 (x.data 1*x.data 2) = y := by simp [x,y,gp,val]
      rw [← eq]; exact op_mul _ _ _ _ hx (eq.symm ▸ hy)
    have hstore : Eval W (.op (.store 92 2)) y 1 z := by
      have eq : y.putData (y.index 92) (y.data 2) = z := by simp [x,y,z,i92]
      rw [← eq]; exact op_store _ _ _ hy (eq.symm ▸ hz)
    have hi1 : Eval W (.op (.incr 91 91)) z 1 f₁ := by
      have eq : z.putIndex 91 (z.index 91+1) = f₁ := by simp [f₁,z,y,x,i91]
      rw [← eq]; exact op_incr _ _ _ hz hz
    have hi2 : Eval W (.op (.incr 92 92)) f₁ 1 t := by
      have eq : f₁.putIndex 92 (f₁.index 92+1) = t := by simp [t,f₁,z,y,x,i92]
      rw [← eq]; exact op_incr _ _ _ hz hz
    refine ⟨t,hload.seq (hmul.seq (hstore.seq (hi1.seq (hi2.seq (.skip hz))))),hz, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [t,f₁,z,y,x,i93]
    · simp [t,f₁,Nat.add_assoc]
    · simp [t,Nat.add_assoc]
    · intro r hr
      by_cases he : r.val = j
      · have eq : r = i := Fin.ext he
        subst r
        simp [t,f₁,z,val,i]
      · have hn : b+r.val ≠ b+j := by omega
        have hn2 : b+r.val ≠ 2 := by dsimp [a,b] at sep lo ⊢; omega
        change z.data (b+r.val) = _
        rw [show z.data (b+r.val) = s.data (b+r.val) by
          dsimp [z,y,x]; rw [Memory.putData_ne _ hn _, Memory.putData_ne _ hn2 _, Memory.putData_ne _ hn2 _]]
        exact wr r (by omega)
    · intro r h2 ho
      have hp : r ≠ b+j := by rcases ho with h | h <;> omega
      have hold : Outside b j r := by rcases ho with h | h; exact Or.inl h; exact Or.inr (by omega)
      simpa [t,f₁,z,y,x,h2,hp] using df r h2 hold
    · intro r h91 h92 h93
      simpa [t,f₁,z,y,x,h91,h92,h93] using idf r h91 h92 h93
  obtain ⟨t, hr, hout⟩ := forRange_invariant_exact (safe := Safe W) (body := mapCell)
    93 0 D 5 I s₀ safe hi ih one
  refine ⟨t, ?_, ?_⟩
  · unfold mapCosts
    convert iset.seq hr using 1
    omega
  · exact ⟨fun i => hout.2.2.2.2.1 i i.isLt, hout.2.2.2.2.2.1, hout.2.2.2.2.2.2⟩
theorem controls_correct {W n c : ℕ} (m : Mem) (safe : Safe W m)
    (hn : m.index 76 = n) (hc : m.index 84 = c) (wide : 3+2*n ≤ W) :
    ∃ t, Eval W controls m (4*n+4*Nat.clog 2 n+15) t ∧
      t.index 26 = n ∧ t.index 28 = c+4+Nat.clog 2 n ∧ t.index 30 = c+3 ∧
      (∀ i, i ≠ 3 → i ≠ 4 → t.data i = m.data i) ∧
      ∀ i, i ≠ 26 → i ≠ 28 → i ≠ 30 → i ≠ 90 → t.index i = m.index i := by
  let L := Nat.clog 2 n
  have two : 1 < (2 : ℕ) := by decide
  have hL : L ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have castSafe (j : ℕ) (hj : j ≤ n) : ratBits (j : ℚ) ≤ W :=
    (((natH (Nat.lt_two_pow_self (n := j)).le).mono hj).ratBits).trans wide
  have powSafe (j : ℕ) (hj : j ≤ n) : ratBits ((2 : ℚ)^j) ≤ W :=
    (((powH j).mono hj).ratBits).trans wide
  let a := m.putData 3 0
  let b := a.putData 4 1
  have ha : Safe W a := safe.putData _ (castSafe 0 (Nat.zero_le _))
  have hb : Safe W b := ha.putData _ (by simpa using powSafe 0 (Nat.zero_le _))
  have init : Eval W (Block.straight [.const 3 0, .const 4 1]) m 2 b :=
    (op_const m 3 0 safe ha).seq ((op_const a 4 1 ha hb).seq (.skip hb))
  let st (j : ℕ) := (b.putData 3 (j : ℚ)).putIndex 90 j
  have stSafe (j : ℕ) (hj : j ≤ n) : Safe W (st j) := (hb.putData _ (castSafe j hj)).putIndex _ _
  have each (j : ℕ) (hj : j < n) : (.addrLT 90 76 : Cond).test (st j) = true ∧
      Eval W (.seq (.op (.add 3 3 4)) (.op (.incr 90 90))) (st j) 2 (st (j+1)) := by
    refine ⟨by simpa [st,b,a,Cond.test,hn] using hj, ?_⟩
    let t := (b.putData 3 ((j+1 : ℕ) : ℚ)).putIndex 90 j
    have ht : Safe W t := (hb.putData _ (castSafe _ (Nat.succ_le_of_lt hj))).putIndex _ _
    have eq : (st j).putData 3 ((st j).data 3 + (st j).data 4) = t := by
      simp [st,t,b,a,Memory.putData,Memory.putIndex,Function.update_idem]
    have first : Eval W (.op (.add 3 3 4)) (st j) 1 t := by
      rw [← eq]; exact op_add _ _ _ _ (stSafe j hj.le) (eq.symm ▸ ht)
    have e₂ : t.putIndex 90 (t.index 90+1) = st (j+1) := by simp [st,t]
    have second : Eval W (.op (.incr 90 90)) t 1 (st (j+1)) := by
      rw [← e₂]; exact op_incr _ _ _ ht (e₂.symm ▸ stSafe _ (Nat.succ_le_of_lt hj))
    exact first.seq second
  have stop : (.addrLT 90 76 : Cond).test (st n) = false := by simp [st,b,a,Cond.test,hn]
  have countLoop := loop_fixed (safe := Safe W) st n 2 each stop (stSafe n le_rfl)
  have hst0 : st 0 = b.putIndex 90 0 := by simp [st,b,a,Memory.putData,Function.update_comm,Function.update_idem]
  rw [hst0] at countLoop
  have first : Eval W countN m (4*n+4) (st n) := by
    unfold countN Block.forRange
    have h := init.seq ((op_addrConst b 90 0 hb hb).seq countLoop)
    convert h using 1 <;> omega
  let c₀ := (st n).putIndex 28 c
  let c₁ := c₀.putIndex 28 (c+4)
  have hf : Safe W (st n) := first.safe_end
  have hcopy : Eval W (.op (.addrCopy 28 84)) (st n) 1 c₀ := by
    have ef : (st n).index 84 = c := by simp [st,b,a,hc]
    simpa only [c₀,ef] using op_addrCopy (st n) 28 84 hf hf
  have hplus : Eval W (inc 28 4) c₀ 4 c₁ := by
    simpa only [c₀,c₁,Memory.putIndex_same] using inc_correct (dst := 28) (s := 4) c₀ hf
  let st₂ (j : ℕ) := (c₁.putData 4 ((2 : ℚ)^j)).putIndex 28 (c+4+j)
  have hst₂ (j : ℕ) (hj : j ≤ L) : Safe W (st₂ j) :=
    ((show Safe W c₁ from hf).putData 4 (powSafe j (hj.trans hL))).putIndex 28 (c+4+j)
  have loopBody (j : ℕ) (hj : j < L) : (.scalarLT 4 3 : Cond).test (st₂ j) = true ∧
      Eval W logBody (st₂ j) 2 (st₂ (j+1)) := by
    have jn : (2 : ℕ)^j < n := (Nat.lt_clog_iff_pow_lt two).mp hj
    have jnq : (2 : ℚ)^j < (n : ℚ) := by exact_mod_cast jn
    refine ⟨by simp [st₂,c₁,c₀,st,Cond.test,jnq], ?_⟩
    let u := (c₁.putData 4 ((2 : ℚ)^(j+1))).putIndex 28 (c+4+j)
    have hu : Safe W u := ((show Safe W c₁ from hf).putData 4
      (powSafe (j+1) ((Nat.succ_le_of_lt hj).trans hL))).putIndex 28 (c+4+j)
    have eq : (st₂ j).putData 4 ((st₂ j).data 4+(st₂ j).data 4) = u := by
      simp [st₂,u,Memory.putData,Memory.putIndex,Function.update_idem,pow_succ]; ring
    have add : Eval W (.op (.add 4 4 4)) (st₂ j) 1 u := by
      rw [← eq]; exact op_add _ _ _ _ (hst₂ _ hj.le) (eq.symm ▸ hu)
    have ei : u.putIndex 28 (u.index 28+1) = st₂ (j+1) := by simp [u,st₂,Nat.add_assoc]
    have step : Eval W (.op (.incr 28 28)) u 1 (st₂ (j+1)) := by
      rw [← ei]; exact op_incr _ _ _ hu (ei.symm ▸ hst₂ _ (Nat.succ_le_of_lt hj))
    exact add.seq (step.seq (.skip (hst₂ _ (Nat.succ_le_of_lt hj))))
  have hnq : (n : ℚ) ≤ (2 : ℚ)^L := by exact_mod_cast Nat.le_pow_clog two n
  have endLoop : (.scalarLT 4 3 : Cond).test (st₂ L) = false := by
    simp [st₂,c₁,c₀,st,Cond.test,not_lt_of_ge hnq]
  have hloop := loop_fixed (safe := Safe W) st₂ L 2 loopBody endLoop (hst₂ L le_rfl)
  have es : st₂ 0 = c₁ := by
    simp [st₂,c₁,c₀,st,b,a,Memory.putData,Memory.putIndex,Function.update_comm,Function.update_idem]
  rw [es] at hloop
  let w := st₂ L
  let u := w.putIndex 30 c
  let v := u.putIndex 30 (c+3)
  let t := v.putIndex 26 n
  have hs : Safe W w := hloop.safe_end
  have rₖ : Eval W (.op (.addrCopy 30 84)) w 1 u := by
    have e : w.index 84 = c := by simp [w,st₂,c₁,c₀,st,b,a,hc]
    simpa only [u,e] using op_addrCopy w 30 84 hs hs
  have rₖ' : Eval W (inc 30 3) u 3 v := by simpa only [u,v,Memory.putIndex_same] using inc_correct (dst := 30) (s := 3) u hs
  have rₙ : Eval W (.op (.addrCopy 26 76)) v 1 t := by
    have e : v.index 76 = n := by simp [v,u,w,st₂,c₁,c₀,st,b,a,hn]
    simpa only [t,e] using op_addrCopy v 26 76 hs hs
  refine ⟨t, ?_, by simp [t], by simp [t,v,u,w,st₂,L], by simp [t,v], ?_, ?_⟩
  · unfold controls
    convert first.seq (hcopy.seq (hplus.seq (hloop.seq (rₖ.seq (rₖ'.seq rₙ))))) using 1
    change 4*n+4*L+15 = _
    omega
  · intro i h3 h4
    simp [t,v,u,w,st₂,c₁,c₀,st,b,a,h3,h4]
  · intro i h26 h28 h30 h90
    simp [t,v,u,w,st₂,c₁,c₀,st,b,a,h26,h28,h30,h90]
theorem abs_of_short {q : ℚ} {S : ℕ} (h : Height S q) : |q| ≤ (2 : ℚ)^S := by
  calc
    _ = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
      conv_lhs => rw [← q.num_div_den]
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg q.den : (0 : ℚ) ≤ (q.den : ℚ)),
        Nat.cast_natAbs, Int.cast_abs]
    _ ≤ (q.num.natAbs : ℚ) := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast q.den_pos)
    _ ≤ _ := by exact_mod_cast h.1

theorem block_correct {W D j p n : ℕ} (q : Fin D → ℚ) (m : Mem) (safe : Safe W m)
    (entry : Entry q m j p n) (grid : OnGrid p q) (short : ∀ i, Height (height D j) (q i))
    (wide : width D j p n ≤ W) :
    ∃ t z, Eval W block m (cost D j p n) t ∧ Output z m t j p n ∧
      (∀ i, (2 : ℚ)^p * q i = (z i : ℚ)) ∧ ∀ i, |(z i : ℝ)| ≤ (scale D j p : ℝ) := by
  let c := capExp D j p
  have hr : 3 + 2*c ≤ W := (Nat.add_le_add_left
    (Nat.mul_le_mul_left 2 (le_max_left c n)) 3).trans wide
  have ht : 3 + 2*n ≤ W := (Nat.add_le_add_left
    (Nat.mul_le_mul_left 2 (le_max_right c n)) 3).trans wide
  have hp : p ≤ c := Nat.le_add_right _ _
  obtain ⟨hD,hj,hpidx,hn,lo,sep,src⟩ := entry
  obtain ⟨z,hz⟩ := grid
  obtain ⟨a,ra,a84,ad,ai⟩ := exponents_correct m safe hD hj hpidx
  obtain ⟨b,rb,b1,bd,bi⟩ := V5EllipsoidRAM.pow2_correct 1 90 80 p W a ra.safe_end
    (by decide) ((ai 80 (by decide) (by decide)).trans hpidx) (by omega)
  have b84 : b.index 84 = c := (bi 84 (by decide)).trans a84
  obtain ⟨s,rs,s64,sd,si⟩ := V5EllipsoidRAM.pow2_correct 64 90 84 c W b rb.safe_end
    (by decide) b84 (by omega)
  have frameI (i : ℕ) (h₁ : i ≠ 84) (h₂ : i ≠ 90) : s.index i = m.index i :=
    (si i h₂).trans ((bi i h₂).trans (ai i h₁ h₂))
  have s6 := frameI 6 (by decide) (by decide)
  have s82 := frameI 82 (by decide) (by decide)
  have s0 := frameI 0 (by decide) (by decide)
  have frameD (i : ℕ) (h1 : i ≠ 1) (h64 : i ≠ 64) : s.data i = m.data i :=
    (sd i h64).trans ((bd i h1).trans (congrFun ad i))
  have ss (i : Fin D) : s.data (s.index 6+i.val) = q i := by
    rw [s6,frameD _ (by omega) (by omega)]
    exact src i
  obtain ⟨u,ru,umap,ud,ui⟩ := map_correct q s rs.safe_end (s0.trans hD) (s6.symm ▸ lo)
    (by simpa only [s6,s82] using sep) ((sd 1 (by decide)).trans b1) ss short hr
  have u76 : u.index 76 = n := (ui _ (by decide) (by decide) (by decide)).trans
    ((frameI _ (by decide) (by decide)).trans hn)
  have u84 : u.index 84 = c := (ui _ (by decide) (by decide) (by decide)).trans
    ((si _ (by decide)).trans b84)
  obtain ⟨t,rt,t26,t28,t30,td,ti⟩ := controls_correct u ru.safe_end u76 u84 ht
  have hout (i : Fin D) : t.data (m.index 82+i.val) = (z i : ℚ) := by
    have lo' : 65 ≤ m.index 82 := by omega
    rw [td _ (by omega) (by omega), ← s82, umap i, hz i]
  have hout64 : t.data 64 = (scale D j p : ℚ) := by
    rw [td 64 (by decide) (by decide), ud 64 (by decide) (.inl (by rw [s82]; omega))]
    simpa only [scale, Nat.cast_pow, Nat.cast_ofNat] using s64
  have hout84 : t.index 84 = c := (ti _ (by decide) (by decide) (by decide) (by decide)).trans u84
  refine ⟨t,z,?_,⟨hout,hout64,hout84,t26,t28,t30,?_,?_⟩,hz,?_⟩
  · unfold block cost
    have r := ra.seq (rb.seq (rs.seq (ru.seq rt)))
    convert r using 1
    change 25*D+9*j+8*p+4*c+4*n+4*Nat.clog 2 n+32 = _
    omega
  · intro i h1 h2 h3 h4 h64 hOut
    exact (td i h3 h4).trans ((ud i h2 (by simpa only [s82] using hOut)).trans (frameD i h1 h64))
  · intro i hi
    have hn : i ≠ 26 ∧ i ≠ 28 ∧ i ≠ 30 ∧ i ≠ 84 ∧ i ≠ 90 ∧ i ≠ 91 ∧ i ≠ 92 ∧ i ≠ 93 := by
      simpa only [IndexScratch, not_or] using hi
    obtain ⟨h26,h28,h30,h84,h90,h91,h92,h93⟩ := hn
    exact (ti i h26 h28 h30 h90).trans ((ui i h91 h92 h93).trans (frameI i h84 h90))
  · intro i
    have hmag : |(z i : ℚ)| ≤ (scale D j p : ℚ) := by
      rw [← hz i, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℚ)^p)]
      have h := mul_le_mul_of_nonneg_left (abs_of_short (short i)) (by positivity : 0 ≤ (2 : ℚ)^p)
      rw [← pow_add] at h
      simpa only [scale, capExp, Nat.cast_pow, Nat.cast_ofNat] using h
    exact_mod_cast hmag

theorem fixedAccess : Fragment.FixedAccess fragment := by
  unfold fragment
  infer_instance

theorem dimension_budget {D M N n j : ℕ} (hN : 0 < N) (hD : D ≤ N) (hM : M ≤ N) (hn : n ≤ N)
    (hj : j ≤ V5SignSearch.queryBudget D M) :
    width D j (gridAt D j) n ≤ V5ShortTrialEnvelope.budget N ∧
      cost D j (gridAt D j) n ≤ 131072 * N ^ 4 := by
  let h := height D j
  let p := gridAt D j
  let c := capExp D j p
  have hh : h ≤ 3200 * N ^ 4 :=
    (V5ShortTrialEnvelope.dimension_bounds hN hD hM (hj.trans (V5ShortTrialEnvelope.sign_horizon D M))).1
  have hp : p ≤ h := by cases j <;> simp [p,h,height,gridAt,V5EllipsoidSqrtBounds.stateWidth] <;> omega
  have hc : c ≤ 6400 * N ^ 4 := by dsimp only [c,capExp]; omega
  have hi : j ≤ h := by change j ≤ 60+6*j+14*D; omega
  have hn4 : N ≤ N ^ 4 := by simpa only [pow_one] using Nat.pow_le_pow_right hN (show 1≤4 by decide)
  have hn47 : N ^ 4 ≤ N ^ 7 := Nat.pow_le_pow_right hN (by decide)
  have one : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ hN
  have hl : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hm : max c n ≤ 6400 * N ^ 4 := max_le hc (by omega)
  constructor
  · change 3+2*max c n ≤ 4294967296*N^7
    omega
  · change 25*D+9*j+8*p+4*c+4*n+4*Nat.clog 2 n+32 ≤ 131072*N^4
    omega

theorem run_sign_center {α : Type*} {D M N n j W : ℕ} (hN : 0 < N) (hD : 2 ≤ D)
    (hDN : D ≤ N) (hMN : M ≤ N) (hn : 0 < n) (hnN : n ≤ N)
    (r : Fin D → ℚ) (ask : (Fin D → ℚ) → Sum α (Fin D → ℤ))
    (hask : ∀ q a, ask q = .inr a → V5SignSearch.Failed r M q a)
    (hj : j ≤ V5SignSearch.queryBudget D M) (m : Mem) (safe : Safe W m)
    (entry : Entry (V5SignSearch.searchState ask j).2 m j (gridAt D j) n)
    (wide : V5ShortTrialEnvelope.budget N ≤ W) :
    ∃ t z, fragment.Run (fun x => ratBits x ≤ W) m (131072 * N ^ 4) t ∧
      Output z m t j (gridAt D j) n ∧
      (∀ i, (2 : ℚ)^(gridAt D j) * (V5SignSearch.searchState ask j).2 i = (z i : ℚ)) ∧
      (∀ i, |(z i : ℝ)| ≤ (scale D j (gridAt D j) : ℝ)) ∧
      0 < (scale D j (gridAt D j) : ℝ) ∧
      (n : ℝ) * (2 * (scale D j (gridAt D j) : ℝ) * precisionError (t.index 28)) ≤ 1/8 ∧
      (scale D j (gridAt D j) : ℝ) * precisionError (t.index 30) ≤ 1/8 ∧
      t.index 28 = V5TrialDriver.biasBits n (scale D j (gridAt D j)) ∧
      t.index 30 = V5TrialDriver.outputBits (scale D j (gridAt D j)) := by
  let p := gridAt D j
  let C := scale D j p
  have short (i : Fin D) : Height (height D j) ((V5SignSearch.searchState ask j).2 i) :=
    V5EllipsoidSqrtBounds.of_size ((V5ShortTrialEnvelope.sign_sizes hD r ask hask j).2 i)
  obtain ⟨hw,hcost⟩ := dimension_budget hN hDN hMN hnN hj
  obtain ⟨t,z,run,hout,hz,habs⟩ := block_correct _ m safe entry (sign_grid ask j) short (hw.trans wide)
  obtain ⟨hB,hK⟩ := exact_precisions (D := D) (j := j) (p := p) hn
  have hb : t.index 28 = V5TrialDriver.biasBits n C := hout.2.2.2.2.1.trans hB
  have hk : t.index 30 = V5TrialDriver.outputBits C := hout.2.2.2.2.2.1.trans hK
  have Cpos : 0 < (C : ℝ) := by unfold C scale; positivity
  obtain ⟨eb,ek⟩ := V5TrialDriver.parameter_bounds n C
  exact ⟨t,z,(Fragment.Run.ofBlock run).mono hcost,hout,hz,habs,Cpos,
    hb.symm ▸ eb, hk.symm ▸ ek,hb,hk⟩

end EF1FPO.V5ShortScaleRAM
