import OAI.Optimization.LinearProgramming.RAM.Array
import EF1FPO.StronglyPolynomial.RamSize
import EF1FPO.StronglyPolynomial.EllipsoidRAM

/-! The row-major scalar RAM implementation of the rounded ellipsoid step. The input
arrays stay in place. In address registers 3–8, the caller supplies bases for
`A`, `a`, `u`, `c`, `C`, and `S`. Address register 0 holds the dimension.
Registers 1 and 6 of the scalar bank hold the floor bracket and grid powers,
and registers 7–11 hold α, β, γ, ρ, δ. Norm and coefficient preparation are
separate. The code rounds the center directly. It rounds the shape before
adding the diagonal allowance and multiplying by ρ. -/

open OAI.Optimization.LinearProgramming.RAM
open EF1FPO.V5RamSize
open scoped BigOperators
namespace EF1FPO.V5EllipsoidMatrix

structure Layout where
  A : ℕ
  a : ℕ
  u : ℕ
  c : ℕ
  C : ℕ
  S : ℕ

def Layout.Valid (L : Layout) (n : ℕ) : Prop :=
  24 ≤ L.A ∧ L.A + n*n ≤ L.a ∧ L.a+n ≤ L.u ∧ L.u+n ≤ L.c ∧
    L.c+n ≤ L.C ∧ L.C+n ≤ L.S

def InputIndex (i : ℕ) : Prop := i = 0 ∨ (3 ≤ i ∧ i ≤ 8) ∨ i = 14

def Layout.At (L : Layout) (n b : ℕ) (m : Memory ℚ) : Prop :=
  m.index 0 = n ∧ m.index 3 = L.A ∧ m.index 4 = L.a ∧ m.index 5 = L.u ∧
    m.index 6 = L.c ∧ m.index 7 = L.C ∧ m.index 8 = L.S ∧ m.index 14 = b+1

def Frame (m t : Memory ℚ) (dst p : ℕ) : Prop :=
  ∀ i, (i = 1 ∨ (6 ≤ i ∧ i ≤ 11) ∨ (24 ≤ i ∧ (i < dst ∨ dst+p ≤ i))) →
    t.data i = m.data i

def IndexFrame (m t : Memory ℚ) : Prop := ∀ i, InputIndex i → t.index i = m.index i

def dotPrefix (n : ℕ) (L : Layout) (m : Memory ℚ) (i p : ℕ) : ℚ :=
  ∑ j ∈ Finset.range p, m.data (L.A+i*n+j) * m.data (L.a+j)

def rnd (e : ℕ) (x : ℚ) : ℚ := (⌊x * (2 : ℚ)^e⌋ : ℚ) / (2 : ℚ)^e

def centerValue (e : ℕ) (L : Layout) (m : Memory ℚ) (i : ℕ) : ℚ :=
  rnd e (m.data (L.c+i) - m.data 9 * m.data (L.u+i))

def shapeValue (n e : ℕ) (L : Layout) (m : Memory ℚ) (i j : ℕ) : ℚ :=
  m.data 10 * (rnd e (m.data 7 * (m.data (L.A+i*n+j) -
    m.data 8 * (m.data (L.u+i) * m.data (L.u+j)))) + if i = j then m.data 11 else 0)

/-- `h` is the input height, including the five precomputed coefficients. -/
def formHeight (n h : ℕ) : ℕ := n*(2*h+1)
def rawHeight (n h : ℕ) : ℕ := 2*formHeight n h + 3*h+1
def width (n h b e : ℕ) : ℕ := 10*(rawHeight n h+b+e+1)
abbrev Safe (W : ℕ) := Memory.AllData (fun q : ℚ => ratBits q ≤ W)

def rowDot : Block :=
  .seq (Block.straight [.addrCopy 20 9, .addrCopy 21 4, .addrCopy 23 0])
    (.seq Dense.dotBlock (Block.straight [.addrCopy 9 20, .store 11 20, .incr 11 11]))

def matVec : Block :=
  .seq (Block.straight [.addrCopy 9 3, .addrCopy 11 5]) (.forRange 1 0 rowDot)

def centerCell : Block :=
  .seq (Block.straight [.load 0 12, .load 12 13, .mul 12 9 12, .sub 0 0 12])
    (.seq (V5EllipsoidRAM.roundDown 0 15 14)
      (Block.straight [.store 11 3, .incr 11 11, .incr 12 12, .incr 13 13]))

def centerUpdate : Block :=
  .seq (Block.straight [.addrCopy 11 7, .addrCopy 12 6, .addrCopy 13 5])
    (.forRange 1 0 centerCell)

def diagonal : Block :=
  .branch (.addrLT 1 2) (Block.straight [.const 13 0, .copy 13 13])
    (.branch (.addrLT 2 1) (.op (.const 13 0)) (Block.straight [.copy 13 11, .copy 13 13]))

def shapeCell : Block :=
  .seq (Block.straight [.load 12 13, .load 13 10, .mul 12 12 13, .mul 12 8 12,
      .load 0 9, .sub 0 0 12, .mul 0 7 0])
    (.seq (V5EllipsoidRAM.roundDown 0 15 14) (.seq diagonal
      (Block.straight [.add 3 3 13, .mul 3 10 3, .store 11 3, .incr 9 9, .incr 10 10, .incr 11 11])))

def shapeRow : Block :=
  .seq (.op (.addrCopy 10 5)) (.seq (.forRange 2 0 shapeCell) (.op (.incr 13 13)))

def shapeUpdate : Block :=
  .seq (Block.straight [.addrCopy 9 3, .addrCopy 11 8, .addrCopy 13 5])
    (.forRange 1 0 shapeRow)

def update : Block := .seq matVec (.seq centerUpdate shapeUpdate)

def matVecCost (n : ℕ) := n*(9*n+12)+4
def centerCost (n b : ℕ) := n*(7*(b+1)+19)+5
def shapeCost (n b : ℕ) := n*(n*(7*(b+1)+28)+7)+5

def OldShort (h : ℕ) (L : Layout) (n : ℕ) (m : Memory ℚ) : Prop :=
  (∀ i<n, ∀ j<n, Height h (m.data (L.A+i*n+j))) ∧
  (∀ i<n, Height h (m.data (L.a+i))) ∧ (∀ i<n, Height h (m.data (L.c+i))) ∧
  (∀ i, 7 ≤ i → i ≤ 11 → Height h (m.data i))

def FormShort (n h : ℕ) (L : Layout) (m : Memory ℚ) : Prop :=
  ∀ i<n, Height (formHeight n h) (m.data (L.u+i))

def GridAt (b e : ℕ) (m : Memory ℚ) : Prop :=
  m.data 1 = (2 : ℚ)^b ∧ m.data 6 = (2 : ℚ)^e

open Block.Eval

private theorem zeroHeight : Height 0 (0 : ℚ) := by simp [Height]

private theorem shortPrefix (n h : ℕ) (L : Layout) (m : Memory ℚ)
    (short : OldShort h L n m) {i : ℕ} (hi : i<n) (p : ℕ) (hp : p≤n) :
    Height (formHeight p h) (dotPrefix n L m i p) := by
  induction p with
  | zero => simpa [formHeight, dotPrefix] using zeroHeight
  | succ p ih =>
    rw [dotPrefix, Finset.sum_range_succ, ← dotPrefix]
    convert (ih (by omega)).add ((short.1 i hi p (by omega)).mul (short.2.1 p (by omega))) using 1
    simp [formHeight, Nat.succ_mul, Nat.add_assoc]

private theorem flat_lt {n i j : ℕ} (hi : i<n) (hj : j<n) : i*n+j<n*n := by
  have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at h
  omega

private theorem formRaw_le (n h : ℕ) : formHeight n h ≤ rawHeight n h := by
  unfold rawHeight; omega

private theorem small {n h b e H : ℕ} {q : ℚ} (hq : Height H q)
    (he : H ≤ rawHeight n h + b + e + 1) : ratBits q ≤ width n h b e := by
  have := hq.ratBits
  unfold width
  omega

private theorem oldSmall {n h b e : ℕ} {q : ℚ} (hq : Height h q) :
    ratBits q ≤ width n h b e :=
  small hq (by unfold rawHeight; omega)

private theorem formSmall {n h b e : ℕ} {q : ℚ} (hq : Height (formHeight n h) q) :
    ratBits q ≤ width n h b e :=
  small hq (by have := formRaw_le n h; omega)

private theorem Frame.coeff {m t : Memory ℚ} {dst p i : ℕ} (f : Frame m t dst p)
    (lo : 7 ≤ i) (hi : i≤11) : t.data i = m.data i := f i (Or.inr (Or.inl ⟨by omega, hi⟩))

private theorem Frame.before {m t : Memory ℚ} {dst p i : ℕ} (f : Frame m t dst p)
    (lo : 24 ≤ i) (hi : i<dst) : t.data i = m.data i := f i (Or.inr (Or.inr ⟨lo, Or.inl hi⟩))

private theorem Frame.next {m s t : Memory ℚ} {dst p : ℕ} (_lo : 24≤dst)
    (h : Frame m s dst p) (hstep : Frame s t (dst+p) 1) : Frame m t dst (p+1) := by
  intro i hi
  rcases hi with h1 | h2 | ⟨h3,h4⟩
  · exact (hstep i (.inl h1)).trans (h i (.inl h1))
  · exact (hstep i (.inr (.inl h2))).trans (h i (.inr (.inl h2)))
  · have hs : i < dst+p ∨ (dst+p)+1 ≤ i := by omega
    have hm : i < dst ∨ dst+p ≤ i := by omega
    exact (hstep i (.inr (.inr ⟨h3,hs⟩))).trans (h i (.inr (.inr ⟨h3,hm⟩)))

private theorem Layout.At.of_indexFrame {L : Layout} {n b : ℕ} {m t : Memory ℚ}
    (entry : L.At n b m) (hf : IndexFrame m t) : L.At n b t := by
  obtain ⟨h0,h3,h4,h5,h6,h7,h8,h14⟩ := entry
  exact ⟨(hf 0 (by unfold InputIndex; decide)).trans h0, (hf 3 (by unfold InputIndex; decide)).trans h3,
    (hf 4 (by unfold InputIndex; decide)).trans h4, (hf 5 (by unfold InputIndex; decide)).trans h5,
    (hf 6 (by unfold InputIndex; decide)).trans h6, (hf 7 (by unfold InputIndex; decide)).trans h7,
    (hf 8 (by unfold InputIndex; decide)).trans h8, (hf 14 (by unfold InputIndex; decide)).trans h14⟩

private theorem IndexFrame.step {m s t : Memory ℚ} (h₁ : IndexFrame m s)
    (h₂ : IndexFrame s t) : IndexFrame m t := fun i hi => (h₂ i hi).trans (h₁ i hi)

private theorem Layout.Valid.low_u {L : Layout} {n : ℕ} (h : L.Valid n) : 24 ≤ L.u := by
  rcases h with ⟨h1,h2,h3,_⟩; omega

private theorem Layout.Valid.low_C {L : Layout} {n : ℕ} (h : L.Valid n) : 24 ≤ L.C := by
  rcases h with ⟨h1,h2,h3,h4,h5,_⟩; omega

private theorem Layout.Valid.low_S {L : Layout} {n : ℕ} (h : L.Valid n) : 24 ≤ L.S := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6⟩; omega

private theorem Frame.oldShort {h n p dst : ℕ} {L : Layout} {m t : Memory ℚ}
    (v : L.Valid n) (before : L.c+n≤dst) (f : Frame m t dst p) (short : OldShort h L n m) :
    OldShort h L n t := by
  rcases v with ⟨h1,h2,h3,h4,h5,h6⟩
  refine ⟨fun i hi j hj => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi hj => ?_⟩
  · have := flat_lt hi hj
    rw [f.before (by omega) (by omega)]; exact short.1 i hi j hj
  · rw [f.before (by omega) (by omega)]; exact short.2.1 i hi
  · rw [f.before (by omega) (by omega)]; exact short.2.2.1 i hi
  · rw [f.coeff hi hj]; exact short.2.2.2 i hi hj

private theorem Frame.grid {b e p dst : ℕ} {m t : Memory ℚ} (f : Frame m t dst p)
    (g : GridAt b e m) : GridAt b e t :=
  ⟨(f 1 (Or.inl rfl)).trans g.1, (f 6 (Or.inr (Or.inl ⟨le_rfl, by decide⟩))).trans g.2⟩

private theorem Frame.formShort {h n p dst : ℕ} {L : Layout} {m t : Memory ℚ}
    (v : L.Valid n) (before : L.u+n≤dst) (f : Frame m t dst p) (short : FormShort n h L m) :
    FormShort n h L t := by
  intro i hi
  have := v.low_u
  rw [f.before (by omega) (by omega)]
  exact short i hi

private theorem rowDot_correct (n h b e : ℕ) (L : Layout) (m s : Memory ℚ) (i : ℕ)
    (v : L.Valid n) (hi : i<n) (entry : L.At n b s) (hs : Safe (width n h b e) s)
    (short : OldShort h L n m) (frame : Frame m s L.u i)
    (ptrA : s.index 9 = L.A+i*n) (ptrU : s.index 11 = L.u+i) :
    ∃ t, Block.Eval (Safe (width n h b e)) rowDot s (9*n+9) t ∧
      Frame s t (L.u+i) 1 ∧ IndexFrame s t ∧ t.index 1 = s.index 1 ∧
      t.index 9 = L.A+(i+1)*n ∧ t.index 11 = L.u+(i+1) ∧
      t.data (L.u+i) = dotPrefix n L m i n := by
  let W := width n h b e
  let P := fun q : ℚ => ratBits q ≤ W
  obtain ⟨hn,hA,ha,hu,hc,hC,hS,hb⟩ := entry
  rcases v with ⟨vA,va,vu,vc,vC,vS⟩
  let s₁ := s.putIndex 20 (s.index 9)
  let s₂ := s₁.putIndex 21 (s.index 4)
  let s₃ := s₂.putIndex 23 (s.index 0)
  have e₀ : Block.Eval (Safe W) (Block.straight [.addrCopy 20 9, .addrCopy 21 4, .addrCopy 23 0]) s 3 s₃ := by
    exact (op_addrCopy s 20 9 hs hs).seq ((op_addrCopy s₁ 21 4 hs hs).seq
      ((op_addrCopy s₂ 23 0 hs hs).seq (.skip hs)))
  have ht (j : ℕ) (hj : j<n) : Dense.dotTerm s₃ j =
      m.data (L.A+i*n+j) * m.data (L.a+j) := by
    have hf := flat_lt hi hj
    simp only [Dense.dotTerm, s₃,s₂,s₁, Memory.putIndex_data]
    have h20 : s₃.index 20 = L.A+i*n := by simp [s₃,s₂,s₁,ptrA]
    have h21 : s₃.index 21 = L.a := by simp [s₃,s₂,s₁,ha]
    rw [h20,h21, frame.before (by omega) (by omega), frame.before (by omega) (by omega)]
  have hp (j : ℕ) (hj : j≤n) : Dense.dotPrefix s₃ j = dotPrefix n L m i j := by
    apply Finset.sum_congr rfl
    intro k hk
    exact ht k ((Finset.mem_range.mp hk).trans_le hj)
  obtain ⟨z, hz, dz⟩ := Dense.dotBlock_correct P s₃ n hs
    (by simp [s₃,s₂,s₁,ptrA]; omega) (by simp [s₃,s₂,s₁,ha]; omega)
    (by simp [s₃,s₂,s₁,hn]) (fun j hj => by
      change ratBits (Dense.dotTerm s₃ j) ≤ W
      rw [ht j hj]
      exact small ((short.1 i hi j hj).mul (short.2.1 j hj)) (by unfold rawHeight; omega))
    (fun j hj => by
      change ratBits (Dense.dotPrefix s₃ j) ≤ W
      rw [hp j hj]
      exact formSmall ((shortPrefix n h L m short hi j hj).mono
        (Nat.mul_le_mul_right _ hj)))
  have hzu : z.index 11 = L.u+i := by rw [dz.indexFrame 11 (by decide)]; simp [s₃,s₂,s₁,ptrU]
  have hzsum : z.data 20 = dotPrefix n L m i n := dz.sum.trans (hp n le_rfl)
  have hzA : z.index 20 = L.A+(i+1)*n := by
    rw [dz.left]; simp [s₃,s₂,s₁,ptrA, Nat.succ_mul, Nat.add_assoc]
  let z₁ := z.putIndex 9 (z.index 20)
  let z₂ := z₁.putData (L.u+i) (z₁.data 20)
  let t := z₂.putIndex 11 (z₂.index 11+1)
  have hz₂ : Safe W z₂ := hz.safe_end.putData _ (hz.safe_end 20)
  have et : Block.Eval (Safe W) (Block.straight [.addrCopy 9 20, .store 11 20, .incr 11 11]) z 3 t := by
    have hstore : z₁.index 11 = L.u+i := by simp [z₁,hzu]
    have estore : Block.Eval (Safe W) (.op (.store 11 20)) z₁ 1 z₂ := by
      have hstart : Safe W z₁ := hz.safe_end
      change Block.Eval (Safe W) (.op (.store 11 20)) z₁ 1
        (z₁.putData (L.u+i) (z₁.data 20))
      rw [← hstore]
      exact op_store z₁ 11 20 hstart (hstart.putData _ (hstart 20))
    exact (op_addrCopy z 9 20 hz.safe_end hz.safe_end).seq
      (estore.seq ((op_incr z₂ 11 11 hz₂ hz₂).seq (.skip hz₂)))
  refine ⟨t, ?_, ?_, ?_, ?_, by simp [t,z₂,z₁,hzA], by simp [t,z₂,z₁,hzu,Nat.add_assoc],
    by simp [t,z₂,z₁,hzsum]⟩
  · unfold rowDot
    rw [show 9*n+9 = 3+((9*n+3)+3) by omega]
    exact e₀.seq (hz.seq et)
  · intro k hk
    have hne : k≠L.u+i := by rcases hk with h | h | ⟨_,h⟩ <;> omega
    have hh : k<20 ∨ 23<k := by rcases hk with h | h | ⟨h,_⟩ <;> omega
    simpa [t,z₂,z₁,s₃,s₂,s₁,hne] using dz.dataFrame k hh
  · intro k hk
    have hh : k<20 ∨ 22<k := by unfold InputIndex at hk; omega
    have hne : k≠9 ∧ k≠11 ∧ k≠23 ∧ k≠21 ∧ k≠20 := by unfold InputIndex at hk; omega
    obtain ⟨h9,h11,h23,h21,h20⟩ := hne
    simpa [t,z₂,z₁,s₃,s₂,s₁,h9,h11,h23,h21,h20] using dz.indexFrame k hh
  · rw [show t.index 1 = z.index 1 by simp [t,z₂,z₁], dz.indexFrame 1 (by decide)]
    simp [s₃,s₂,s₁]

theorem matVec_correct (n h b e : ℕ) (L : Layout) (m : Memory ℚ)
    (valid : L.Valid n) (entry : L.At n b m) (safe : Safe (width n h b e) m)
    (short : OldShort h L n m) :
    ∃ t, Block.Eval (Safe (width n h b e)) matVec m (matVecCost n) t ∧
      Frame m t L.u n ∧ IndexFrame m t ∧ FormShort n h L t ∧
      ∀ i<n, t.data (L.u+i) = dotPrefix n L m i n := by
  let W := width n h b e
  let s := (m.putIndex 9 (m.index 3)).putIndex 11 (m.index 5)
  have he : Block.Eval (Safe W) (Block.straight [.addrCopy 9 3, .addrCopy 11 5]) m 2 s :=
    (op_addrCopy m 9 3 safe safe).seq ((op_addrCopy (m.putIndex 9 (m.index 3)) 11 5 safe safe).seq (.skip safe))
  let I (p : ℕ) (t : Memory ℚ) := Safe W t ∧ t.index 1=p ∧
    t.index 9=L.A+p*n ∧ t.index 11=L.u+p ∧ Frame m t L.u p ∧ IndexFrame m t ∧
    ∀ i<p, t.data (L.u+i) = dotPrefix n L m i n
  have hi : I 0 (s.putIndex 1 0) := by
    refine ⟨safe, by simp, by simp [s,entry.2.1], by simp [s,entry.2.2.2.1],
      fun _ _ => rfl, ?_, by simp⟩
    intro j hj
    have hn : j≠1 ∧ j≠9 ∧ j≠11 := by unfold InputIndex at hj; omega
    obtain ⟨h1,h9,h11⟩ := hn
    simp [s,h1,h9,h11]
  obtain ⟨t, et, _, _, _, _, hf, hif, hout⟩ := forRange_invariant_exact (body := rowDot)
    1 0 n (9*n+9) I s safe hi
    (fun _ _ hs => ⟨hs.1,hs.2.1,(entry.of_indexFrame hs.2.2.2.2.2.1).1⟩) (by
      intro p hp u ⟨hs,hi,hA,hu,hf,hif,hout⟩
      obtain ⟨z, ez, zf,zif,zi,zA,zu,zout⟩ := rowDot_correct n h b e L m u p
        valid hp (entry.of_indexFrame hif) hs short hf hA hu
      refine ⟨z, ez, ez.safe_end, by simp [zi,hi], by simpa using zA, by simpa using zu,
        hf.next valid.low_u zf, ?_, ?_⟩
      · intro j hj
        have hn : j≠1 := by unfold InputIndex at hj; omega
        simpa [hn] using (hif.step zif j hj)
      · intro i hi'
        change z.data (L.u+i) = _
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi') with rfl | hi'
        · exact zout
        · rw [zf.before (by have := valid.low_u; omega) (by omega)]
          exact hout i hi')
  refine ⟨t, ?_, hf, hif, fun i hi => by rw [hout i hi]; exact shortPrefix n h L m short hi n le_rfl, hout⟩
  unfold matVec matVecCost
  rw [show n*(9*n+12)+4 = 2+(n*(9*n+9+3)+2) by ring]
  exact he.seq et

private theorem heightAbs {H : ℕ} {q : ℚ} (hq : Height H q) : |q| ≤ (2 : ℚ)^H := by
  have hd : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have hn : |(q.num : ℚ)| ≤ (2 : ℚ)^H := by
    have h : (q.num.natAbs : ℚ) ≤ (2 : ℚ)^H := by exact_mod_cast hq.1
    simpa only [Nat.cast_natAbs, Int.cast_abs] using h
  have he : |q| = |(q.num : ℚ)| / q.den := by
    nth_rw 1 [← Rat.num_div_den q]
    simp only [abs_div, abs_of_nonneg (show (0 : ℚ) ≤ (q.den : ℚ) from Nat.cast_nonneg _)]
  rw [he]
  exact (div_le_self (abs_nonneg _) hd).trans hn

private theorem round_correct (n h b e : ℕ) (s : Memory ℚ)
    (hs : Safe (width n h b e) s) (hx : Height (rawHeight n h) (s.data 0))
    (hg : GridAt b e s) (hl : s.index 14=b+1) (precision : rawHeight n h+e < b) :
    ∃ z, Block.Eval (Safe (width n h b e)) (V5EllipsoidRAM.roundDown 0 15 14) s
        (7*(b+1)+8) z ∧
      z.data 3 = rnd e (s.data 0) ∧ Height b (z.data 3) ∧
      (∀ j, j=1 ∨ 5<j → z.data j = s.data j) ∧
      ∀ j, j≠15 → z.index j = s.index j := by
  let q := s.data 0 * (2 : ℚ)^e
  have hm : |q| < (2 : ℚ)^b := by
    calc
      |q| ≤ (2 : ℚ)^(rawHeight n h+e) := by
        dsimp only [q]
        rw [abs_mul, pow_add]; simp only [abs_of_nonneg (by positivity : (0 : ℚ) ≤ 2^e)]
        exact mul_le_mul_of_nonneg_right (heightAbs hx) (by positivity)
      _ < _ := pow_lt_pow_right₀ (by norm_num) precision
  have hb₀ : -(2 : ℚ)^b ≤ q := (abs_lt.mp hm).1.le
  have hb₁ : q < (2 : ℚ)^b := (abs_lt.mp hm).2
  have hlog : (s.data 0).den.log2 ≤ rawHeight n h := by
    have hh := Nat.log_mono_right (b := 2) hx.2
    simpa only [← Nat.log2_eq_log_two, Nat.log2_two_pow] using hh
  obtain ⟨z,ez,hz,hdf,hif⟩ := V5EllipsoidRAM.roundDown_correct 0 15 14 b e (width n h b e)
    s hs (by decide) hl hg.1 hg.2 (by simpa [hg.2,q] using hb₀) (by simpa [hg.2,q] using hb₁)
    (by rw [max_le_iff]; unfold width; omega)
  refine ⟨z,ez,hz,?_,?_,hif⟩
  · have hn₀ : -((2 : ℤ)^b) ≤ ⌊q⌋ := Int.le_floor.mpr (by exact_mod_cast hb₀)
    have hn₁ : ⌊q⌋ ≤ (2 : ℤ)^b := (Int.floor_lt.mpr (by exact_mod_cast hb₁)).le
    have hn : ⌊q⌋.natAbs ≤ 2^b := by
      have hh := abs_le.mpr ⟨hn₀,hn₁⟩
      exact_mod_cast (show (⌊q⌋.natAbs : ℤ) ≤ ((2^b : ℕ) : ℤ) by simpa using hh)
    have hd : 2^e ≤ (2^b : ℕ) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [hz]
    change Height b ((⌊q⌋ : ℚ) / (2 : ℚ)^e)
    rw [show (2 : ℚ)^e = ((2^e : ℕ) : ℚ) by simp, ← Int.cast_natCast, ← Rat.divInt_eq_div, Rat.divInt_ofNat]
    exact height_mkRat hn hd
  · intro j hj; apply hdf; omega

private theorem centerCell_correct (n h b e : ℕ) (L : Layout) (s : Memory ℚ) (i : ℕ)
    (v : L.Valid n) (hi : i<n) (entry : L.At n b s) (hs : Safe (width n h b e) s)
    (short : OldShort h L n s) (form : FormShort n h L s) (grid : GridAt b e s)
    (precision : rawHeight n h+e<b) (po : s.index 11=L.C+i)
    (pc : s.index 12=L.c+i) (pu : s.index 13=L.u+i) :
    ∃ t, Block.Eval (Safe (width n h b e)) centerCell s (7*(b+1)+16) t ∧
      Frame s t (L.C+i) 1 ∧ IndexFrame s t ∧ t.index 1=s.index 1 ∧
      t.index 11=L.C+(i+1) ∧ t.index 12=L.c+(i+1) ∧ t.index 13=L.u+(i+1) ∧
      t.data (L.C+i)=centerValue e L s i := by
  let W := width n h b e
  let c := s.data (L.c+i)
  let u := s.data (L.u+i)
  let y := s.data 9 * u
  let x := c-y
  let s₁ := s.putData 0 c
  let s₂ := s₁.putData 12 u
  let s₃ := s₂.putData 12 y
  let s₄ := s₃.putData 0 x
  have hu : L.u+i≠0 := by have := v.low_u; omega
  have hy : Height (h+formHeight n h) y := (short.2.2.2 9 (by decide) (by decide)).mul (form i hi)
  have hx : Height (rawHeight n h) x := ((short.2.2.1 i hi).sub hy).mono (by unfold rawHeight; omega)
  have h₁ : Safe W s₁ := hs.putData _ (hs _)
  have h₂ : Safe W s₂ := h₁.putData _ (hs _)
  have h₃ : Safe W s₃ := h₂.putData _ (small hy (by unfold rawHeight; omega))
  have h₄ : Safe W s₄ := h₃.putData _ (small hx (by omega))
  have e₁ : Block.Eval (Safe W) (.op (.load 0 12)) s 1 s₁ := by
    simpa [s₁,c,pc] using op_load s 0 12 hs (by simpa [pc] using h₁)
  have e₂ : Block.Eval (Safe W) (.op (.load 12 13)) s₁ 1 s₂ := by
    have he : s₁.data (s₁.index 13)=u := by
      rw [show s₁.index 13 = L.u+i by simp [s₁,pu]]
      exact Memory.putData_ne s hu c
    simpa only [he] using op_load s₁ 12 13 h₁ (by simpa only [he] using h₂)
  have e₃ : Block.Eval (Safe W) (.op (.mul 12 9 12)) s₂ 1 s₃ := by
    have he : s₂.data 9 * s₂.data 12=y := by simp [s₂,s₁,y]
    simpa only [he] using op_mul s₂ 12 9 12 h₂ (by simpa only [he] using h₃)
  have e₄ : Block.Eval (Safe W) (.op (.sub 0 0 12)) s₃ 1 s₄ := by
    have he : s₃.data 0 - s₃.data 12=x := by simp [s₃,s₂,s₁,x]
    simpa only [he] using op_sub s₃ 0 0 12 h₃ (by simpa only [he] using h₄)
  obtain ⟨z,ez,hz,_,hdf,hif⟩ := round_correct n h b e s₄ h₄ (by simpa [s₄] using hx)
    (by simpa [GridAt,s₄,s₃,s₂,s₁] using grid) (by simpa [s₄,s₃,s₂,s₁] using entry.2.2.2.2.2.2.2) precision
  have hzo : z.index 11=L.C+i := (hif 11 (by decide)).trans po
  have hzc : z.index 12=L.c+i := (hif 12 (by decide)).trans pc
  have hzu : z.index 13=L.u+i := (hif 13 (by decide)).trans pu
  let z₁ := z.putData (L.C+i) (z.data 3)
  let z₂ := z₁.putIndex 11 (z.index 11+1)
  let z₃ := z₂.putIndex 12 (z.index 12+1)
  let t := z₃.putIndex 13 (z.index 13+1)
  have h₅ : Safe W z₁ := ez.safe_end.putData _ (ez.safe_end 3)
  have e₅ : Block.Eval (Safe W) (.op (.store 11 3)) z 1 z₁ := by
    simpa only [hzo] using op_store z 11 3 ez.safe_end (by simpa only [hzo] using h₅)
  have ef : Block.Eval (Safe W) (Block.straight [.store 11 3, .incr 11 11, .incr 12 12, .incr 13 13]) z 4 t :=
    e₅.seq ((op_incr z₁ 11 11 h₅ h₅).seq ((op_incr z₂ 12 12 h₅ h₅).seq
      ((op_incr z₃ 13 13 h₅ h₅).seq (.skip h₅))))
  have hc : 24≤L.C := v.low_C
  refine ⟨t, ?_, ?_, ?_, ?_, by simp [t,z₃,z₂,z₁,hzo,Nat.add_assoc],
    by simp [t,z₃,z₂,z₁,hzc,Nat.add_assoc], by simp [t,z₃,z₂,z₁,hzu,Nat.add_assoc], ?_⟩
  · unfold centerCell
    rw [show 7*(b+1)+16 = 4+((7*(b+1)+8)+4) by omega]
    exact (e₁.seq (e₂.seq (e₃.seq (e₄.seq (.skip h₄))))).seq (ez.seq ef)
  · intro k hk
    have hne : k≠L.C+i ∧ k≠0 ∧ k≠12 ∧ (k=1 ∨ 5<k) := by
      rcases hk with h | h | ⟨h1,h2⟩ <;> omega
    obtain ⟨ho,h0,h12,hkeep⟩ := hne
    simpa [t,z₃,z₂,z₁,s₄,s₃,s₂,s₁,ho,h0,h12] using hdf k hkeep
  · intro k hk
    have hne : k≠11 ∧ k≠12 ∧ k≠13 ∧ k≠15 := by unfold InputIndex at hk; omega
    obtain ⟨h11,h12,h13,h15⟩ := hne
    simpa [t,z₃,z₂,z₁,h11,h12,h13,s₄,s₃,s₂,s₁] using hif k h15
  · simpa [t,z₃,z₂,z₁,s₄,s₃,s₂,s₁] using hif 1 (by decide)
  · simpa [t,z₃,z₂,z₁,s₄,centerValue,x,c,y,u] using hz

theorem centerUpdate_correct (n h b e : ℕ) (L : Layout) (m : Memory ℚ)
    (valid : L.Valid n) (entry : L.At n b m) (safe : Safe (width n h b e) m)
    (short : OldShort h L n m) (form : FormShort n h L m) (grid : GridAt b e m)
    (precision : rawHeight n h+e < b) :
    ∃ t, Block.Eval (Safe (width n h b e)) centerUpdate m (centerCost n b) t ∧
      Frame m t L.C n ∧ IndexFrame m t ∧
      ∀ i<n, t.data (L.C+i) = centerValue e L m i := by
  let W := width n h b e
  let s := ((m.putIndex 11 (m.index 7)).putIndex 12 (m.index 6)).putIndex 13 (m.index 5)
  have he : Block.Eval (Safe W) (Block.straight [.addrCopy 11 7, .addrCopy 12 6, .addrCopy 13 5]) m 3 s :=
    (op_addrCopy m 11 7 safe safe).seq ((op_addrCopy (m.putIndex 11 (m.index 7)) 12 6 safe safe).seq
      ((op_addrCopy ((m.putIndex 11 (m.index 7)).putIndex 12 (m.index 6)) 13 5 safe safe).seq (.skip safe)))
  let I (p : ℕ) (t : Memory ℚ) := Safe W t ∧ t.index 1=p ∧
    t.index 11=L.C+p ∧ t.index 12=L.c+p ∧ t.index 13=L.u+p ∧ Frame m t L.C p ∧ IndexFrame m t ∧
    ∀ i<p, t.data (L.C+i) = centerValue e L m i
  obtain ⟨vA,va,vu,vc,vC,vS⟩ := id valid
  have hi : I 0 (s.putIndex 1 0) := by
    obtain ⟨_,_,_,hu,hc,hC,_,_⟩ := entry
    refine ⟨safe, by simp, by simp [s,hC], by simp [s,hc], by simp [s,hu],
      fun _ _ => rfl, ?_, by simp⟩
    intro j hj
    have hn : j≠1 ∧ j≠11 ∧ j≠12 ∧ j≠13 := by unfold InputIndex at hj; omega
    obtain ⟨h1,h11,h12,h13⟩ := hn
    simp [s,h1,h11,h12,h13]
  obtain ⟨t, et, _, _, _, _, _, hf, hif, hout⟩ := forRange_invariant_exact (body := centerCell)
    1 0 n (7*(b+1)+16) I s safe hi
    (fun _ _ hs => ⟨hs.1,hs.2.1,(entry.of_indexFrame hs.2.2.2.2.2.2.1).1⟩) (by
      intro p hp u ⟨hs,hi,ho,hc,hu,hf,hif,hout⟩
      obtain ⟨z,ez,zf,zif,zi,zo,zc,zu,zout⟩ := centerCell_correct n h b e L u p
        valid hp (entry.of_indexFrame hif) hs (hf.oldShort valid vC short)
        (hf.formShort valid (by omega) form) (hf.grid grid) precision ho hc hu
      refine ⟨z,ez,ez.safe_end,by simp [zi,hi],by simpa using zo,by simpa using zc,by simpa using zu,
        hf.next valid.low_C zf,?_,?_⟩
      · intro j hj
        have hn : j≠1 := by unfold InputIndex at hj; omega
        simpa [hn] using (hif.step zif j hj)
      · intro i hi'
        change z.data (L.C+i) = _
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi') with rfl | hi'
        · rw [zout, centerValue, centerValue, hf.before (by omega) (by omega),
            hf.coeff (by decide) (by decide), hf.before (by omega) (by omega)]
        · rw [zf.before (by have := valid.low_C; omega) (by omega)]
          exact hout i hi')
  refine ⟨t,?_,hf,hif,hout⟩
  unfold centerUpdate centerCost
  rw [show n*(7*(b+1)+19)+5 = 3+(n*(7*(b+1)+16+3)+2) by ring]
  exact he.seq et

private theorem diagonal_correct (W : ℕ) (s : Memory ℚ) (hs : Safe W s) (hzero : ratBits 0 ≤ W) :
    Block.Eval (Safe W) diagonal s 4
      (s.putData 13 (if s.index 1=s.index 2 then s.data 11 else 0)) := by
  unfold diagonal
  have h0 := hs.putData 13 hzero
  have h1 := hs.putData 13 (hs 11)
  have const : Block.Eval (Safe W) (.op (.const 13 0)) s 1 (s.putData 13 0) :=
    op_const s 13 0 hs (by simpa using h0)
  have self (x : ℚ) (hx : Safe W (s.putData 13 x)) :
      Block.Eval (Safe W) (.op (.copy 13 13)) (s.putData 13 x) 1 (s.putData 13 x) := by
    have hsame : (s.putData 13 x).putData 13 ((s.putData 13 x).data 13)=s.putData 13 x := by
      simp [Memory.putData, Function.update_idem]
    have ht : Safe W ((s.putData 13 x).putData 13 ((s.putData 13 x).data 13)) := by rwa [hsame]
    simpa only [hsame] using op_copy (s.putData 13 x) 13 13 hx ht
  by_cases hlt : s.index 1 < s.index 2
  · rw [ite_eq_right (Nat.ne_of_lt hlt)]
    exact .branchTrue (by simpa [Cond.test] using hlt) (const.seq ((self 0 h0).seq (.skip h0)))
  · by_cases hgt : s.index 2 < s.index 1
    · rw [ite_eq_right (Nat.ne_of_gt hgt)]
      exact .branchFalse (by simpa [Cond.test] using hlt)
        (.branchTrue (by simpa [Cond.test] using hgt) const)
    · rw [ite_eq_left (by omega : s.index 1=s.index 2)]
      exact .branchFalse (by simpa [Cond.test] using hlt)
        (.branchFalse (by simpa [Cond.test] using hgt)
          ((op_copy s 13 11 hs h1).seq ((self _ h1).seq (.skip h1))))

private theorem shapeCell_correct (n h b e : ℕ) (L : Layout) (s : Memory ℚ) (i j : ℕ)
    (v : L.Valid n) (hi : i<n) (hj : j<n) (entry : L.At n b s) (hs : Safe (width n h b e) s)
    (short : OldShort h L n s) (form : FormShort n h L s) (grid : GridAt b e s)
    (precision : rawHeight n h+e<b) (pi : s.index 1=i) (pj : s.index 2=j)
    (pa : s.index 9=L.A+(i*n+j)) (pv : s.index 10=L.u+j)
    (po : s.index 11=L.S+(i*n+j)) (pu : s.index 13=L.u+i) :
    ∃ t, Block.Eval (Safe (width n h b e)) shapeCell s (7*(b+1)+25) t ∧
      Frame s t (L.S+(i*n+j)) 1 ∧ IndexFrame s t ∧ t.index 1=i ∧ t.index 2=j ∧
      t.index 9=L.A+(i*n+(j+1)) ∧ t.index 10=L.u+(j+1) ∧
      t.index 11=L.S+(i*n+(j+1)) ∧ t.index 13=L.u+i ∧
      t.data (L.S+(i*n+j))=shapeValue n e L s i j := by
  let W := width n h b e
  let ui := s.data (L.u+i)
  let uj := s.data (L.u+j)
  let A := s.data (L.A+(i*n+j))
  let y := ui*uj
  let v' := s.data 8*y
  let w := A-v'
  let x := s.data 7*w
  let d := if i=j then s.data 11 else 0
  let s₁ := s.putData 12 ui
  let s₂ := s₁.putData 13 uj
  let s₃ := s₂.putData 12 y
  let s₄ := s₃.putData 12 v'
  let s₅ := s₄.putData 0 A
  let s₆ := s₅.putData 0 w
  let s₇ := s₆.putData 0 x
  have hU : 24≤L.u := v.low_u
  have hA : 24≤L.A := v.1
  have h₀ : ratBits (0 : ℚ) ≤ W := small zeroHeight (by omega)
  have hy : Height (formHeight n h + formHeight n h) y := (form i hi).mul (form j hj)
  have hv : Height (h+(formHeight n h+formHeight n h)) v' := (short.2.2.2 8 (by decide) (by decide)).mul hy
  have hw : Height (h+(h+(formHeight n h+formHeight n h))+1) w :=
    (by simpa [A,Nat.add_assoc] using short.1 i hi j hj : Height h A).sub hv
  have hx : Height (rawHeight n h) x := by
    have hh := (short.2.2.2 7 (by decide) (by decide)).mul hw
    exact hh.mono (by unfold rawHeight; omega)
  have hd : Height h d := by
    unfold d
    split
    · exact short.2.2.2 11 (by decide) (by decide)
    · exact zeroHeight.mono (by omega)
  have h₁ : Safe W s₁ := hs.putData _ (hs _)
  have h₂ : Safe W s₂ := h₁.putData _ (hs _)
  have h₃ : Safe W s₃ := h₂.putData _ (small hy (by unfold rawHeight; omega))
  have h₄ : Safe W s₄ := h₃.putData _ (small hv (by unfold rawHeight; omega))
  have h₅ : Safe W s₅ := h₄.putData _ (hs _)
  have h₆ : Safe W s₆ := h₅.putData _ (small hw (by unfold rawHeight; omega))
  have h₇ : Safe W s₇ := h₆.putData _ (small hx (by omega))
  have e₁ : Block.Eval (Safe W) (.op (.load 12 13)) s 1 s₁ := by
    simpa only [pu] using op_load s 12 13 hs (by simpa only [pu] using h₁)
  have e₂ : Block.Eval (Safe W) (.op (.load 13 10)) s₁ 1 s₂ := by
    have he : s₁.data (s₁.index 10)=uj := by simp [s₁,pv,uj,show L.u+j≠12 by omega]
    simpa only [he] using op_load s₁ 13 10 h₁ (by simpa only [he] using h₂)
  have e₃ : Block.Eval (Safe W) (.op (.mul 12 12 13)) s₂ 1 s₃ := by
    have he : s₂.data 12 * s₂.data 13=y := by simp [s₂,s₁,y]
    simpa only [he] using op_mul s₂ 12 12 13 h₂ (by simpa only [he] using h₃)
  have e₄ : Block.Eval (Safe W) (.op (.mul 12 8 12)) s₃ 1 s₄ := by
    have he : s₃.data 8 * s₃.data 12=v' := by simp [s₃,s₂,s₁,v']
    simpa only [he] using op_mul s₃ 12 8 12 h₃ (by simpa only [he] using h₄)
  have e₅ : Block.Eval (Safe W) (.op (.load 0 9)) s₄ 1 s₅ := by
    have he : s₄.data (s₄.index 9)=A := by
      simp [s₄,s₃,s₂,s₁,pa,A,show L.A+(i*n+j)≠12 by omega,show L.A+(i*n+j)≠13 by omega]
    simpa only [he] using op_load s₄ 0 9 h₄ (by simpa only [he] using h₅)
  have e₆ : Block.Eval (Safe W) (.op (.sub 0 0 12)) s₅ 1 s₆ := by
    have he : s₅.data 0 - s₅.data 12=w := by simp [s₅,s₄,w]
    simpa only [he] using op_sub s₅ 0 0 12 h₅ (by simpa only [he] using h₆)
  have e₇ : Block.Eval (Safe W) (.op (.mul 0 7 0)) s₆ 1 s₇ := by
    have he : s₆.data 7 * s₆.data 0=x := by simp [s₆,s₅,s₄,s₃,s₂,s₁,x]
    simpa only [he] using op_mul s₆ 0 7 0 h₆ (by simpa only [he] using h₇)
  obtain ⟨z, ez, hz, hround, hdf, hif⟩ := round_correct n h b e s₇ h₇ (by simpa [s₇] using hx)
    (by simpa [GridAt,s₇,s₆,s₅,s₄,s₃,s₂,s₁] using grid)
    (by simpa [s₇,s₆,s₅,s₄,s₃,s₂,s₁] using entry.2.2.2.2.2.2.2) precision
  have hzidx (k : ℕ) (hk : k≠15) : z.index k=s.index k := hif k hk
  have hzd : (if z.index 1=z.index 2 then z.data 11 else 0)=d := by
    rw [hzidx 1 (by decide),hzidx 2 (by decide), pi,pj,hdf 11 (by decide)]
    simp [d,s₇,s₆,s₅,s₄,s₃,s₂,s₁]
  let z₁ := z.putData 13 d
  have e₈ : Block.Eval (Safe W) diagonal z 4 z₁ := by
    simpa only [hzd] using diagonal_correct W z ez.safe_end h₀
  let r := z.data 3 + d
  let out := s.data 10 * r
  let z₂ := z₁.putData 3 r
  let z₃ := z₂.putData 3 out
  let z₄ := z₃.putData (L.S+(i*n+j)) out
  let z₅ := z₄.putIndex 9 (z.index 9+1)
  let z₆ := z₅.putIndex 10 (z.index 10+1)
  let t := z₆.putIndex 11 (z.index 11+1)
  have hr := hround.add hd
  have hout := (short.2.2.2 10 (by decide) (by decide)).mul hr
  have h₈ : Safe W z₁ := e₈.safe_end
  have h₉ : Safe W z₂ := h₈.putData _ (small hr (by unfold rawHeight; omega))
  have h₁₀ : Safe W z₃ := h₉.putData _ (small hout (by unfold rawHeight; omega))
  have h₁₁ : Safe W z₄ := h₁₀.putData _ (small hout (by unfold rawHeight; omega))
  have e₉ : Block.Eval (Safe W) (.op (.add 3 3 13)) z₁ 1 z₂ := by
    have he : z₁.data 3 + z₁.data 13=r := by simp [z₁,r]
    simpa only [he] using op_add z₁ 3 3 13 h₈ (by simpa only [he] using h₉)
  have e₁₀ : Block.Eval (Safe W) (.op (.mul 3 10 3)) z₂ 1 z₃ := by
    have he : z₂.data 10 * z₂.data 3=out := by
      simp [z₂,z₁,out,hdf 10 (by decide),s₇,s₆,s₅,s₄,s₃,s₂,s₁]
    simpa only [he] using op_mul z₂ 3 10 3 h₉ (by simpa only [he] using h₁₀)
  have e₁₁ : Block.Eval (Safe W) (.op (.store 11 3)) z₃ 1 z₄ := by
    have he : z₃.index 11=L.S+(i*n+j) := (hzidx 11 (by decide)).trans po
    have hv : z₃.data 3=out := by simp [z₃]
    simpa only [he,hv] using op_store z₃ 11 3 h₁₀ (by simpa only [he,hv] using h₁₁)
  have ef : Block.Eval (Safe W) (Block.straight
      [.add 3 3 13, .mul 3 10 3, .store 11 3, .incr 9 9, .incr 10 10, .incr 11 11]) z₁ 6 t :=
    e₉.seq (e₁₀.seq (e₁₁.seq ((op_incr z₄ 9 9 h₁₁ h₁₁).seq ((op_incr z₅ 10 10 h₁₁ h₁₁).seq
      ((op_incr z₆ 11 11 h₁₁ h₁₁).seq (.skip h₁₁))))))
  refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold shapeCell
    rw [show 7*(b+1)+25 = 7+((7*(b+1)+8)+(4+6)) by omega]
    exact (e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq (.skip h₇)))))))).seq
      (ez.seq (e₈.seq ef))
  · intro k hk
    have hS := v.low_S
    have hne : k≠L.S+(i*n+j) ∧ k≠0 ∧ k≠3 ∧ k≠12 ∧ k≠13 ∧ (k=1 ∨ 5<k) := by
      rcases hk with h | h | ⟨h1,h2⟩ <;> omega
    obtain ⟨ho,h0,h3,h12,h13,hkeep⟩ := hne
    simpa [t,z₆,z₅,z₄,z₃,z₂,z₁,s₇,s₆,s₅,s₄,s₃,s₂,s₁,ho,h0,h3,h12,h13] using hdf k hkeep
  · intro k hk
    have hne : k≠9 ∧ k≠10 ∧ k≠11 ∧ k≠15 := by unfold InputIndex at hk; omega
    obtain ⟨h9,h10,h11,h15⟩ := hne
    simpa [t,z₆,z₅,z₄,z₃,z₂,z₁,h9,h10,h11] using hzidx k h15
  · simp [t,z₆,z₅,z₄,z₃,z₂,z₁,hzidx 1 (by decide),pi]
  · simp [t,z₆,z₅,z₄,z₃,z₂,z₁,hzidx 2 (by decide),pj]
  · simp [t,z₆,z₅,hzidx 9 (by decide),pa,Nat.add_assoc]
  · simp [t,z₆,hzidx 10 (by decide),pv,Nat.add_assoc]
  · simp [t,hzidx 11 (by decide),po,Nat.add_assoc]
  · simp [t,z₆,z₅,z₄,z₃,z₂,z₁,hzidx 13 (by decide),pu]
  · simpa [t,z₆,z₅,z₄,out,r,d,shapeValue,A,ui,uj,x,w,v',y,Nat.add_assoc,s₇] using
      congrArg (fun q : ℚ => s.data 10 * (q+d)) hz

private theorem flat_inj {n i j r c : ℕ} (hj : j<n) (hc : c<n)
    (he : i*n+j=r*n+c) : i=r ∧ j=c := by
  have h (x y a b : ℕ) (hx : x<y) (ha : a<n) : x*n+a<y*n+b := by
    have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hx)
    rw [Nat.succ_mul] at h
    omega
  have hi : i=r := by
    rcases lt_trichotomy i r with hh | hh | hh
    · have := h i r j c hh hj; omega
    · exact hh
    · have := h r i c j hh hc; omega
  exact ⟨hi, by subst r; omega⟩

private theorem Frame.shapeValue_eq {n e dst p : ℕ} {L : Layout} {m t : Memory ℚ}
    (v : L.Valid n) (bd : L.u+n≤dst) (f : Frame m t dst p) {i j : ℕ}
    (hi : i<n) (hj : j<n) : shapeValue n e L t i j = shapeValue n e L m i j := by
  obtain ⟨vA,va,vu,vc,vC,vS⟩ := v
  have h := flat_lt hi hj
  have hA := f.before (i := L.A+i*n+j) (by omega) (by omega)
  have hui := f.before (i := L.u+i) (by omega) (by omega)
  have huj := f.before (i := L.u+j) (by omega) (by omega)
  unfold shapeValue
  rw [hA,hui,huj, f.coeff (i := 7) (by decide) (by decide),
    f.coeff (i := 8) (by decide) (by decide), f.coeff (i := 10) (by decide) (by decide),
    f.coeff (i := 11) (by decide) (by decide)]

private def ShapeDone (n e : ℕ) (L : Layout) (m : Memory ℚ) (p : ℕ) (t : Memory ℚ) : Prop :=
  ∀ i<n, ∀ j<n, i*n+j<p → t.data (L.S+(i*n+j)) = shapeValue n e L m i j

private def ShapeRowAt (W n e : ℕ) (L : Layout) (m : Memory ℚ) (i : ℕ) (t : Memory ℚ) : Prop :=
  Safe W t ∧ t.index 1=i ∧ t.index 9=L.A+i*n ∧ t.index 11=L.S+i*n ∧ t.index 13=L.u+i ∧
    Frame m t L.S (i*n) ∧ IndexFrame m t ∧ ShapeDone n e L m (i*n) t

private theorem shapeRow_correct (n h b e : ℕ) (L : Layout) (m s : Memory ℚ) (i : ℕ)
    (v : L.Valid n) (hi : i<n) (entry : L.At n b m) (short : OldShort h L n m)
    (form : FormShort n h L m) (grid : GridAt b e m) (precision : rawHeight n h+e<b)
    (start : ShapeRowAt (width n h b e) n e L m i s) :
    ∃ t, Block.Eval (Safe (width n h b e)) shapeRow s (n*(7*(b+1)+28)+4) t ∧
      ShapeRowAt (width n h b e) n e L m (i+1) (t.putIndex 1 (t.index 1+1)) := by
  let W := width n h b e
  obtain ⟨hs,pi,pa,po,pu,hf,hif,hdone⟩ := start
  have hU : L.u+n≤L.S := by rcases v with ⟨_,_,_,_,_,_⟩; omega
  have hC : L.c+n≤L.S := by rcases v with ⟨_,_,_,_,_,_⟩; omega
  have hS := v.low_S
  let s₁ := s.putIndex 10 (s.index 5)
  have e₁ : Block.Eval (Safe W) (.op (.addrCopy 10 5)) s 1 s₁ := op_addrCopy s 10 5 hs hs
  let I (j : ℕ) (t : Memory ℚ) := Safe W t ∧ t.index 1=i ∧ t.index 2=j ∧
    t.index 9=L.A+(i*n+j) ∧ t.index 10=L.u+j ∧ t.index 11=L.S+(i*n+j) ∧ t.index 13=L.u+i ∧
    Frame m t L.S (i*n+j) ∧ IndexFrame m t ∧ ShapeDone n e L m (i*n+j) t
  have hi0 : I 0 (s₁.putIndex 2 0) := by
    have hu := (entry.of_indexFrame hif).2.2.2.1
    refine ⟨hs,by simp [s₁,pi],by simp,by simp [s₁,pa],by simp [s₁,hu],
      by simp [s₁,po],by simp [s₁,pu],by simpa [Frame,s₁] using hf,?_,
      by simpa [ShapeDone,s₁] using hdone⟩
    intro j hj
    have hne : j≠2 ∧ j≠10 := by unfold InputIndex at hj; omega
    simpa [s₁,hne.1,hne.2] using hif j hj
  obtain ⟨z,ez,hz,zi,_,za,_,zo,zu,zf,zif,zd⟩ :=
    forRange_invariant_exact (body := shapeCell) 2 0 n (7*(b+1)+25) I s₁ hs hi0
      (fun _ _ ht => ⟨ht.1,ht.2.2.1,(entry.of_indexFrame ht.2.2.2.2.2.2.2.2.1).1⟩) (by
        intro j hj t ⟨ht,ti,tj,ta,tv,too,tu,tf,tif,td⟩
        obtain ⟨k,ek,kf,kif,ki,kj,ka,kv,ko,ku,kout⟩ := shapeCell_correct n h b e L t i j
          v hi hj (entry.of_indexFrame tif) ht (tf.oldShort v hC short) (tf.formShort v hU form)
          (tf.grid grid) precision ti tj ta tv too tu
        refine ⟨k,ek,ek.safe_end,by simpa using ki,by simp [kj],by simpa using ka,
          by simpa using kv,by simpa using ko,by simpa using ku,?_,?_,?_⟩
        · exact tf.next hS kf
        · intro x hx
          have hn : x≠2 := by unfold InputIndex at hx; omega
          simpa [hn] using (tif.step kif x hx)
        · intro a ha c hc hlt
          have hh : a*n+c < i*n+j ∨ a*n+c = i*n+j := by omega
          change k.data (L.S+(a*n+c)) = _
          rcases hh with hh | hh
          · rw [kf.before (i := L.S+(a*n+c)) (by omega) (by omega)]
            exact td a ha c hc hh
          · obtain ⟨hea,hec⟩ := flat_inj hc hj hh
            subst a
            subst c
            exact kout.trans (tf.shapeValue_eq v hU hi hj))
  let t := z.putIndex 13 (z.index 13+1)
  have e₂ : Block.Eval (Safe W) (.op (.incr 13 13)) z 1 t := op_incr z 13 13 hz hz
  refine ⟨t, ?_, hz, by simp [t,zi], ?_, ?_, by simp [t,zu,Nat.add_assoc], ?_, ?_, ?_⟩
  · unfold shapeRow
    rw [show n*(7*(b+1)+28)+4 = 1+(n*(7*(b+1)+25+3)+2+1) by ring]
    exact e₁.seq (ez.seq e₂)
  · simpa [t,Nat.succ_mul] using za
  · simpa [t,Nat.succ_mul] using zo
  · simpa [t,Nat.succ_mul,Frame] using zf
  · intro x hx
    have hn : x≠1 ∧ x≠13 := by unfold InputIndex at hx; omega
    simpa [t,hn.1,hn.2] using zif x hx
  · simpa [t,Nat.succ_mul,ShapeDone] using zd

theorem shapeUpdate_correct (n h b e : ℕ) (L : Layout) (m : Memory ℚ)
    (valid : L.Valid n) (entry : L.At n b m) (safe : Safe (width n h b e) m)
    (short : OldShort h L n m) (form : FormShort n h L m) (grid : GridAt b e m)
    (precision : rawHeight n h+e < b) :
    ∃ t, Block.Eval (Safe (width n h b e)) shapeUpdate m (shapeCost n b) t ∧
      Frame m t L.S (n*n) ∧ IndexFrame m t ∧
      ∀ i<n, ∀ j<n, t.data (L.S+i*n+j) = shapeValue n e L m i j := by
  let W := width n h b e
  let s₁ := m.putIndex 9 (m.index 3)
  let s₂ := s₁.putIndex 11 (m.index 8)
  let s := s₂.putIndex 13 (m.index 5)
  have he : Block.Eval (Safe W) (Block.straight [.addrCopy 9 3, .addrCopy 11 8, .addrCopy 13 5]) m 3 s :=
    (op_addrCopy m 9 3 safe safe).seq ((op_addrCopy s₁ 11 8 safe safe).seq
      ((op_addrCopy s₂ 13 5 safe safe).seq (.skip safe)))
  have hi : ShapeRowAt W n e L m 0 (s.putIndex 1 0) := by
    obtain ⟨_,hA,_,hu,_,_,hS,_⟩ := entry
    refine ⟨safe, by simp, by simp [s,s₂,s₁,hA], by simp [s,s₂,s₁,hS], by simp [s,s₂,s₁,hu],
      fun _ _ => rfl, ?_, ?_⟩
    · intro j hj
      have hn : j≠1 ∧ j≠9 ∧ j≠11 ∧ j≠13 := by unfold InputIndex at hj; omega
      obtain ⟨h1,h9,h11,h13⟩ := hn
      simp [s,s₂,s₁,h1,h9,h11,h13]
    · intro i _ j _ h
      rw [Nat.zero_mul] at h
      omega
  obtain ⟨t,et,_,_,_,_,_,hf,hif,hdone⟩ := forRange_invariant_exact (body := shapeRow)
    1 0 n (n*(7*(b+1)+28)+4) (ShapeRowAt W n e L m) s safe hi
    (fun _ _ ht => ⟨ht.1,ht.2.1,(entry.of_indexFrame ht.2.2.2.2.2.2.1).1⟩)
    (fun i hi u hu => shapeRow_correct n h b e L m u i valid hi entry short form grid precision hu)
  refine ⟨t, ?_, hf, hif, fun i hi j hj => ?_⟩
  · unfold shapeUpdate shapeCost
    rw [show n*(n*(7*(b+1)+28)+7)+5 = 3+(n*(n*(7*(b+1)+28)+4+3)+2) by ring]
    exact he.seq et
  · simpa [Nat.add_assoc] using hdone i hi j hj (flat_lt hi hj)

theorem update_correct (n h b e : ℕ) (L : Layout) (m : Memory ℚ)
    (valid : L.Valid n) (entry : L.At n b m) (safe : Safe (width n h b e) m)
    (short : OldShort h L n m) (grid : GridAt b e m) (precision : rawHeight n h+e < b) :
    ∃ t, Block.Eval (Safe (width n h b e)) update m
      (matVecCost n + (centerCost n b + shapeCost n b)) t ∧
      IndexFrame m t ∧
      (∀ i<L.u, 24 ≤ i → t.data i = m.data i) ∧
      (∀ i<n, t.data (L.u+i) = dotPrefix n L m i n) ∧
      (∀ i<n, t.data (L.C+i) = rnd e (m.data (L.c+i) - m.data 9 * dotPrefix n L m i n)) ∧
      ∀ i<n, ∀ j<n, t.data (L.S+i*n+j) = m.data 10 *
        (rnd e (m.data 7 * (m.data (L.A+i*n+j) -
          m.data 8 * (dotPrefix n L m i n * dotPrefix n L m j n))) +
          if i = j then m.data 11 else 0) := by
  obtain ⟨vA,va,vu,vc,vC,vS⟩ := id valid
  have hU := valid.low_u
  have hC := valid.low_C
  obtain ⟨u,eu,fu,iu,shortU,hu⟩ := matVec_correct n h b e L m valid entry safe short
  have huc (i : ℕ) : u.data (L.c+i)=m.data (L.c+i) := fu _ (Or.inr (Or.inr ⟨by omega, Or.inr (by omega)⟩))
  have short' : OldShort h L n u := by
    refine ⟨fun i hi j hj => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi hj => ?_⟩
    · have := flat_lt hi hj
      rw [fu.before (i := L.A+i*n+j) (by omega) (by omega)]
      exact short.1 i hi j hj
    · rw [fu.before (i := L.a+i) (by omega) (by omega)]
      exact short.2.1 i hi
    · rw [huc]; exact short.2.2.1 i hi
    · rw [fu.coeff hi hj]; exact short.2.2.2 i hi hj
  obtain ⟨c,ec,fc,ic,hc⟩ := centerUpdate_correct n h b e L u valid (entry.of_indexFrame iu)
    eu.safe_end short' shortU (fu.grid grid) precision
  obtain ⟨s,es,fs,is,hshape⟩ := shapeUpdate_correct n h b e L c valid
    (entry.of_indexFrame (iu.step ic)) ec.safe_end (fc.oldShort valid vC short')
    (fc.formShort valid (by omega) shortU) (fc.grid (fu.grid grid)) precision
  refine ⟨s,eu.seq (ec.seq es), (iu.step ic).step is, ?_, ?_, ?_, ?_⟩
  · intro i hi hlo
    rw [fs.before hlo (by omega), fc.before hlo (by omega), fu.before hlo hi]
  · intro i hi
    rw [fs.before (i := L.u+i) (by omega) (by omega), fc.before (i := L.u+i) (by omega) (by omega)]
    exact hu i hi
  · intro i hi
    rw [fs.before (i := L.C+i) (by omega) (by omega), hc i hi, centerValue, huc,
      fu.coeff (i := 9) (by decide) (by decide), hu i hi]
  · intro i hi j hj
    have hf := flat_lt hi hj
    rw [hshape i hi j hj, fc.shapeValue_eq valid (by omega) hi hj, shapeValue,
      hu i hi, hu j hj, fu.before (i := L.A+i*n+j) (by omega) (by omega),
      fu.coeff (i := 7) (by decide) (by decide), fu.coeff (i := 8) (by decide) (by decide),
      fu.coeff (i := 10) (by decide) (by decide), fu.coeff (i := 11) (by decide) (by decide)]

end EF1FPO.V5EllipsoidMatrix
