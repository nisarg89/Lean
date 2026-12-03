import EF1FPO.StronglyPolynomial.EllipsoidMatrix
import EF1FPO.StronglyPolynomial.EllipsoidSqrtBounds
import OAI.Optimization.LinearProgramming.RAM.RAMFrame
import OAI.Optimization.LinearProgramming.RAM.CallableScopedAccess

/-! A native rounded ellipsoid step. It computes the signed form, the square
root and the coefficients before updating the center and shape. The program
exchanges the contents of the two arrays while preserving the caller's addresses
and the disjoint input and output ranges for the next step. The update uses a
negated comparison normal and dyadic precision `2^(2*k+3*n+9)`. It adds the
diagonal allowance after flooring the shape. -/

open scoped Matrix
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open EF1FPO.V5RamSize
namespace EF1FPO.V5EllipsoidStepRAM

open EF1FPO.V5EllipsoidMatrix (Layout)

def accuracyExp (n : ℕ) : ℕ := 2*n+4
def capGrid (n M : ℕ) : ℕ := EF1FPO.V5EllipsoidSqrtBounds.gridExponent n (EF1FPO.V5EllipsoidSqrtBounds.stepLimit n M)
def matrixHeight (n M : ℕ) : ℕ := 64*(EF1FPO.V5EllipsoidSqrtBounds.scalarBudget n M+accuracyExp n+n+capGrid n M+1)
def bracketExp (n M : ℕ) : ℕ := EF1FPO.V5EllipsoidMatrix.rawHeight n (matrixHeight n M)+capGrid n M+1
def width (n M k : ℕ) : ℕ := EF1FPO.V5EllipsoidMatrix.width n (matrixHeight n M) (bracketExp n M) (EF1FPO.V5EllipsoidSqrtBounds.gridExponent n k)
abbrev Safe (W : ℕ) := EF1FPO.V5EllipsoidMatrix.Safe W

def matrix (n : ℕ) (L : Layout) (m : Memory ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => m.data (L.A+i.val*n+j.val)
def normal (n : ℕ) (L : Layout) (m : Memory ℚ) : Fin n → ℚ := fun i => m.data (L.a+i.val)
def center (n : ℕ) (L : Layout) (m : Memory ℚ) : Fin n → ℚ := fun i => m.data (L.c+i.val)
def direction (n : ℕ) (L : Layout) (m : Memory ℚ) : Fin n → ℚ := matrix n L m *ᵥ normal n L m
def quadratic (n : ℕ) (L : Layout) (m : Memory ℚ) : ℚ := normal n L m ⬝ᵥ direction n L m

def alpha (n : ℕ) : ℚ := (n : ℚ)^2 / ((n : ℚ)^2-1)
def beta (n : ℕ) (q : ℚ) : ℚ := 2 / (((n : ℚ)+1)*q)
def gamma (n : ℕ) (r : ℚ) : ℚ := 1 / (((n : ℚ)+1)*r)
def rho (n : ℕ) : ℚ := (1+1/(2 : ℚ)^accuracyExp n)^2
def delta (n e : ℕ) : ℚ := (n : ℚ)/(2 : ℚ)^e

def nextCenter (n k : ℕ) (L : Layout) (m : Memory ℚ) (i : Fin n) : ℚ :=
  let d := EF1FPO.V5EllipsoidSqrtBounds.gridExponent n k
  let r := EF1FPO.V5EllipsoidSqrt.sqrtUpper (quadratic n L m) ((2 : ℚ)^d)
  EF1FPO.V5EllipsoidMatrix.rnd d (center n L m i - gamma n r * direction n L m i)

def nextShape (n k : ℕ) (L : Layout) (m : Memory ℚ) (i j : Fin n) : ℚ :=
  let d := EF1FPO.V5EllipsoidSqrtBounds.gridExponent n k
  rho n * (EF1FPO.V5EllipsoidMatrix.rnd d (alpha n * (matrix n L m i j - beta n (quadratic n L m) *
    (direction n L m i * direction n L m j))) + if i=j then delta n d else 0)

def Addresses (n M k : ℕ) (L : Layout) (m : Memory ℚ) : Prop :=
  m.index 0=n ∧ m.index 3=L.A ∧ m.index 4=L.a ∧ m.index 5=L.u ∧
  m.index 6=L.c ∧ m.index 7=L.C ∧ m.index 8=L.S ∧
  m.index 40=EF1FPO.V5EllipsoidSqrtBounds.rootExponent n M ∧ m.index 41=EF1FPO.V5EllipsoidSqrtBounds.gridExponent n k ∧
  m.index 42=n*n ∧ m.index 43=bracketExp n M ∧ m.index 44=accuracyExp n

def Outside (base count i : ℕ) : Prop := i < base ∨ base+count≤ i

def PayloadFrame (n : ℕ) (L : Layout) (m t : Memory ℚ) : Prop :=
  ∀ i, 40≤ i → Outside L.A (n*n) i → Outside L.u n i → Outside L.c n i →
    Outside L.C n i → Outside L.S (n*n) i → t.data i=m.data i

def AddressFrame (m t : Memory ℚ) : Prop :=
  ∀ i, (i=0 ∨ (3≤ i ∧ i≤8) ∨ 40≤ i) → t.index i=m.index i

def bootStep : Block := Block.straight [.addrCopy 18 40, .addrCopy 19 41, .incr 14 43,
  .const 7 0, .const 8 0, .const 9 0, .const 10 0, .const 11 0]

def norm : Block := .seq (Block.straight [.addrCopy 20 4, .addrCopy 21 5, .addrCopy 23 0])
  (.seq Dense.dotBlock (Block.straight [.copy 24 20,.copy 12 20]))

def dimension : Block :=
  .seq (Block.straight [.const 33 0, .const 35 1]) (.forRange 15 0 (.op (.add 33 33 35)))

def rounding : Block := .seq (EF1FPO.V5EllipsoidRAM.pow2 1 15 43)
  (.seq (EF1FPO.V5EllipsoidRAM.pow2 34 15 44) (.op (.copy 6 30)))

def coeff : Block := Block.straight [.const 36 2, .add 37 33 35, .mul 38 33 33,
  .sub 39 38 35, .div 7 38 39, .mul 38 37 12, .div 8 36 38,
  .mul 38 37 27, .div 9 35 38, .div 38 35 34, .add 38 35 38,
  .mul 10 38 38, .div 11 33 6]

def swapCell : Block := Block.straight [.load 12 27, .load 13 28, .store 27 13,
  .store 28 12, .incr 27 27, .incr 28 28]

def swapWindow (left right size : ℕ) : Block :=
  .seq (Block.straight [.addrCopy 27 left, .addrCopy 28 right]) (.forRange 29 size swapCell)

def step : Fragment :=
  Fragment.seq (.ofBlock bootStep) <|
  Fragment.seq (.ofBlock EF1FPO.V5EllipsoidSqrtBounds.setup) <|
  Fragment.seq (.ofBlock EF1FPO.V5EllipsoidMatrix.matVec) <|
  Fragment.seq (.ofBlock norm) <|
  Fragment.seq (EF1FPO.V5EllipsoidSqrt.fragment 24 16 17) <|
  Fragment.seq (.ofBlock dimension) <|
  Fragment.seq (.ofBlock rounding) <|
  Fragment.seq (.ofBlock coeff) <|
  Fragment.seq (.ofBlock EF1FPO.V5EllipsoidMatrix.centerUpdate) <|
  Fragment.seq (.ofBlock EF1FPO.V5EllipsoidMatrix.shapeUpdate) <|
  Fragment.seq (.ofBlock (swapWindow 3 8 42)) (.ofBlock (swapWindow 6 7 0))

def cost (n M k : ℕ) : ℕ := 8+(4*EF1FPO.V5EllipsoidSqrtBounds.gridExponent n k+4)+(EF1FPO.V5EllipsoidMatrix.matVecCost n)+(9*n+8)+
  (14*EF1FPO.V5EllipsoidSqrtBounds.rootExponent n M+13)+(4*n+4)+(4*bracketExp n M+4*accuracyExp n+7)+13+
  EF1FPO.V5EllipsoidMatrix.centerCost n (bracketExp n M)+EF1FPO.V5EllipsoidMatrix.shapeCost n (bracketExp n M)+(9*(n*n)+4)+(9*n+4)

open Block.Eval

private theorem addr_ne {i : ℕ} (h : i = 0 ∨ (3≤ i ∧ i≤8) ∨ 40≤ i) {j : ℕ}
    (jlo : 8 < j) (jhi : j<40) : i ≠ j := by omega

private theorem AddressFrame.then_ {m s t : Memory ℚ} (hs : AddressFrame m s)
    (ht : AddressFrame s t) : AddressFrame m t := fun i hi => (ht i hi).trans (hs i hi)

private theorem Addresses.preserve {n M k : ℕ} {L : Layout} {m t : Memory ℚ}
    (e : Addresses n M k L m) (f : AddressFrame m t) : Addresses n M k L t := by
  obtain ⟨h0,h3,h4,h5,h6,h7,h8,h40,h41,h42,h43,h44⟩ := e
  exact ⟨(f 0 (by decide)).trans h0,(f 3 (by decide)).trans h3,(f 4 (by decide)).trans h4,
    (f 5 (by decide)).trans h5,(f 6 (by decide)).trans h6,(f 7 (by decide)).trans h7,
    (f 8 (by decide)).trans h8,(f 40 (by decide)).trans h40,(f 41 (by decide)).trans h41,
    (f 42 (by decide)).trans h42,(f 43 (by decide)).trans h43,(f 44 (by decide)).trans h44⟩

private theorem mtxAddresses {n M k : ℕ} {L : Layout} {m : Memory ℚ}
    (entry : Addresses n M k L m) (hr : m.index 14=bracketExp n M+1) :
    L.At n (bracketExp n M) m := by
  obtain ⟨h0,h3,h4,h5,h6,h7,h8,_⟩ := entry
  exact ⟨h0,h3,h4,h5,h6,h7,h8,hr⟩

private theorem matVecFrame {W c : ℕ} {m z : Memory ℚ}
    (e : Block.Eval (Safe W) EF1FPO.V5EllipsoidMatrix.matVec m c z)
    (f : EF1FPO.V5EllipsoidMatrix.IndexFrame m z) : AddressFrame m z := by
  intro i hi
  rcases hi with hi | hi | hi
  · exact f i (.inl hi)
  · exact f i (.inr (.inl hi))
  · exact e.index_frame (R := 24) (by decide) (by omega)

private theorem centerFrame {W c : ℕ} {m z : Memory ℚ}
    (e : Block.Eval (Safe W) EF1FPO.V5EllipsoidMatrix.centerUpdate m c z)
    (f : EF1FPO.V5EllipsoidMatrix.IndexFrame m z) : AddressFrame m z := by
  intro i hi
  rcases hi with hi | hi | hi
  · exact f i (.inl hi)
  · exact f i (.inr (.inl hi))
  · exact e.index_frame (R := 24) (by decide) (by omega)

private theorem shapeFrame {W c : ℕ} {m z : Memory ℚ}
    (e : Block.Eval (Safe W) EF1FPO.V5EllipsoidMatrix.shapeUpdate m c z)
    (f : EF1FPO.V5EllipsoidMatrix.IndexFrame m z) : AddressFrame m z := by
  intro i hi
  rcases hi with hi | hi | hi
  · exact f i (.inl hi)
  · exact f i (.inr (.inl hi))
  · exact e.index_frame (R := 24) (by decide) (by omega)

private theorem flat_lt {n i j : ℕ} (hi : i < n) (hj : j < n) : i*n+j < n*n := by
  have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at h
  omega

private theorem outside_mtx {m t : Memory ℚ} {p n i : ℕ}
    (f : EF1FPO.V5EllipsoidMatrix.Frame m t p n) (hi : 40≤ i) (ho : Outside p n i) :
    t.data i=m.data i := f i (.inr (.inr ⟨by omega,ho⟩))

private theorem before_mtx {m t : Memory ℚ} {p n i : ℕ}
    (f : EF1FPO.V5EllipsoidMatrix.Frame m t p n) (hi : 40≤ i) (ho : i < p) :
    t.data i=m.data i := outside_mtx f hi (.inl ho)

private theorem coeff_mtx {m t : Memory ℚ} {p n i : ℕ}
    (f : EF1FPO.V5EllipsoidMatrix.Frame m t p n) (h₁ : 6≤ i) (h₂ : i≤11) :
    t.data i=m.data i := f i (.inr (.inl ⟨h₁,h₂⟩))

private theorem swapCell_correct (W a b : ℕ) (s : Memory ℚ)
    (hs : Safe W s) (ha : 40≤a) (hb : 40≤b) (hab : a≠b)
    (pa : s.index 27=a) (pb : s.index 28=b) :
    ∃ t, Block.Eval (Safe W) swapCell s 6 t ∧ t.data a=s.data b ∧ t.data b=s.data a ∧
      t.index 27=a+1 ∧ t.index 28=b+1 ∧
      (∀ i, 40≤ i → i≠a → i≠b → t.data i=s.data i) ∧
      ∀ i, i≠27 → i≠28 → t.index i=s.index i := by
  let x := s.data a
  let y := s.data b
  let s₁ := s.putData 12 x
  let s₂ := s₁.putData 13 y
  let s₃ := s₂.putData a y
  let s₄ := s₃.putData b x
  let s₅ := s₄.putIndex 27 (s.index 27+1)
  let t := s₅.putIndex 28 (s.index 28+1)
  have hs₁ : Safe W s₁ := hs.putData _ (hs _)
  have hs₂ : Safe W s₂ := hs₁.putData _ (hs _)
  have hs₃ : Safe W s₃ := hs₂.putData _ (hs _)
  have hs₄ : Safe W s₄ := hs₃.putData _ (hs _)
  have e₁ : Block.Eval (Safe W) (.op (.load 12 27)) s 1 s₁ := by
    have v : s.data (s.index 27)=x := by rw [pa]
    simpa only [v] using op_load s 12 27 hs (by simpa only [v] using hs₁)
  have e₂ : Block.Eval (Safe W) (.op (.load 13 28)) s₁ 1 s₂ := by
    have v : s₁.data (s₁.index 28)=y := by
      rw [show s₁.index 28 = b by simp [s₁,pb]]
      exact Memory.putData_ne _ (by omega) _
    simpa only [v] using op_load s₁ 13 28 hs₁ (by simpa only [v] using hs₂)
  have e₃ : Block.Eval (Safe W) (.op (.store 27 13)) s₂ 1 s₃ := by
    have p : s₂.index 27=a := pa
    have d : s₂.data 13=y := by simp [s₂]
    simpa only [p,d] using op_store s₂ 27 13 hs₂ (by simpa only [p,d] using hs₃)
  have e₄ : Block.Eval (Safe W) (.op (.store 28 12)) s₃ 1 s₄ := by
    have p : s₃.index 28=b := pb
    have d : s₃.data 12=x := by
      rw [show s₃.data 12=s₂.data 12 from Memory.putData_ne _ (by omega) _]
      simp [s₂,s₁]
    simpa only [p,d] using op_store s₃ 28 12 hs₃ (by simpa only [p,d] using hs₄)
  refine ⟨t,e₁.seq (e₂.seq (e₃.seq (e₄.seq ((op_incr s₄ 27 27 hs₄ hs₄).seq
    ((op_incr s₅ 28 28 hs₄ hs₄).seq (.skip hs₄)))))),
    by simp [t,s₅,s₄,s₃,hab,y],by simp [t,s₅,s₄,x],by simp [t,s₅,pa],by simp [t,pb],?_,?_⟩
  · intro i hi h₁ h₂
    simp [t,s₅,s₄,s₃,s₂,s₁,h₁,h₂,show i≠12 by omega,show i≠13 by omega]
  · intro i h₁ h₂
    simp [t,s₅,s₄,s₃,s₂,s₁,h₁,h₂]

theorem swapWindow_correct (W left right size a b N : ℕ) (m : Memory ℚ)
    (hs : Safe W m) (ha : 40≤a) (hab : a+N≤b)
    (il : m.index left=a) (ir : m.index right=b) (inn : m.index size=N)
    (hl : left<27 ∨ 29 < left) (hr : right<27 ∨ 29 < right) (hn : size<27 ∨ 29 < size) :
    ∃ t, Block.Eval (Safe W) (swapWindow left right size) m (9*N+4) t ∧
      (∀ i < N, t.data (a+i)=m.data (b+i)) ∧ (∀ i < N, t.data (b+i)=m.data (a+i)) ∧
      (∀ i, 40≤ i → Outside a N i → Outside b N i → t.data i=m.data i) ∧
      ∀ i, i<27 ∨ 29 < i → t.index i=m.index i := by
  let s₁ := m.putIndex 27 (m.index left)
  let s := s₁.putIndex 28 (m.index right)
  have esi : s₁.index right = m.index right := Memory.putIndex_ne _ (by omega) _
  have e : Block.Eval (Safe W) (Block.straight [.addrCopy 27 left,.addrCopy 28 right]) m 2 s := by
    exact (op_addrCopy m 27 left hs hs).seq ((by
      simpa only [esi] using op_addrCopy s₁ 28 right hs hs :
      Block.Eval (Safe W) (.op (.addrCopy 28 right)) s₁ 1 s).seq (.skip hs))
  let I (p : ℕ) (t : Memory ℚ) := Safe W t ∧ t.index 29=p ∧ t.index 27=a+p ∧ t.index 28=b+p ∧
    (∀ i < p, t.data (a+i)=m.data (b+i)) ∧ (∀ i < p, t.data (b+i)=m.data (a+i)) ∧
    (∀ i, 40≤ i → Outside a p i → Outside b p i → t.data i=m.data i) ∧
    ∀ i, i<27 ∨ 29 < i → t.index i=m.index i
  have init : I 0 (s.putIndex 29 0) := by
    refine ⟨hs,by simp,by simp [s,s₁,il],by simp [s,ir],by simp,by simp,fun _ _ _ _ => rfl,?_⟩
    intro i hi
    simp [s,s₁,show i≠27 by omega,show i≠28 by omega,show i≠29 by omega]
  obtain ⟨t, et, _, _, _, _, hA, hB, hf, hix⟩ := forRange_invariant_exact (body := swapCell)
    29 size N 6 I s hs init (fun _ _ hu => ⟨hu.1,hu.2.1,(hu.2.2.2.2.2.2.2 size hn).trans inn⟩)
    (by
      intro p hp u ⟨hu,hp',pA,pB,hA,hB,f,ix⟩
      obtain ⟨z,ez,za,zb,zA,zB,zf,zi⟩ := swapCell_correct W (a+p) (b+p) u hu
        (by omega) (by omega) (by omega) pA pB
      have sA : u.data (a+p)=m.data (a+p) := f _ (by omega) (.inr le_rfl) (.inl (by omega))
      have sB : u.data (b+p)=m.data (b+p) := f _ (by omega) (.inr (by omega)) (.inr le_rfl)
      have h29 : z.index 29 = p := (zi 29 (by decide) (by decide)).trans hp'
      refine ⟨z,ez,ez.safe_end,by simp [h29],by simpa [Nat.add_assoc] using zA,by simpa [Nat.add_assoc] using zB,?_,?_,?_,?_⟩
      · intro i hi
        change z.data (a+i)=_
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi
        · exact za.trans sB
        · exact (zf _ (by omega) (by omega) (by omega)).trans (hA i hi)
      · intro i hi
        change z.data (b+i)=_
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi
        · exact zb.trans sA
        · exact (zf _ (by omega) (by omega) (by omega)).trans (hB i hi)
      · intro i hi fa fb
        unfold Outside at fa fb
        exact (zf i hi (by omega) (by omega)).trans (f i hi (by unfold Outside; omega) (by unfold Outside; omega))
      · intro i hi
        exact (Memory.putIndex_ne _ (by omega) _).trans ((zi i (by omega) (by omega)).trans (ix i hi)))
  refine ⟨t,?_,hA,hB,hf,hix⟩
  unfold swapWindow
  rw [show 9*N+4=2+(N*(6+3)+2) by omega]
  exact e.seq et

private theorem zeroHeight : Height 0 (0 : ℚ) := by simp [Height]
private theorem oneHeight : Height 0 (1 : ℚ) := by simp [Height]
private theorem twoHeight : Height 1 (2 : ℚ) := by norm_num [Height]

private theorem natHeight (n : ℕ) : Height n (n : ℚ) := by
  exact ⟨by simpa using (show n ≤ 2^n from Nat.lt_two_pow_self.le), by simpa using Nat.one_le_pow n 2 (by decide)⟩

private theorem powerHeight (p : ℕ) : Height p ((2 : ℚ)^p) := by
  simpa using twoHeight.pow p

private theorem bits_of_height {s W : ℕ} {q : ℚ} (h : Height s q) (b : 3+2*s≤W) :
    ratBits q≤W := h.ratBits.trans b

private theorem prefix_correct (W : ℕ) (m : Memory ℚ) (hs : Safe W m) (hzero : 3≤W) :
    ∃ t, Block.Eval (Safe W) bootStep m 8 t ∧ t.index 18=m.index 40 ∧ t.index 19=m.index 41 ∧
      t.index 14=m.index 43+1 ∧ (∀ i, 7≤ i → i≤11 → t.data i=0) ∧
      (∀ i, 40≤ i → t.data i=m.data i) ∧ AddressFrame m t := by
  let s₁ := m.putIndex 18 (m.index 40)
  let s₂ := s₁.putIndex 19 (m.index 41)
  let s₃ := s₂.putIndex 14 (m.index 43+1)
  let s₄ := s₃.putData 7 0
  let s₅ := s₄.putData 8 0
  let s₆ := s₅.putData 9 0
  let s₇ := s₆.putData 10 0
  let t := s₇.putData 11 0
  have h0 := bits_of_height zeroHeight (by simpa using hzero)
  have h4 : Safe W s₄ := hs.putData _ h0
  have h5 : Safe W s₅ := h4.putData _ h0
  have h6 : Safe W s₆ := h5.putData _ h0
  have h7 : Safe W s₇ := h6.putData _ h0
  have ht : Safe W t := h7.putData _ h0
  have e₁ : Block.Eval (Safe W) (.op (.addrCopy 18 40)) m 1 s₁ := op_addrCopy m 18 40 hs hs
  have e₂ : Block.Eval (Safe W) (.op (.addrCopy 19 41)) s₁ 1 s₂ := op_addrCopy s₁ 19 41 hs hs
  have e₃ : Block.Eval (Safe W) (.op (.incr 14 43)) s₂ 1 s₃ := op_incr s₂ 14 43 hs hs
  have e₄ : Block.Eval (Safe W) (.op (.const 7 0)) s₃ 1 s₄ := op_const s₃ 7 0 hs h4
  have e₅ : Block.Eval (Safe W) (.op (.const 8 0)) s₄ 1 s₅ := op_const s₄ 8 0 h4 h5
  have e₆ : Block.Eval (Safe W) (.op (.const 9 0)) s₅ 1 s₆ := op_const s₅ 9 0 h5 h6
  have e₇ : Block.Eval (Safe W) (.op (.const 10 0)) s₆ 1 s₇ := op_const s₆ 10 0 h6 h7
  have e₈ : Block.Eval (Safe W) (.op (.const 11 0)) s₇ 1 t := op_const s₇ 11 0 h7 ht
  refine ⟨t,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq (e₈.seq (.skip ht)))))))),
    by simp [t,s₇,s₆,s₅,s₄,s₃,s₂,s₁],by simp [t,s₇,s₆,s₅,s₄,s₃,s₂],
    by simp [t,s₇,s₆,s₅,s₄,s₃],?_,?_,?_⟩
  · intro i hi hj
    interval_cases i <;> simp [t,s₇,s₆,s₅,s₄]
  · intro i hi
    simp [t,s₇,s₆,s₅,s₄,s₃,s₂,s₁,show i≠7 by omega,show i≠8 by omega,
      show i≠9 by omega,show i≠10 by omega,show i≠11 by omega]
  · intro i hi
    simp [t,s₇,s₆,s₅,s₄,s₃,s₂,s₁,addr_ne hi (j:=14) (by decide) (by decide),
      addr_ne hi (j:=18) (by decide) (by decide),addr_ne hi (j:=19) (by decide) (by decide)]

private theorem sumHeight (f : ℕ → ℚ) (U n : ℕ) (term : ∀ i < n, Height U (f i)) :
    ∀ p≤n, Height (p*(U+1)) (∑ i ∈ Finset.range p, f i) := by
  intro p hp
  induction p with
  | zero => simpa using zeroHeight
  | succ p ih =>
    rw [Finset.sum_range_succ]
    convert (ih (by omega)).add (term p (by omega)) using 1
    rw [Nat.succ_mul, Nat.add_assoc]

private theorem norm_correct (W n a u : ℕ) (m : Memory ℚ) (hs : Safe W m)
    (ha : 40≤a) (hu : 40≤u) (ia : m.index 4=a) (iu : m.index 5=u) (hn : m.index 0=n)
    (term : ∀ j < n, ratBits (m.data (a+j)*m.data (u+j))≤W)
    (bootStep : ∀ p≤n, ratBits (∑ j ∈ Finset.range p, m.data (a+j)*m.data (u+j))≤W) :
    ∃ t, Block.Eval (Safe W) norm m (9*n+8) t ∧
      t.data 24=(∑ j ∈ Finset.range n, m.data (a+j)*m.data (u+j)) ∧ t.data 12=t.data 24 ∧
      (∀ i, 40≤ i ∨ i=1 ∨ 6≤ i ∧ i≤11 → t.data i=m.data i) ∧
      AddressFrame m t ∧ t.index 14=m.index 14 ∧ t.index 17=m.index 17 ∧ t.data 30=m.data 30 := by
  let s₁ := m.putIndex 20 (m.index 4)
  let s₂ := s₁.putIndex 21 (m.index 5)
  let s := s₂.putIndex 23 (m.index 0)
  have init : Block.Eval (Safe W) (Block.straight [.addrCopy 20 4,.addrCopy 21 5,.addrCopy 23 0]) m 3 s :=
    (op_addrCopy m 20 4 hs hs).seq ((op_addrCopy s₁ 21 5 hs hs).seq
      ((op_addrCopy s₂ 23 0 hs hs).seq (.skip hs)))
  have dh (j : ℕ) : Dense.dotTerm s j=m.data (a+j)*m.data (u+j) := by simp [Dense.dotTerm,s,s₂,s₁,ia,iu]
  have ds (p : ℕ) : Dense.dotPrefix s p=(∑ j ∈ Finset.range p, m.data (a+j)*m.data (u+j)) := by
    simp only [Dense.dotPrefix,dh]
  obtain ⟨z,ez,zf⟩ := Dense.dotBlock_correct (fun q : ℚ => ratBits q≤W) s n hs
    (by simp [s,s₂,s₁,ia]; omega) (by simp [s,s₂,s₁,iu]; omega) (by simp [s,s₂,s₁,hn])
    (fun j hj => by rw [dh]; exact term j hj) (fun p hp => by rw [ds]; exact bootStep p hp)
  let z₁ := z.putData 24 (z.data 20)
  let t := z₁.putData 12 (z₁.data 20)
  have hz₁ : Safe W z₁ := ez.safe_end.putData _ (ez.safe_end 20)
  have ht : Safe W t := hz₁.putData _ (hz₁ 20)
  have last : Block.Eval (Safe W) (Block.straight [.copy 24 20,.copy 12 20]) z 2 t :=
    (op_copy z 24 20 ez.safe_end hz₁).seq ((op_copy z₁ 12 20 hz₁ ht).seq (.skip ht))
  have e : Block.Eval (Safe W) norm m (9*n+8) t := by
    unfold norm
    rw [show 9*n+8=3+((9*n+3)+2) by omega]
    exact init.seq (ez.seq last)
  have fix (i : ℕ) (hi : i<20 ∨ 23 < i) (hne : i≠24) (h12 : i≠12) : t.data i=m.data i := by
    simpa [t,z₁,s,s₂,s₁,hne,h12] using zf.dataFrame i hi
  have ix (i : ℕ) (hi : i<20 ∨ 23 < i) : t.index i=m.index i := by
    have h20 : i≠20 := by omega
    have h21 : i≠21 := by omega
    have h23 : i≠23 := by omega
    simpa [t,z₁,s,s₂,s₁,h20,h21,h23] using zf.indexFrame i (by omega)
  refine ⟨t,e,?_,by simp [t,z₁],fun i hi => fix i (by omega) (by omega) (by omega),fun i hi => ix i (by omega),
    ix 14 (by decide),ix 17 (by decide),fix 30 (by decide) (by decide) (by decide)⟩
  simpa [t,z₁,ds] using zf.sum

private theorem dimension_correct (W n : ℕ) (m : Memory ℚ) (hs : Safe W m)
    (hn : m.index 0=n) (wide : 3+2*n≤W) :
    ∃ t, Block.Eval (Safe W) dimension m (4*n+4) t ∧ t.data 33=(n : ℚ) ∧ t.data 35=1 ∧
      (∀ i, i≠33 → i≠35 → t.data i=m.data i) ∧ ∀ i, i≠15 → t.index i=m.index i := by
  let z := m.putData 33 0
  let s := z.putData 35 1
  have h0 := bits_of_height zeroHeight (by omega : 3+2*0≤W)
  have h1 := bits_of_height oneHeight (by omega : 3+2*0≤W)
  have hz : Safe W z := hs.putData _ h0
  have hS : Safe W s := hz.putData _ h1
  have ei : Block.Eval (Safe W) (Block.straight [.const 33 0,.const 35 1]) m 2 s :=
    (op_const m 33 0 hs hz).seq ((op_const z 35 1 hz hS).seq (.skip hS))
  let I (p : ℕ) (u : Memory ℚ) := Safe W u ∧ u.index 15=p ∧ u.data 33=(p : ℚ) ∧ u.data 35=1 ∧
    (∀ i, i≠33 → i≠35 → u.data i=m.data i) ∧ ∀ i, i≠15 → u.index i=m.index i
  have init : I 0 (s.putIndex 15 0) := by
    exact ⟨hS,by simp,by simp [s,z],by simp [s],fun i hi hj => by simp [s,z,hi,hj],
      fun i hi => by simp [s,z,hi]⟩
  obtain ⟨t,et,_,_,tv,t1,tf,ti⟩ := forRange_invariant_exact (body := .op (.add 33 33 35))
    15 0 n 1 I s hS init (fun _ _ u => ⟨u.1,u.2.1,(u.2.2.2.2.2 0 (by decide)).trans hn⟩) (by
      intro p hp u ⟨hu,ui,uv,u1,uf,uix⟩
      let v := u.putData 33 (u.data 33+u.data 35)
      have next : u.data 33+u.data 35 = ((p+1 : ℕ) : ℚ) := by rw [uv,u1,Nat.cast_add,Nat.cast_one]
      have safe : Safe W v := hu.putData _ (by rw [next]; exact bits_of_height (natHeight _) (by omega))
      refine ⟨v,op_add u 33 33 35 hu safe,safe,by simp [v,ui],by simpa [v] using next,
        by simp [v,u1],fun i hi hj => by simp [v,hi,uf i hi hj],fun i hi => by simp [v,hi,uix i hi]⟩)
  refine ⟨t,?_,tv,t1,tf,ti⟩
  unfold dimension
  rw [show 4*n+4=2+(n*(1+3)+2) by omega]
  exact ei.seq et

private theorem rounding_correct (W b t e : ℕ) (m : Memory ℚ) (hs : Safe W m)
    (ib : m.index 43=b) (it : m.index 44=t) (ge : m.data 30=(2 : ℚ)^e)
    (wb : 3+b≤W) (wt : 3+t≤W) :
    ∃ z, Block.Eval (Safe W) rounding m (4*b+4*t+7) z ∧
      EF1FPO.V5EllipsoidMatrix.GridAt b e z ∧ z.data 34=(2 : ℚ)^t ∧
      (∀ i, i≠1 → i≠6 → i≠34 → z.data i=m.data i) ∧ ∀ i, i≠15 → z.index i=m.index i := by
  obtain ⟨s,rs,sb,sf,si⟩ := EF1FPO.V5EllipsoidRAM.pow2_correct 1 15 43 b W m hs (by decide) ib wb
  obtain ⟨v,rv,vt,vf,vi⟩ := EF1FPO.V5EllipsoidRAM.pow2_correct 34 15 44 t W s rs.safe_end (by decide)
    ((si 44 (by decide)).trans it) wt
  let z := v.putData 6 (v.data 30)
  have hv : Safe W v := rv.safe_end
  have rz : Block.Eval (Safe W) (.op (.copy 6 30)) v 1 z :=
    op_copy v 6 30 hv (hv.putData _ (hv 30))
  refine ⟨z,?_,⟨?_,?_⟩,?_,?_,fun i hi => (vi i hi).trans (si i hi)⟩
  · unfold rounding
    rw [show 4*b+4*t+7=(4*b+3)+((4*t+3)+1) by omega]
    exact rs.seq (rv.seq rz)
  · exact (Memory.putData_ne _ (by decide) _).trans ((vf 1 (by decide)).trans sb)
  · exact (Memory.putData_same _ _ _).trans ((vf 30 (by decide)).trans ((sf 30 (by decide)).trans ge))
  · exact (Memory.putData_ne _ (by decide) _).trans vt
  · intro i h1 h6 h34
    exact (Memory.putData_ne _ h6 _).trans ((vf i h34).trans (sf i h1))

private def keepsIndexOp (i : ℕ) : Instr → Bool
  | .addrConst d _ | .addrCopy d _ | .incr d _ | .decr d _ | .addrLoad d _ => decide (i≠d)
  | .addrStore _ _ => false
  | _ => true

private def keepsIndex (i : ℕ) : Block → Bool
  | .skip => true
  | Block.op ins => keepsIndexOp i ins
  | .seq a b | .branch _ a b => keepsIndex i a && keepsIndex i b
  | .loop _ a => keepsIndex i a

private theorem protectsIndex {W k i : ℕ} {b : Block} {m t : Memory ℚ}
    (e : Block.Eval (Safe W) b m k t) (keeps : keepsIndex i b=true) : t.index i=m.index i := by
  induction e with
  | skip => rfl
  | @op ins m t _ _ run =>
    have eq := congrArg (fun x : Option (State ℚ) => x.map (fun s => s.index i)) (run 0)
    cases ins with
    | addrConst d _ | addrCopy d _ | incr d _ | decr d _ | addrLoad d _ =>
      have hn : i≠d := of_decide_eq_true keeps
      simpa only [execInstr,Memory.atPC,State.putIndex,Option.map_some,Option.some.injEq,
        Function.update_of_ne hn] using eq.symm
    | addrStore _ _ => contradiction
    | div d x y =>
      by_cases h : m.data y=0
      · simp [execInstr,Memory.atPC,h] at eq
      · simpa [execInstr,Memory.atPC,State.putData,h] using eq.symm
    | const _ _ | copy _ _ | add _ _ _ | sub _ _ _ | mul _ _ _ | load _ _ | store _ _ =>
      simpa [execInstr,Memory.atPC,State.putData] using eq.symm
    | branchLT _ _ _ _ | branchAddrLT _ _ _ _ | jump _ | halt _ =>
      simpa [execInstr,Memory.atPC,State.putData] using eq.symm
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp keeps
    exact (ih₂ b).trans (ih₁ a)
  | branchTrue _ _ ih => exact ih (Bool.and_eq_true_iff.mp keeps).1
  | branchFalse _ _ ih => exact ih (Bool.and_eq_true_iff.mp keeps).2
  | loopFalse => rfl
  | loopTrue _ _ _ ih₁ ih₂ => exact (ih₂ keeps).trans (ih₁ keeps)

private theorem highBound {H : ℕ} {q : ℚ} (hq : Height H q) : q≤(2 : ℚ)^H := by
  have hp : (0 : ℚ) < q.den := Nat.cast_pos.mpr q.den_pos
  have h₁ : (1 : ℚ)≤q.den := by exact_mod_cast q.den_pos
  have hn : (q.num : ℚ)≤(2 : ℚ)^H := by
    have habs : (q.num.natAbs : ℚ)≤(2 : ℚ)^H := by exact_mod_cast hq.1
    rw [Nat.cast_natAbs,Int.cast_abs] at habs
    exact (le_abs_self _).trans habs
  rw [← q.num_div_den,div_le_iff₀ hp]
  exact hn.trans (le_mul_of_one_le_right (by positivity) h₁)

private theorem sqrtHeight (H e : ℕ) (q : ℚ) (hq : Height H q) :
    Height (H+3*e+1) (EF1FPO.V5EllipsoidSqrt.sqrtUpper q ((2 : ℚ)^e)) := by
  let B := H+2*e
  have hx : q*((2 : ℚ)^e)^2 ≤ (2 : ℚ)^B := by
    calc
      _ ≤ (2 : ℚ)^H*((2 : ℚ)^e)^2 := mul_le_mul_of_nonneg_right (highBound hq) (sq_nonneg _)
      _ = _ := by dsimp only [B]; rw [pow_add,mul_comm 2 e,pow_mul]
  have hceil : Nat.ceil (q*((2 : ℚ)^e)^2) ≤ 2^B := by
    apply Nat.ceil_le.mpr
    simpa using hx
  let z := Nat.sqrt (Nat.ceil (q*((2 : ℚ)^e)^2))+1
  have hz : z≤2^(B+1) := by
    have hh := (Nat.sqrt_le_self (Nat.ceil (q*((2 : ℚ)^e)^2))).trans hceil
    have hpos : 0 < (2^B : ℕ) := by positivity
    rw [pow_succ]
    dsimp [z]
    omega
  have hc : Height (B+1) (z : ℚ) := ⟨by simpa using hz,by simp [Nat.one_le_pow]⟩
  exact (hc.div (powerHeight e)).mono (by dsimp only [B]; omega)

private theorem sqrtPos (e : ℕ) (q : ℚ) :
    0 < EF1FPO.V5EllipsoidSqrt.sqrtUpper q ((2 : ℚ)^e) := by
  unfold EF1FPO.V5EllipsoidSqrt.sqrtUpper
  positivity

private theorem direction_prefix (n : ℕ) (L : Layout) (m : Memory ℚ) (i : Fin n) :
    direction n L m i = EF1FPO.V5EllipsoidMatrix.dotPrefix n L m i.val n := by
  rw [direction,Matrix.mulVec_apply_eq_sum]
  let f (j : ℕ) := m.data (L.A+i.val*n+j)*m.data (L.a+j)
  change (∑ j : Fin n, f j.val) = ∑ j ∈ Finset.range n, f j
  exact Fin.sum_univ_eq_sum_range f n

private theorem form_range (n : ℕ) (L : Layout) (m : Memory ℚ) (f : ℕ → ℚ)
    (a : ℕ → ℚ) (ha : ∀ i : Fin n, a i.val=normal n L m i)
    (hf : ∀ i : Fin n, f i.val=direction n L m i) :
    (∑ i ∈ Finset.range n, a i*f i)=quadratic n L m := by
  let g (i : ℕ) := a i*f i
  calc
    (∑ i ∈ Finset.range n, a i*f i) = ∑ i : Fin n, a i.val*f i.val :=
      (Fin.sum_univ_eq_sum_range g n).symm
    _ = _ := by
      unfold quadratic dotProduct
      exact Finset.sum_congr rfl (fun i _ => by rw [ha,hf])

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
private theorem coeff_correct (W n e H h : ℕ) (m : Memory ℚ) (hs : Safe W m)
    (dim : 2≤n) (dq : 0 < m.data 12) (dr : 0 < m.data 27)
    (d33 : m.data 33=(n : ℚ)) (d35 : m.data 35=1) (d34 : m.data 34=(2 : ℚ)^accuracyExp n)
    (d6 : m.data 6=(2 : ℚ)^e) (hq : Height H (m.data 12)) (hr : Height H (m.data 27))
    (fit : 4*n+2*accuracyExp n+H+e+4≤h) (wide : 3+2*h≤W) :
    ∃ t, Block.Eval (Safe W) coeff m 13 t ∧
      t.data 7=alpha n ∧ t.data 8=beta n (m.data 12) ∧ t.data 9=gamma n (m.data 27) ∧
      t.data 10=rho n ∧ t.data 11=delta n e ∧
      (∀ i, 7≤ i → i≤11 → Height h (t.data i)) ∧
      (∀ i, i=1 ∨ i=6 ∨ 40≤ i → t.data i=m.data i) ∧ t.index=m.index := by
  let x1 := (2 : ℚ)
  let s1 := m.putData 36 x1
  let x2 := (n : ℚ)+1
  let s2 := s1.putData 37 x2
  let x3 := (n : ℚ)*(n : ℚ)
  let s3 := s2.putData 38 x3
  let x4 := x3-1
  let s4 := s3.putData 39 x4
  let x5 := x3/x4
  let s5 := s4.putData 7 x5
  let x6 := x2*m.data 12
  let s6 := s5.putData 38 x6
  let x7 := x1/x6
  let s7 := s6.putData 8 x7
  let x8 := x2*m.data 27
  let s8 := s7.putData 38 x8
  let x9 := 1/x8
  let s9 := s8.putData 9 x9
  let x10 := 1/((2 : ℚ)^accuracyExp n)
  let s10 := s9.putData 38 x10
  let x11 := 1+x10
  let s11 := s10.putData 38 x11
  let x12 := x11*x11
  let s12 := s11.putData 10 x12
  let x13 := (n : ℚ)/(2 : ℚ)^e
  let s13 := s12.putData 11 x13
  have hn : (1 : ℚ) < n := by exact_mod_cast (show 1 < n by omega)
  have ha : x4 ≠ 0 := by
    dsimp [x4,x3]
    exact sub_ne_zero.mpr (ne_of_gt (by rw [← pow_two]; exact one_lt_pow₀ hn (by decide)))
  have hnp : (0 : ℚ) < x2 := by dsimp [x2]; positivity
  have hb : x6 ≠ 0 := ne_of_gt (mul_pos hnp dq)
  have hc : x8 ≠ 0 := ne_of_gt (mul_pos hnp dr)
  have hg : (2 : ℚ)^accuracyExp n ≠ 0 := by positivity
  have hd : (2 : ℚ)^e ≠ 0 := by positivity
  have hx1 : Height (1) x1 := twoHeight
  have safe1 : Safe W s1 := hs.putData _ (bits_of_height hx1 (by omega))
  have hx2 : Height (n+1) x2 := by simpa using (natHeight n).add oneHeight
  have safe2 : Safe W s2 := safe1.putData _ (bits_of_height hx2 (by omega))
  have hx3 : Height (n+n) x3 := (natHeight n).mul (natHeight n)
  have safe3 : Safe W s3 := safe2.putData _ (bits_of_height hx3 (by omega))
  have hx4 : Height (n+n+1) x4 := by simpa using hx3.sub oneHeight
  have safe4 : Safe W s4 := safe3.putData _ (bits_of_height hx4 (by omega))
  have hx5 : Height ((n+n)+(n+n+1)) x5 := hx3.div hx4
  have safe5 : Safe W s5 := safe4.putData _ (bits_of_height hx5 (by omega))
  have hx6 : Height (n+1+H) x6 := hx2.mul hq
  have safe6 : Safe W s6 := safe5.putData _ (bits_of_height hx6 (by omega))
  have hx7 : Height (1+(n+1+H)) x7 := hx1.div hx6
  have safe7 : Safe W s7 := safe6.putData _ (bits_of_height hx7 (by omega))
  have hx8 : Height (n+1+H) x8 := hx2.mul hr
  have safe8 : Safe W s8 := safe7.putData _ (bits_of_height hx8 (by omega))
  have hx9 : Height (0+(n+1+H)) x9 := oneHeight.div hx8
  have safe9 : Safe W s9 := safe8.putData _ (bits_of_height hx9 (by omega))
  have hx10 : Height (0+accuracyExp n) x10 := oneHeight.div (powerHeight _)
  have safe10 : Safe W s10 := safe9.putData _ (bits_of_height hx10 (by omega))
  have hx11 : Height (0+(0+accuracyExp n)+1) x11 := oneHeight.add hx10
  have safe11 : Safe W s11 := safe10.putData _ (bits_of_height hx11 (by omega))
  have hx12 : Height ((0+(0+accuracyExp n)+1)+(0+(0+accuracyExp n)+1)) x12 := hx11.mul hx11
  have safe12 : Safe W s12 := safe11.putData _ (bits_of_height hx12 (by omega))
  have hx13 : Height (n+e) x13 := (natHeight n).div (powerHeight e)
  have safe13 : Safe W s13 := safe12.putData _ (bits_of_height hx13 (by omega))
  have run1 : Block.Eval (Safe W) (.op (.const 36 2)) m 1 s1 := by
    exact op_const m 36 2 hs safe1
  have run2 : Block.Eval (Safe W) (.op (.add 37 33 35)) s1 1 s2 := by
    have v : s1.data 33 + s1.data 35 = x2 := by simp [x2,s1,d33,d35,d34,d6]
    simpa only [v] using op_add s1 37 33 35 safe1 (by simpa only [v] using safe2)
  have run3 : Block.Eval (Safe W) (.op (.mul 38 33 33)) s2 1 s3 := by
    have v : s2.data 33 * s2.data 33 = x3 := by simp [x3,s2,s1,d33,d35,d34,d6]
    simpa only [v] using op_mul s2 38 33 33 safe2 (by simpa only [v] using safe3)
  have run4 : Block.Eval (Safe W) (.op (.sub 39 38 35)) s3 1 s4 := by
    have v : s3.data 38 - s3.data 35 = x4 := by simp [x4,s3,s2,s1,d33,d35,d34,d6]
    simpa only [v] using op_sub s3 39 38 35 safe3 (by simpa only [v] using safe4)
  have run5 : Block.Eval (Safe W) (.op (.div 7 38 39)) s4 1 s5 := by
    have de : s4.data 39 = x4 := by simp [x5,s4,s3,s2,s1,d33,d35,d34,d6]
    have nz : s4.data 39 ≠ 0 := de.symm ▸ ha
    have v : s4.data 38 / s4.data 39 = x5 := by simp [x5,s4,s3,s2,s1,d33,d35,d34,d6]
    simpa only [v] using op_div s4 7 38 39 nz safe4 (by simpa only [v] using safe5)
  have run6 : Block.Eval (Safe W) (.op (.mul 38 37 12)) s5 1 s6 := by
    have v : s5.data 37 * s5.data 12 = x6 := by simp [x6,s5,s4,s3,s2,s1,d33,d35,d34,d6]
    simpa only [v] using op_mul s5 38 37 12 safe5 (by simpa only [v] using safe6)
  have run7 : Block.Eval (Safe W) (.op (.div 8 36 38)) s6 1 s7 := by
    have de : s6.data 38 = x6 := by simp [x7,s6,s5,s4,s3,s2,s1,d33,d35,d34,d6]
    have nz : s6.data 38 ≠ 0 := de.symm ▸ hb
    have v : s6.data 36 / s6.data 38 = x7 := by simp [x7,s6,s5,s4,s3,s2,s1,d33,d35,d34,d6]
    simpa only [v] using op_div s6 8 36 38 nz safe6 (by simpa only [v] using safe7)
  have run8 : Block.Eval (Safe W) (.op (.mul 38 37 27)) s7 1 s8 := by
    have v : s7.data 37 * s7.data 27 = x8 := by simp [x8,s7,s6,s5,s4,s3,s2,s1,d33,d35,d34,d6]
    simpa only [v] using op_mul s7 38 37 27 safe7 (by simpa only [v] using safe8)
  have run9 : Block.Eval (Safe W) (.op (.div 9 35 38)) s8 1 s9 := by
    have de : s8.data 38 = x8 := by simp [x9,s8,s7,s6,s5,s4,s3,s2,s1,d33,d35,d34,d6]
    have nz : s8.data 38 ≠ 0 := de.symm ▸ hc
    have v : s8.data 35 / s8.data 38 = x9 := by simp [x9,s8,s7,s6,s5,s4,s3,s2,s1,d33,d35,d34,d6]
    simpa only [v] using op_div s8 9 35 38 nz safe8 (by simpa only [v] using safe9)
  have run10 : Block.Eval (Safe W) (.op (.div 38 35 34)) s9 1 s10 := by
    have de : s9.data 34 = (2 : ℚ)^accuracyExp n := by simp [x10,s9,s8,s7,s6,s5,s4,s3,s2,s1,d33,d35,d34,d6]
    have nz : s9.data 34 ≠ 0 := de.symm ▸ hg
    have v : s9.data 35 / s9.data 34 = x10 := by simp [x10,s9,s8,s7,s6,s5,s4,s3,s2,s1,d33,d35,d34,d6]
    simpa only [v] using op_div s9 38 35 34 nz safe9 (by simpa only [v] using safe10)
  have run11 : Block.Eval (Safe W) (.op (.add 38 35 38)) s10 1 s11 := by
    have v : s10.data 35 + s10.data 38 = x11 := by simp [x11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,d33,d35,d34,d6]
    simpa only [v] using op_add s10 38 35 38 safe10 (by simpa only [v] using safe11)
  have run12 : Block.Eval (Safe W) (.op (.mul 10 38 38)) s11 1 s12 := by
    have v : s11.data 38 * s11.data 38 = x12 := by simp [x12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,d33,d35,d34,d6]
    simpa only [v] using op_mul s11 10 38 38 safe11 (by simpa only [v] using safe12)
  have run13 : Block.Eval (Safe W) (.op (.div 11 33 6)) s12 1 s13 := by
    have de : s12.data 6 = (2 : ℚ)^e := by simp [x13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,d33,d35,d34,d6]
    have nz : s12.data 6 ≠ 0 := de.symm ▸ hd
    have v : s12.data 33 / s12.data 6 = x13 := by simp [x13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,d33,d35,d34,d6]
    simpa only [v] using op_div s12 11 33 6 nz safe12 (by simpa only [v] using safe13)
  refine ⟨s13,(run1.seq (run2.seq (run3.seq (run4.seq (run5.seq (run6.seq (run7.seq (run8.seq (run9.seq (run10.seq (run11.seq (run12.seq (run13.seq (.skip safe13)))))))))))))),?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp [s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,x5,x4,x3,alpha,pow_two]
  · simp [s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,x7,x6,x2,x1,beta]
  · simp [s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,x9,x8,x2,gamma]
  · simp [s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,x12,x11,x10,rho,pow_two]
  · simp [s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,x13,delta]
  · intro i hi hj
    interval_cases i
    · simpa [s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1] using hx5.mono (show (n+n)+(n+n+1)≤h by omega)
    · simpa [s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1] using hx7.mono (show 1+(n+1+H)≤h by omega)
    · simpa [s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1] using hx9.mono (show 0+(n+1+H)≤h by omega)
    · simpa [s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1] using hx12.mono (show (0+(0+accuracyExp n)+1)+(0+(0+accuracyExp n)+1)≤h by omega)
    · simpa [s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1] using hx13.mono (show n+e≤h by omega)
  · intro i hi
    have hne : i≠7 ∧ i≠8 ∧ i≠9 ∧ i≠10 ∧ i≠11 ∧ i≠36 ∧ i≠37 ∧ i≠38 ∧ i≠39 := by omega
    obtain ⟨h7,h8,h9,h10,h11,h36,h37,h38,h39⟩ := hne
    simp [s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,h7,h8,h9,h10,h11,h36,h37,h38,h39]


private def prelude (tail : Fragment) : Fragment :=
  Fragment.seq (.ofBlock bootStep) <|
  Fragment.seq (.ofBlock V5EllipsoidSqrtBounds.setup) <|
  Fragment.seq (.ofBlock V5EllipsoidMatrix.matVec) <|
  Fragment.seq (.ofBlock norm) <|
  Fragment.seq (V5EllipsoidSqrt.fragment 24 16 17) <|
  Fragment.seq (.ofBlock dimension) <|
  Fragment.seq (.ofBlock rounding) <|
  Fragment.seq (.ofBlock coeff) tail

private def suffix : Fragment :=
  Fragment.seq (.ofBlock V5EllipsoidMatrix.centerUpdate) <|
  Fragment.seq (.ofBlock V5EllipsoidMatrix.shapeUpdate) <|
  Fragment.seq (.ofBlock (swapWindow 3 8 42)) (.ofBlock (swapWindow 6 7 0))

private def prepareCost (n M k : ℕ) : ℕ :=
  8+(4*V5EllipsoidSqrtBounds.gridExponent n k+4)+V5EllipsoidMatrix.matVecCost n+(9*n+8)+
  (14*V5EllipsoidSqrtBounds.rootExponent n M+13)+(4*n+4)+
  (4*bracketExp n M+4*accuracyExp n+7)+13

private def publishCost (n M : ℕ) : ℕ :=
  V5EllipsoidMatrix.centerCost n (bracketExp n M)+V5EllipsoidMatrix.shapeCost n (bracketExp n M)+
  (9*(n*n)+4)+(9*n+4)

private structure Prepared (n M k : ℕ) (L : Layout) (m x : Memory ℚ) : Prop where
  safe : Safe (width n M k) x
  indexFrame : AddressFrame m x
  bracket : x.index 14=bracketExp n M+1
  grid : V5EllipsoidMatrix.GridAt (bracketExp n M) (V5EllipsoidSqrtBounds.gridExponent n k) x
  inputs : V5EllipsoidMatrix.OldShort (matrixHeight n M) L n x
  form : V5EllipsoidMatrix.FormShort n (matrixHeight n M) L x
  dataFrame : ∀ i, 40≤ i → Outside L.u n i → x.data i=m.data i
  u : ∀ i : Fin n, x.data (L.u+i.val)=direction n L m i
  acoef : x.data 7=alpha n
  bcoef : x.data 8=beta n (quadratic n L m)
  ccoef : x.data 9=gamma n (V5EllipsoidSqrt.sqrtUpper (quadratic n L m)
    ((2 : ℚ)^V5EllipsoidSqrtBounds.gridExponent n k))
  rcoef : x.data 10=rho n
  dcoef : x.data 11=delta n (V5EllipsoidSqrtBounds.gridExponent n k)

private theorem raw_le (n h : ℕ) : 3*h ≤ V5EllipsoidMatrix.rawHeight n h := by
  unfold V5EllipsoidMatrix.rawHeight
  omega

private theorem schedule_arithmetic (n S M H T E e h R b W : ℕ)
    (he : e≤E) (hs : 3+2*(S+M)≤H) (hh : 64*(H+T+n+E+1)=h)
    (hr : 3*h≤R) (hb : R+E+1=b) (hw : W=10*(R+b+e+1)) :
    3+2*h≤W ∧ H≤W ∧ 4*n+2*T+H+e+4≤h ∧ S≤h ∧ M≤h ∧
      3+2*n≤W ∧ 3+b≤W ∧ 3+T≤W := by omega

private theorem bounded_root_arithmetic (Q e H : ℕ) (hc : 3+2*(Q+2*e)≤H) :
    Q+3*e+1≤H ∧ Q≤H ∧ 3+2*Q≤H := by omega

set_option maxHeartbeats 2000000 in
private theorem preparation_correct (n M k : ℕ) (L : Layout) (m : Memory ℚ) (a : Fin n → ℤ)
    (dim : 2≤n) (valid : L.Valid n) (low : 40≤L.A) (entry : Addresses n M k L m)
    (safe : Safe (width n M k) m) (hk : k≤EF1FPO.V5EllipsoidSqrtBounds.stepLimit n M)
    (ha : ∀ i, (a i).natAbs≤M) (wire : ∀ i, normal n L m i = (a i : ℚ))
    (hA : ∀ i j, (matrix n L m i j).num.natAbs.size+(matrix n L m i j).den.size≤EF1FPO.V5EllipsoidSqrtBounds.stateWidth n k)
    (hc : ∀ i, (center n L m i).num.natAbs.size+(center n L m i).den.size≤EF1FPO.V5EllipsoidSqrtBounds.stateWidth n k)
    (positive : 0 < quadratic n L m) :

    ∃ x, Prepared n M k L m x ∧ ∀ (tail : Fragment) (T : ℕ) (z : Memory ℚ),
      tail.Run (fun q : ℚ => ratBits q≤width n M k) x T z →
      (prelude tail).Run (fun q : ℚ => ratBits q≤width n M k) m (prepareCost n M k+T) z := by
  let S := V5EllipsoidSqrtBounds.stateWidth n (V5EllipsoidSqrtBounds.stepLimit n M)
  let U := n*(S+M+1)
  let Q := V5EllipsoidSqrtBounds.formHeight n M
  let H := V5EllipsoidSqrtBounds.scalarBudget n M
  let E := capGrid n M
  let e := V5EllipsoidSqrtBounds.gridExponent n k
  let h := matrixHeight n M
  let b := bracketExp n M
  let W := width n M k
  let q := quadratic n L m
  let root := V5EllipsoidSqrt.sqrtUpper q ((2 : ℚ)^e)
  obtain ⟨vA,va,vu,vc,vC,vS⟩ := id valid
  have sizes : V5EllipsoidSqrtBounds.stateWidth n k ≤ S := by
    dsimp [S,V5EllipsoidSqrtBounds.stateWidth]; omega
  have he : e≤E := by dsimp [e,E,capGrid,V5EllipsoidSqrtBounds.gridExponent]; omega
  have wS : 3+2*(S+M)≤H := le_max_left ..
  have hh : 64*(H+accuracyExp n+n+E+1)=h := rfl
  have hw : W=V5EllipsoidMatrix.width n h b e := rfl
  have hb : V5EllipsoidMatrix.rawHeight n h+E+1=b := rfl
  have hw' : W=10*(V5EllipsoidMatrix.rawHeight n h+b+e+1) := rfl
  obtain ⟨hx,hwH,coeffFit,Sh,Mh,dimW,bracketW,accW⟩ := schedule_arithmetic n S M H
    (accuracyExp n) E e h (V5EllipsoidMatrix.rawHeight n h) b W he wS hh (raw_le n h) hb hw'
  clear hh hb hw hw' wS
  have hAt (i j : Fin n) : Height S (matrix n L m i j) := (V5EllipsoidSqrtBounds.of_size (hA i j)).mono sizes
  have hct (i : Fin n) : Height S (center n L m i) := (V5EllipsoidSqrtBounds.of_size (hc i)).mono sizes
  have hat (i : Fin n) : Height M (normal n L m i) := by
    rw [wire i]
    exact ⟨by simpa using (ha i).trans (show M≤2^M from Nat.lt_two_pow_self.le),
      by simpa using Nat.one_le_pow M 2 (by decide)⟩
  have wire_eq : normal n L m = fun i => (a i : ℚ) := funext wire
  have env := V5EllipsoidSqrtBounds.step_envelope (matrix n L m) (center n L m) a hk ha hA hc
  dsimp only at env
  rw [← wire_eq] at env
  obtain ⟨qH,qCap,_,_,_,rootW⟩ := env
  change Height Q q at qH
  change q*((2:ℚ)^e)^2≤((2:ℚ)^V5EllipsoidSqrtBounds.rootExponent n M)^2-1 at qCap
  change V5EllipsoidSqrt.width (V5EllipsoidSqrtBounds.rootExponent n M) e Q≤H at rootW
  have qW : 3+2*(Q+2*e)≤H := (le_max_left ..).trans rootW
  obtain ⟨qroot,QH,QW⟩ := bounded_root_arithmetic Q e H qW
  have rH : Height H root := (sqrtHeight Q e q qH).mono qroot
  obtain ⟨p,ep,p18,p19,p14,pzero,pd,pi⟩ := prefix_correct W m safe ((show 3 ≤ 3+2*h by omega).trans hx)
  obtain ⟨m₀,e₀,m₀root,m₀grid,m₀d,m₀i⟩ := V5EllipsoidSqrtBounds.setup_correct n M k W p
    ep.safe_end hwH hk (p18.trans entry.2.2.2.2.2.2.2.1) (p19.trans entry.2.2.2.2.2.2.2.2.1)
  have i₀ : AddressFrame m m₀ := pi.then_ fun j hj => m₀i j (by omega) (by omega)
  have a₀ := entry.preserve i₀
  have b₀ : m₀.index 14=b+1 := (m₀i 14 (by decide) (by decide)).trans (p14.trans
    (congrArg (fun x : ℕ => x+1) entry.2.2.2.2.2.2.2.2.2.2.1))
  have d₀ (i : ℕ) (hi : 40≤ i) : m₀.data i=m.data i := (m₀d i (by omega)).trans (pd i hi)
  have short₀ : V5EllipsoidMatrix.OldShort h L n m₀ := by
    refine ⟨fun i hi j hj => ?_,fun i hi => ?_,fun i hi => ?_,fun i hi hj => ?_⟩
    · rw [d₀ _ (by omega)]; exact (hAt ⟨i,hi⟩ ⟨j,hj⟩).mono Sh
    · rw [d₀ _ (by omega)]; exact (hat ⟨i,hi⟩).mono Mh
    · rw [d₀ _ (by omega)]; exact (hct ⟨i,hi⟩).mono Sh
    · rw [m₀d i (by omega),pzero i hi hj]; exact zeroHeight.mono (by omega)
  obtain ⟨v,ev,vf,vi,vs,vuval⟩ := V5EllipsoidMatrix.matVec_correct n h b e L m₀ valid
    (mtxAddresses a₀ b₀) e₀.safe_end short₀
  have iv : AddressFrame m v := i₀.then_ (matVecFrame ev vi)
  have av := entry.preserve iv
  have dv (i : ℕ) (hi : 40≤ i) (ho : Outside L.u n i) : v.data i=m.data i :=
    (outside_mtx vf hi ho).trans (d₀ i hi)
  have vr : v.index 17=V5EllipsoidSqrtBounds.rootExponent n M :=
    (protectsIndex ev (i := 17) (by decide)).trans m₀root
  have vg : v.data 30=(2 : ℚ)^e := (vf 30 (.inr (.inr ⟨by decide,.inl (by omega)⟩))).trans m₀grid
  have vform (i : Fin n) : v.data (L.u+i.val)=direction n L m i := by
    rw [vuval i.val i.isLt, direction_prefix]
    unfold V5EllipsoidMatrix.dotPrefix
    apply Finset.sum_congr rfl
    intro j hj
    rw [d₀ (L.A+i.val*n+j) (by omega), d₀ (L.a+j) (by omega)]
  have vnormal (i : Fin n) : v.data (L.a+i.val)=normal n L m i :=
    dv _ (by omega) (.inl (by have := i.isLt; omega))
  have htvec (i : Fin n) : Height U (direction n L m i) := by
    rw [direction_prefix]
    exact sumHeight (fun j => m.data (L.A+i.val*n+j)*m.data (L.a+j)) (S+M) n
      (fun j hj => (hAt i ⟨j,hj⟩).mul (hat ⟨j,hj⟩)) n le_rfl
  have hterm (i : ℕ) (hi : i < n) : Height (U+M) (v.data (L.a+i)*v.data (L.u+i)) := by
    rw [vnormal ⟨i,hi⟩,vform ⟨i,hi⟩, Nat.add_comm U M]
    exact (hat ⟨i,hi⟩).mul (htvec ⟨i,hi⟩)
  have hQdef : Q=n*(U+M+1) := rfl
  have tq : U+M≤Q := by
    rw [hQdef]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨vQ,eq,vqq,vQcopy,vQd,vQi,vQ14,vQ17,vQ30⟩ := norm_correct W n L.a L.u v ev.safe_end
    (by omega) (by omega) av.2.2.1 av.2.2.2.1 av.1
    (fun j hj => ((hterm j hj).mono tq).ratBits.trans (QW.trans hwH)) (fun j hj => by
      have hh := (sumHeight _ (U+M) n hterm j hj).mono (M := Q)
        (by rw [hQdef]; exact Nat.mul_le_mul_right _ hj)
      exact bits_of_height hh (QW.trans hwH))
  have hquad : vQ.data 24=q := vqq.trans (form_range n L m _ _ vnormal vform)
  have vQgrid : vQ.data 30=(2 : ℚ)^e := vQ30.trans vg
  obtain ⟨r,er,rr,rf,ri⟩ := V5EllipsoidSqrt.fragment_correct 24 16 17
    (V5EllipsoidSqrtBounds.rootExponent n M) e Q W vQ eq.safe_end (by decide) (vQ17.trans vr) vQgrid
    (by rwa [hquad]) (by rw [hquad]; exact positive.le) (by rw [hquad,vQgrid]; exact qCap)
    (rootW.trans hwH)
  have rr' : r.data 27=root := by rw [rr,hquad,vQgrid]
  have ir : AddressFrame m r := (iv.then_ vQi).then_ fun j hj => ri j (by omega)
  have dr (i : ℕ) (hi : 40≤ i) : r.data i=v.data i :=
    (rf i (.inr (.inr (by omega)))).trans (vQd i (.inl hi))
  have r14 : r.index 14=b+1 := (ri 14 (by decide)).trans (vQ14.trans ((vi 14 (.inr (.inr rfl))).trans b₀))
  have ar := entry.preserve ir
  obtain ⟨d,ed,dn,d1,dd,di⟩ := dimension_correct W n r er.safe_end ar.1 dimW
  have idim : AddressFrame m d := ir.then_ fun j hj => di j (by omega)
  have ad := entry.preserve idim
  have g30 : d.data 30=(2 : ℚ)^e := (dd 30 (by decide) (by decide)).trans
    ((rf 30 (.inr (.inl rfl))).trans vQgrid)
  obtain ⟨w,ew,wg,w34,wd,wi⟩ := rounding_correct W b (accuracyExp n) e d ed.safe_end
    ad.2.2.2.2.2.2.2.2.2.2.1 ad.2.2.2.2.2.2.2.2.2.2.2 g30 bracketW accW
  have iw : AddressFrame m w := idim.then_ fun j hj => wi j (by omega)
  have wq : w.data 12=q := (wd 12 (by decide) (by decide) (by decide)).trans
    ((dd 12 (by decide) (by decide)).trans ((rf 12 (.inl (by decide))).trans (vQcopy.trans hquad)))
  have wr : w.data 27=root := (wd 27 (by decide) (by decide) (by decide)).trans
    ((dd 27 (by decide) (by decide)).trans rr')
  obtain ⟨x,ex,x7,x8,x9,x10,x11,xH,xd,xi⟩ := coeff_correct W n e H h w ew.safe_end dim
    (by rw [wq]; exact positive) (by rw [wr]; exact sqrtPos e q)
    ((wd 33 (by decide) (by decide) (by decide)).trans dn)
    ((wd 35 (by decide) (by decide) (by decide)).trans d1) w34 wg.2
    (by rw [wq]; exact qH.mono QH) (by rwa [wr]) coeffFit hx
  rw [wq] at x8
  rw [wr] at x9
  have ix : AddressFrame m x := iw.then_ (fun j _ => congrFun xi j)
  have ax := entry.preserve ix
  have x14 : x.index 14=b+1 := (congrFun xi 14).trans
    ((wi 14 (by decide)).trans ((di 14 (by decide)).trans r14))
  have xgrid : V5EllipsoidMatrix.GridAt b e x :=
    ⟨(xd 1 (.inl rfl)).trans wg.1, (xd 6 (.inr (.inl rfl))).trans wg.2⟩
  have xhigh (i : ℕ) (hi : 40≤ i) : x.data i=v.data i := (xd i (.inr (.inr hi))).trans
    ((wd i (by omega) (by omega) (by omega)).trans ((dd i (by omega) (by omega)).trans (dr i hi)))
  have xold (i : ℕ) (hi : 40≤ i) (ho : Outside L.u n i) : x.data i=m.data i :=
    (xhigh i hi).trans (dv i hi ho)
  have xu (i : Fin n) : x.data (L.u+i.val)=direction n L m i := (xhigh _ (by omega)).trans (vform i)
  have xform : V5EllipsoidMatrix.FormShort n h L x := by
    intro i hi
    rw [xhigh _ (by omega)]
    exact vs i hi
  have xshort : V5EllipsoidMatrix.OldShort h L n x := by
    refine ⟨fun i hi j hj => ?_,fun i hi => ?_,fun i hi => ?_,xH⟩
    · have ij := flat_lt hi hj
      rw [xold (L.A+i*n+j) (by omega) (.inl (by omega))]
      exact (hAt ⟨i,hi⟩ ⟨j,hj⟩).mono Sh
    · rw [xold (L.a+i) (by omega) (.inl (by omega))]
      exact (hat ⟨i,hi⟩).mono Mh
    · rw [xold (L.c+i) (by omega) (.inr (by omega))]
      exact (hct ⟨i,hi⟩).mono Sh
  refine ⟨x,⟨ex.safe_end,ix,x14,xgrid,xshort,xform,xold,xu,x7,x8,x9,x10,x11⟩,?_⟩
  intro tail T z last
  have run₅ := (Fragment.Run.ofBlock ex).seq last
  have run₆ := (Fragment.Run.ofBlock ew).seq run₅
  have run₇ := (Fragment.Run.ofBlock ed).seq run₆
  have run₈ := er.seq run₇
  have run₉ := (Fragment.Run.ofBlock eq).seq run₈
  have run₁₀ := (Fragment.Run.ofBlock ev).seq run₉
  have run₁₁ := e₀.seq run₁₀
  have run := (Fragment.Run.ofBlock ep).seq run₁₁
  exact run.mono (by simp only [prepareCost, Nat.add_assoc, b, Nat.le_refl])

set_option maxHeartbeats 1000000 in
private theorem publication_correct (n M k : ℕ) (L : Layout) (m x : Memory ℚ)
    (valid : L.Valid n) (low : 40≤L.A) (entry : Addresses n M k L m)
    (hk : k≤V5EllipsoidSqrtBounds.stepLimit n M) (p : Prepared n M k L m x) :
    ∃ t, suffix.Run (fun q : ℚ => ratBits q≤width n M k) x (publishCost n M) t ∧
      AddressFrame m t ∧ PayloadFrame n L m t ∧
      (∀ i, normal n L t i = normal n L m i) ∧
      (∀ i, center n L t i = nextCenter n k L m i ∧ t.data (L.C+i.val)=center n L m i) ∧
      ∀ i j, matrix n L t i j = nextShape n k L m i j ∧
        t.data (L.S+i.val*n+j.val)=matrix n L m i j := by
  let e := V5EllipsoidSqrtBounds.gridExponent n k
  let h := matrixHeight n M
  let b := bracketExp n M
  let W := width n M k
  let q := quadratic n L m
  obtain ⟨vA,va,vu,vc,vC,vS⟩ := id valid
  obtain ⟨xs,ix,x14,xgrid,xshort,xform,xold,xu,x7,x8,x9,x10,x11⟩ := p
  have ax := entry.preserve ix
  have he : e≤capGrid n M := by dsimp [e,capGrid,V5EllipsoidSqrtBounds.gridExponent]; omega
  have hb : V5EllipsoidMatrix.rawHeight n h+capGrid n M+1=b := rfl
  have precision : V5EllipsoidMatrix.rawHeight n h+e < b := by omega
  obtain ⟨c,ec,cf,ci,cout⟩ := V5EllipsoidMatrix.centerUpdate_correct n h b e L x valid
    (mtxAddresses ax x14) xs xshort xform xgrid precision
  have ic : AddressFrame m c := ix.then_ (centerFrame ec ci)
  have ac := entry.preserve ic
  have c14 : c.index 14=b+1 := (ci 14 (.inr (.inr rfl))).trans x14
  have cgrid : V5EllipsoidMatrix.GridAt b e c :=
    ⟨(cf 1 (.inl rfl)).trans xgrid.1, (coeff_mtx cf le_rfl (by decide)).trans xgrid.2⟩
  have cshort : V5EllipsoidMatrix.OldShort h L n c := by
    refine ⟨fun i hi j hj => ?_,fun i hi => ?_,fun i hi => ?_,fun i hi hj => ?_⟩
    · have ij := flat_lt hi hj
      rw [before_mtx cf (i:=L.A+i*n+j) (by omega) (by omega)]
      exact xshort.1 i hi j hj
    · rw [before_mtx cf (i:=L.a+i) (by omega) (by omega)]
      exact xshort.2.1 i hi
    · rw [before_mtx cf (i:=L.c+i) (by omega) (by omega)]
      exact xshort.2.2.1 i hi
    · rw [coeff_mtx cf (by omega) hj]; exact xshort.2.2.2 i hi hj
  have cform : V5EllipsoidMatrix.FormShort n h L c := by
    intro i hi
    rw [before_mtx cf (i := L.u+i) (by omega) (by omega)]
    exact xform i hi
  obtain ⟨s,es,sf,si,sout⟩ := V5EllipsoidMatrix.shapeUpdate_correct n h b e L c valid
    (mtxAddresses ac c14) ec.safe_end cshort cform cgrid precision
  have is : AddressFrame m s := ic.then_ (shapeFrame es si)
  have as' := entry.preserve is
  have hCenter (i : Fin n) : s.data (L.C+i.val)=nextCenter n k L m i := by
    have hi := i.isLt
    rw [before_mtx sf (i:=L.C+i.val) (by omega) (by omega), cout i.val hi,
      V5EllipsoidMatrix.centerValue, x9, xu i, xold (L.c+i.val) (by omega) (.inr (by omega))]
    rfl
  have hShape (i j : Fin n) : s.data (L.S+i.val*n+j.val)=nextShape n k L m i j := by
    have hi := i.isLt
    have hj := j.isLt
    have ij := flat_lt hi hj
    have hA' := before_mtx cf (i:=L.A+i.val*n+j.val) (by omega) (by omega)
    have hu₁ := before_mtx cf (i:=L.u+i.val) (by omega) (by omega)
    have hu₂ := before_mtx cf (i:=L.u+j.val) (by omega) (by omega)
    rw [sout i.val hi j.val hj, V5EllipsoidMatrix.shapeValue,
      hA', hu₁, hu₂, xu i, xu j, xold (L.A+i.val*n+j.val) (by omega) (.inl (by omega)),
      coeff_mtx cf (i:=7) (by decide) (by decide), coeff_mtx cf (i:=8) (by decide) (by decide),
      coeff_mtx cf (i:=10) (by decide) (by decide), coeff_mtx cf (i:=11) (by decide) (by decide),
      x7,x8,x10,x11]
    have hij : i.val=j.val ↔ i=j := ⟨Fin.ext,congrArg Fin.val⟩
    simp only [hij,nextShape,matrix,e]
  have dataS (i : ℕ) (hi : 40≤ i) (hu : Outside L.u n i)
      (hC : Outside L.C n i) (hS : Outside L.S (n*n) i) : s.data i=m.data i :=
    (outside_mtx sf hi hS).trans ((outside_mtx cf hi hC).trans (xold i hi hu))
  obtain ⟨u,eu,uA,uS,uf,ui⟩ := swapWindow_correct W 3 8 42 L.A L.S (n*n) s es.safe_end
    low (by omega) as'.2.1 as'.2.2.2.2.2.2.1 as'.2.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (by decide)
  have iu : AddressFrame m u := is.then_ (fun j hj => ui j (by omega))
  have au := entry.preserve iu
  obtain ⟨t,et,tC,tOldC,tf,ti⟩ := swapWindow_correct W 6 7 0 L.c L.C n u eu.safe_end
    (by omega) vC au.2.2.2.2.1 au.2.2.2.2.2.1 au.1 (by decide) (by decide) (by decide)
  have it : AddressFrame m t := iu.then_ (fun j hj => ti j (by omega))
  have payload : PayloadFrame n L m t := by
    intro i hi fA fU fc fC fS
    exact (tf i hi fc fC).trans ((uf i hi fA fS).trans (dataS i hi fU fC fS))
  refine ⟨t,?_,it,payload,?_,?_,?_⟩
  · have run₂ := (Fragment.Run.ofBlock (P := fun q : ℚ => ratBits q ≤ W) eu).seq
      (Fragment.Run.ofBlock (P := fun q : ℚ => ratBits q ≤ W) et)
    have run₃ := (Fragment.Run.ofBlock es).seq run₂
    have run := (Fragment.Run.ofBlock ec).seq run₃
    exact run.mono (by simp only [publishCost,Nat.add_assoc,b,Nat.le_refl])
  · intro i
    have hi := i.isLt
    exact payload _ (by omega) (.inr (by omega)) (.inl (by omega)) (.inl (by omega))
      (.inl (by omega)) (.inl (by omega))
  · intro i
    have hi := i.isLt
    constructor
    · exact (tC i.val hi).trans ((uf _ (by omega) (.inr (by omega)) (.inl (by omega))).trans (hCenter i))
    · exact (tOldC i.val hi).trans ((uf _ (by omega) (.inr (by omega)) (.inl (by omega))).trans
        (dataS _ (by omega) (.inr (by omega)) (.inl (by omega)) (.inl (by omega))))
  · intro i j
    have hi := i.isLt
    have hj := j.isLt
    have ij := flat_lt hi hj
    let p := i.val*n+j.val
    have hp : p < n*n := ij
    have h0 := tf (L.A+p) (by omega) (.inl (by omega)) (.inl (by omega))
    have h1 := tf (L.S+p) (by omega) (.inr (by omega)) (.inr (by omega))
    constructor
    · have hv : s.data (L.S+p)=nextShape n k L m i j := by simpa [p,Nat.add_assoc] using hShape i j
      have hh := (h0.trans (uA p hp)).trans hv
      simpa [matrix,p,Nat.add_assoc] using hh
    · have hv := dataS (L.A+p) (by omega) (.inl (by omega)) (.inl (by omega)) (.inl (by omega))
      have hh := (h1.trans (uS p hp)).trans hv
      simpa [matrix,p,Nat.add_assoc] using hh

theorem step_correct (n M k : ℕ) (L : Layout) (m : Memory ℚ) (a : Fin n → ℤ)
    (dim : 2≤n) (valid : L.Valid n) (low : 40≤L.A) (entry : Addresses n M k L m)
    (safe : Safe (width n M k) m) (hk : k≤EF1FPO.V5EllipsoidSqrtBounds.stepLimit n M)
    (ha : ∀ i, (a i).natAbs≤M) (wire : ∀ i, normal n L m i = (a i : ℚ))
    (hA : ∀ i j, (matrix n L m i j).num.natAbs.size+(matrix n L m i j).den.size≤EF1FPO.V5EllipsoidSqrtBounds.stateWidth n k)
    (hc : ∀ i, (center n L m i).num.natAbs.size+(center n L m i).den.size≤EF1FPO.V5EllipsoidSqrtBounds.stateWidth n k)
    (positive : 0 < quadratic n L m) :
    ∃ t, step.Run (fun q : ℚ => ratBits q≤width n M k) m (cost n M k) t ∧
      AddressFrame m t ∧ PayloadFrame n L m t ∧
      (∀ i, normal n L t i = normal n L m i) ∧
      (∀ i, center n L t i = nextCenter n k L m i ∧ t.data (L.C+i.val)=center n L m i) ∧
      ∀ i j, matrix n L t i j = nextShape n k L m i j ∧
        t.data (L.S+i.val*n+j.val)=matrix n L m i j := by

  obtain ⟨x,prep,run₁⟩ := preparation_correct n M k L m a dim valid low entry safe hk ha wire hA hc positive
  obtain ⟨t,run₂,idx,df,nv,cent,shape⟩ := publication_correct n M k L m x valid low entry hk prep
  have run := run₁ suffix (publishCost n M) t run₂
  exact ⟨t,run.mono (by simp only [prepareCost,publishCost,cost,Nat.add_assoc,Nat.le_refl]),idx,df,nv,cent,shape⟩

instance step_fixedAccess : Fragment.FixedAccess step := by
  letI := V5EllipsoidSqrt.fragment_fixedAccess 24 16 17
  unfold step
  infer_instance

end EF1FPO.V5EllipsoidStepRAM

