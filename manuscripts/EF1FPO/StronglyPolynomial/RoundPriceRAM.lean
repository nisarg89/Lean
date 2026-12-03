import EF1FPO.Core.RoundData
import EF1FPO.StronglyPolynomial.RamSize
import OAI.Optimization.LinearProgramming.RAM.CallableBase
import OAI.Optimization.LinearProgramming.RAM.Loops

/-! Two strided scalar sweeps for the exact prepared-weight rounding packet. -/

set_option autoImplicit false

namespace EF1FPO.V5RoundPriceRAM
open OAI.Optimization.LinearProgramming RAM RAM.Callable Block.Eval
open V5RamSize (Height)

/-- Scalar cells 0–3 are scratch; all four arrays are adjacent and disjoint.
Both matrices use agent-major order, with row stride `m`. -/
def valAddr (m i g : ℕ) : ℕ := 4 + i*m+g
def weightAddr (n m i : ℕ) : ℕ := 4+n*m+i
def priceAddr (n m g : ℕ) : ℕ := 4+n*m+n+g
def markAddr (n m i g : ℕ) : ℕ := 4+n*m+n+m+i*m+g

/-- Address registers 8–13 carry the dimensions and immutable array bases. -/
def Banks (n m : ℕ) (s : Memory ℚ) : Prop :=
  s.index 8 = n ∧ s.index 9 = m ∧ s.index 10 = valAddr m 0 0 ∧
  s.index 11 = weightAddr n m 0 ∧ s.index 12 = priceAddr n m 0 ∧
  s.index 13 = markAddr n m 0 0

def Input (d : RoundData.Packet) (s : Memory ℚ) : Prop :=
  (∀ (i : d.inst.Agent) (g : d.inst.Good), s.data (valAddr d.inst.m i.val g.val) = d.inst.v i g) ∧
  ∀ i : d.inst.Agent, s.data (weightAddr d.inst.n d.inst.m i.val) = d.weights i

private def bidCode : Block := .straight [.load 0 5, .load 1 4, .mul 1 0 1, .load 2 6]
private def maxCode : Block := .seq bidCode (.branch (.scalarLT 2 1) (.op (.store 6 1)) .skip)
private def markCode : Block := .seq bidCode
  (.seq (.branch (.scalarLT 1 2) (.op (.const 3 0))
    (.branch (.scalarLT 2 1) (.op (.const 3 0)) (.op (.const 3 1)))) (.op (.store 7 3)))
private def advance : Block := .straight [.incr 4 4, .incr 6 6, .incr 7 7]
private def scan (cell : Block) : Block :=
  .seq (.straight [.addrCopy 4 10, .addrCopy 5 11, .addrCopy 7 13])
    (.forRange 0 8 (.seq (.op (.addrCopy 6 12))
      (.seq (.forRange 1 9 (.seq cell advance)) (.op (.incr 5 5)))))
private def clearPrices : Block :=
  .seq (.straight [.const 3 0, .addrCopy 6 12])
    (.forRange 1 9 (.straight [.store 6 3, .incr 6 6]))

def block : Block := .seq clearPrices (.seq (scan maxCode) (scan markCode))
def fragment : Fragment := .ofBlock block

def scanCost (n m B : ℕ) : ℕ := 3 + (n * (m * (B+6) + 7) + 2)
def cost (n m : ℕ) : ℕ := (5*m+4) + (scanCost n m 7 + scanCost n m 9)

/-- Indices outside the scan ABI and scalar cells following the packet stay unchanged. -/
def Frame (n m : ℕ) (s t : Memory ℚ) : Prop :=
  (∀ j, 14 ≤ j → t.index j = s.index j) ∧
  ∀ j, markAddr n m n 0 ≤ j → t.data j = s.data j

private theorem Frame.trans {n m : ℕ} {s t u : Memory ℚ} (h : Frame n m s t)
    (h' : Frame n m t u) : Frame n m s u :=
  ⟨fun j hj => (h'.1 j hj).trans (h.1 j hj), fun j hj => (h'.2 j hj).trans (h.2 j hj)⟩

private theorem Frame.putIndex {n m : ℕ} {s t : Memory ℚ} (h : Frame n m s t) (i x : ℕ)
    (hi : i < 14) : Frame n m s (t.putIndex i x) := by
  refine ⟨fun j hj => ?_, h.2⟩
  simp [show j ≠ i by omega,h.1 j hj]

private def Controls (n m r c : ℕ) (s : Memory ℚ) : Prop :=
  s.index 0 = r ∧ s.index 1 = c ∧ s.index 4 = valAddr m r c ∧
  s.index 5 = weightAddr n m r ∧ s.index 6 = priceAddr n m c ∧ s.index 7 = markAddr n m r c

private theorem scan_run {safe : (ℕ → ℚ) → Prop} {cell : Block} {B n m : ℕ}
    (Q : ℕ → ℕ → (ℕ → ℚ) → Prop) (s : Memory ℚ) (hs : safe s.data) (hb : Banks n m s)
    (hQ : Q 0 0 s.data) (hend : ∀ r < n, ∀ data, Q r m data → Q (r+1) 0 data)
    (hcell : ∀ r < n, ∀ c < m, ∀ u, safe u.data → Controls n m r c u → Q r c u.data →
      ∃ t k, k ≤ B ∧ Block.Eval (fun z => safe z.data) cell u k t ∧ t.index = u.index ∧
        Q r (c+1) t.data ∧ (∀ a, markAddr n m n 0 ≤ a → t.data a = u.data a)) :
    ∃ t k, k ≤ scanCost n m B ∧ Block.Eval (fun z => safe z.data) (scan cell) s k t ∧
      Banks n m t ∧ Q n 0 t.data ∧ Frame n m s t := by
  let S := fun z : Memory ℚ => safe z.data
  let a := s.putIndex 4 (s.index 10)
  let b := a.putIndex 5 (a.index 11)
  let v := b.putIndex 7 (b.index 13)
  have setup : Block.Eval S (.straight [.addrCopy 4 10, .addrCopy 5 11, .addrCopy 7 13]) s 3 v :=
    (op_addrCopy s 4 10 hs hs).seq ((op_addrCopy a 5 11 hs hs).seq
      ((op_addrCopy b 7 13 hs hs).seq (.skip hs)))
  let R := fun r (u : Memory ℚ) => S u ∧ Banks n m u ∧ u.index 0 = r ∧
    u.index 4 = valAddr m r 0 ∧ u.index 5 = weightAddr n m r ∧
    u.index 7 = markAddr n m r 0 ∧ Q r 0 u.data ∧ Frame n m s u
  have f₀ : Frame n m s s := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  have fV : Frame n m s v :=
    ((f₀.putIndex 4 _ (by decide)).putIndex 5 _ (by decide)).putIndex 7 _ (by decide)
  have init : R 0 (v.putIndex 0 0) := by
    rcases hb with ⟨h8,h9,h10,h11,h12,h13⟩
    refine ⟨?_,?_,?_,?_,?_,?_,?_,fV.putIndex 0 0 (by decide)⟩ <;>
      simp [S, v, b, a, Banks, hs, hQ, h8,h9,h10,h11,h12,h13]
  have Ruse : ∀ r u, R r u → S u ∧ u.index 0 = r ∧ u.index 8 = n :=
    fun _ _ h => ⟨h.1,h.2.2.1,h.2.1.1⟩
  have rowStep : ∀ r < n, ∀ u, R r u → ∃ t k, k ≤ m*(B+6)+4 ∧
      Block.Eval S (.seq (.op (.addrCopy 6 12))
        (.seq (.forRange 1 9 (.seq cell advance)) (.op (.incr 5 5)))) u k t ∧
      R (r+1) (t.putIndex 0 (t.index 0+1)) := by
    intro r hr u hu
    rcases hu with ⟨hS,hBanks,hrow,hv,hw,hm,hq,hFr⟩
    let v := u.putIndex 6 (u.index 12)
    let C := fun c (a : Memory ℚ) => S a ∧ Banks n m a ∧ Controls n m r c a ∧ Q r c a.data ∧ Frame n m s a
    have initC : C 0 (v.putIndex 1 0) := by
      rcases hBanks with ⟨h8,h9,h10,h11,h12,h13⟩
      refine ⟨?_,?_,?_,?_,(hFr.putIndex 6 _ (by decide)).putIndex 1 0 (by decide)⟩ <;>
        simp [S, v, Banks, Controls, hS, hrow,hv,hw,hm,hq,h8,h9,h10,h11,h12,h13]
    have Cuse : ∀ c a, C c a → S a ∧ a.index 1 = c ∧ a.index 9 = m :=
      fun _ _ h => ⟨h.1,h.2.2.1.2.1,h.2.1.2.1⟩
    have colStep : ∀ c < m, ∀ a, C c a → ∃ z k, k ≤ B+3 ∧
        Block.Eval S (.seq cell advance) a k z ∧ C (c+1) (z.putIndex 1 (z.index 1+1)) := by
      intro c hc a ha
      rcases ha with ⟨haS,hBank,hCtrl,hQa,hFr⟩
      obtain ⟨e,j,hj,run,he,hQe,hf⟩ := hcell r hr c hc a haS hCtrl hQa
      have hS := run.safe_end
      let e1 := e.putIndex 4 (e.index 4+1)
      let e2 := e1.putIndex 6 (e1.index 6+1)
      let e3 := e2.putIndex 7 (e2.index 7+1)
      have step : Block.Eval S advance e 3 e3 := (op_incr e 4 4 hS hS).seq
        ((op_incr e1 6 6 hS hS).seq ((op_incr e2 7 7 hS hS).seq (.skip hS)))
      have fE : Frame n m s e := hFr.trans ⟨fun j _ => congrFun he j,hf⟩
      have fOut : Frame n m s (e3.putIndex 1 (e3.index 1+1)) :=
        ((((fE.putIndex 4 _ (by decide)).putIndex 6 _ (by decide)).putIndex 7 _ (by decide)).putIndex 1 _ (by decide))
      refine ⟨e3,j+3,by omega,run.seq step,?_⟩
      rcases hBank with ⟨h8,h9,h10,h11,h12,h13⟩
      rcases hCtrl with ⟨h0,h1,h4,h5,h6,h7⟩
      refine ⟨?_,?_,?_,?_,fOut⟩ <;>
        simp [S,e3,e2,e1,he,Banks,Controls,hS,h8,h9,h10,h11,h12,h13,h0,h1,h4,h5,h6,h7,
          hQe,valAddr,priceAddr,markAddr,Nat.add_assoc]
    obtain ⟨z,l,hl,ez,hz⟩ := forRange_invariant (safe := S) 1 9 m (B+3) C v hS initC Cuse colStep
    let f := z.putIndex 5 (z.index 5+1)
    change l ≤ m*((B+3)+3)+2 at hl
    rw [show (B+3)+3 = B+6 by omega] at hl
    refine ⟨f,1+(l+1),by omega,(op_addrCopy u 6 12 hS hS).seq
      (ez.seq (op_incr z 5 5 hz.1 hz.1)),?_⟩
    rcases hz with ⟨hzS,hBank,⟨h0,_,h4,h5,_,h7⟩,hQ,hFr⟩
    simp [R,S,f,Banks, hBank.1,hBank.2.1,hBank.2.2.1,hBank.2.2.2.1,
      hBank.2.2.2.2.1,hBank.2.2.2.2.2,hzS,h0,h4,h5,h7, valAddr,weightAddr,markAddr,
      Nat.add_mul, Nat.add_assoc, hend r hr _ hQ,
      (hFr.putIndex 5 _ (by decide)).putIndex 0 _ (by decide)]
  obtain ⟨t,k,hk,ev,ht⟩ := forRange_invariant (safe := S) 0 8 n (m*(B+6)+4) R v hs init Ruse rowStep
  exact ⟨t,3+k,by simpa [scanCost] using Nat.add_le_add_left hk 3,setup.seq ev,ht.2.1,ht.2.2.2.2.2.2.1,ht.2.2.2.2.2.2.2⟩

private def Safe (P : ℚ → Prop) (s : Memory ℚ) : Prop := ∀ a, P (s.data a)

private theorem putSafe {P : ℚ → Prop} {s : Memory ℚ} (hs : Safe P s) (a : ℕ)
    {x : ℚ} (hx : P x) : Safe P (s.putData a x) := by
  intro j
  by_cases h : j = a
  · subst j; simpa using hx
  · simpa [h] using hs j

private theorem bid_run {P : ℚ → Prop} (s : Memory ℚ) (hs : Safe P s) (hp : 4 ≤ s.index 6)
    (hv : 4 ≤ s.index 4) (hmul : P (s.data (s.index 5) * s.data (s.index 4))) :
    ∃ t, Block.Eval (Safe P) bidCode s 4 t ∧ t.index = s.index ∧
      t.data 1 = s.data (s.index 5) * s.data (s.index 4) ∧
      t.data 2 = s.data (s.index 6) ∧ ∀ j, 4 ≤ j → t.data j = s.data j := by
  let w := s.data (s.index 5)
  let v := s.data (s.index 4)
  let p := s.data (s.index 6)
  let a := s.putData 0 w
  let b := a.putData 1 v
  let c := b.putData 1 (w*v)
  let t := c.putData 2 p
  have ha := putSafe hs 0 (hs (s.index 5))
  have hb := putSafe (s := a) ha 1 (hs (s.index 4))
  have hc := putSafe (s := b) hb 1 hmul
  have ht := putSafe (s := c) hc 2 (hs (s.index 6))
  have e1 : Block.Eval (Safe P) (.op (.load 0 5)) s 1 a := op_load s 0 5 hs ha
  have e2 : Block.Eval (Safe P) (.op (.load 1 4)) a 1 b := by
    have h : a.data (a.index 4) = v := by simp [a,v,show s.index 4 ≠ 0 by omega]
    simpa only [h] using op_load a 1 4 ha (by simpa only [h] using hb)
  have e3 : Block.Eval (Safe P) (.op (.mul 1 0 1)) b 1 c := by
    have h : b.data 0 * b.data 1 = w*v := by simp [b,a]
    simpa only [h] using op_mul b 1 0 1 hb (by simpa only [h] using hc)
  have e4 : Block.Eval (Safe P) (.op (.load 2 6)) c 1 t := by
    have h : c.data (c.index 6) = p := by
      simp [c,b,a,p,show s.index 6 ≠ 0 by omega,show s.index 6 ≠ 1 by omega]
    simpa only [h] using op_load c 2 6 hc (by simpa only [h] using ht)
  refine ⟨t,e1.seq (e2.seq (e3.seq (e4.seq (.skip ht)))),rfl,by simp [t,c,w,v],by simp [t,p],?_⟩
  intro j hj
  simp [t,c,b,a,show j ≠ 0 by omega,show j ≠ 1 by omega,show j ≠ 2 by omega]

private def bit (x y : ℚ) : ℚ := if x = y then 1 else 0

private theorem cell_run {P : ℚ → Prop} (mark : Bool) (s : Memory ℚ) (hs : Safe P s)
    (h0 : P 0) (h1 : P 1) (hp : 4 ≤ s.index 6) (hv : 4 ≤ s.index 4)
    (hmul : P (s.data (s.index 5) * s.data (s.index 4))) :
    let x := s.data (s.index 5) * s.data (s.index 4)
    let y := s.data (s.index 6)
    let dst := s.index (if mark then 7 else 6)
    ∃ t k, k ≤ (if mark then 9 else 7) ∧
      Block.Eval (Safe P) (if mark then markCode else maxCode) s k t ∧ t.index = s.index ∧
      t.data dst = (if mark then bit x y else max x y) ∧
      ∀ a, 4 ≤ a → a ≠ dst → t.data a = s.data a := by
  dsimp only
  obtain ⟨u,bu,hi,hx,hy,hframe⟩ := bid_run s hs hp hv hmul
  have hu := bu.safe_end
  let x := s.data (s.index 5) * s.data (s.index 4)
  let y := s.data (s.index 6)
  have hlt {a b : ℕ} (h : u.data a < u.data b) : (Cond.scalarLT a b).test u = true := by
    simp [Cond.test,h]
  have hnlt {a b : ℕ} (h : ¬u.data a < u.data b) : (Cond.scalarLT a b).test u = false := by
    simp [Cond.test,h]
  cases mark
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h : y < x
    · let t := u.putData (u.index 6) (u.data 1)
      refine ⟨t,7,le_rfl,bu.seq (.branchTrue (hlt (by simpa [hx,hy] using h))
        (op_store u 6 1 hu (putSafe hu _ (hu 1)))),hi,?_,?_⟩
      · change t.data (s.index 6) = max x y
        rw [max_eq_left h.le]
        simp [t,hi,hx,x]
      · intro a ha hne
        simpa [t,hi,hne] using hframe a ha
    · refine ⟨u,5,by decide,bu.seq (.branchFalse (hnlt (by simpa [hx,hy] using h)) (.skip hu)),hi,?_,fun a ha _ => hframe a ha⟩
      change u.data (s.index 6) = max x y
      rw [max_eq_right (le_of_not_gt h)]
      exact hframe _ hp
  · simp only [↓reduceIte]
    let a := u.putData 3 (bit x y)
    have ha : Safe P a := putSafe hu 3 (by unfold bit; split <;> assumption)
    have hflag : ∃ k ≤ 4, Block.Eval (Safe P)
        (.branch (.scalarLT 1 2) (.op (.const 3 0))
          (.branch (.scalarLT 2 1) (.op (.const 3 0)) (.op (.const 3 1)))) u k a := by
      rcases lt_trichotomy x y with h | h | h
      · have eq : a = u.putData 3 0 := by simp [a,bit,h.ne]
        rw [eq] at ha ⊢
        exact ⟨3,by decide,.branchTrue (hlt (by simpa [hx,hy] using h)) (op_const u 3 0 hu ha)⟩
      · have eq : a = u.putData 3 1 := by simp [a,bit,h]
        rw [eq] at ha ⊢
        have he : u.data 1 = u.data 2 := hx.trans (h.trans hy.symm)
        exact ⟨3,by decide,.branchFalse (hnlt (by simp [he]))
          (.branchFalse (hnlt (by simp [he])) (op_const u 3 1 hu ha))⟩
      · have eq : a = u.putData 3 0 := by simp [a,bit,h.ne']
        rw [eq] at ha ⊢
        exact ⟨4,le_rfl,.branchFalse (hnlt (by simpa [hx,hy] using h.not_gt))
          (.branchTrue (hlt (by simpa [hx,hy] using h)) (op_const u 3 0 hu ha))⟩
    obtain ⟨k,hk,flag⟩ := hflag
    let t := a.putData (a.index 7) (a.data 3)
    refine ⟨t,4+(k+1),by omega,bu.seq (flag.seq (op_store a 7 3 ha (putSafe ha _ (ha 3)))),hi,?_,?_⟩
    · simp [t,a,hi,x,y]
    · intro j hj hne
      simpa [t,a,hi,hne,show j ≠ 3 by omega] using hframe j hj

private theorem clear_run {P : ℚ → Prop} {n m : ℕ} (s : Memory ℚ) (hs : Safe P s)
    (hb : Banks n m s) (h0 : P 0) :
    ∃ t k, k ≤ 5*m+4 ∧ Block.Eval (Safe P) clearPrices s k t ∧ Banks n m t ∧
      (∀ g < m, t.data (priceAddr n m g) = 0) ∧
      (∀ a, 4 ≤ a → (∀ g < m, a ≠ priceAddr n m g) → t.data a = s.data a) ∧
      (∀ j, 14 ≤ j → t.index j = s.index j) := by
  let a := s.putData 3 0
  let b := a.putIndex 6 (a.index 12)
  have ha : Safe P a := putSafe hs 3 h0
  have setup : Block.Eval (Safe P) (.straight [.const 3 0, .addrCopy 6 12]) s 2 b :=
    (op_const s 3 0 hs ha).seq ((op_addrCopy a 6 12 ha ha).seq (.skip ha))
  let Inv := fun c (z : Memory ℚ) => Safe P z ∧ Banks n m z ∧ z.index 1 = c ∧
    z.index 6 = priceAddr n m c ∧ z.data 3 = 0 ∧
    (∀ g < c, z.data (priceAddr n m g) = 0) ∧
    (∀ j, 4 ≤ j → (∀ g < m, j ≠ priceAddr n m g) → z.data j = s.data j) ∧
    ∀ j, 14 ≤ j → z.index j = s.index j
  have init : Inv 0 (b.putIndex 1 0) := by
    rcases hb with ⟨h8,h9,h10,h11,h12,h13⟩
    refine ⟨ha,by simp [b,a,Banks,h8,h9,h10,h11,h12,h13],by simp,by simp [b,a,h12],
      by simp [b,a],by simp,?_,?_⟩
    · intro j hj _
      simp [b,a,show j ≠ 3 by omega]
    · intro j hj
      simp [b,a,show j ≠ 1 by omega,show j ≠ 6 by omega]
  have step : ∀ c < m, ∀ z, Inv c z → ∃ t k, k ≤ 2 ∧
      Block.Eval (Safe P) (.straight [.store 6 3, .incr 6 6]) z k t ∧
      Inv (c+1) (t.putIndex 1 (t.index 1+1)) := by
    intro c hc z hz
    rcases hz with ⟨hz,hBanks,hcReg,hptr,hzero,hprior,hFrame,hIdx⟩
    let u := z.putData (z.index 6) (z.data 3)
    let v := u.putIndex 6 (u.index 6+1)
    have hu : Safe P u := putSafe hz _ (hz 3)
    refine ⟨v,2,le_rfl,(op_store z 6 3 hz hu).seq ((op_incr u 6 6 hu hu).seq (.skip hu)),?_⟩
    have hhi : 4 ≤ priceAddr n m c := by unfold priceAddr; omega
    rcases hBanks with ⟨h8,h9,h10,h11,h12,h13⟩
    refine ⟨hu,by simp [v,u,Banks,h8,h9,h10,h11,h12,h13],by simp [v,u,hcReg],
      by simp [v,u,hptr,priceAddr,Nat.add_assoc],by simp [v,u,hptr,hzero,show 3 ≠ priceAddr n m c by omega],?_,?_,?_⟩
    · intro g hg
      by_cases e : g = c
      · subst g; simp [v,u,hptr,hzero]
      · have hne : priceAddr n m g ≠ priceAddr n m c := by simpa [priceAddr] using e
        simp [v,u,hptr,hne,hprior g (by omega)]
    · intro j hj he
      simp [v,u,hptr,he c hc,hFrame j hj he]
    · intro j hj
      simp [v,u,show j ≠ 1 by omega,show j ≠ 6 by omega,hIdx j hj]
  obtain ⟨t,k,hk,run,ht⟩ := forRange_invariant 1 9 m 2 Inv b ha init
    (fun _ _ h => ⟨h.1,h.2.2.1,h.2.1.2.1⟩) step
  exact ⟨t,2+k,by omega,setup.seq run,ht.2.1,ht.2.2.2.2.2.1,ht.2.2.2.2.2.2.1,ht.2.2.2.2.2.2.2⟩

private theorem offset_lt {n m i g : ℕ} (hi : i < n) (hg : g < m) : i*m+g < n*m := by
  have h := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hi)
  simp only [Nat.succ_mul] at h
  omega

private theorem offset_inj {m i g j h : ℕ} (hg : g < m) (hh : h < m)
    (e : i*m+g = j*m+h) : i = j ∧ g = h := by
  have hi : i = j := by
    rcases lt_trichotomy i j with hlt | he | hgt
    · have := offset_lt hlt hg; omega
    · exact he
    · have := offset_lt hgt hh; omega
  subst j
  exact ⟨rfl,by omega⟩

private def InData (d : RoundData.Packet) (a : ℕ → ℚ) : Prop :=
  Input d ⟨a,fun _ => 0⟩

private theorem input_frame {d : RoundData.Packet} {a b : ℕ → ℚ} (h : InData d a)
    (frame : ∀ j, 4 ≤ j → j < priceAddr d.inst.n d.inst.m 0 → b j = a j) : InData d b := by
  constructor
  · intro i g
    have hb := offset_lt i.isLt g.isLt
    change b _ = _
    rw [frame _ (by unfold valAddr; omega) (by unfold valAddr priceAddr; omega)]
    exact h.1 i g
  · intro i
    have hi := i.isLt
    change b _ = _
    rw [frame _ (by unfold weightAddr; omega) (by unfold weightAddr priceAddr; omega)]
    exact h.2 i

private theorem read_range {α : Type} (z : α) {n j : ℕ} (f : ℕ → α) (h : j < n) :
    PreparationMatrixWire.readCell z ((List.range n).map f) j = f j := by
  rw [PreparationMatrixWire.readCell, List.headD_eq_head?_getD, List.head?_drop,
    List.getElem?_eq_getElem (by simpa using h), Option.getD_some]
  simp

private theorem read_fin {α : Type} (z : α) {n : ℕ} (f : Fin n → α) (i : Fin n) :
    PreparationMatrixWire.readCell z (List.ofFn f) i.val = f i := by
  rw [PreparationMatrixWire.readCell, List.headD_eq_head?_getD, List.head?_drop,
    List.getElem?_eq_getElem (by simp), Option.getD_some]
  simp

private theorem bid_spec (d : RoundData.Packet) (i : d.inst.Agent) (g : d.inst.Good) :
    RoundData.bidEntry d.weighed g.val i.val = d.weights i * d.inst.v i g := by
  let table := (List.ofFn (fun j : d.inst.Agent => List.ofFn (d.inst.v j))).flatten
  have h' : PreparationMatrixWire.readCell 0 table (i.val*d.inst.m+g.val) = d.inst.v i g := by
    have rows := PreparationMatrixWire.unpackRows_agrees d.inst
    have row := congrArg (fun rs : List (List ℚ) => PreparationMatrixWire.readCell [] rs i.val) rows
    simp only [PreparationMatrixWire.unpackRows, read_range _ _ i.isLt, read_fin] at row
    have col := congrArg (fun xs : List ℚ => PreparationMatrixWire.readCell 0 xs g.val) row
    simpa only [PreparationMatrixWire.unpackRow, read_range _ _ g.isLt, read_fin] using col
  change PreparationMatrixWire.readCell 0 (List.ofFn d.weights) i.val *
    PreparationMatrixWire.readCell 0 table (i.val*d.inst.m+g.val) = _
  rw [read_fin,h']

private def partialPrice (d : RoundData.Packet) (g r : ℕ) : ℚ :=
  RoundData.colPrice ((List.range r).map (RoundData.bidEntry d.weighed g))

private theorem partialPrice_succ (d : RoundData.Packet) (g r : ℕ) :
    partialPrice d g (r+1) = max (RoundData.bidEntry d.weighed g r) (partialPrice d g r) := by
  simp [partialPrice, RoundData.colPrice, List.range_succ, List.foldl_append]

private def Prices (d : RoundData.Packet) (r c : ℕ) (a : ℕ → ℚ) : Prop :=
  ∀ g : d.inst.Good, a (priceAddr d.inst.n d.inst.m g.val) =
    partialPrice d g.val (r + if g.val < c then 1 else 0)

private def Marks (d : RoundData.Packet) (r c : ℕ) (a : ℕ → ℚ) : Prop :=
  ∀ (i : d.inst.Agent) (g : d.inst.Good), i.val < r ∨ i.val = r ∧ g.val < c →
    a (markAddr d.inst.n d.inst.m i.val g.val) =
      bit (RoundData.bidEntry d.weighed g.val i.val) (partialPrice d g.val d.inst.n)

private theorem prices_row (d : RoundData.Packet) (r : ℕ) (a : ℕ → ℚ)
    (h : Prices d r d.inst.m a) : Prices d (r+1) 0 a := by
  intro g
  simpa [g.isLt] using h g

private theorem prices_cell {P : ℚ → Prop} (d : RoundData.Packet) (r c : ℕ)
    (hr : r < d.inst.n) (hc : c < d.inst.m) (s : Memory ℚ) (hs : Safe P s)
    (hcReg : Controls d.inst.n d.inst.m r c s) (h0 : P 0) (h1 : P 1)
    (hprod : ∀ i g, P (d.weights i * d.inst.v i g))
    (hIn : InData d s.data) (hP : Prices d r c s.data) :
    ∃ t k, k ≤ 7 ∧ Block.Eval (Safe P) maxCode s k t ∧ t.index = s.index ∧
      InData d t.data ∧ Prices d r (c+1) t.data ∧
      (∀ a, markAddr d.inst.n d.inst.m d.inst.n 0 ≤ a → t.data a = s.data a) := by
  let i : d.inst.Agent := ⟨r,hr⟩
  let g : d.inst.Good := ⟨c,hc⟩
  rcases hcReg with ⟨_,_,hv,hw,hp,_⟩
  have hmul : s.data (s.index 5) * s.data (s.index 4) = d.weights i * d.inst.v i g := by
    rw [hw,hv,hIn.2 i,hIn.1 i g]
  obtain ⟨t,k,hk,run,hidx,hout,hframe⟩ := cell_run false s hs h0 h1
    (by rw [hp]; unfold priceAddr; omega) (by rw [hv]; unfold valAddr; omega)
    (hmul.symm ▸ hprod i g)
  simp only [Bool.false_eq_true, ↓reduceIte] at hk run hout hframe
  rw [hp,hmul,← bid_spec d i g] at hout
  have old : s.data (priceAddr d.inst.n d.inst.m c) = partialPrice d c r := by
    simpa [g] using hP g
  rw [old, ← partialPrice_succ] at hout
  refine ⟨t,k,hk,run,hidx,input_frame hIn (fun a ha ha' => hframe a ha ?_),?_,?_⟩
  · rw [hp]; unfold priceAddr at *; omega
  swap
  · intro a ha
    apply hframe
    · unfold markAddr at ha; omega
    · rw [hp]; unfold markAddr priceAddr at *; omega
  intro j
  by_cases e : j.val = c
  · simpa [e] using hout
  · have he : priceAddr d.inst.n d.inst.m j.val ≠ s.index 6 := by
      rw [hp]; simpa [priceAddr] using e
    have lt : j.val < c+1 ↔ j.val < c := by omega
    rw [hframe _ (by unfold priceAddr; omega) he, hP j]
    simp only [lt]

private theorem marks_cell {P : ℚ → Prop} (d : RoundData.Packet) (r c : ℕ)
    (hr : r < d.inst.n) (hc : c < d.inst.m) (s : Memory ℚ) (hs : Safe P s)
    (hcReg : Controls d.inst.n d.inst.m r c s) (h0 : P 0) (h1 : P 1)
    (hprod : ∀ i g, P (d.weights i * d.inst.v i g))
    (hIn : InData d s.data) (hP : Prices d d.inst.n 0 s.data) (hM : Marks d r c s.data) :
    ∃ t k, k ≤ 9 ∧ Block.Eval (Safe P) markCode s k t ∧ t.index = s.index ∧
      InData d t.data ∧ Prices d d.inst.n 0 t.data ∧ Marks d r (c+1) t.data ∧
      (∀ a, markAddr d.inst.n d.inst.m d.inst.n 0 ≤ a → t.data a = s.data a) := by
  let i : d.inst.Agent := ⟨r,hr⟩
  let g : d.inst.Good := ⟨c,hc⟩
  rcases hcReg with ⟨_,_,hv,hw,hp,hm⟩
  have hmul : s.data (s.index 5) * s.data (s.index 4) = d.weights i * d.inst.v i g := by
    rw [hw,hv,hIn.2 i,hIn.1 i g]
  obtain ⟨t,k,hk,run,hidx,hout,hframe⟩ := cell_run true s hs h0 h1
    (by rw [hp]; unfold priceAddr; omega) (by rw [hv]; unfold valAddr; omega)
    (hmul.symm ▸ hprod i g)
  simp only [↓reduceIte] at hk run hout hframe
  rw [hm,hmul,← bid_spec d i g,hp] at hout
  have old : s.data (priceAddr d.inst.n d.inst.m c) = partialPrice d c d.inst.n := by
    simpa [g] using hP g
  rw [old] at hout
  refine ⟨t,k,hk,run,hidx,input_frame hIn (fun a ha ha' => hframe a ha ?_),?_,?_,?_⟩
  · rw [hm]; unfold markAddr priceAddr at *; omega
  · intro j
    rw [hframe _ (by unfold priceAddr; omega) (by
      rw [hm]; have := j.isLt; unfold priceAddr markAddr; omega)]
    exact hP j
  · intro j l hl
    by_cases he : j.val = r ∧ l.val = c
    · simpa [he.1,he.2,g,i] using hout
    · have hne : markAddr d.inst.n d.inst.m j.val l.val ≠ s.index 7 := by
        rw [hm]
        intro eq
        apply he
        apply offset_inj l.isLt hc
        unfold markAddr at eq
        omega
      rw [hframe _ (by unfold markAddr; omega) hne]
      exact hM j l (by omega)
  · intro a ha
    have hb := offset_lt hr hc
    apply hframe
    · unfold markAddr at ha; omega
    · rw [hm]; unfold markAddr at *; omega

/-- Dense scalar readout, in storage order. Marks are exactly zero or one on a verified run. -/
def priceVector (n m : ℕ) (s : Memory ℚ) : List ℚ :=
  (List.range m).map fun g => s.data (priceAddr n m g)

def supportRows (n m : ℕ) (s : Memory ℚ) : List (List Bool) :=
  (List.range n).map fun i => (List.range m).map fun g => decide (s.data (markAddr n m i g) = 1)

/-- The kernel's `Packed` view uses good-major bidder lists, not the RAM storage order. -/
def readPacked (n m : ℕ) (s : Memory ℚ) : RoundData.Packed :=
  ⟨n,m,(List.range m).map fun g => (List.range n).map fun i =>
    decide (s.data (markAddr n m i g) = 1), priceVector n m s⟩

private theorem packed_eq (d : RoundData.Packet) (s : Memory ℚ)
    (hp : Prices d d.inst.n 0 s.data) (hm : Marks d d.inst.n 0 s.data) :
    readPacked d.inst.n d.inst.m s = d.pack := by
  unfold readPacked priceVector RoundData.Packet.pack RoundData.fromWeighed
  change RoundData.Packed.mk d.inst.n d.inst.m ((List.range d.inst.m).map _) ((List.range d.inst.m).map _) =
    RoundData.Packed.mk d.inst.n d.inst.m (((List.range d.inst.m).map _).map _)
      (((List.range d.inst.m).map _).map _)
  simp only [RoundData.Packed.mk.injEq, List.map_map, eq_self, true_and]
  constructor
  · apply List.map_congr_left
    intro g hg
    let j : d.inst.Good := ⟨g,List.mem_range.mp hg⟩
    unfold RoundData.bidColumn
    change (List.range d.inst.n).map _ = ((List.range d.inst.n).map _).map _
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    let a : d.inst.Agent := ⟨i,List.mem_range.mp hi⟩
    have h := hm a j (Or.inl a.isLt)
    change s.data (markAddr d.inst.n d.inst.m i g) = bit _ _ at h
    rw [h]
    change decide (bit (RoundData.bidEntry d.weighed g i) (partialPrice d g d.inst.n) = 1) =
      decide (RoundData.bidEntry d.weighed g i = partialPrice d g d.inst.n)
    unfold bit
    split <;> simp_all
  · apply List.map_congr_left
    intro g hg
    let j : d.inst.Good := ⟨g,List.mem_range.mp hg⟩
    change s.data (priceAddr d.inst.n d.inst.m g) = partialPrice d g d.inst.n
    simpa using hp j

/-- Exact packet production preserving the protected tail of both banks. -/
theorem run_packet_framed (d : RoundData.Packet) (s : Memory ℚ) (P : ℚ → Prop)
    (hs : ∀ a, P (s.data a)) (hb : Banks d.inst.n d.inst.m s) (hIn : Input d s)
    (h0 : P 0) (h1 : P 1) (hprod : ∀ i g, P (d.weights i * d.inst.v i g)) :
    ∃ t, fragment.Run P s (cost d.inst.n d.inst.m) t ∧ Banks d.inst.n d.inst.m t ∧ Input d t ∧
      readPacked d.inst.n d.inst.m t = d.pack ∧
      (∀ (i : d.inst.Agent) (g : d.inst.Good),
        t.data (markAddr d.inst.n d.inst.m i.val g.val) =
          if RoundData.marked d.pack i.val g.val then 1 else 0) ∧ Frame d.inst.n d.inst.m s t := by
  let n := d.inst.n
  let m := d.inst.m
  obtain ⟨u,ku,hku,eu,hbu,hzero,huframe,huIdx⟩ := clear_run s hs hb h0
  have iU : InData d u.data := input_frame hIn (fun j hj hj' => huframe j hj (fun g _ => by
    unfold priceAddr at *; omega))
  have pU : Prices d 0 0 u.data := by
    intro g
    simpa [partialPrice,RoundData.colPrice] using hzero g.val g.isLt
  have fU : Frame n m s u := by
    refine ⟨huIdx,fun a ha => huframe a ?_ ?_⟩
    · unfold markAddr at ha; omega
    · intro g hg
      change markAddr d.inst.n d.inst.m d.inst.n 0 ≤ a at ha
      unfold markAddr priceAddr at *; omega
  let Q := fun r c a => InData d a ∧ Prices d r c a
  obtain ⟨v,kv,hkv,ev,hbv,⟨iv,pv⟩,fV⟩ := scan_run (safe := fun a => ∀ i, P (a i)) (cell := maxCode) (B := 7) Q u
    eu.safe_end hbu ⟨iU,pU⟩ (fun r _ a h => ⟨h.1,prices_row d r a h.2⟩)
    (fun r hr c hc z hz hz' h => by
      obtain ⟨t,k,hk,run,hi,hIn,hP,hF⟩ := prices_cell d r c hr hc z hz hz' h0 h1 hprod h.1 h.2
      exact ⟨t,k,hk,run,hi,⟨hIn,hP⟩,hF⟩)
  let T := fun r c a => InData d a ∧ Prices d n 0 a ∧ Marks d r c a
  have hinit : T 0 0 v.data := ⟨iv,pv,fun _ _ h => by omega⟩
  obtain ⟨t,kt,hkt,et,hbt,⟨it,pt,mt⟩,fT⟩ := scan_run (safe := fun a => ∀ i, P (a i)) (cell := markCode) (B := 9) T v ev.safe_end hbv hinit
    (fun r _ a h => ⟨h.1,h.2.1,fun i g hi => h.2.2 i g (by omega)⟩)
    (fun r hr c hc z hz hz' h => by
      obtain ⟨t,k,hk,run,hi,hIn,hP,hM,hF⟩ :=
        marks_cell d r c hr hc z hz hz' h0 h1 hprod h.1 h.2.1 h.2.2
      exact ⟨t,k,hk,run,hi,⟨hIn,hP,hM⟩,hF⟩)
  refine ⟨t,(Fragment.Run.ofBlock (eu.seq (ev.seq et))).mono (by unfold cost; omega),hbt,it,
    packed_eq d t pt mt,?_,fU.trans (fV.trans fT)⟩
  intro i g
  have he : RoundData.marked d.pack i.val g.val =
      decide (RoundData.bidEntry d.weighed g.val i.val = partialPrice d g.val n) := by
    change PreparationMatrixWire.readCell false
      (PreparationMatrixWire.readCell [] (((List.range d.inst.m).map (RoundData.bidColumn d.weighed)).map
        (fun col => col.map fun q => decide (q = RoundData.colPrice col))) g.val) i.val = _
    rw [List.map_map, read_range _ _ g.isLt]
    change PreparationMatrixWire.readCell false
      (((List.range d.inst.n).map (RoundData.bidEntry d.weighed g.val)).map
        (fun q => decide (q = partialPrice d g.val n))) i.val = _
    rw [List.map_map, read_range _ _ i.isLt]
    rfl
  rw [he, mt i g (Or.inl i.isLt)]
  simp [bit,n]

/-- Exact row-major scalar output and kernel readback, with the inputs preserved.
The checked trace bounds every intermediate scalar, not just the output. -/
theorem run_packet (d : RoundData.Packet) (s : Memory ℚ) (P : ℚ → Prop)
    (hs : ∀ a, P (s.data a)) (hb : Banks d.inst.n d.inst.m s) (hIn : Input d s)
    (h0 : P 0) (h1 : P 1) (hprod : ∀ i g, P (d.weights i * d.inst.v i g)) :
    ∃ t, fragment.Run P s (cost d.inst.n d.inst.m) t ∧ Banks d.inst.n d.inst.m t ∧ Input d t ∧
      readPacked d.inst.n d.inst.m t = d.pack ∧
      (∀ (i : d.inst.Agent) (g : d.inst.Good),
        t.data (markAddr d.inst.n d.inst.m i.val g.val) =
          if RoundData.marked d.pack i.val g.val then 1 else 0) := by
  obtain ⟨t,run,ht,hi,hpack,hmark,_⟩ := run_packet_framed d s P hs hb hIn h0 h1 hprod
  exact ⟨t,run,ht,hi,hpack,hmark⟩

/-- Height budget for the scalar scan: one product, with no sums or quotients. -/
def budget (A L : ℕ) : ℕ := max 1 (A+L)

theorem cost_bound (n m : ℕ) : cost n m ≤ 28 * (n+1) * (m+1) := by
  have h : 28 * (n+1) * (m+1) = cost n m + (14*n+23*m+14) := by
    unfold cost scanCost
    ring
  omega

/-- The prepared input has positive prices and exactly the kernel's full support,
including ties. Only positivity of the supplied weights is needed here. -/
theorem run_prepared {I : Instance} {mode : Bool} (p : Preparation I mode) (hp : p.IsPreparation)
    (q : p.prepared.Agent → ℚ) (hq : p.prepared.Positive (fun i => (q i : ℝ)))
    (s : Memory ℚ) (A L : ℕ) (hs : ∀ a, Height (budget A L) (s.data a))
    (hb : Banks p.prepared.n p.prepared.m s) (hIn : Input (⟨p.prepared, q⟩ : RoundData.Packet) s)
    (hw : ∀ i, Height A (q i)) (hv : ∀ i g, Height L (p.prepared.v i g)) :
    ∃ t, fragment.Run (Height (budget A L)) s (cost p.prepared.n p.prepared.m) t ∧
      Banks p.prepared.n p.prepared.m t ∧ Input (⟨p.prepared, q⟩ : RoundData.Packet) t ∧
      readPacked p.prepared.n p.prepared.m t = (⟨p.prepared, q⟩ : RoundData.Packet).pack ∧
      (∀ g : p.prepared.Good, 0 < t.data (priceAddr p.prepared.n p.prepared.m g.val)) ∧
      (∀ (i : p.prepared.Agent) (g : p.prepared.Good),
        t.data (markAddr p.prepared.n p.prepared.m i.val g.val) =
          if RoundData.marked (⟨p.prepared, q⟩ : RoundData.Packet).pack i.val g.val then 1 else 0) := by
  have h0 : Height 1 (0 : ℚ) := by norm_num [Height]
  have h1 : Height 1 (1 : ℚ) := by norm_num [Height]
  obtain ⟨t,run,ht,hi,he,hm⟩ := run_packet (⟨p.prepared, q⟩ : RoundData.Packet) s (Height (budget A L)) hs hb hIn
    (h0.mono (le_max_left ..)) (h1.mono (le_max_left ..))
    (fun i g => ((hw i).mul (hv i g)).mono (le_max_right ..))
  refine ⟨t,run,ht,hi,he,?_,hm⟩
  intro g
  obtain ⟨i,hpos⟩ := p.prepared_positive_goods hp g
  have hVal : (0 : ℝ) < (p.prepared.v i g : ℝ) := by exact_mod_cast hpos
  have hReal : (0 : ℝ) < p.prepared.price (fun i => (q i : ℝ)) g :=
    calc
      _ < p.prepared.bid (fun j => (q j : ℝ)) i g := mul_pos (hq i) hVal
      _ ≤ _ := p.prepared.bid_le_price _ i g
  have hRat : (0 : ℚ) < RoundData.price (⟨p.prepared, q⟩ : RoundData.Packet).pack g.val := by
    have hCast : (0 : ℝ) < (RoundData.price (⟨p.prepared, q⟩ : RoundData.Packet).pack g.val : ℝ) := by
      rwa [(RoundData.packet_agrees (⟨p.prepared, q⟩ : RoundData.Packet) hq).1 g]
    exact_mod_cast hCast
  rw [← he] at hRat
  unfold RoundData.price readPacked priceVector at hRat
  rwa [read_range _ _ g.isLt] at hRat

end EF1FPO.V5RoundPriceRAM
