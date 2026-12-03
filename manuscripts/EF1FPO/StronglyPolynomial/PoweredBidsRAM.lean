import EF1FPO.StronglyPolynomial.DeleteScanRAM
import EF1FPO.StronglyPolynomial.RamSize
import OAI.Optimization.LinearProgramming.RAM.ArrayFill
import OAI.Optimization.LinearProgramming.RAM.StrideCopy

/-! Produce the stationary native deletion windows from contiguous rational
weights and a dense working valuation table. Reuse the audited scan contract,
`V5RamSize.Height.pow_le`/`mul`/`ratBits`, and the pinned `fillBlock_correct`,
`forRange_invariant_exact`, and `StrideCopy.block_correct`. General rational
powering of a valuation is new; the existing `pow2` only doubles. -/

set_option autoImplicit false
namespace EF1FPO.V5PoweredBidsRAM
open OAI.Optimization.LinearProgramming RAM V5RamSize
open V5Eliminate (Pair)
abbrev Mem := Memory ℚ

def outside (base len j : ℕ) : Prop := j < base ∨ base + len ≤ j

def protectedIndex (j : ℕ) : Prop := j < 34 ∨ 42 ≤ j

structure Input (I : Instance) (Φ : ℚ) (W : I.Agent → ℚ) (m : Mem) : Prop where
  cols : m.index 6 = I.m
  rows : m.index 8 = I.n
  size : m.index 28 = I.n * I.m
  stop : m.index 24 = 0
  high : 24 ≤ m.index 11
  valBeforeW : m.index 11 + I.n * I.m ≤ m.index 32
  wBeforeBid : m.index 32 + I.n ≤ m.index 30
  bidBeforeCol : m.index 30 + I.n * I.m ≤ m.index 33
  colBeforeMax : m.index 33 + I.m ≤ m.index 31
  zeroReg : m.data 7 = 0
  phiReg : m.data 6 = Φ
  values : ∀ p, m.data (V5MaskRAM.cell I m p) = I.v p.1 p.2
  weights : ∀ i : I.Agent, m.data (m.index 32 + i.val) = W i
  nonnegative : ∀ i, 0 ≤ W i

structure Arithmetic (P : ℚ → Prop) (I : Instance) (Φ : ℚ) (W : I.Agent → ℚ) : Prop where
  partials : ∀ (p : Pair I) (k : ℕ), k ≤ I.n + 1 → P (W p.1 * I.v p.1 p.2 ^ k)
  scan : ∀ p, P (Φ * V5DeleteScanRAM.poweredBid I W p)

def bits (n L : ℕ) : ℕ := 3 + 2 * (L * (n + 3))

def dataFrame (I : Instance) (m out : Mem) : Prop :=
  ∀ j, 3 ≤ j → outside (m.index 30) (I.n * I.m) j → outside (m.index 33) I.m j →
    outside (m.index 31) (I.n * I.m) j → out.data j = m.data j

def power : Block := .seq (.op (.mul 1 1 0)) (.forRange 36 8 (.op (.mul 1 1 0)))
def maxStore : Block := .seq (.branch (.scalarLT 2 1) .skip (.op (.copy 1 2))) (.op (.store 40 1))
def entry : Block := .seq (.straight [.load 0 38, .load 1 37]) (.seq power
  (.seq (.straight [.store 39 1, .load 2 40]) (.seq maxStore
    (.straight [.incr 38 38, .incr 39 39, .incr 40 40]))))
def row : Block := .seq (.op (.addrCopy 40 33)) (.seq (.forRange 35 6 entry) (.op (.incr 37 37)))
def bidBlock : Block := .seq (.straight [.addrCopy 37 32, .addrCopy 38 11, .addrCopy 39 30])
  (.forRange 34 8 row)
def broadcastRow : Block :=
  .seq (.op (.addrCopy 40 33)) (StrideCopy.block false 40 41 35 6 0 1 1)
def broadcast : Block := .seq (.op (.addrCopy 41 31)) (.forRange 34 8 broadcastRow)
def block : Block := .seq (fillBlock 7 33 40 35 6) (.seq bidBlock broadcast)
def fragment : Callable.Fragment := .ofBlock block

def cost (I : Instance) : ℕ :=
  (5 * I.m + 3) + (I.n * (I.m * (4 * I.n + 16) + 7) + 5) + (I.n * (7 * I.m + 6) + 3)

instance fragment_fixedAccess : fragment.FixedAccess := by
  unfold fragment
  infer_instance

theorem power_correct (P : ℚ → Prop) (m : Mem) (n : ℕ) (safe : m.AllData P)
    (rows : m.index 8 = n) (mulSafe : ∀ k ≤ n + 1, P (m.data 1 * m.data 0 ^ k)) :
    ∃ out, Block.Eval (Memory.AllData P) power m (4 * n + 3) out ∧
      out.data 1 = m.data 1 * m.data 0 ^ (n + 1) ∧
      (∀ j, j ≠ 1 → out.data j = m.data j) ∧ (∀ j, j ≠ 36 → out.index j = m.index j) := by
  let a := m.putData 1 (m.data 1 * m.data 0)
  have ha : a.AllData P := safe.putData _ (by simpa using mulSafe 1 (by omega))
  have ea := Block.Eval.op_mul m 1 1 0 safe ha
  let inv (j : ℕ) (t : Mem) := t.AllData P ∧ t.index 36 = j ∧
    t.data 1 = m.data 1 * m.data 0 ^ (j + 1) ∧
    (∀ r, r ≠ 1 → t.data r = m.data r) ∧ (∀ r, r ≠ 36 → t.index r = m.index r)
  have init : inv 0 (a.putIndex 36 0) := by
    refine ⟨ha.putIndex _ _, by simp, by simp [a], ?_, ?_⟩
    · intro r hr; simp [a, hr]
    · intro r hr; simp [a, hr]
  obtain ⟨out, run, _, _, hval, hd, hi⟩ := Block.Eval.forRange_invariant_exact
    (body := .op (.mul 1 1 0)) 36 8 n 1 inv a ha init
    (fun _ _ h => ⟨h.1, h.2.1, (h.2.2.2.2 8 (by decide)).trans rows⟩)
    (fun j hj t ht => by
      rcases ht with ⟨hs, hidx, val, df, inf⟩
      let u := t.putData 1 (t.data 1 * t.data 0)
      have eq : t.data 1 * t.data 0 = m.data 1 * m.data 0 ^ (j + 1 + 1) := by
        rw [val, df 0 (by decide), pow_succ _ (j + 1), ← mul_assoc]
      have su : u.AllData P := hs.putData _ (by rw [eq]; exact mulSafe _ (by omega))
      refine ⟨u, Block.Eval.op_mul t 1 1 0 hs su, su.putIndex _ _, ?_, ?_, ?_, ?_⟩
      · simp [u, hidx]
      · simp [u, eq]
      · intro r hr; simpa [u, hr] using df r hr
      · intro r hr; simpa [u, hr] using inf r hr)
  refine ⟨out, ?_, hval, hd, hi⟩
  have e : Block.Eval (Memory.AllData P) power m (1 + (n * (1 + 3) + 2)) out := ea.seq run
  rw [show 4 * n + 3 = 1 + (n * (1 + 3) + 2) by omega]
  exact e

theorem arithmetic_of_heights {I : Instance} {Φ : ℚ} {W : I.Agent → ℚ} {L : ℕ}
    (hv : ∀ i g, Height L (I.v i g)) (hw : ∀ i, Height L (W i)) (hΦ : Height L Φ) :
    Arithmetic (fun q => RAM.ratBits q ≤ bits I.n L) I Φ W := by
  have h (p : Pair I) (k : ℕ) (hk : k ≤ I.n + 1) := (hw p.1).mul ((hv p.1 p.2).pow_le hk)
  constructor
  · intro p k hk
    exact (h p k hk).ratBits.trans (by simp only [bits, Nat.mul_add, Nat.mul_one]; omega)
  · intro p
    exact (hΦ.mul (h p (I.n + 1) le_rfl)).ratBits.trans
      (by simp only [bits, Nat.mul_add, Nat.mul_one]; omega)

theorem cost_bound (I : Instance) : cost I ≤ RAM.polyBound 64 3 (I.n + I.m) := by
  let d := I.n + I.m + 1
  have hn : I.n ≤ d := by omega
  have hm : I.m ≤ d := by omega
  have hd : 1 ≤ d := by omega
  have hd2 : d ≤ d ^ 2 := by simpa using Nat.pow_le_pow_right (show 0 < d by omega) (show 1 ≤ 2 by decide)
  have hd3 : d ^ 2 ≤ d ^ 3 := Nat.pow_le_pow_right (show 0 < d by omega) (by decide)
  have hpow : 4 * I.n + 16 ≤ 16 * d := by dsimp only [d]; omega
  have h1 : 5 * I.m + 3 ≤ 5 * d + 3 := by omega
  have h2 := Nat.mul_le_mul hn (Nat.add_le_add_right (Nat.mul_le_mul hm hpow) 7)
  have h3 := Nat.mul_le_mul hn (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hm) 6)
  change cost I ≤ 64 * d ^ 3
  unfold cost
  calc
    _ ≤ (5 * d + 3) + (d * (d * (16 * d) + 7) + 5) + (d * (7 * d + 6) + 3) := by omega
    _ ≤ _ := by nlinarith

private def maxPrefix (I : Instance) (W : I.Agent → ℚ) (g : I.Good) : ℕ → ℚ
  | 0 => 0
  | r + 1 => if h : r < I.n then
      max (maxPrefix I W g r) (V5DeleteScanRAM.poweredBid I W (⟨r, h⟩, g))
    else maxPrefix I W g r

private theorem maxPrefix_price (I : Instance) (W : I.Agent → ℚ) (nonneg : ∀ i, 0 ≤ W i)
    (g : I.Good) : maxPrefix I W g I.n = V5Forest.poweredPrice I W g := by
  have upper (i : I.Agent) : V5DeleteScanRAM.poweredBid I W (i, g) ≤ V5Forest.poweredPrice I W g :=
    Finset.le_sup' (fun i => W i * I.v i g ^ (I.n + 1)) (Finset.mem_univ i)
  have h0 : 0 ≤ V5Forest.poweredPrice I W g :=
    (mul_nonneg (nonneg ⟨0, I.hn⟩) (pow_nonneg (I.nonneg ⟨0, I.hn⟩ g) _)).trans (upper ⟨0, I.hn⟩)
  have H (r : ℕ) : maxPrefix I W g r ≤ V5Forest.poweredPrice I W g := by
    induction r with
    | zero => exact h0
    | succ r ih =>
      unfold maxPrefix
      split
      · exact max_le ih (upper _)
      · exact ih
  have L (r : ℕ) (hr : r ≤ I.n) (i : I.Agent) (hi : i.val < r) :
      V5DeleteScanRAM.poweredBid I W (i, g) ≤ maxPrefix I W g r := by
    induction r with
    | zero => omega
    | succ r ih =>
      rw [maxPrefix, dite_eq_left (show r < I.n by omega)]
      by_cases he : i.val = r
      · have he' : i = ⟨r, by omega⟩ := Fin.ext he
        rw [he']
        exact le_max_right _ _
      · exact (ih (by omega) (by omega)).trans (le_max_left _ _)
  exact le_antisymm (H _) (Finset.sup'_le _ _ (fun i _ => L _ le_rfl i i.isLt))

private theorem max_eval (P : ℚ → Prop) (m : Mem) (safe : m.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) maxStore m 3 t ∧
      t.data (m.index 40) = max (m.data 2) (m.data 1) ∧
      (∀ r, r ≠ 1 → r ≠ m.index 40 → t.data r = m.data r) ∧ t.index = m.index := by
  by_cases h : m.data 2 < m.data 1
  · let t := m.putData (m.index 40) (m.data 1)
    have e : (Cond.scalarLT 2 1).test m = true := by simp [Cond.test, h]
    have se : t.AllData P := safe.putData _ (safe _)
    refine ⟨t, (Block.Eval.branchTrue e (.skip safe)).seq
      (Block.Eval.op_store m 40 1 safe se), ?_, ?_, rfl⟩
    · simp [t, max_eq_right h.le]
    · intro r _ hr; simp [t, hr]
  · let a := m.putData 1 (m.data 2)
    let t := a.putData (m.index 40) (m.data 2)
    have e : (Cond.scalarLT 2 1).test m = false := by simp [Cond.test, h]
    have sa : a.AllData P := safe.putData _ (safe _)
    have st : t.AllData P := sa.putData _ (safe _)
    have e1 := Block.Eval.op_copy m 1 2 safe sa
    have e2 : Block.Eval (Memory.AllData P) (.op (.store 40 1)) a 1 t := by
      exact Block.Eval.op_store a 40 1 sa st
    refine ⟨t, (Block.Eval.branchFalse e e1).seq e2, ?_, ?_, rfl⟩
    · simp [t, max_eq_left (le_of_not_gt h)]
    · intro r h1 hr; simp [t, a, h1, hr]

private def cursors : Block := .straight [.incr 38 38, .incr 39 39, .incr 40 40]
private def cursorEffect (m : Mem) : Mem :=
  ((m.putIndex 38 (m.index 38 + 1)).putIndex 39 (m.index 39 + 1)).putIndex 40 (m.index 40 + 1)

private theorem cursor_eval (P : ℚ → Prop) (m : Mem) (safe : m.AllData P) :
    Block.Eval (Memory.AllData P) cursors m 3 (cursorEffect m) := by
  let a := m.putIndex 38 (m.index 38 + 1)
  let b := a.putIndex 39 (m.index 39 + 1)
  let c := cursorEffect m
  have sa : a.AllData P := safe.putIndex _ _
  have sb : b.AllData P := sa.putIndex _ _
  have sc : c.AllData P := sb.putIndex _ _
  have ea := Block.Eval.op_incr m 38 38 safe sa
  have eb : Block.Eval (Memory.AllData P) (.op (.incr 39 39)) a 1 b := by
    simpa [a, b] using Block.Eval.op_incr a 39 39 sa (sa.putIndex 39 (a.index 39 + 1))
  have ec : Block.Eval (Memory.AllData P) (.op (.incr 40 40)) b 1 c := by
    simpa [a, b, c, cursorEffect] using Block.Eval.op_incr b 40 40 sb (sb.putIndex 40 (b.index 40 + 1))
  simpa only [cursors, Block.straight] using ea.seq (eb.seq (ec.seq (.skip sc)))

private structure EntryPost (m t : Mem) (b : ℚ) : Prop where
  bid : t.data (m.index 39) = b
  max : t.data (m.index 40) = max (m.data (m.index 40)) b
  dataFrame : ∀ j, 3 ≤ j → j ≠ m.index 39 → j ≠ m.index 40 → t.data j = m.data j
  valCursor : t.index 38 = m.index 38 + 1
  bidCursor : t.index 39 = m.index 39 + 1
  maxCursor : t.index 40 = m.index 40 + 1
  indexFrame : ∀ j, j ≠ 36 → j ≠ 38 → j ≠ 39 → j ≠ 40 → t.index j = m.index j

private theorem entry_eval (P : ℚ → Prop) (m : Mem) (n : ℕ) (safe : m.AllData P)
    (rows : m.index 8 = n) (highW : 3 ≤ m.index 37) (highB : 3 ≤ m.index 39)
    (highM : 3 ≤ m.index 40) (disj : m.index 39 ≠ m.index 40)
    (hs : ∀ k ≤ n + 1, P (m.data (m.index 37) * m.data (m.index 38) ^ k)) :
    ∃ out, Block.Eval (Memory.AllData P) entry m (4 * n + 13) out ∧
      EntryPost m out (m.data (m.index 37) * m.data (m.index 38) ^ (n + 1)) := by
  let a := m.putData 0 (m.data (m.index 38))
  let b := a.putData 1 (m.data (m.index 37))
  have sa : a.AllData P := safe.putData _ (safe _)
  have sb : b.AllData P := sa.putData _ (safe _)
  have ea := Block.Eval.op_load m 0 38 safe sa
  have wa : a.data (a.index 37) = m.data (m.index 37) := by
    simp [a, show m.index 37 ≠ 0 by omega]
  have eb : Block.Eval (Memory.AllData P) (.op (.load 1 37)) a 1 b := by
    simpa only [wa] using Block.Eval.op_load a 1 37 sa (by simpa only [wa] using sb)
  have w0 : b.data 0 = m.data (m.index 38) := by simp [b, a]
  have w1 : b.data 1 = m.data (m.index 37) := by simp [b]
  obtain ⟨c, ec, hc, dc, ic⟩ := power_correct P b n sb rows (by simpa only [w0, w1] using hs)
  have hc' : c.data 1 = m.data (m.index 37) * m.data (m.index 38) ^ (n + 1) := by
    simpa only [w0, w1] using hc
  have ci39 : c.index 39 = m.index 39 := ic 39 (by decide)
  have ci40 : c.index 40 = m.index 40 := ic 40 (by decide)
  let d := c.putData (m.index 39) (c.data 1)
  have sd : d.AllData P := ec.safe_end.putData _ (ec.safe_end _)
  have ed : Block.Eval (Memory.AllData P) (.op (.store 39 1)) c 1 d := by
    simpa only [ci39] using Block.Eval.op_store c 39 1 ec.safe_end
      (by simpa only [ci39] using sd)
  have dcHigh (r : ℕ) (hr : 3 ≤ r) : c.data r = m.data r := by
    rw [dc _ (by omega)]
    simp [b, a, show r ≠ 0 by omega, show r ≠ 1 by omega]
  have old : d.data (d.index 40) = m.data (m.index 40) := by
    simp only [d, Memory.putData_index, ci40, Memory.putData_ne _ disj.symm]
    exact dcHigh _ highM
  let e := d.putData 2 (m.data (m.index 40))
  have se : e.AllData P := sd.putData _ (safe _)
  have ee : Block.Eval (Memory.AllData P) (.op (.load 2 40)) d 1 e := by
    simpa only [old] using Block.Eval.op_load d 2 40 sd (by simpa only [old] using se)
  have ec1 : e.data 1 = c.data 1 := by simp [e, d, show 1 ≠ m.index 39 by omega]
  obtain ⟨f, ef, hf, df, fi⟩ := max_eval P e se
  let out := cursorEffect f
  have eo := cursor_eval P f ef.safe_end
  have f40 : e.index 40 = m.index 40 := ci40
  have hfIdx (r : ℕ) (hr : r ≠ 36) : f.index r = m.index r :=
    (congrFun fi r).trans (ic r hr)
  have hS : Block.Eval (Memory.AllData P) (.straight [.load 0 38, .load 1 37]) m 2 b :=
    ea.seq (eb.seq (.skip sb))
  have hT : Block.Eval (Memory.AllData P) (.straight [.store 39 1, .load 2 40]) c 2 e :=
    ed.seq (ee.seq (.skip se))
  have run : Block.Eval (Memory.AllData P) entry m (2 + ((4*n+3) + (2 + (3 + 3)))) out :=
    hS.seq (ec.seq (hT.seq (ef.seq eo)))
  refine ⟨out, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert run using 1; omega
  · change f.data (m.index 39) = _
    rw [df _ (by omega) (by rwa [f40])]
    simp [e, d, hc', show m.index 39 ≠ 2 by omega]
  · change f.data (m.index 40) = _
    calc
      _ = f.data (e.index 40) := congrArg f.data f40.symm
      _ = _ := by rw [hf, ec1, hc']; rfl
  · intro r hr hb hm
    change f.data r = m.data r
    rw [df _ (by omega) (by rwa [f40])]
    simpa [e, d, hb, show r ≠ 2 by omega] using dcHigh r hr
  · simp [out, cursorEffect, hfIdx 38 (by decide)]
  · simp [out, cursorEffect, hfIdx 39 (by decide)]
  · simp [out, cursorEffect, hfIdx 40 (by decide)]
  · intro r h36 h38 h39 h40
    simpa [out, cursorEffect, h38, h39, h40] using hfIdx r h36

private theorem offset_lt (I : Instance) (p : Pair I) : V5DeleteScanRAM.offset I p < I.n * I.m := by
  change p.1.val * I.m + p.2.val < I.n * I.m
  calc
    _ < p.1.val * I.m + I.m := Nat.add_lt_add_left p.2.isLt _
    _ = (p.1.val + 1) * I.m := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ p.1.isLt

private theorem outside_ne {base len j x : ℕ} (h : outside base len j)
    (lo : base ≤ x) (hi : x < base + len) : j ≠ x := by
  unfold outside at h
  omega

private def firstFrame (I : Instance) (m t : Mem) : Prop :=
  ∀ j, 3 ≤ j → outside (m.index 30) (I.n * I.m) j → outside (m.index 33) I.m j →
    t.data j = m.data j

private structure Stage (I : Instance) (W : I.Agent → ℚ) (P : ℚ → Prop)
    (m : Mem) (r j : ℕ) (t : Mem) : Prop where
  safe : t.AllData P
  weight : t.index 37 = m.index 32 + r
  valuation : t.index 38 = m.index 11 + (r * I.m + j)
  bidCursor : t.index 39 = m.index 30 + (r * I.m + j)
  bids : ∀ p, V5DeleteScanRAM.offset I p < r * I.m + j →
    t.data (m.index 30 + V5DeleteScanRAM.offset I p) = V5DeleteScanRAM.poweredBid I W p
  cols : ∀ g : I.Good, t.data (m.index 33 + g.val) =
    maxPrefix I W g (r + if g.val < j then 1 else 0)
  dataFrame : firstFrame I m t
  indexFrame : ∀ k, protectedIndex k → t.index k = m.index k

private theorem Stage.aux {I : Instance} {W : I.Agent → ℚ} {P : ℚ → Prop} {m t : Mem}
    {r j k a : ℕ} (h : Stage I W P m r j t) (hp : ¬ protectedIndex k)
    (h37 : k ≠ 37) (h38 : k ≠ 38) (h39 : k ≠ 39) : Stage I W P m r j (t.putIndex k a) := by
  refine ⟨h.safe.putIndex _ _, ?_, ?_, ?_, h.bids, h.cols, h.dataFrame, ?_⟩
  · simpa [h37.symm] using h.weight
  · simpa [h38.symm] using h.valuation
  · simpa [h39.symm] using h.bidCursor
  · intro z hz
    have hz' : z ≠ k := fun he => hp (he ▸ hz)
    simpa [hz'] using h.indexFrame z hz

private theorem entry_stage {I : Instance} {Φ : ℚ} {W : I.Agent → ℚ} {P : ℚ → Prop}
    {m t : Mem} {r j : ℕ} (input : Input I Φ W m) (arith : Arithmetic P I Φ W)
    (hr : r < I.n) (hj : j < I.m) (h : Stage I W P m r j t)
    (ptr : t.index 40 = m.index 33 + j) :
    ∃ u, Block.Eval (Memory.AllData P) entry t (4 * I.n + 13) u ∧
      Stage I W P m r (j + 1) u ∧ u.index 40 = m.index 33 + (j + 1) ∧
      u.index 34 = t.index 34 ∧ u.index 35 = t.index 35 := by
  let p : Pair I := (⟨r, hr⟩, ⟨j, hj⟩)
  have ho : r * I.m + j < I.n * I.m := offset_lt I p
  have a := input.high
  have b := input.valBeforeW
  have c := input.wBeforeBid
  have d := input.bidBeforeCol
  have h37 : 3 ≤ t.index 37 := by rw [h.weight]; omega
  have h38 : 3 ≤ t.index 38 := by rw [h.valuation]; omega
  have h39 : 3 ≤ t.index 39 := by rw [h.bidCursor]; omega
  have h40 : 3 ≤ t.index 40 := by rw [ptr]; omega
  have disj : t.index 39 ≠ t.index 40 := by rw [h.bidCursor, ptr]; omega
  have val : t.data (t.index 38) = I.v p.1 p.2 := by
    rw [h.dataFrame _ h38 (Or.inl (by rw [h.valuation]; omega)) (Or.inl (by rw [h.valuation]; omega)),
      h.valuation]
    simpa [V5MaskRAM.cell, p, Nat.add_assoc] using input.values p
  have wgt : t.data (t.index 37) = W p.1 := by
    rw [h.dataFrame _ h37 (Or.inl (by rw [h.weight]; omega)) (Or.inl (by rw [h.weight]; omega)), h.weight]
    exact input.weights p.1
  obtain ⟨u, run, hu⟩ := entry_eval P t I.n h.safe
    ((h.indexFrame 8 (by simp [protectedIndex])).trans input.rows) h37 h39 h40 disj
    (by intro k hk; rw [wgt, val]; exact arith.partials p k hk)
  have result (z : ℕ) (f : protectedIndex z) : u.index z = m.index z := by
    have zn : z ≠ 36 ∧ z ≠ 38 ∧ z ≠ 39 ∧ z ≠ 40 := by unfold protectedIndex at f; omega
    exact (hu.indexFrame _ zn.1 zn.2.1 zn.2.2.1 zn.2.2.2).trans (h.indexFrame _ f)
  have prodEq : t.data (t.index 37) * t.data (t.index 38) ^ (I.n + 1) =
      V5DeleteScanRAM.poweredBid I W p := by rw [wgt, val]; rfl
  refine ⟨u, run, ⟨run.safe_end, ?_, ?_, ?_, ?_, ?_, ?_, result⟩, ?_, ?_, ?_⟩
  · exact (hu.indexFrame 37 (by decide) (by decide) (by decide) (by decide)).trans h.weight
  · rw [hu.valCursor, h.valuation]; omega
  · rw [hu.bidCursor, h.bidCursor]; omega
  · intro q hq
    by_cases eq : V5DeleteScanRAM.offset I q = r * I.m + j
    · have hq' : q = p := by
        apply V5MaskRAM.cell_injective I t
        simp only [V5MaskRAM.cell, Nat.add_assoc]
        change t.index 11 + V5DeleteScanRAM.offset I q = t.index 11 + V5DeleteScanRAM.offset I p
        exact congrArg (t.index 11 + ·) eq
      subst q
      rw [← prodEq, ← hu.bid, h.bidCursor]
      rfl
    · have hn : m.index 30 + V5DeleteScanRAM.offset I q ≠ t.index 39 := by rw [h.bidCursor]; omega
      have hm : m.index 30 + V5DeleteScanRAM.offset I q ≠ t.index 40 := by
        have := offset_lt I q
        rw [ptr]; omega
      rw [hu.dataFrame _ (by omega) hn hm]
      exact h.bids q (by omega)
  · intro g
    by_cases eg : g.val = j
    · have eg' : g = p.2 := Fin.ext eg
      subst g
      have prior : t.data (t.index 40) = maxPrefix I W p.2 r := by
        rw [ptr]
        simpa [p] using h.cols p.2
      rw [show m.index 33 + p.2.val = t.index 40 from ptr.symm, hu.max, prior, prodEq]
      simp [p, maxPrefix, hr]
    · have hn : m.index 33 + g.val ≠ t.index 39 := by rw [h.bidCursor]; omega
      have hm : m.index 33 + g.val ≠ t.index 40 := by rw [ptr]; omega
      have cmp : (g.val < j + 1) = (g.val < j) := propext ⟨by omega, by omega⟩
      rw [hu.dataFrame _ (by omega) hn hm, h.cols]
      simp only [cmp]
  · intro z hz hb hc
    have hB : t.index 39 < m.index 30 + I.n * I.m := by rw [h.bidCursor]; omega
    have hC : t.index 40 < m.index 33 + I.m := by rw [ptr]; omega
    rw [hu.dataFrame _ hz (outside_ne hb (by rw [h.bidCursor]; omega) hB)
      (outside_ne hc (by rw [ptr]; omega) hC)]
    exact h.dataFrame z hz hb hc
  · rw [hu.maxCursor, ptr]; omega
  · exact hu.indexFrame 34 (by decide) (by decide) (by decide) (by decide)
  · exact hu.indexFrame 35 (by decide) (by decide) (by decide) (by decide)

private theorem bid_eval {I : Instance} {Φ : ℚ} {W : I.Agent → ℚ} {P : ℚ → Prop}
    {m f : Mem} (input : Input I Φ W m) (arith : Arithmetic P I Φ W) (safe : f.AllData P)
    (clear : ∀ g : I.Good, f.data (m.index 33 + g.val) = 0)
    (frame : firstFrame I m f) (indices : ∀ k, protectedIndex k → f.index k = m.index k) :
    ∃ out, Block.Eval (Memory.AllData P) bidBlock f (I.n * (I.m * (4 * I.n + 16) + 7) + 5) out ∧
      Stage I W P m I.n 0 out := by
  let a := f.putIndex 37 (f.index 32)
  let b := a.putIndex 38 (a.index 11)
  let t := b.putIndex 39 (b.index 30)
  have sa : a.AllData P := safe.putIndex _ _
  have sb : b.AllData P := sa.putIndex _ _
  have st : t.AllData P := sb.putIndex _ _
  have ea := Block.Eval.op_addrCopy f 37 32 safe sa
  have eb := Block.Eval.op_addrCopy a 38 11 sa sb
  have et := Block.Eval.op_addrCopy b 39 30 sb st
  have setup : Block.Eval (Memory.AllData P)
      (.straight [.addrCopy 37 32, .addrCopy 38 11, .addrCopy 39 30]) f 3 t :=
    ea.seq (eb.seq (et.seq (.skip st)))
  have start : Stage I W P m 0 0 t := by
    refine ⟨st, ?_, ?_, ?_, by simp, ?_, frame, ?_⟩
    · simp [t, b, a, indices 32 (by simp [protectedIndex])]
    · simp [t, b, a, indices 11 (by simp [protectedIndex])]
    · simp [t, b, a, indices 30 (by simp [protectedIndex])]
    · intro g
      simpa [maxPrefix, t, b, a] using clear g
    · intro k hk
      have h : k ≠ 37 ∧ k ≠ 38 ∧ k ≠ 39 := by unfold protectedIndex at hk; omega
      simpa [t, b, a, h.1, h.2.1, h.2.2] using indices k hk
  let R (r : ℕ) (s : Mem) := Stage I W P m r 0 s ∧ s.index 34 = r
  have init : R 0 (t.putIndex 34 0) :=
    ⟨start.aux (by simp [protectedIndex]) (by decide) (by decide) (by decide), by simp⟩
  obtain ⟨out, walk, hend, _⟩ := Block.Eval.forRange_invariant_exact
    (body := row) 34 8 I.n (I.m * (4 * I.n + 16) + 4) R t st init
    (fun _ _ ⟨h, rc⟩ => ⟨h.safe, rc, (h.indexFrame 8 (by simp [protectedIndex])).trans input.rows⟩)
    (fun r hr s ⟨h, rc⟩ => by
      let a := s.putIndex 40 (s.index 33)
      have ha : Stage I W P m r 0 a := h.aux (by simp [protectedIndex]) (by decide) (by decide) (by decide)
      have ea := Block.Eval.op_addrCopy s 40 33 h.safe ha.safe
      let C (j : ℕ) (z : Mem) := Stage I W P m r j z ∧ z.index 34 = r ∧
        z.index 35 = j ∧ z.index 40 = m.index 33 + j
      have ci : C 0 (a.putIndex 35 0) := by
        refine ⟨ha.aux (by simp [protectedIndex]) (by decide) (by decide) (by decide), ?_, by simp, ?_⟩
        · simp [a, rc]
        · simp [a, h.indexFrame 33 (by simp [protectedIndex])]
      obtain ⟨z, er, hz, zr, _, _⟩ := Block.Eval.forRange_invariant_exact (body := entry)
        35 6 I.m (4 * I.n + 13) C a ha.safe ci
        (fun _ _ ht => ⟨ht.1.safe, ht.2.2.1, (ht.1.indexFrame 6 (by simp [protectedIndex])).trans input.cols⟩)
        (fun j hj z ⟨hz, zr, zc, zp⟩ => by
          obtain ⟨u, eu, hu, up, ur, uc⟩ := entry_stage input arith hr hj hz zp
          exact ⟨u, eu, hu.aux (by simp [protectedIndex]) (by decide) (by decide) (by decide),
            by simp [ur, zr], by simp [uc, zc], by simp [up]⟩)
      let next := z.putIndex 37 (z.index 37 + 1)
      have sn : next.AllData P := hz.safe.putIndex _ _
      have rnext : Stage I W P m (r + 1) 0 next := by
        refine ⟨sn, ?_, ?_, ?_, ?_, ?_, hz.dataFrame, ?_⟩
        · simp [next, hz.weight, Nat.add_assoc]
        · simpa [next, Nat.succ_mul] using hz.valuation
        · simpa [next, Nat.succ_mul] using hz.bidCursor
        · intro p hp
          exact hz.bids p (by simpa [Nat.succ_mul] using hp)
        · intro g
          simpa [next, g.isLt] using hz.cols g
        · intro k hk
          have hneq : k ≠ 37 := by unfold protectedIndex at hk; omega
          simpa [next, hneq] using hz.indexFrame k hk
      have ef := Block.Eval.op_incr z 37 37 hz.safe sn
      refine ⟨next, ?_, rnext.aux (by simp [protectedIndex]) (by decide) (by decide) (by decide), ?_⟩
      · have e : Block.Eval (Memory.AllData P) row s
            (1 + (I.m * ((4 * I.n + 13) + 3) + 2 + 1)) next := ea.seq (er.seq ef)
        rw [show 4 * I.n + 13 + 3 = 4 * I.n + 16 by omega] at e
        convert e using 1; omega
      · simp [next, zr])
  refine ⟨out, ?_, hend⟩
  have run : Block.Eval (Memory.AllData P) bidBlock f
      (3 + (I.n * ((I.m * (4 * I.n + 16) + 4) + 3) + 2)) out := setup.seq walk
  rw [show I.m * (4 * I.n + 16) + 4 + 3 = I.m * (4 * I.n + 16) + 7 by omega] at run
  convert run using 1; omega

private theorem max_row (I : Instance) (p : Pair I) {r : ℕ}
    (lo : r * I.m ≤ V5DeleteScanRAM.offset I p) (hi : V5DeleteScanRAM.offset I p < (r + 1) * I.m) :
    p.1.val = r := by
  unfold V5DeleteScanRAM.offset at lo hi
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have lhs := Nat.mul_le_mul_right I.m (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at lhs
    have := p.2.isLt
    omega
  · have rhs : (r + 1) * I.m ≤ p.1.val * I.m := Nat.mul_le_mul_right I.m (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge (rhs.trans (Nat.le_add_right _ _))) hi

private def broadcastFrame (I : Instance) (m f out : Mem) : Prop :=
  ∀ j, 3 ≤ j → outside (m.index 31) (I.n * I.m) j → out.data j = f.data j

private theorem broadcast_eval {I : Instance} {Φ : ℚ} {W : I.Agent → ℚ} {P : ℚ → Prop}
    {m f : Mem} (input : Input I Φ W m) (safe : f.AllData P)
    (columns : ∀ g : I.Good, f.data (m.index 33 + g.val) = V5Forest.poweredPrice I W g)
    (indices : ∀ k, protectedIndex k → f.index k = m.index k) :
    ∃ out, Block.Eval (Memory.AllData P) broadcast f (I.n * (7 * I.m + 6) + 3) out ∧
      (∀ p, out.data (m.index 31 + V5DeleteScanRAM.offset I p) = V5Forest.poweredPrice I W p.2) ∧
      broadcastFrame I m f out ∧ (∀ k, protectedIndex k → out.index k = m.index k) := by
  have hV := input.high
  have hW := input.valBeforeW
  have hB := input.wBeforeBid
  have hC := input.bidBeforeCol
  have hM := input.colBeforeMax
  let t := f.putIndex 41 (f.index 31)
  have st : t.AllData P := safe.putIndex _ _
  have setup := Block.Eval.op_addrCopy f 41 31 safe st
  let R (r : ℕ) (s : Mem) := s.AllData P ∧ s.index 34 = r ∧
    s.index 41 = m.index 31 + r * I.m ∧
    (∀ p, V5DeleteScanRAM.offset I p < r * I.m →
      s.data (m.index 31 + V5DeleteScanRAM.offset I p) = V5Forest.poweredPrice I W p.2) ∧
    broadcastFrame I m f s ∧ (∀ k, protectedIndex k → s.index k = m.index k)
  have ini : R 0 (t.putIndex 34 0) := by
    refine ⟨st.putIndex _ _, by simp, ?_, by simp, fun _ _ _ => rfl, ?_⟩
    · simp [t, indices 31 (by simp [protectedIndex])]
    · intro k hk
      have h : k ≠ 34 ∧ k ≠ 41 := by unfold protectedIndex at hk; omega
      simpa [t, h.1, h.2] using indices k hk
  obtain ⟨out, walk, _, _, _, written, frame, after⟩ := Block.Eval.forRange_invariant_exact
    (body := broadcastRow) 34 8 I.n (7 * I.m + 3) R t st ini
    (fun _ _ h => ⟨h.1, h.2.1, (h.2.2.2.2.2 8 (by simp [protectedIndex])).trans input.rows⟩)
    (fun r hr s h => by
      rcases h with ⟨hs, rc, dst, prior, oldFrame, oldIdx⟩
      let a := s.putIndex 40 (s.index 33)
      have ha : a.AllData P := hs.putIndex _ _
      have ea := Block.Eval.op_addrCopy s 40 33 hs ha
      have src : a.index 40 = m.index 33 := by simp [a, oldIdx 33 (by simp [protectedIndex])]
      have dst' : a.index 41 = m.index 31 + r * I.m := dst
      have nCols : a.index 6 = I.m := (oldIdx 6 (by simp [protectedIndex])).trans input.cols
      have sH (j : ℕ) (_ : j < I.m) : StrideCopy.address false (a.index 40) 1 j ≠ 0 := by
        simp only [StrideCopy.address_forward, src, Nat.one_mul]; omega
      have dH (j : ℕ) (_ : j < I.m) : StrideCopy.address false (a.index 41) 1 j ≠ 0 := by
        simp only [StrideCopy.address_forward, dst', Nat.one_mul]; omega
      have sep (i j : ℕ) (_ : i < j) (hj : j < I.m) :
          StrideCopy.address false (a.index 41) 1 i ≠ StrideCopy.address false (a.index 40) 1 j := by
        simp only [StrideCopy.address_forward, src, dst', Nat.one_mul]; omega
      obtain ⟨u, eu, vals, df, _, du, _, fi⟩ := StrideCopy.block_correct P a false 40 41 35 6 0 1 1 I.m
        ha nCols (by decide) (by decide) (by simp) sH dH sep
      let v := u.putIndex 34 (u.index 34 + 1)
      have done (k : ℕ) (hk : protectedIndex k) : v.index k = m.index k := by
        have h : k ≠ 34 ∧ k ≠ 40 ∧ k ≠ 41 ∧ k ≠ 35 := by unfold protectedIndex at hk; omega
        have eq := (fi k h.2.1 h.2.2.1 h.2.2.2).trans (show a.index k = s.index k by simp [a, h.2.1])
        exact (by simpa [v, h.1] using eq : v.index k = s.index k).trans (oldIdx k hk)
      have adv : (r + 1) * I.m ≤ I.n * I.m := Nat.mul_le_mul_right _ hr
      have next : R (r + 1) v := by
        refine ⟨eu.safe_end.putIndex _ _, ?_, ?_, ?_, ?_, done⟩
        · have rSame : u.index 34 = s.index 34 := fi 34 (by decide) (by decide) (by decide)
          simp [v, rSame, rc]
        · simpa [v, StrideCopy.address_forward, dst', Nat.succ_mul, Nat.add_assoc] using du
        · intro p hp
          by_cases old : V5DeleteScanRAM.offset I p < r * I.m
          · change u.data _ = _
            rw [df _ (by omega) (fun j hj => by simp only [StrideCopy.address_forward, dst', Nat.one_mul]; omega)]
            exact prior p old
          · have ep := max_row I p (le_of_not_gt old) hp
            have hread : s.data (m.index 33 + p.2.val) = V5Forest.poweredPrice I W p.2 := by
              rw [oldFrame _ (by omega) (Or.inl (by have := p.2.isLt; omega))]
              exact columns p.2
            specialize vals p.2.val p.2.isLt
            have vEq : u.data (m.index 31 + r * I.m + p.2.val) = s.data (m.index 33 + p.2.val) := by
              simpa only [StrideCopy.address_forward, src, dst', Nat.one_mul, a, Memory.putIndex_data] using vals
            rw [hread] at vEq
            simpa [v, V5DeleteScanRAM.offset, ep, Nat.add_assoc] using vEq
        · intro k hk ho
          change u.data k = f.data k
          rw [df _ (by omega) (fun j hj => by
            simp only [StrideCopy.address_forward, dst', Nat.one_mul]
            apply outside_ne ho (by omega)
            rw [Nat.succ_mul] at adv
            omega)]
          exact oldFrame k hk ho
      have er : Block.Eval (Memory.AllData P) broadcastRow s (1 + (I.m * (1+1+5) + 2)) u := ea.seq eu
      exact ⟨u, by convert er using 1; omega, next⟩)
  refine ⟨out, ?_, fun p => written p (offset_lt I p), frame, after⟩
  have e : Block.Eval (Memory.AllData P) broadcast f
      (1 + (I.n * ((7 * I.m + 3) + 3) + 2)) out := setup.seq walk
  rw [show 7 * I.m + 3 + 3 = 7 * I.m + 6 by omega] at e
  convert e using 1; omega

theorem build_correct {I : Instance} {Φ : ℚ} {W : I.Agent → ℚ} {m : Mem}
    (P : ℚ → Prop) (safe : m.AllData P) (input : Input I Φ W m) (arith : Arithmetic P I Φ W) :
    ∃ out, Block.Eval (Memory.AllData P) block m (cost I) out ∧ fragment.Run P m (cost I) out ∧
      V5DeleteScanRAM.Window I Φ W (out.putIndex 29 (out.index 11)) ∧
      (∀ p, P (Φ * V5DeleteScanRAM.poweredBid I W p)) ∧ dataFrame I m out ∧
      ∀ j, protectedIndex j → out.index j = m.index j := by
  have hV := input.high
  have hW := input.valBeforeW
  have hB := input.wBeforeBid
  have hC := input.bidBeforeCol
  have hM := input.colBeforeMax
  obtain ⟨f, ef, clear, df, _, _, fi⟩ := fillBlock_correct P m 7 33 40 35 6 I.m
    (by decide) (by decide) (by decide) input.cols (by omega) safe
  have cf (g : I.Good) : f.data (m.index 33 + g.val) = 0 := (clear _ g.isLt).trans input.zeroReg
  have fi' (k : ℕ) (hk : protectedIndex k) : f.index k = m.index k := by
    have h : k ≠ 35 ∧ k ≠ 40 := by unfold protectedIndex at hk; omega
    exact fi k h.1 h.2
  obtain ⟨g, eg, stage⟩ := bid_eval input arith ef.safe_end cf (fun j _ _ h => df j h) fi'
  have cells (k : I.Good) : g.data (m.index 33 + k.val) = V5Forest.poweredPrice I W k := by
    exact (by simpa using stage.cols k : g.data (m.index 33 + k.val) = maxPrefix I W k I.n).trans
      (maxPrefix_price I W input.nonnegative k)
  obtain ⟨out, eo, repeated, od, oi⟩ := broadcast_eval input eg.safe_end cells stage.indexFrame
  have run : Block.Eval (Memory.AllData P) block m (cost I) out := by
    change Block.Eval (fun s : Mem => ∀ k, P (s.data k)) block m (cost I) out
    simpa only [block, cost, Nat.add_assoc] using ef.seq (eg.seq eo)
  have frame : dataFrame I m out := fun j hj hb hc hm =>
    (od j hj hm).trans (stage.dataFrame j hj hb hc)
  let t := out.putIndex 29 (out.index 11)
  have ti (j : ℕ) (hj : protectedIndex j) (h : j ≠ 29) : t.index j = m.index j := by
    simpa [t, h] using oi j hj
  have t11 := ti 11 (by simp [protectedIndex]) (by decide)
  have t30 := ti 30 (by simp [protectedIndex]) (by decide)
  have t31 := ti 31 (by simp [protectedIndex]) (by decide)
  refine ⟨out, run, Callable.Fragment.Run.ofBlock run, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    arith.scan, frame, oi⟩
  · exact (ti 24 (by simp [protectedIndex]) (by decide)).trans input.stop
  · exact (ti 28 (by simp [protectedIndex]) (by decide)).trans input.size
  · simp
  · rw [t11]; omega
  · rw [t30]; omega
  · rw [t31]; omega
  · exact (frame 7 (by decide) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))).trans input.zeroReg
  · exact (frame 6 (by decide) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))).trans input.phiReg
  · intro p
    have eq : V5MaskRAM.cell I t p = V5MaskRAM.cell I m p := by simp [V5MaskRAM.cell, t11]
    have hcell : V5MaskRAM.cell I m p = m.index 11 + V5DeleteScanRAM.offset I p := by
      simp [V5MaskRAM.cell, V5DeleteScanRAM.offset, Nat.add_assoc]
    rw [eq]
    have hp := offset_lt I p
    exact (frame _ (by rw [hcell]; omega) (Or.inl (by rw [hcell]; omega))
      (Or.inl (by rw [hcell]; omega)) (Or.inl (by rw [hcell]; omega))).trans (input.values p)
  · intro p
    rw [t30]
    have hp := offset_lt I p
    exact (od _ (by omega) (Or.inl (by omega))).trans (stage.bids p (by simpa using hp))
  · intro p
    rw [t31]
    exact repeated p

end EF1FPO.V5PoweredBidsRAM
