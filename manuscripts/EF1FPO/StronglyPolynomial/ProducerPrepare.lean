import EF1FPO.StronglyPolynomial.ProducerScaleNative
import EF1FPO.StronglyPolynomial.PrepareRosterRAM
import EF1FPO.StronglyPolynomial.PrepareDeltaRAM
import EF1FPO.StronglyPolynomial.PrepareTableRAM
import EF1FPO.StronglyPolynomial.ParametricBudgetRAM

/-! Staging for the native preparation pipeline; allocation is address-only. -/
set_option autoImplicit false

namespace EF1FPO.V5ProducerPrepare

open OAI.Optimization.LinearProgramming RAM RAM.Callable RAM.Tape
open V5ProducerComposition (Table Stage Safe Width IntegralAt ScaleSound PrepareSound)
open scoped BigOperators

/-- Descriptor addresses fixed by the preparation-table and ceiling interfaces. -/
def ports (weight : ℕ → ℕ) : V5ProducerScale.Ports := ⟨41, 42, 38, 43, 44, weight⟩

def representation (weight : ℕ → ℕ) : V5ProducerComposition.Representation :=
  { V5ProducerScale.representation (ports weight) with
    scaledAux := fun I s => s.index 4 = I.m ∧ s.index 9 = 2 * I.n + 1 }

def keysBase (n m : ℕ) : ℕ := 41 + 4 * (n * m)
def immutableBase (n m : ℕ) : ℕ := keysBase n m + m
def workingBase (n m : ℕ) : ℕ := immutableBase n m + n * (m + n)

def rowTick : Block := Block.straight [.incr 30 30, .incr 57 57, .incr 57 57]
def decodeRows : Block := .seq (.op (.addrConst 30 0)) <|
  .seq (.op (.addrConst 57 1)) (.loop (.addrLT 57 9) rowTick)

def keysTerm : AddressTerm 44 := .val 41 + .val 4 * (.reg 30 * .reg 4)
def immutableTerm : AddressTerm 44 := .reg 31 + .reg 4
def workingTerm : AddressTerm 44 := .reg 43 + .reg 30 * (.reg 4 + .reg 30)

def install (e : AddressTerm 44) (dst : ℕ) : Block :=
  .seq (e.code 60) (.op (.addrCopy dst 60))

private def anchorBlock (key : AddressTerm 44) : Block :=
  .seq (install key 31) (.seq (install immutableTerm 43) (install workingTerm 11))

def bootBlock : Block := .seq decodeRows (anchorBlock keysTerm)
def bootFragment : Fragment := .ofBlock bootBlock

def BootAtOffset (extra n m : ℕ) (s : Memory ℚ) : Prop :=
  s.index 30 = n ∧ s.index 4 = m ∧ s.index 31 = extra + keysBase n m ∧
  s.index 43 = extra + immutableBase n m ∧ s.index 11 = extra + workingBase n m

def BootAt (n m : ℕ) (s : Memory ℚ) : Prop :=
  s.index 30 = n ∧ s.index 4 = m ∧ s.index 31 = keysBase n m ∧
  s.index 43 = immutableBase n m ∧ s.index 11 = workingBase n m

def reservePorts : V5ParametricBudgetRAM.Ports 44 := ⟨30, 4, 33⟩

def boot_reserved (C e : ℕ) : Fragment := .ofBlock <|
  .seq decodeRows (.seq (V5ParametricBudgetRAM.block reservePorts C e) (anchorBlock (.reg 33 + keysTerm)))

def offset (C e n m : ℕ) : ℕ := RAM.polyBound C e (n + m)

noncomputable def bootCost (C e n m : ℕ) : ℕ :=
  (V5ParametricBudgetRAM.setupPoly reservePorts C e).eval (n + m) + RAM.polyBound 450 2 (n + m)

instance (C e : ℕ) : (boot_reserved C e).FixedAccess := by
  unfold boot_reserved
  infer_instance

def tableLayout (s : Memory ℚ) (n m k : ℕ) : Prop :=
  41 ≤ s.index 31 ∧ V5RowsRAM.addr 6 m n 0 ≤ s.index 31 ∧
  s.index 31 + k ≤ s.index 43 ∧ s.index 43 + n * (k + n) ≤ s.index 11


instance : bootFragment.FixedAccess := by
  unfold bootFragment
  infer_instance

private theorem terminal_eq {p : Program} {safe : State ℚ → Prop} {s t u : State ℚ} {k l : ℕ}
    (h : Execution p safe s k t) (h' : Execution p safe s l u)
    (ht : RAM.step p t = none) (hu : RAM.step p u = none) : t = u := by
  induction h generalizing l u with
  | done s _ =>
    cases h' with
    | done => rfl
    | next _ hstep _ => rw [ht] at hstep; contradiction
  | next _ hstep _ ih =>
    cases h' with
    | done => rw [hu] at hstep; contradiction
    | next _ hstep' rest =>
      rw [hstep] at hstep'
      cases Option.some.inj hstep'
      exact ih rest ht hu

private theorem same_result (f : Fragment) {P : ℚ → Prop} {s t u : Memory ℚ} {k l : ℕ}
    (h : f.Run P s k t) (h' : f.Run P s l u) : t = u := by
  obtain ⟨_, _, e⟩ := h _ 0 (CodeAt.whole _)
  obtain ⟨_, _, e'⟩ := h' _ 0 (CodeAt.whole _)
  have stop (v : Memory ℚ) : RAM.step (f.emit 0) (v.atPC (0 + f.size)) = none := by
    have hi : (f.emit 0)[f.size]? = none := List.getElem?_eq_none (f.length_emit 0).le
    simp [RAM.step, Memory.atPC, hi]
  exact congrArg State.memory (terminal_eq e e' (stop t) (stop u))

/-- Preserve the row endpoint needed to materialize the preparation descriptors. -/
theorem scaleSound (weight : ℕ → ℕ) : ScaleSound (representation weight) V5ProducerScaleNative.stage := by
  intro n m hn a b hb W hW s hs
  obtain ⟨t, ht, hscaled⟩ := V5ProducerScaleNative.scaleSound (ports weight) n m hn a b hb W hW hs
  obtain ⟨entry, hnum, hden⟩ := V5ProducerScale.boot_alignment a b
  obtain ⟨u, hu, hout⟩ := V5ProducerScaleNative.rows_run a b s hs hW entry hb hnum hden
  have eq : t = u := same_result V5RowsRAM.fragment ht hu
  exact ⟨t, ht, ⟨⟨hscaled.1, eq.symm ▸ hout.limit⟩, hscaled.2⟩⟩

private theorem decode_correct (s : Memory ℚ) (P : ℚ → Prop) (n : ℕ) (safe : s.AllData P)
    (hrows : s.index 9 = 2 * n + 1) :
    ∃ t, Block.Eval (Memory.AllData P) decodeRows s (2 + (n * 5 + 1)) t ∧
      t.index 30 = n ∧ t.data = s.data ∧
      ∀ r, r ≠ 30 → r ≠ 57 → t.index r = s.index r := by
  let a := s.putIndex 30 0
  let b := a.putIndex 57 1
  let inv (j : ℕ) (t : Memory ℚ) := t.index 30 = j ∧ t.index 57 = 2*j+1 ∧
    t.data = s.data ∧ ∀ r, r ≠ 30 → r ≠ 57 → t.index r = s.index r
  have hstart : inv 0 b := by
    refine ⟨by simp [b, a], by simp [b], rfl, ?_⟩
    intro r hr hs; simp [b, a, hr, hs]
  obtain ⟨t, rt, ht⟩ := Block.Eval.loop_invariant_exact (safe := Memory.AllData P)
    (c := .addrLT 57 9) (body := rowTick) inv b n 3 hstart (by
      intro j hj u hu
      obtain ⟨h₁, h₂, hD, hI⟩ := hu
      have su : u.AllData P := fun i => by rw [hD]; exact safe i
      have test : (Cond.addrLT 57 9).test u = true := by
        simp only [Cond.test, h₂, hI 9 (by decide) (by decide), hrows, decide_eq_true_eq]
        omega
      let u₁ := u.putIndex 30 (u.index 30 + 1)
      let u₂ := u₁.putIndex 57 (u₁.index 57 + 1)
      let u₃ := u₂.putIndex 57 (u₂.index 57 + 1)
      have su₁ : u₁.AllData P := su.putIndex 30 _
      have su₂ : u₂.AllData P := su₁.putIndex 57 _
      have su₃ : u₃.AllData P := su₂.putIndex 57 _
      have e₁ := Block.Eval.op_incr u 30 30 su su₁
      have e₂ := Block.Eval.op_incr u₁ 57 57 su₁ su₂
      have e₃ := Block.Eval.op_incr u₂ 57 57 su₂ su₃
      refine ⟨test, u₃, e₁.seq (e₂.seq (e₃.seq (.skip su₃))), ?_, ?_, hD, ?_⟩
      · simp [u₃, u₂, u₁, h₁]
      · simp [u₃, u₂, u₁, h₂]; omega
      · intro r hr h57
        simpa [u₃, u₂, u₁, hr, h57] using hI r hr h57) (by
      intro u hu
      obtain ⟨_, h₅₇, hD, hI⟩ := hu
      refine ⟨?_, fun i => by rw [hD]; exact safe i⟩
      simp [Cond.test, h₅₇, hI 9 (by decide) (by decide), hrows])
  have e₁ := Block.Eval.op_addrConst s 30 0 safe (safe.putIndex 30 0)
  have e₂ := Block.Eval.op_addrConst a 57 1 (safe.putIndex 30 0) (safe.putIndex 30 0 |>.putIndex 57 1)
  have whole : Block.Eval (Memory.AllData P) decodeRows s (2 + (n * 5 + 1)) t := by
    simpa only [decodeRows, ← Nat.add_assoc] using e₁.seq (e₂.seq rt)
  exact ⟨t, whole, ht.1, ht.2.2.1, ht.2.2.2⟩

private theorem install_correct (e : AddressTerm 44) (dst : ℕ) (_hdst : dst < 60)
    (s : Memory ℚ) (P : ℚ → Prop) (safe : s.AllData P) :
    ∃ t k, k ≤ e.cost (fun i => s.index i.val) + 1 ∧
      Block.Eval (Memory.AllData P) (install e dst) s k t ∧
      t.data = s.data ∧ t.index dst = e.value (fun i => s.index i.val) ∧
      ∀ r < 60, r ≠ dst → t.index r = s.index r := by
  obtain ⟨k, u, exec, hk, hd, hf, hv⟩ := AddressTerm.correct (P := P) e (fun i => s.index i.val)
    60 s (by decide) (fun _ => rfl) safe
  let t := u.putIndex dst (u.index 60)
  have su : u.AllData P := exec.safe_end
  have copy := Block.Eval.op_addrCopy u dst 60 su (su.putIndex dst _)
  exact ⟨t, k+1, Nat.add_le_add_right hk _, exec.seq copy, hd, by simpa [t] using hv,
    fun r hr hne => (Memory.putIndex_ne u hne _).trans (hf r hr)⟩

private theorem anchors_correct (key : AddressTerm 44) (extra n m W K : ℕ) (s : Memory ℚ)
    (safe : Safe W s) (hm : s.index 4 = m) (hn : s.index 30 = n)
    (keyValue : key.value (fun j => s.index j.val) = extra + keysBase n m)
    (keyClock : key.cost (fun j => s.index j.val) + 1 ≤ K) :
    ∃ t k, Block.Eval (Safe W) (anchorBlock key) s k t ∧ k ≤ K + RAM.polyBound 100 2 (n+m) ∧
      BootAtOffset extra n m t ∧ t.data = s.data := by
  obtain ⟨b, kb, hkb, eb, hbd, hbkey, hbf⟩ := install_correct key 31 (by decide) s _ safe
  have hbn := (hbf 30 (by decide) (by decide)).trans hn
  have hbm := (hbf 4 (by decide) (by decide)).trans hm
  have hbkey' : b.index 31 = extra + keysBase n m := hbkey.trans keyValue
  obtain ⟨c, kc, hkc, ec, hcd, hcimm, hcf⟩ := install_correct immutableTerm 43 (by decide) b _ eb.safe_end
  have hcn := (hcf 30 (by decide) (by decide)).trans hbn
  have hcm := (hcf 4 (by decide) (by decide)).trans hbm
  have hckey := (hcf 31 (by decide) (by decide)).trans hbkey'
  have hcimm' : c.index 43 = extra + immutableBase n m := by
    simpa [immutableTerm, AddressTerm.value, AddressOp.value, hbkey', hbm, immutableBase, Nat.add_assoc] using hcimm
  obtain ⟨t, kt, hkt, et, htd, htwork, htf⟩ := install_correct workingTerm 11 (by decide) c _ ec.safe_end
  have htwork' : t.index 11 = extra + workingBase n m := by
    simpa [workingTerm, AddressTerm.value, AddressOp.value, hcn, hcm, hcimm', workingBase, Nat.add_assoc] using htwork
  have kb' : kb ≤ K := hkb.trans keyClock
  have kc' : kc ≤ 5 + 4*m := hkc.trans (by
    simp [immutableTerm, AddressTerm.cost, AddressOp.cost, AddressTerm.value, hbm]
    <;> omega)
  have kt' : kt ≤ 13 + 4*n + 5*(n+m) + 8*(n*(n+m)) := hkt.trans (by
    simp [workingTerm, AddressTerm.cost, AddressOp.cost, AddressTerm.value, AddressOp.value, hcn, hcm]
    <;> ring_nf <;> omega)
  have leN : n ≤ (n+m+1)^2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul (show n ≤ n+m+1 by omega) (show 1 ≤ n+m+1 by omega)
  have leM : m ≤ (n+m+1)^2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul (show m ≤ n+m+1 by omega) (show 1 ≤ n+m+1 by omega)
  have leNM : n * m ≤ (n+m+1)^2 := by
    rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have leNNM : n * (n+m) ≤ (n+m+1)^2 := by
    rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have leOne : 1 ≤ (n+m+1)^2 := Nat.one_le_pow 2 _ (by omega)
  refine ⟨t, kb+(kc+kt), eb.seq (ec.seq et), ?_, ⟨(htf 30 (by decide) (by decide)).trans hcn,
    (htf 4 (by decide) (by decide)).trans hcm, (htf 31 (by decide) (by decide)).trans hckey,
    (htf 43 (by decide) (by decide)).trans hcimm', htwork'⟩, htd.trans (hcd.trans hbd)⟩
  unfold RAM.polyBound
  omega

private theorem keyClock (n m : ℕ) (s : Memory ℚ) (hn : s.index 30 = n) (hm : s.index 4 = m) :
    keysTerm.cost (fun j => s.index j.val) + 1 ≤ 15 + 5*m + 41*(n*m) := by
  simp [keysTerm, AddressTerm.cost, AddressOp.cost, AddressTerm.value, AddressOp.value, hn, hm]
  <;> ring_nf <;> omega

private theorem keyValue (n m : ℕ) (s : Memory ℚ) (hn : s.index 30 = n) (hm : s.index 4 = m) :
    keysTerm.value (fun j => s.index j.val) = keysBase n m := by
  simp [keysTerm, AddressTerm.value, AddressOp.value, hn, hm, keysBase]

private theorem dimensions_square (n m : ℕ) :
    n ≤ (n+m+1)^2 ∧ m ≤ (n+m+1)^2 ∧ n*m ≤ (n+m+1)^2 ∧ 1 ≤ (n+m+1)^2 := by
  have h : 1 ≤ n+m+1 := by omega
  refine ⟨?_, ?_, ?_, Nat.one_le_pow 2 _ (by omega)⟩
  · rw [pow_two]
    simpa using Nat.mul_le_mul (show n ≤ n+m+1 by omega) h
  · rw [pow_two]
    simpa using Nat.mul_le_mul (show m ≤ n+m+1 by omega) h
  · rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)

/-- Allocate worst-case table regions using only address arithmetic, which leaves
    the already-scaled numeric input intact. -/
theorem boot_correct (n m W : ℕ) (s : Memory ℚ) (safe : Safe W s)
    (hm : s.index 4 = m) (hn : s.index 9 = 2*n+1) :
    ∃ t, bootFragment.Run (fun q => RAM.ratBits q ≤ W) s (RAM.polyBound 200 2 (n+m)) t ∧
      BootAt n m t ∧ t.data = s.data := by
  obtain ⟨a, ea, han, had, haf⟩ := decode_correct s _ n safe hn
  have ham := (haf 4 (by decide) (by decide)).trans hm
  obtain ⟨t, k, exec, hk, result, td⟩ := anchors_correct keysTerm 0 n m W _ a ea.safe_end ham han
    (by simpa only [Nat.zero_add] using keyValue n m a han ham) (keyClock n m a han ham)
  obtain ⟨hN, hM, hNM, h1⟩ := dimensions_square n m
  refine ⟨t, (Fragment.Run.ofBlock (ea.seq exec)).mono ?_, ?_, td.trans had⟩
  · unfold RAM.polyBound at *
    omega
  · simpa only [BootAtOffset, BootAt, Nat.zero_add] using result

theorem boot_reserved_correct (C e n m W : ℕ) (s : Memory ℚ) (safe : Safe W s)
    (hm : s.index 4 = m) (hn : s.index 9 = 2*n+1) :
    ∃ t, (boot_reserved C e).Run (fun q => RAM.ratBits q ≤ W) s (bootCost C e n m) t ∧
      BootAtOffset (offset C e n m) n m t ∧ t.data = s.data := by
  obtain ⟨a, ea, han, had, haf⟩ := decode_correct s _ n safe hn
  have ham := (haf 4 (by decide) (by decide)).trans hm
  have sep : V5ParametricBudgetRAM.Separate reservePorts := ⟨by decide, by decide, by decide⟩
  obtain ⟨b, kb, br, hb, hready⟩ := V5ParametricBudgetRAM.block_correct reservePorts C e n m sep a
    (fun q => RAM.ratBits q ≤ W) ea.safe_end han ham
  have bn : b.index 30 = n := hready.rows
  have bm : b.index 4 = m := hready.goods
  have bo : b.index 33 = offset C e n m := hready.ordinal
  let key : AddressTerm 44 := .reg 33 + keysTerm
  have hv : key.value (fun j => b.index j.val) = offset C e n m + keysBase n m := by
    change b.index 33 + keysTerm.value (fun j => b.index j.val) = _
    rw [bo, keyValue n m b bn bm]
  have hc : key.cost (fun j => b.index j.val) + 1 ≤ 3 + (15 + 5*m + 41*(n*m)) + 4*keysBase n m := by
    have hk := keyClock n m b bn bm
    change 1 + (keysTerm.cost (fun j => b.index j.val) + (2+4*keysTerm.value (fun j => b.index j.val))) + 1 ≤ _
    rw [keyValue n m b bn bm]
    omega
  obtain ⟨t, k, tr, hk, result, td⟩ := anchors_correct key (offset C e n m) n m W _ b br.safe_end bm bn hv hc
  obtain ⟨hN, hM, hNM, h1⟩ := dimensions_square n m
  refine ⟨t, (Fragment.Run.ofBlock (ea.seq (br.seq tr))).mono ?_, result, td.trans (hready.data.trans had)⟩
  unfold bootCost RAM.polyBound keysBase at *
  omega

private theorem boot_layout_offset {s : Memory ℚ} {extra n m k : ℕ}
    (h : BootAtOffset extra n m s) (hk : k ≤ m) : tableLayout s n m k := by
  obtain ⟨_, _, h31, h43, h11⟩ := h
  unfold tableLayout
  rw [h31, h43, h11]
  have hp := Nat.mul_le_mul_left n (Nat.add_le_add_right hk n)
  simp only [keysBase, immutableBase, workingBase, V5RowsRAM.addr, Nat.add_zero]
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem boot_layout {s : Memory ℚ} {n m k : ℕ} (h : BootAt n m s) (hk : k ≤ m) :
    tableLayout s n m k :=
  boot_layout_offset (extra := 0) (by simpa only [BootAt, BootAtOffset, Nat.zero_add] using h) hk


/-- The final-table adapter receives exactly the verified roster/delta frames and
    the separated buffer layout. It does not receive a prepared-table claim. -/
structure Prefix {n m : ℕ} {hn : 0 < n} {a b : Table n m}
    (P : Preparation (V5Preparation.integral hn a b) true) (weight : ℕ → ℕ)
    (s r t : Memory ℚ) (raw : ℕ) : Prop where
  scaled : IntegralAt (V5ProducerScale.representation (ports weight)) (V5Preparation.integral hn a b) s
  boot : V5PrepareRosterRAM.Entry s n m
  roster : V5PrepareRosterRAM.Output (V5PrepareRosterRAM.scaled n m a b) n m s r
  delta : V5PrepareDeltaRAM.Output r t n P.keptCount P.positiveEntries.card raw
  perturbation : t.data 16 = P.perturbation
  layout : tableLayout t n m P.keptCount

def TableRun (weight : ℕ → ℕ) (table : Fragment) (C E : ℕ) : Prop :=
  ∀ {n m : ℕ} {hn : 0 < n} {a b : Table n m} {W raw : ℕ}
    (_hb : ∀ i g, 0 < b i g) (P : Preparation (V5Preparation.integral hn a b) true)
    (_hP : P.IsPreparation) (s r t : Memory ℚ), Width V5ScalarEnvelope.Q a b ≤ W →
    Safe W t → Prefix P weight s r t raw →
    ∃ u, table.Run (fun q => RAM.ratBits q ≤ W) t (RAM.polyBound C E (n + m)) u ∧
      (representation weight).prepared P u

def prefixFragment : Fragment := (bootFragment.seq V5PrepareRosterRAM.fragment).seq V5PrepareDeltaRAM.fragment

def prefix_reserved (C e : ℕ) : Fragment :=
  ((boot_reserved C e).seq V5PrepareRosterRAM.fragment).seq V5PrepareDeltaRAM.fragment

instance (C e : ℕ) : (prefix_reserved C e).FixedAccess := by
  letI : V5PrepareDeltaRAM.fragment.FixedAccess := V5PrepareDeltaRAM.fixedAccess
  unfold prefix_reserved
  infer_instance

instance : prefixFragment.FixedAccess := by
  letI : V5PrepareDeltaRAM.fragment.FixedAccess := V5PrepareDeltaRAM.fixedAccess
  unfold prefixFragment
  infer_instance

noncomputable def stage (table : Fragment) [table.FixedAccess] (C E : ℕ) : Stage := by
  exact ⟨prefixFragment.seq table,
    310 + C, max 3 E, V5ScalarEnvelope.Q, inferInstance⟩


private theorem scaled_fin {n m : ℕ} (a b : Table n m) (i : Fin n) (g : Fin m) :
    V5PrepareRosterRAM.scaled n m a b i.val g.val = V5Preparation.integerValue a b i g := by
  simp only [V5PrepareRosterRAM.scaled, dite_eq_left i.isLt, dite_eq_left g.isLt, Fin.eta]

theorem roster_aggregates {n m : ℕ} (hn : 0 < n) (a b : Table n m)
    (P : Preparation (V5Preparation.integral hn a b) true) (hP : P.IsPreparation) :
    V5PrepareRosterRAM.positiveCount (V5PrepareRosterRAM.scaled n m a b) n m = P.positiveEntries.card ∧
    max 1 (V5PrepareRosterRAM.maximum (V5PrepareRosterRAM.scaled n m a b) n m) = P.maxValue := by
  let U := (Finset.univ : Finset (Fin n × Fin m)).filter (fun p => 0 < V5Preparation.integerValue a b p.1 p.2)
  let emb : Fin n × Fin P.keptCount ↪ Fin n × Fin m := ⟨fun p => (p.1, P.keptGood p.2), by
    intro p q e
    exact Prod.ext (congrArg (fun x : Fin n × Fin m => x.1) e)
      (hP.1.injective (congrArg (fun x : Fin n × Fin m => x.2) e))⟩
  have hmap : P.positiveEntries.map emb = U := by
    ext p
    change p ∈ P.positiveEntries.map emb ↔ p ∈ Finset.univ.filter _
    rw [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hq' := (Finset.mem_filter.mp hq).2
      change (0 : ℚ) < (V5Preparation.integerValue a b q.1 (P.keptGood q.2) : ℚ) at hq'
      exact ⟨Finset.mem_univ _, by exact_mod_cast hq'⟩
    · rintro ⟨_, hp⟩
      have hv : 0 < (V5Preparation.integral hn a b).v p.1 p.2 := by
        change (0 : ℚ) < (V5Preparation.integerValue a b p.1 p.2 : ℚ)
        exact_mod_cast hp
      obtain ⟨k, hk⟩ := (hP.2.1 p.2).mpr ⟨p.1, hv⟩
      refine ⟨(p.1, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext rfl hk⟩
      change (0 : ℚ) < (V5Preparation.integerValue a b p.1 (P.keptGood k) : ℚ)
      rw [hk]
      exact_mod_cast hp
  have raw_le (i : Fin n) (g : Fin m) : V5Preparation.integerValue a b i g ≤
      V5PrepareRosterRAM.maximum (V5PrepareRosterRAM.scaled n m a b) n m := by
    rw [← scaled_fin a b i g]
    exact (Finset.le_sup (f := fun j => V5PrepareRosterRAM.scaled n m a b j g.val)
      (Finset.mem_range.mpr i.isLt)).trans
      (Finset.le_sup (f := fun k => V5PrepareRosterRAM.columnMax (V5PrepareRosterRAM.scaled n m a b) k n)
        (Finset.mem_range.mpr g.isLt))
  constructor
  · calc
      _ = ∑ g : Fin m, ∑ i : Fin n, if 0 < V5Preparation.integerValue a b i g then 1 else 0 := by
        unfold V5PrepareRosterRAM.positiveCount V5PrepareRosterRAM.columnCount
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro g _
        rw [← Fin.sum_univ_eq_sum_range]
        simp only [scaled_fin]
      _ = ∑ p : Fin n × Fin m, if 0 < V5Preparation.integerValue a b p.1 p.2 then 1 else 0 := by
        rw [← Finset.univ_product_univ, Finset.sum_product_right]
      _ = U.card := Finset.sum_boole ..
      _ = P.positiveEntries.card := by rw [← hmap, Finset.card_map]
  · apply le_antisymm
    · refine max_le (le_max_left _ _) ?_
      unfold V5PrepareRosterRAM.maximum V5PrepareRosterRAM.columnMax
      apply Finset.sup_le
      intro g hg
      apply Finset.sup_le
      intro i hi
      let j : Fin n := ⟨i, Finset.mem_range.mp hi⟩
      let k : Fin m := ⟨g, Finset.mem_range.mp hg⟩
      change V5PrepareRosterRAM.scaled n m a b j.val k.val ≤ P.maxValue
      rw [scaled_fin]
      by_cases hv : 0 < V5Preparation.integerValue a b j k
      · have hp : 0 < (V5Preparation.integral hn a b).v j k := by
          change (0 : ℚ) < (V5Preparation.integerValue a b j k : ℚ)
          exact_mod_cast hv
        obtain ⟨z, hz⟩ := (hP.2.1 k).mpr ⟨j,hp⟩
        have hmem : (j, z) ∈ P.positiveEntries := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change (0 : ℚ) < (V5Preparation.integerValue a b j (P.keptGood z) : ℚ)
          rw [hz]
          exact_mod_cast hv⟩
        have hs := Finset.le_sup (f := fun q => P.scaled q.1 q.2) hmem
        have ht : V5Preparation.integerValue a b j k ≤ P.positiveEntries.sup (fun q => P.scaled q.1 q.2) := by
          simpa only [V5Preparation.scaled_eq P, hz] using hs
        exact ht.trans (le_max_right _ _)
      · have hz : V5Preparation.integerValue a b j k = 0 := by omega
        simp [hz]
    · unfold Preparation.maxValue
      refine max_le (le_max_left _ _) ?_
      apply Finset.sup_le
      intro p _
      rw [V5Preparation.scaled_eq P]
      exact (raw_le p.1 (P.keptGood p.2)).trans (le_max_right _ _)

private theorem roster_room {n m W : ℕ} (a b : Table n m) (hw : Width V5ScalarEnvelope.Q a b ≤ W)
    (j : ℕ) (hj : j ≤ n*m+m+1) : RAM.ratBits (j : ℚ) ≤ W := by
  let N := V5ScalarEnvelope.inputSize a b
  have he : N = n + m + V5ScalarEnvelope.inputBits a b + 1 := rfl
  have hp : 0 < N := by omega
  have hnm : n*m ≤ N^2 := by
    rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have hn₂ : N ≤ N^2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp (show 1 ≤ 2 by decide)
  have hj' : j ≤ N^2 + N := by omega
  have ht : V5RamSize.Height (N^2+N) (j : ℚ) := by
    simp only [V5RamSize.Height, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
    exact ⟨hj'.trans Nat.lt_two_pow_self.le, Nat.one_le_pow (N^2+N) 2 (by decide)⟩
  apply ht.ratBits.trans
  apply Nat.le_trans _ hw
  change 3 + 2 * (N^2+N) ≤ V5ScalarEnvelope.Q.eval N
  rw [V5ScalarEnvelope.eval_Q]
  omega

private theorem roster_cost (n m : ℕ) : V5PrepareRosterRAM.cost n m ≤ RAM.polyBound 50 3 (n+m) := by
  let N := n + m + 1
  have hn : n ≤ N := by dsimp [N]; omega
  have hm : m ≤ N := by dsimp [N]; omega
  have hp : 1 ≤ N := by dsimp [N]; omega
  have hnmm : n*m*m ≤ N^3 := by
    rw [pow_succ, pow_two]; exact Nat.mul_le_mul (Nat.mul_le_mul hn hm) hm
  have hnm : n*m ≤ N^3 := by
    rw [pow_succ, pow_two]; simpa using Nat.mul_le_mul (Nat.mul_le_mul hn hm) hp
  have hm' : m ≤ N^3 := by
    rw [pow_succ, pow_two]; simpa using Nat.mul_le_mul (Nat.mul_le_mul hm hp) hp
  have h1 : 1 ≤ N^3 := Nat.one_le_pow 3 _ (by omega)
  unfold V5PrepareRosterRAM.cost RAM.polyBound
  change _ ≤ 50 * N^3
  calc
    _ = 10*1 + 17*m + 13*(n*m) + 7*(n*m*m) := by ring
    _ ≤ 10*N^3 + 17*N^3 + 13*N^3 + 7*N^3 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h1)
        (Nat.mul_le_mul_left _ hm')) (Nat.mul_le_mul_left _ hnm)) (Nat.mul_le_mul_left _ hnmm)
    _ ≤ _ := by rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)

private theorem run_prefix_using_boot {n m : ℕ} (weight : ℕ → ℕ) (hn : 0 < n) (a b : Table n m)
    (hb : ∀ i g, 0 < b i g) (W K extra : ℕ) (s : Memory ℚ) (hW : Width V5ScalarEnvelope.Q a b ≤ W)
    (hscaled : IntegralAt (representation weight) (V5Preparation.integral hn a b) s) (boot : Fragment)
    (start : ∃ u, boot.Run (fun q => RAM.ratBits q ≤ W) s K u ∧ BootAtOffset extra n m u ∧ u.data = s.data) :
    ∃ (P : Preparation (V5Preparation.integral hn a b) true) (u r t : Memory ℚ) (raw : ℕ),
      ((boot.seq V5PrepareRosterRAM.fragment).seq V5PrepareDeltaRAM.fragment).Run
        (fun q => RAM.ratBits q ≤ W) s (K + RAM.polyBound 110 3 (n+m)) t ∧
      P.IsPreparation ∧ Prefix P weight u r t raw ∧ t.index 31 = extra + keysBase n m ∧
        t.index 11 = extra + workingBase n m := by
  obtain ⟨u, hboot, hu, hdata⟩ := start
  have hLayout := boot_layout_offset (k := 0) hu (Nat.zero_le m)
  have hentry : V5PrepareRosterRAM.Entry u n m :=
    ⟨hu.1, hu.2.1, (by omega : 25 ≤ 41).trans hLayout.1, hLayout.2.1⟩
  have hscaledU : IntegralAt (V5ProducerScale.representation (ports weight))
      (V5Preparation.integral hn a b) u := ⟨hu.2.1, fun i g => by rw [hdata]; exact hscaled.2 i g⟩
  obtain ⟨r, kr, hkr, hroster, hr⟩ := V5PrepareRosterRAM.from_producer hn a b (ports weight) u
    (fun q => RAM.ratBits q ≤ W) hboot.safe_end hentry.1 hentry.2.2.1 hentry.2.2.2 (roster_room a b hW) hscaledU
  obtain ⟨P, hP⟩ := Preparation.exists_preparation_with (V5Preparation.integral hn a b) true
  have hkeys := V5PrepareRosterRAM.keys_agree hn a b hb P hP
  obtain ⟨hcount, hmax⟩ := roster_aggregates hn a b P hP
  let raw := V5PrepareRosterRAM.maximum (V5PrepareRosterRAM.scaled n m a b) n m
  have hentryD : V5PrepareDeltaRAM.Entry r n m P.keptCount P.positiveEntries.card raw := by
    refine ⟨(hr.2.2.2.2.2 30 (.inl (by decide))).trans hu.1,
      (hr.2.2.2.2.2 4 (.inl (by decide))).trans hu.2.1, ?_, ?_, hr.2.2.2.1⟩
    · rw [hr.1, hkeys, List.length_ofFn]
    · rw [hr.2.2.1, hcount]
  obtain ⟨t, hdelta, hD, _, hrecip⟩ :=
    V5PrepareDeltaRAM.run_prepared P hP r hroster.safe_end hW hentryD hmax
  have hi := hD.2.2.2.2.2
  have ir := hr.2.2.2.2.2
  have hLayoutU := boot_layout_offset hu (V5Preparation.keptCount_le P hP)
  have hLayoutT : tableLayout t n m P.keptCount := by
    unfold tableLayout at *
    rw [hi 31 (by decide) (by decide), hi 43 (by decide) (by decide), hi 11 (by decide) (by decide),
      ir 31 (.inl (by decide)), ir 43 (.inr (by decide)), ir 11 (.inl (by decide))]
    exact hLayoutU
  have hR := (Fragment.Run.ofBlock (P := fun q => RAM.ratBits q ≤ W) hroster).mono (hkr.trans (roster_cost n m))
  have keyBase : t.index 31 = extra + keysBase n m :=
    (hi 31 (by decide) (by decide)).trans ((ir 31 (.inl (by decide))).trans hu.2.2.1)
  have activeBase : t.index 11 = extra + workingBase n m :=
    (hi 11 (by decide) (by decide)).trans ((ir 11 (.inl (by decide))).trans hu.2.2.2.2)
  exact ⟨P, u, r, t, raw, ((hboot.seq hR).seq hdelta).mono (by
      have cost := V5RamSize.polyBound_add_le 50 60 3 2 (n+m)
      rw [show 50+60 = (110 : ℕ) by decide, show max 3 2 = (3 : ℕ) by decide] at cost
      simpa only [Nat.add_assoc] using Nat.add_le_add_left cost K), hP,
    ⟨hscaledU, hentry, hr, hD, hrecip, hLayoutT⟩, keyBase, activeBase⟩

/-- Native boot, roster and reciprocal perturbation; no final-table premise. -/
theorem run_prefix {n m : ℕ} (weight : ℕ → ℕ) (hn : 0 < n) (a b : Table n m)
    (hb : ∀ i g, 0 < b i g) (W : ℕ) (s : Memory ℚ) (hW : Width V5ScalarEnvelope.Q a b ≤ W)
    (hs : Safe W s) (hscaled : IntegralAt (representation weight) (V5Preparation.integral hn a b) s) :
    ∃ (P : Preparation (V5Preparation.integral hn a b) true) (u r t : Memory ℚ) (raw : ℕ),
      prefixFragment.Run (fun q => RAM.ratBits q ≤ W) s (RAM.polyBound 310 3 (n + m)) t ∧
      P.IsPreparation ∧ Prefix P weight u r t raw := by
  have hboot : ∃ u, bootFragment.Run (fun q => RAM.ratBits q ≤ W) s (RAM.polyBound 200 2 (n+m)) u ∧
      BootAtOffset 0 n m u ∧ u.data = s.data := by
    simpa only [BootAtOffset, BootAt, Nat.zero_add] using boot_correct n m W s hs hscaled.1.1 hscaled.1.2
  obtain ⟨P, u, r, t, raw, hrun, hP, hPrefix, _⟩ :=
    run_prefix_using_boot weight hn a b hb W _ 0 s hW hscaled bootFragment hboot
  exact ⟨P, u, r, t, raw, hrun.mono (V5RamSize.polyBound_add_le 200 110 2 3 (n+m)), hP, hPrefix⟩

theorem run_prefix_reserved {n m : ℕ} (C e : ℕ) (weight : ℕ → ℕ) (hn : 0 < n) (a b : Table n m)
    (hb : ∀ i g, 0 < b i g) (W : ℕ) (s : Memory ℚ) (hW : Width V5ScalarEnvelope.Q a b ≤ W)
    (hs : Safe W s) (hscaled : IntegralAt (representation weight) (V5Preparation.integral hn a b) s) :
    ∃ (P : Preparation (V5Preparation.integral hn a b) true) (u r t : Memory ℚ) (raw : ℕ),
      (prefix_reserved C e).Run (fun q => RAM.ratBits q ≤ W) s
        (bootCost C e n m + RAM.polyBound 110 3 (n + m)) t ∧
      P.IsPreparation ∧ Prefix P weight u r t raw ∧ t.index 31 = offset C e n m + keysBase n m ∧
        t.index 11 = offset C e n m + workingBase n m :=
  run_prefix_using_boot weight hn a b hb W _ _ s hW hscaled (boot_reserved C e)
    (boot_reserved_correct C e n m W s hs hscaled.1.1 hscaled.1.2)

/-- All native prefix calls are discharged. Only the final-table fragment is supplied. -/
theorem prepareSound (weight : ℕ → ℕ) (table : Fragment) [table.FixedAccess] (C E : ℕ)
    (finish : TableRun weight table C E) : PrepareSound (representation weight) (stage table C E) := by
  intro n m hn a b hb W s hW hs hscaled
  obtain ⟨P, u, r, t, _, hpre, hP, hframe⟩ := run_prefix weight hn a b hb W s hW hs hscaled
  obtain ⟨v, htable, hv⟩ := finish hb P hP u r t hW hpre.safe_end hframe
  have hall := (hpre.seq htable).mono (V5RamSize.polyBound_add_le 310 C 3 E (n+m))
  exact ⟨v, P, hall, hP, hv⟩


noncomputable abbrev concreteStage : Stage := stage V5PrepareTableRAM.fragment 110 3


private theorem table_cost (n m k : ℕ) (hk : k ≤ m) :
    V5PrepareTableRAM.cost n m k ≤ RAM.polyBound 110 3 (n + m) := by
  let N := n + m + 1
  have hn : n ≤ N := by dsimp [N]; omega
  have hm : m ≤ N := by dsimp [N]; omega
  have hk' := hk.trans hm
  have h1 : 1 ≤ N := by dsimp [N]; omega
  have h1₃ : 1 ≤ N^3 := Nat.one_le_pow 3 _ (by omega)
  have hn₃ : n ≤ N^3 := by
    rw [pow_succ, pow_two]; simpa using Nat.mul_le_mul (Nat.mul_le_mul hn h1) h1
  have hnk : n*k ≤ N^3 := by
    rw [pow_succ, pow_two]; simpa using Nat.mul_le_mul (Nat.mul_le_mul hn hk') h1
  have hnkm : n*k*m ≤ N^3 := by
    rw [pow_succ, pow_two]; exact Nat.mul_le_mul (Nat.mul_le_mul hn hk') hm
  have hnn : n*n ≤ N^3 := by
    rw [pow_succ, pow_two]; simpa using Nat.mul_le_mul (Nat.mul_le_mul hn hn) h1
  have hnm : n*m ≤ N^3 := by
    rw [pow_succ, pow_two]; simpa using Nat.mul_le_mul (Nat.mul_le_mul hn hm) h1
  unfold V5PrepareTableRAM.cost RAM.polyBound
  change _ ≤ 110 * N^3
  calc
    _ = 30*1 + 24*n + 20*(n*k) + 8*(n*k*m) + 20*(n*n) + 8*(n*m) := by ring
    _ ≤ 30*N^3 + 24*N^3 + 20*N^3 + 8*N^3 + 20*N^3 + 8*N^3 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left _ h1₃) (Nat.mul_le_mul_left _ hn₃)) (Nat.mul_le_mul_left _ hnk))
        (Nat.mul_le_mul_left _ hnkm)) (Nat.mul_le_mul_left _ hnn)) (Nat.mul_le_mul_left _ hnm)
    _ = _ := by ring

theorem tableRun_with_placement_and_key_base (weight : ℕ → ℕ) {n m : ℕ} {hn : 0 < n} {a b : Table n m}
    {W raw : ℕ} (hb : ∀ i g, 0 < b i g) (P : Preparation (V5Preparation.integral hn a b) true)
    (hP : P.IsPreparation) (s r t : Memory ℚ) (hW : Width V5ScalarEnvelope.Q a b ≤ W)
    (hs : Safe W t) (p : Prefix P weight s r t raw) :
    ∃ u, V5PrepareTableRAM.fragment.Run (fun q => RAM.ratBits q ≤ W) t (RAM.polyBound 110 3 (n + m)) u ∧
      (representation weight).prepared P u ∧ u.index 8 = P.prepared.n ∧ u.index 6 = P.prepared.m ∧
      u.index 28 = P.prepared.n * P.prepared.m ∧ 41 ≤ u.index 44 ∧
      u.index 44 + P.keptCount ≤ u.index 43 ∧
      u.index 43 + P.prepared.n * P.prepared.m ≤ u.index 11 ∧ u.index 44 = t.index 31 ∧ u.index 11=t.index 11 := by
  have dd (q : ℕ) (h0 : q ≠ 0) (h2 : q ≠ 2) (h4 : q ≠ 4) (h8 : q ≠ 8)
      (h12 : q ≠ 12) (h16 : q ≠ 16) : t.data q = r.data q := by
    apply p.delta.2.2.2.2.1
    simp only [V5PrepareDeltaRAM.DataScratch, not_or]
    exact ⟨h0, h2, h4, h8, h12, h16⟩
  have hEntry := V5PrepareTableRAM.entry_of_roster_delta P hP hb s r t weight
    p.scaled p.boot p.roster p.perturbation p.delta.2.2.2.2.2 dd p.layout
  obtain ⟨u, run, hout, hkey⟩ := V5PrepareTableRAM.run_prepared_with_key_base P hP t hs hEntry hW
  obtain ⟨hprepared, hcols, hrows, hcells, _, hindex, _⟩ := hout
  have h43 := hindex 43 (by simp [V5PrepareTableRAM.frameIndex])
  have h11 := hindex 11 (by simp [V5PrepareTableRAM.frameIndex])
  refine ⟨u, run.mono (table_cost n m _ (V5Preparation.keptCount_le P hP)),
    hprepared weight, hrows, hcols, hcells, ?_, ?_, ?_, hkey,h11⟩
  · rw [hkey]
    exact p.layout.1
  · rw [hkey, h43]
    exact p.layout.2.2.1
  · rw [h43, h11]
    exact p.layout.2.2.2

theorem tableRun_with_placement (weight : ℕ → ℕ) {n m : ℕ} {hn : 0 < n} {a b : Table n m}
    {W raw : ℕ} (hb : ∀ i g, 0 < b i g) (P : Preparation (V5Preparation.integral hn a b) true)
    (hP : P.IsPreparation) (s r t : Memory ℚ) (hW : Width V5ScalarEnvelope.Q a b ≤ W)
    (hs : Safe W t) (p : Prefix P weight s r t raw) :
    ∃ u, V5PrepareTableRAM.fragment.Run (fun q => RAM.ratBits q ≤ W) t (RAM.polyBound 110 3 (n + m)) u ∧
      (representation weight).prepared P u ∧ u.index 8 = P.prepared.n ∧ u.index 6 = P.prepared.m ∧
      u.index 28 = P.prepared.n * P.prepared.m ∧ 41 ≤ u.index 44 ∧
      u.index 44 + P.keptCount ≤ u.index 43 ∧
      u.index 43 + P.prepared.n * P.prepared.m ≤ u.index 11 := by
  obtain ⟨u, run, hrep, hrows, hcols, hcells, hkeys, hkeysSep, hvalsSep, _⟩ :=
    tableRun_with_placement_and_key_base weight hb P hP s r t hW hs p
  exact ⟨u, run, hrep, hrows, hcols, hcells, hkeys, hkeysSep, hvalsSep⟩

theorem tableRun (weight : ℕ → ℕ) : TableRun weight V5PrepareTableRAM.fragment 110 3 := by
  intro n m hn a b W raw hb P hP s r t hW hs p
  obtain ⟨u, run, hp, _⟩ := tableRun_with_placement weight hb P hP s r t hW hs p
  exact ⟨u, run, hp⟩

/-- The real native preparation program, with all four fragment contracts discharged. -/
theorem concrete_prepareSound (weight : ℕ → ℕ) : PrepareSound (representation weight) concreteStage :=
  prepareSound weight V5PrepareTableRAM.fragment 110 3 (tableRun weight)

end EF1FPO.V5ProducerPrepare
