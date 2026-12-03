import EF1FPO.StronglyPolynomial.PrepareTableRAM
import EF1FPO.StronglyPolynomial.Round

/-! Merge the sorted retained keys with original columns. Prepared owners are
read from index 54 at a fixed stride; neither recoverable owners nor the private
good suffix are recomputed. Index 44 points to the keys, 42 is the original
length and 38 is the retained length. Writes go to the disjoint window at
`L.base`, and the existing owner compactor can publish that window.

The address-key mode copies owners or writes zero without scalar arithmetic.
The producer’s scalar-key mode uses a scalar ordinal solely for key comparison;
its width follows from the input envelope. -/
set_option autoImplicit false
namespace EF1FPO.V5RecoverOwnersRAM

open OAI.Optimization.LinearProgramming RAM RAM.Callable

abbrev Mem := Memory ℚ
abbrev Layout := V5OwnerOutputRAM.Layout

inductive KeyMode where
  | scalar
  | address
  deriving DecidableEq

noncomputable def recovered {I : Instance} {mode : Bool} (Q : Preparation I mode)
    (A : Q.prepared.Allocation) (g : I.Good) : I.Agent := by
  classical
  exact if h : ∃ j, Q.keptGood j = g then Fin.cast (rfl : Q.prepared.n = I.n) (A (Q.originalColumn h.choose))
    else ⟨0, I.hn⟩

def dataScratch (q : ℕ) : Prop := q = 0 ∨ q = 4 ∨ q = 8 ∨ q = 12 ∨ q = 16

def indexFrame (L : Layout) (q : ℕ) : Prop := q ≠ L.dim ∧ (q < 55 ∨ 60 < q)

def KeysAt {I : Instance} {mode : Bool} (K : KeyMode) (Q : Preparation I mode) (s : Mem) : Prop :=
  ∀ j : Fin Q.keptCount,
    match K with
    | .scalar => s.data (s.index 44 + j.val) = ((Q.keptGood j).val : ℚ)
    | .address => s.index (s.index 44 + j.val) = (Q.keptGood j).val

def PreparedAt {I : Instance} {mode : Bool} (Q : Preparation I mode) (stride : ℕ)
    (A : Q.prepared.Allocation) (s : Mem) : Prop :=
  ∀ j : Fin Q.keptCount, s.data (s.index 54 + stride * j.val) = ((A (Q.originalColumn j)).val : ℚ)

def Entry {I : Instance} {mode : Bool} (K : KeyMode) (L : Layout) (stride : ℕ)
    (Q : Preparation I mode) (A : Q.prepared.Allocation) (s : Mem) : Prop :=
  61 ≤ L.first ∧ s.index 42 = I.m ∧ s.index 38 = Q.keptCount ∧
  I.m ≤ s.index L.base ∧ 17 ≤ s.index 44 ∧ 17 ≤ s.index 54 ∧
  s.index 44 + Q.keptCount ≤ s.index L.base ∧
  s.index 54 + stride * Q.keptCount + 1 ≤ s.index L.base ∧
  (∀ j < Q.keptCount, K = .address → indexFrame L (s.index 44 + j)) ∧
  KeysAt K Q s ∧ PreparedAt Q stride A s

def Room (K : KeyMode) (P : ℚ → Prop) (m : ℕ) : Prop :=
  match K with
  | .scalar => P 1 ∧ ∀ j ≤ m, P (j : ℚ)
  | .address => P 0

def Output {I : Instance} {mode : Bool} (L : Layout) (Q : Preparation I mode)
    (A : Q.prepared.Allocation) (s t : Mem) : Prop :=
  t.index L.dim = I.m ∧ I.m ≤ t.index L.base ∧ t.index 56 = Q.keptCount ∧
  V5OwnerOutputRAM.buffered L 1 t (recovered Q A) ∧
  (∀ q, indexFrame L q → t.index q = s.index q) ∧
  ∀ q, ¬ dataScratch q → (q < s.index L.base ∨ s.index L.base + I.m ≤ q) → t.data q = s.data q

def hit (stride : ℕ) : Block := .seq
  (Block.straight [.load 16 58, .incr 56 56, .incr 57 57]) (V5OwnerOutputRAM.advance 58 stride)

def checkKey (K : KeyMode) (stride : ℕ) : Block :=
  match K with
  | .scalar => .seq (.op (.load 12 57)) (.branch (.scalarLT 8 12) .skip (hit stride))
  | .address => .seq (.op (.addrLoad 60 57)) (.branch (.addrLT 55 60) .skip (hit stride))

def tick (K : KeyMode) : Block :=
  match K with
  | .scalar => .op (.add 8 8 4)
  | .address => .skip

def body (K : KeyMode) (stride : ℕ) : Block := .seq (.op (.copy 16 0)) <|
  .seq (.branch (.addrLT 56 38) (checkKey K stride) .skip) <|
  .seq (Block.straight [.store 59 16, .incr 59 59]) (tick K)

def init (K : KeyMode) : Block :=
  match K with
  | .scalar => Block.straight [.const 4 1, .const 8 0]
  | .address => .skip

def block (K : KeyMode) (L : Layout) (stride : ℕ) : Block := .seq
  (Block.straight [.const 0 0, .addrConst 56 0, .addrCopy 57 44, .addrCopy 58 54,
     .addrCopy 59 L.base, .addrCopy L.dim 42]) <| .seq (init K)
    (.forRange 55 42 (body K stride))

def fragment (K : KeyMode) (L : Layout) (stride : ℕ) : Fragment := .ofBlock (block K L stride)
def cost (stride m : ℕ) : ℕ := 12 + m * (stride + 16)

instance (K : KeyMode) (L : Layout) (stride : ℕ) : (fragment K L stride).FixedAccess := by
  unfold fragment
  infer_instance

private theorem recovered_key {I : Instance} {mode : Bool} (Q : Preparation I mode)
    (hQ : Q.IsPreparation) (A : Q.prepared.Allocation) (j : Fin Q.keptCount) :
    recovered Q A (Q.keptGood j) = A (Q.originalColumn j) := by
  unfold recovered
  split
  · rename_i h
    rw [hQ.1.injective h.choose_spec]
    rfl
  · rename_i h
    exact (h ⟨j, rfl⟩).elim

private theorem recovered_missing {I : Instance} {mode : Bool} (Q : Preparation I mode)
    (A : Q.prepared.Allocation) (g : I.Good) (h : ¬ ∃ j, Q.keptGood j = g) :
    recovered Q A g = ⟨0, I.hn⟩ := by
  unfold recovered
  split
  · rename_i hm
    exact (h hm).elim
  · rfl

theorem recovered_correct {I : Instance} {mode : Bool} (Q : Preparation I mode)
    (hQ : Q.IsPreparation) (A : Q.prepared.Allocation) :
    Q.IsRecoveredAllocation A (recovered Q A) := by
  refine ⟨recovered_key Q hQ A, ?_⟩
  intro g zero
  apply recovered_missing
  intro hx
  obtain ⟨i, hi⟩ := (hQ.2.1 _).mp hx
  rw [zero i] at hi
  exact (lt_irrefl _) hi

theorem round_agrees {I : Instance} {mode : Bool} (Q : Preparation I mode)
    (hQ : Q.IsPreparation) (q : Q.prepared.Agent → ℚ) (A : Q.prepared.Allocation)
    (hRaw : V5Round.preparedOwners Q q = List.ofFn (fun g => (A g).val)) :
    V5Round.owners Q q = List.ofFn (fun g => (recovered Q A g).val) :=
  V5Round.recoverOwners_correct Q hQ _ _ _ hRaw (recovered_correct Q hQ A)

theorem scalar_keys_of_static {I : Instance} (Q : Preparation I true) (s : Mem)
    (weight : ℕ → ℕ) (h : V5ProducerScale.StaticAt (V5PrepareTableRAM.ports weight) Q s) :
    KeysAt .scalar Q s := h.2.2.2.2

private def Prefix {I : Instance} {mode : Bool} (Q : Preparation I mode) (j p : ℕ) : Prop :=
  ∀ k : Fin Q.keptCount, k.val < j ↔ (Q.keptGood k).val < p

private theorem key_eq_cursor {I : Instance} {mode : Bool} {Q : Preparation I mode}
    (hQ : Q.IsPreparation) {j : ℕ} {g : I.Good} (h : Prefix Q j g.val)
    (k : Fin Q.keptCount) (eq : Q.keptGood k = g) : k.val = j := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hlt
  · have he := (h k).mp hlt
    simp [eq] at he
  · let p : Fin Q.keptCount := ⟨j, hlt.trans k.isLt⟩
    have he : (Q.keptGood p).val < g.val := by
      rw [← eq]
      exact hQ.1 (show p < k from hlt)
    exact (Nat.lt_irrefl j) ((h p).mpr he)

private theorem prefix_hit {I : Instance} {mode : Bool} {Q : Preparation I mode}
    (hQ : Q.IsPreparation) {j : ℕ} {g : I.Good} (h : Prefix Q j g.val)
    (k : Fin Q.keptCount) (eq : Q.keptGood k = g) : Prefix Q (j+1) (g.val+1) := by
  intro l
  rw [← key_eq_cursor hQ h k eq, ← eq, Nat.lt_succ_iff, Nat.lt_succ_iff]
  exact hQ.1.le_iff_le.symm

private theorem prefix_miss {I : Instance} {mode : Bool} {Q : Preparation I mode}
    {j : ℕ} {g : I.Good} (h : Prefix Q j g.val) (miss : ¬ ∃ k, Q.keptGood k = g) :
    Prefix Q j (g.val+1) := by
  intro k
  have hk : (Q.keptGood k).val ≠ g.val := fun eq => miss ⟨k, Fin.ext eq⟩
  exact (h k).trans (by omega)

private def CounterAt (K : KeyMode) (s : Mem) (g : ℕ) : Prop :=
  match K with
  | .scalar => s.data 4 = 1 ∧ s.data 8 = (g : ℚ)
  | .address => s.index 55 = g

private def readMode (K : KeyMode) (s : Mem) (g : ℕ) : Prop :=
  match K with
  | .scalar => s.data (s.index 57) = (g : ℚ)
  | .address => s.index (s.index 57) = g

private theorem advance_correct (s : Mem) (P : ℚ → Prop) (hs : s.AllData P) (stride : ℕ) :
    Block.Eval (Memory.AllData P) (V5OwnerOutputRAM.advance 58 stride) s stride
      (s.putIndex 58 (s.index 58 + stride)) := by
  induction stride generalizing s with
  | zero =>
    have eq : s.putIndex 58 (s.index 58 + 0) = s := by
      cases s
      simp [Memory.putIndex, Function.update_eq_self]
    rw [eq]
    exact .skip hs
  | succ j ih =>
    let t := s.putIndex 58 (s.index 58 + 1)
    have ht : t.AllData P := hs.putIndex 58 _
    have first := Block.Eval.op_incr s 58 58 hs ht
    have rest := ih t ht
    have eq : t.putIndex 58 (t.index 58 + j) = s.putIndex 58 (s.index 58 + (j+1)) := by
      simp [t, Memory.putIndex, Function.update_idem, Nat.add_assoc, Nat.add_comm]
    rw [eq] at rest
    simpa only [V5OwnerOutputRAM.advance, List.replicate_succ, Block.straight, Nat.one_add] using first.seq rest

private def hitState (s : Mem) (stride : ℕ) :=
  let t := s.putData 16 (s.data (s.index 58))
  (((t.putIndex 56 (s.index 56 + 1)).putIndex 57 (s.index 57 + 1)).putIndex 58 (s.index 58 + stride))

private theorem hit_correct (s : Mem) (P : ℚ → Prop) (hs : s.AllData P) (stride : ℕ) :
    Block.Eval (Memory.AllData P) (hit stride) s (3+stride) (hitState s stride) := by
  let t := s.putData 16 (s.data (s.index 58))
  let u := t.putIndex 56 (t.index 56 + 1)
  let v := u.putIndex 57 (u.index 57 + 1)
  have st : t.AllData P := hs.putData 16 (hs _)
  have su : u.AllData P := st.putIndex 56 _
  have sv : v.AllData P := su.putIndex 57 _
  have e := (Block.Eval.op_load s 16 58 hs st).seq ((Block.Eval.op_incr t 56 56 st su).seq
    ((Block.Eval.op_incr u 57 57 su sv).seq (.skip sv)))
  have h := advance_correct v P sv stride
  have eq : v.putIndex 58 (v.index 58 + stride) = hitState s stride := by simp [v, u, t, hitState]
  rw [eq] at h
  exact e.seq h

private def loaded (K : KeyMode) (s : Mem) : Mem :=
  match K with
  | .scalar => s.putData 12 (s.data (s.index 57))
  | .address => s.putIndex 60 (s.index (s.index 57))

private theorem check_correct (K : KeyMode) (stride : ℕ) (s : Mem) (P : ℚ → Prop)
    (hs : s.AllData P) (g key : ℕ) (hc : CounterAt K s g) (hr : readMode K s key) :
    ∃ c ≤ stride+5, Block.Eval (Memory.AllData P) (checkKey K stride) s c
      (if g < key then loaded K s else hitState (loaded K s) stride) := by
  let w := loaded K s
  have sw : w.AllData P := by
    cases K with
    | scalar => exact hs.putData 12 (hs _)
    | address => exact hs.putIndex 60 _
  have hitRun := hit_correct w P sw stride
  cases K with
  | scalar =>
    have r := Block.Eval.op_load s 12 57 hs sw
    obtain ⟨_, hcnt⟩ := hc
    have hkey : s.data (s.index 57) = (key : ℚ) := hr
    have htest : (Cond.scalarLT 8 12).test w = decide (g < key) := by
      simp only [Cond.test, w, loaded, Memory.putData_ne _ (by decide : 8 ≠ 12), Memory.putData_same,
        hkey, hcnt, Nat.cast_lt]
    by_cases h : g < key
    · rw [ite_eq_left h]
      have hs : (Cond.scalarLT 8 12).test w = true := htest.trans (decide_eq_true h)
      exact ⟨3, by omega, r.seq (.branchTrue hs (.skip sw))⟩
    · rw [ite_eq_right h]
      have hs : (Cond.scalarLT 8 12).test w = false := htest.trans (decide_eq_false h)
      exact ⟨1+(1+(3+stride)), by omega, r.seq (.branchFalse hs hitRun)⟩
  | address =>
    have r := Block.Eval.op_addrLoad s 60 57 hs sw
    have hcnt : s.index 55 = g := hc
    have hkey : s.index (s.index 57) = key := hr
    have htest : (Cond.addrLT 55 60).test w = decide (g < key) := by
      simp [Cond.test, w, loaded, hcnt, hkey]
    by_cases h : g < key
    · rw [ite_eq_left h]
      have hs : (Cond.addrLT 55 60).test w = true := htest.trans (decide_eq_true h)
      exact ⟨3, by omega, r.seq (.branchTrue hs (.skip sw))⟩
    · rw [ite_eq_right h]
      have hs : (Cond.addrLT 55 60).test w = false := htest.trans (decide_eq_false h)
      exact ⟨1+(1+(3+stride)), by omega, r.seq (.branchFalse hs hitRun)⟩

private theorem loaded_i (K : KeyMode) (s : Mem) (q : ℕ) (hq : q ≠ 60) :
    (loaded K s).index q = s.index q := by cases K <;> simp [loaded, hq]
private theorem loaded_d (K : KeyMode) (s : Mem) (q : ℕ) (hq : q ≠ 12) :
    (loaded K s).data q = s.data q := by cases K <;> simp [loaded, hq]

private structure Picked {I : Instance} {mode : Bool} (Q : Preparation I mode)
    (A : Q.prepared.Allocation) (stride : ℕ) (before : Mem) (g : I.Good) (j : ℕ) (after : Mem) : Prop where
  bounded : j ≤ Q.keptCount
  passed : Prefix Q j (g.val+1)
  consumed : after.index 56 = j
  key : after.index 57 + before.index 56 = before.index 57 + j
  owner : after.index 58 + stride * before.index 56 = before.index 58 + stride * j
  value : after.data 16 = ((recovered Q A g).val : ℚ)
  index : ∀ q, q ≠ 56 → q ≠ 57 → q ≠ 58 → q ≠ 60 → after.index q = before.index q
  data : ∀ q, q ≠ 12 → q ≠ 16 → after.data q = before.data q

private theorem pick_correct {I : Instance} {mode : Bool} {Q : Preparation I mode}
    (hQ : Q.IsPreparation) (A : Q.prepared.Allocation) (K : KeyMode) (stride : ℕ) (s : Mem)
    (P : ℚ → Prop) (hs : s.AllData P) (g : I.Good) (j : ℕ) (hb : j ≤ Q.keptCount)
    (pref : Prefix Q j g.val) (ctr : s.index 56 = j) (lim : s.index 38 = Q.keptCount)
    (hc : CounterAt K s g.val) (hz : s.data 16 = 0) (away : s.index 58 ≠ 12)
    (keyAt : ∀ hj : j < Q.keptCount, readMode K s (Q.keptGood ⟨j,hj⟩).val)
    (ownerAt : ∀ hj : j < Q.keptCount,
      s.data (s.index 58) = ((A (Q.originalColumn ⟨j,hj⟩)).val : ℚ)) :
    ∃ u c j', c ≤ stride+7 ∧ Block.Eval (Memory.AllData P)
      (.branch (.addrLT 56 38) (checkKey K stride) .skip) s c u ∧ Picked Q A stride s g j' u := by
  by_cases hj : j < Q.keptCount
  · let k : Fin Q.keptCount := ⟨j,hj⟩
    let w := loaded K s
    have guard : (Cond.addrLT 56 38).test s = true := by simp [Cond.test, ctr, lim, hj]
    obtain ⟨c, costLe, e⟩ := check_correct K stride s P hs g.val (Q.keptGood k).val hc (keyAt hj)
    by_cases ahead : g.val < (Q.keptGood k).val
    · rw [ite_eq_left ahead] at e
      have miss : ¬ ∃ l, Q.keptGood l = g := by
        rintro ⟨l, eq⟩
        have lk : l = k := Fin.ext (key_eq_cursor hQ pref l eq)
        subst l
        rw [eq] at ahead
        exact (Nat.lt_irrefl _) ahead
      refine ⟨w, 1+c+1, j, by omega, .branchTrue guard e, hb, prefix_miss pref miss, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (loaded_i K s 56 (by decide)).trans ctr
      · simp [w, loaded_i K s 57 (by decide), ctr]
      · simp [w, loaded_i K s 58 (by decide), ctr]
      · simp [w, loaded_d K s 16 (by decide), recovered_missing Q A g miss, hz]
      · intro q _ _ _ hq
        exact loaded_i K s q hq
      · intro q hq _
        exact loaded_d K s q hq
    · rw [ite_eq_right ahead] at e
      have low : g.val ≤ (Q.keptGood k).val := le_of_not_gt (mt (pref k).mpr (Nat.lt_irrefl j))
      have eq : Q.keptGood k = g := Fin.ext (le_antisymm (le_of_not_gt ahead) low)
      have value : (w.data (w.index 58)) = ((A (Q.originalColumn k)).val : ℚ) := by
        have addr : w.index 58 = s.index 58 := loaded_i K s 58 (by decide)
        rw [addr]
        exact (loaded_d K s _ away).trans (ownerAt hj)
      refine ⟨hitState w stride, 1+c+1, j+1, by omega, .branchTrue guard e, hj, prefix_hit hQ pref k eq,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hitState, w, loaded_i K s 56 (by decide), ctr]
      · simp [hitState, w, loaded_i K s 57 (by decide), ctr, Nat.add_assoc, Nat.add_comm]
      · simp [hitState, w, loaded_i K s 58 (by decide), ctr, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      · rw [← eq, recovered_key Q hQ A k]
        simpa [hitState] using value
      · intro q h56 h57 h58 h60
        simp [hitState, h56, h57, h58, w, loaded_i K s q h60]
      · intro q h12 h16
        simp [hitState, h16, w, loaded_d K s q h12]
  · have guard : (Cond.addrLT 56 38).test s = false := by simp [Cond.test, ctr, lim, hj]
    have miss : ¬ ∃ l, Q.keptGood l = g := by
      rintro ⟨l, eq⟩
      exact hj (key_eq_cursor hQ pref l eq ▸ l.isLt)
    refine ⟨s, 1, j, by omega, .branchFalse guard (.skip hs), hb, prefix_miss pref miss,
      ctr, by rw [ctr], by rw [ctr], ?_, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
    simp [hz, recovered_missing Q A g miss]

private def tickState (K : KeyMode) (s : Mem) (g : ℕ) :=
  match K with
  | .scalar => s.putData 8 (g : ℚ)
  | .address => s

private theorem tick_correct (K : KeyMode) (s : Mem) (P : ℚ → Prop) (hs : s.AllData P)
    (m g : ℕ) (hg : g < m) (room : Room K P m) (cnt : CounterAt K s g) :
    ∃ c ≤ 1, Block.Eval (Memory.AllData P) (tick K) s c (tickState K s (g+1)) := by
  cases K with
  | address => exact ⟨0, by decide, .skip hs⟩
  | scalar =>
    have h := hs.putData 8 (room.2 _ (Nat.succ_le_of_lt hg))
    have he : s.data 8 + s.data 4 = ((g+1 : ℕ) : ℚ) := by rw [cnt.1, cnt.2, Nat.cast_add, Nat.cast_one]
    have r := Block.Eval.op_add s 8 8 4 hs (by rw [he]; exact h)
    rw [he] at r
    exact ⟨1, le_rfl, r⟩

private structure Scan {I : Instance} {mode : Bool} (K : KeyMode) (L : Layout) (stride : ℕ)
    (Q : Preparation I mode) (A : Q.prepared.Allocation) (P : ℚ → Prop) (s : Mem)
    (p : ℕ) (t : Mem) : Prop where
  safe : t.AllData P
  cursor : t.index 55 = p
  dim : t.index L.dim = I.m
  bounded : t.index 56 ≤ Q.keptCount
  passed : Prefix Q (t.index 56) p
  srcKeys : t.index 57 = s.index 44 + t.index 56
  srcOwners : t.index 58 = s.index 54 + stride * t.index 56
  dst : t.index 59 = s.index L.base + p
  counter : CounterAt K t p
  zero : t.data 0 = 0
  written : ∀ g : I.Good, g.val < p → t.data (s.index L.base + g.val) = ((recovered Q A g).val : ℚ)
  index : ∀ q, indexFrame L q → t.index q = s.index q
  data : ∀ q, ¬ dataScratch q → (q < s.index L.base ∨ s.index L.base + I.m ≤ q) → t.data q = s.data q

private theorem scan_step {I : Instance} {mode : Bool} (K : KeyMode) (L : Layout) (stride : ℕ)
    (Q : Preparation I mode) (hQ : Q.IsPreparation) (A : Q.prepared.Allocation) (P : ℚ → Prop)
    (s t : Mem) (room : Room K P I.m) (entry : Entry K L stride Q A s)
    (g : I.Good) (h : Scan K L stride Q A P s g.val t) :
    ∃ u c, c ≤ stride+12 ∧ Block.Eval (Memory.AllData P) (body K stride) t c u ∧
      Scan K L stride Q A P s (g.val+1) (u.putIndex 55 (u.index 55+1)) := by
  obtain ⟨large, _, lim, _, keyHi, ownerHi, keySep, ownerSep, indexKeys, keyRead, ownerRead⟩ := entry
  have bd : 17 ≤ s.index L.base := by omega
  have dimHigh : 61 ≤ L.dim := by unfold V5OwnerOutputRAM.Layout.dim; omega
  let j := t.index 56
  let v := t.putData 16 (t.data 0)
  have clear := Block.Eval.op_copy t 16 0 h.safe (h.safe.putData 16 (h.safe _))
  have v16 : v.data 16 = 0 := by simp [v, h.zero]
  have vc : CounterAt K v g.val := by cases K <;> simpa [v, CounterAt] using h.counter
  have vk (hj : j < Q.keptCount) : readMode K v (Q.keptGood ⟨j,hj⟩).val := by
    have hj' := h.srcKeys
    cases K with
    | scalar =>
      have hr := keyRead ⟨j,hj⟩
      have hi : 17 ≤ s.index 44 + j := by omega
      have hh : s.index 44 + j < s.index L.base := by omega
      have away : ¬dataScratch (s.index 44 + j) := by simp only [dataScratch]; omega
      exact (show v.data (v.index 57) = _ from by
        rw [show v.index 57 = s.index 44 + j from hj']
        simpa only [v, Memory.putData_ne _ (show s.index 44 + j ≠ 16 by omega), h.data _ away (.inl hh)] using hr)
    | address =>
      have hr := keyRead ⟨j,hj⟩
      exact (show v.index (v.index 57) = _ from by
        rw [show v.index 57 = s.index 44+j from hj', show v.index = t.index from rfl,
          h.index _ (indexKeys j hj rfl)]
        exact hr)
  have ownerBound : 17 ≤ v.index 58 := by
    change 17 ≤ t.index 58
    rw [h.srcOwners]
    omega
  have vo (hj : j < Q.keptCount) : v.data (v.index 58) = ((A (Q.originalColumn ⟨j,hj⟩)).val : ℚ) := by
    have hi : 17 ≤ s.index 54 + stride*j := by omega
    have hs := Nat.mul_le_mul_left stride hj.le
    have hh : s.index 54 + stride*j < s.index L.base := by omega
    have away : ¬dataScratch (s.index 54 + stride*j) := by simp only [dataScratch]; omega
    rw [show v.index 58 = s.index 54 + stride*j from h.srcOwners]
    simpa only [v, Memory.putData_ne _ (show s.index 54 + stride*j ≠ 16 by omega), h.data _ away (.inl hh)] using
      ownerRead ⟨j,hj⟩
  obtain ⟨w, l, next, hl, pick, hp⟩ := pick_correct hQ A K stride v P clear.safe_end g j h.bounded h.passed rfl
    ((h.index 38 (by unfold indexFrame; omega)).trans lim) vc v16 (by omega) vk vo
  have widx (q : ℕ) (q56 : q ≠ 56) (q57 : q ≠ 57) (q58 : q ≠ 58) (q60 : q ≠ 60) :
      w.index q = t.index q := hp.index q q56 q57 q58 q60
  have wdata (q : ℕ) (q12 : q ≠ 12) (q16 : q ≠ 16) : w.data q = t.data q := by
    simpa [v, q16] using hp.data q q12 q16
  have wdst : w.index 59 = s.index L.base + g.val := (widx 59 (by decide) (by decide) (by decide) (by decide)).trans h.dst
  let x := w.putData (w.index 59) (w.data 16)
  let y := x.putIndex 59 (x.index 59+1)
  have sx : x.AllData P := pick.safe_end.putData _ (pick.safe_end _)
  have sy : y.AllData P := sx.putIndex _ _
  have writeRun := (Block.Eval.op_store w 59 16 pick.safe_end sx).seq
    ((Block.Eval.op_incr x 59 59 sx sy).seq (.skip sy))
  have yw (q : ℕ) (hq : q ≠ s.index L.base + g.val) : y.data q = w.data q := by simp [y, x, wdst, hq]
  have cy : CounterAt K y g.val := by
    cases K with
    | scalar =>
      have hv : t.data 4 = 1 ∧ t.data 8 = (g.val : ℚ) := h.counter
      change y.data 4 = 1 ∧ y.data 8 = (g.val : ℚ)
      rw [yw 4 (by omega), yw 8 (by omega), wdata 4 (by decide) (by decide), wdata 8 (by decide) (by decide)]
      exact hv
    | address =>
      simpa [CounterAt, y, x, widx 55 (by decide) (by decide) (by decide) (by decide)] using h.cursor
  obtain ⟨k, hk, tk⟩ := tick_correct K y P sy I.m g.val g.isLt room cy
  let u := tickState K y (g.val+1)
  let z := u.putIndex 55 (u.index 55+1)
  have ui : u.index = y.index := by cases K <;> rfl
  have ud (q : ℕ) (hq : q ≠ 8) : u.data q = y.data q := by cases K <;> simp [u, tickState, hq]
  have zi (q : ℕ) (h55 : q ≠ 55) (h59 : q ≠ 59) : z.index q = w.index q := by simp [z, ui, y, x, h55, h59]
  have zval (q : ℕ) (h8 : q ≠ 8) : z.data q = x.data q := (ud q h8)
  have z56 := zi 56 (by decide) (by decide)
  have z55 : z.index 55 = g.val + 1 := by
    simp [z, ui, y, x, widx 55 (by decide) (by decide) (by decide) (by decide), h.cursor]
  refine ⟨u, 1+(l+(2+k)), by omega, clear.seq (pick.seq (writeRun.seq tk)), ?_⟩
  change Scan K L stride Q A P s (g.val+1) z
  refine ⟨tk.safe_end.putIndex _ _, z55, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [zi _ (by omega) (by omega), widx _ (by omega) (by omega) (by omega) (by omega)]
    exact h.dim
  · rw [z56, hp.consumed]; exact hp.bounded
  · rw [z56, hp.consumed]; exact hp.passed
  · rw [zi 57 (by decide) (by decide), z56, hp.consumed]
    have e := hp.key
    change w.index 57 + t.index 56 = t.index 57 + next at e
    have e' := h.srcKeys
    omega
  · rw [zi 58 (by decide) (by decide), z56, hp.consumed]
    have e := hp.owner
    change w.index 58 + stride * t.index 56 = t.index 58 + stride*next at e
    have e' := h.srcOwners
    omega
  · simp [z, ui, y, x, wdst, Nat.add_assoc]
  · cases K with
    | address => exact z55
    | scalar =>
      change z.data 4 = 1 ∧ z.data 8 = ((g.val+1 : ℕ) : ℚ)
      exact ⟨by simpa [z, u, tickState] using cy.1, by simp [z, u, tickState]⟩
  · rw [zval _ (by decide), show x.data 0 = w.data 0 from yw 0 (by omega), wdata 0 (by decide) (by decide), h.zero]
  · intro f hf
    have hf' : 17 ≤ s.index L.base + f.val := by omega
    rw [zval _ (by omega)]
    by_cases ee : f = g
    · subst f
      simp [x, wdst, hp.value]
    · have neq : f.val ≠ g.val := fun eq => ee (Fin.ext eq)
      have before : f.val < g.val := by omega
      exact (yw _ (by omega)).trans ((wdata _ (by omega) (by omega)).trans (h.written f before))
  · intro q hq
    have range := hq.2
    rw [zi q (by omega) (by omega), widx q (by omega) (by omega) (by omega) (by omega)]
    exact h.index q hq
  · intro q hq away
    simp only [dataScratch, not_or] at hq
    rw [zval q hq.2.2.1, show x.data q = w.data q from yw q (by have := g.isLt; omega),
      wdata q hq.2.2.2.1 hq.2.2.2.2]
    exact h.data q (by simpa only [dataScratch, not_or]) away

private def initialized (K : KeyMode) (s : Mem) : Mem :=
  match K with
  | .scalar => (s.putData 4 1).putData 8 0
  | .address => s

private theorem init_correct (K : KeyMode) (s : Mem) (P : ℚ → Prop) (hs : s.AllData P)
    (zero : P 0) (m : ℕ) (room : Room K P m) :
    ∃ l ≤ 2, Block.Eval (Memory.AllData P) (init K) s l (initialized K s) := by
  cases K with
  | address => exact ⟨0, by decide, .skip hs⟩
  | scalar =>
    let t := s.putData 4 1
    have ht : t.AllData P := hs.putData _ room.1
    have hu : (t.putData 8 0).AllData P := ht.putData _ zero
    exact ⟨2, le_rfl, (Block.Eval.op_const s 4 1 hs ht).seq ((Block.Eval.op_const t 8 0 ht hu).seq (.skip hu))⟩

private def startState (L : Layout) (s : Mem) : Mem :=
  let t := (s.putData 0 0).putIndex 56 0
  let u := (t.putIndex 57 (s.index 44)).putIndex 58 (s.index 54)
  (u.putIndex 59 (s.index L.base)).putIndex L.dim (s.index 42)

private theorem start_correct (L : Layout) (s : Mem) (P : ℚ → Prop) (hs : s.AllData P)
    (zero : P 0) (large : 61 ≤ L.first) : Block.Eval (Memory.AllData P)
      (Block.straight [.const 0 0, .addrConst 56 0, .addrCopy 57 44, .addrCopy 58 54,
        .addrCopy 59 L.base, .addrCopy L.dim 42]) s 6 (startState L s) := by
  let a := s.putData 0 0
  let b := a.putIndex 56 0
  let c := b.putIndex 57 (b.index 44)
  let d := c.putIndex 58 (c.index 54)
  let e := d.putIndex 59 (d.index L.base)
  let f := e.putIndex L.dim (e.index 42)
  have sa : a.AllData P := hs.putData _ zero
  have sb : b.AllData P := sa.putIndex _ _
  have sc : c.AllData P := sb.putIndex _ _
  have sd : d.AllData P := sc.putIndex _ _
  have se : e.AllData P := sd.putIndex _ _
  have sf : f.AllData P := se.putIndex _ _
  have eq : f = startState L s := by
    simp [f, e, d, c, b, a, startState, V5OwnerOutputRAM.Layout.base,
      show L.first ≠ 56 by omega, show L.first ≠ 57 by omega, show L.first ≠ 58 by omega]
  rw [← eq]
  exact (Block.Eval.op_const s 0 0 hs sa).seq ((Block.Eval.op_addrConst a 56 0 sa sb).seq
    ((Block.Eval.op_addrCopy b 57 44 sb sc).seq ((Block.Eval.op_addrCopy c 58 54 sc sd).seq
    ((Block.Eval.op_addrCopy d 59 L.base sd se).seq ((Block.Eval.op_addrCopy e L.dim 42 se sf).seq (.skip sf))))))

private theorem initialized_i (K : KeyMode) (s : Mem) : (initialized K s).index = s.index := by cases K <;> rfl
private theorem initialized_d (K : KeyMode) (s : Mem) (q : ℕ) (h4 : q ≠ 4) (h8 : q ≠ 8) :
    (initialized K s).data q = s.data q := by cases K <;> simp [initialized, h4, h8]

theorem block_correct {I : Instance} {mode : Bool} (K : KeyMode) (L : Layout) (stride : ℕ)
    (Q : Preparation I mode) (hQ : Q.IsPreparation) (A : Q.prepared.Allocation)
    (s : Mem) (P : ℚ → Prop) (safe : s.AllData P) (zero : P 0) (room : Room K P I.m)
    (entry : Entry K L stride Q A s) :
    ∃ t c, c ≤ cost stride I.m ∧ Block.Eval (Memory.AllData P) (block K L stride) s c t ∧
      Output L Q A s t := by
  have large := entry.1
  have dimHigh : 61 ≤ L.dim := by unfold V5OwnerOutputRAM.Layout.dim; omega
  have baseHigh : 61 ≤ L.base := large
  have baseNotDim : L.base ≠ L.dim := by
    unfold V5OwnerOutputRAM.Layout.base V5OwnerOutputRAM.Layout.dim
    omega
  let v := startState L s
  let boot := initialized K v
  have ev := start_correct L s P safe zero large
  obtain ⟨j, hj, ei⟩ := init_correct K v P ev.safe_end zero I.m room
  let Inv := Scan K L stride Q A P s
  have first : Inv 0 (boot.putIndex 55 0) := by
    have idx : boot.index 56 = 0 := by
      simp [boot, initialized_i, v, startState, show 56 ≠ L.dim by omega]
    refine ⟨ei.safe_end.putIndex _ _, by simp, ?_, by simp [idx], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [boot, initialized_i, v, startState, show L.dim ≠ 55 by omega, entry.2.1]
    · intro k
      simp [idx]
    · change (boot.putIndex 55 0).index 57 = s.index 44 + boot.index 56
      rw [idx]
      simp [boot, initialized_i, v, startState, show 57 ≠ L.dim by omega]
    · change (boot.putIndex 55 0).index 58 = s.index 54 + stride * boot.index 56
      rw [idx]
      simp [boot, initialized_i, v, startState, show 58 ≠ L.dim by omega]
    · simp [boot, initialized_i, v, startState, show 59 ≠ L.dim by omega]
    · cases K with
      | address => simp [CounterAt]
      | scalar => simp [CounterAt, boot, initialized]
    · simpa [boot, v, startState] using initialized_d K v 0 (by decide) (by decide)
    · simp
    · intro q hq
      have qdim := hq.1
      have rr := hq.2
      simp [boot, initialized_i, v, startState, qdim, show q ≠ 55 by omega, show q ≠ 56 by omega,
        show q ≠ 57 by omega, show q ≠ 58 by omega, show q ≠ 59 by omega]
    · intro q hq _
      simp only [dataScratch, not_or] at hq
      change boot.data q = s.data q
      rw [show boot.data q = v.data q from initialized_d K v q hq.2.1 hq.2.2.1]
      simp [v, startState, hq.1]
  have measure (p : ℕ) (t : Mem) (ht : Inv p t) : t.AllData P ∧ t.index 55 = p ∧ t.index 42 = I.m :=
    ⟨ht.safe, ht.cursor, (ht.index 42 (by unfold indexFrame; omega)).trans entry.2.1⟩
  obtain ⟨t, k, hk, er, ht⟩ := Block.Eval.forRange_invariant 55 42 I.m (stride+12)
    Inv boot ei.safe_end first measure (fun g hg u hu => scan_step K L stride Q hQ A P s u room entry ⟨g,hg⟩ hu)
  have hbase : t.index L.base = s.index L.base := ht.index _ (by unfold indexFrame; omega)
  have consumed : t.index 56 = Q.keptCount := by
    apply le_antisymm ht.bounded
    by_contra hc
    let g : Fin Q.keptCount := ⟨t.index 56, by omega⟩
    exact (Nat.lt_irrefl _) ((ht.passed g).mpr (Q.keptGood g).isLt)
  have bound : 6 + (j+k) ≤ cost stride I.m := by
    have hm := Nat.mul_le_mul_left I.m (show stride + 12 + 3 ≤ stride + 16 by omega)
    unfold cost
    omega
  refine ⟨t, 6+(j+k), bound, ev.seq (ei.seq er), ht.dim, hbase.symm ▸ entry.2.2.2.1, consumed,
    ?_, ht.index, ht.data⟩
  intro g
  simp only [Nat.one_mul, hbase]
  exact ht.written g g.isLt

theorem scalar_room {n m W : ℕ} (a b : V5Preparation.Table n m)
    (hw : V5ScalarEnvelope.width V5ScalarEnvelope.Q a b ≤ W) :
    RAM.ratBits 0 ≤ W ∧ Room .scalar (fun x => RAM.ratBits x ≤ W) m := by
  have big := (V5ScalarEnvelope.scalar_domination a b).2.2.2.1.trans hw
  let N := V5ScalarEnvelope.inputSize a b
  have mN : m ≤ N := by unfold N V5ScalarEnvelope.inputSize; omega
  have Npos : 0 < N := by unfold N V5ScalarEnvelope.inputSize; omega
  have hN : N ≤ N ^ 3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right Npos (show 1 ≤ 3 by decide)
  refine ⟨(show RAM.ratBits (0 : ℚ) = 3 by decide).le.trans (by omega),
    (show RAM.ratBits (1 : ℚ) = 3 by decide).le.trans (by omega), ?_⟩
  intro j hj
  have h : V5RamSize.Height N (j : ℚ) := by
    simp only [V5RamSize.Height, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
    exact ⟨(hj.trans mN).trans Nat.lt_two_pow_self.le, Nat.one_le_pow N 2 (by decide)⟩
  exact h.ratBits.trans (by change 3 + 2 * (16 * N ^ 3) ≤ W at big; omega)

theorem native_trace {I : Instance} {mode : Bool} (K : KeyMode) (L : Layout) (stride W : ℕ)
    (Q : Preparation I mode) (hQ : Q.IsPreparation) (A : Q.prepared.Allocation) (s : Mem)
    (safe : V5ScalarEnvelope.Safe W s) (zero : RAM.ratBits 0 ≤ W)
    (room : Room K (fun x => RAM.ratBits x ≤ W) I.m) (entry : Entry K L stride Q A s) :
    ∃ t, ∃ c ≤ cost stride I.m, ∃ tr : Fin (c+1) → State ℚ,
      RAM.Trace ((fragment K L stride).emit 0) (s.atPC 0) c tr ∧
      tr (Fin.last c) = t.atPC (0 + (fragment K L stride).size) ∧
      (∀ j, RAM.scalarBound W (tr j)) ∧ Output L Q A s t := by
  obtain ⟨t, c, hc, run, ht⟩ := block_correct K L stride Q hQ A s _ safe zero room entry
  have executed := run.compile_correct (CodeAt.whole ((block K L stride).compile 0))
  obtain ⟨tr, htrace, hend, hsafe⟩ := executed.to_trace
  exact ⟨t, c, hc, tr, htrace, hend, hsafe, ht⟩

theorem run_public {I : Instance} {mode : Bool} (K : KeyMode) (L : Layout) (stride : ℕ)
    (Q : Preparation I mode) (hQ : Q.IsPreparation) (A : Q.prepared.Allocation) (s : Mem)
    (P : ℚ → Prop) (safe : s.AllData P) (zero : P 0) (room : Room K P I.m)
    (entry : Entry K L stride Q A s) :
    ∃ t, ((fragment K L stride).seq (V5OwnerOutputRAM.fragment L 1)).Run P s
      (cost stride I.m + RAM.polyBound 7 1 (I.n + I.m)) t ∧
      (∀ g : I.Good, t.data g.val = ((recovered Q A g).val : ℚ)) ∧
      Q.IsRecoveredAllocation A (recovered Q A) := by
  obtain ⟨u, k, hk, r, ho⟩ := block_correct K L stride Q hQ A s P safe zero room entry
  obtain ⟨v, rv, hv, _, _⟩ := V5OwnerOutputRAM.run_owners L 1 u P r.safe_end ho.1 ho.2.1
    (recovered Q A) ho.2.2.2.1
  exact ⟨v, ((Fragment.Run.ofBlock r).mono hk).seq rv, hv, recovered_correct Q hQ A⟩

end EF1FPO.V5RecoverOwnersRAM
