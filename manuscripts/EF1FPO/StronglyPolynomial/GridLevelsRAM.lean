import EF1FPO.StronglyPolynomial.CeilingSize
import OAI.Optimization.LinearProgramming.RAM.Array
import OAI.Optimization.LinearProgramming.RAM.CallableScopedAccess

/-! Exact rational powered levels and clip names in a native row-major buffer. -/

set_option autoImplicit false
namespace EF1FPO.V5GridLevelsRAM
open OAI.Optimization.LinearProgramming RAM RAM.Callable

abbrev Mem := Memory ℚ

structure Ports where
  centerBase : ℕ
  levelBase : ℕ

def workIndex (r : ℕ) : Prop := r = 47 ∨ r = 48 ∨ r = 49 ∨ r = 50 ∨ r = 51

def scratch (r : ℕ) : Prop := r = 9 ∨ r = 10 ∨ r = 11

def span (n : ℕ) : ℕ := 2 * V5Grid.radius n + 1

def levelAddr (L : Ports) (m : Mem) (n i a : ℕ) : ℕ := m.index L.levelBase + i * span n + a

def power (base dst limit : ℕ) : Fragment := .seq (.ofBlock (.op (.const dst 1)))
  (.forRange 50 limit (.ofBlock (.op (.mul dst dst base))))

def powCost (e : ℕ) : ℕ := 4 * e + 3

def emitOne : Fragment := .ofBlock (.seq (.op (.store 48 11)) (.op (.incr 48 48)))

def ladder : Fragment := .seq emitOne
  (.forRange 51 44 (.seq (.ofBlock (.op (.mul 11 11 6))) emitOne))

def ladderCost (k : ℕ) : ℕ := 6 * k + 4

def row : Fragment := .seq (.ofBlock (.seq (.op (.load 10 47)) (.op (.div 10 10 9))))
  (.seq (power 10 11 43) (.seq ladder (.ofBlock (.op (.incr 47 47)))))

def fragment (L : Ports) : Fragment := .seq
  (.ofBlock (.seq (.op (.addrCopy 47 L.centerBase)) (.op (.addrCopy 48 L.levelBase))))
  (.seq (power 6 9 42) (.forRange 49 8 row))

def rowCost (n : ℕ) : ℕ := 3 + powCost (n + 1) + ladderCost (2 * V5Grid.radius n)

def cost (n : ℕ) : ℕ := 4 + powCost (2 * n) + n * (rowCost n + 3)

structure Layout (L : Ports) (n : ℕ) (m : Mem) : Prop where
  centersHeader : ¬workIndex L.centerBase
  levelsHeader : ¬workIndex L.levelBase
  rows : m.index 8 = n
  denPower : m.index 42 = 2 * n
  rowPower : m.index 43 = n + 1
  lastLevel : m.index 44 = 2 * V5Grid.radius n
  centersHigh : 24 ≤ m.index L.centerBase
  levelsHigh : 24 ≤ m.index L.levelBase
  separated : m.index L.centerBase + n ≤ m.index L.levelBase ∨
    m.index L.levelBase + n * span n ≤ m.index L.centerBase

structure Arithmetic (safe : ℚ → Prop) {n : ℕ} (b : Fin n → ℚ) (p : ℚ) : Prop where
  unit : safe 1
  denominator : ∀ e ≤ 2*n, safe (p^e)
  low : ∀ i, safe (V5Grid.low n (b i) p)
  lowPower : ∀ i e, e ≤ n+1 → safe ((V5Grid.low n (b i) p)^e)
  levels : ∀ (i : Fin n) (a : V5Grid.Index n), safe (V5Grid.level n (b i) p a)

structure Packet (L : Ports) {n : ℕ} (m t : Mem) (b : Fin n → ℚ) (p : ℚ) : Prop where
  levels : ∀ i (a : V5Grid.Index n), t.data (levelAddr L m n i.val a.val) = V5Grid.level n (b i) p a
  indexFrame : ∀ j, ¬workIndex j → t.index j = m.index j
  dataFrame : ∀ j, ¬scratch j →
    (j < m.index L.levelBase ∨ m.index L.levelBase + n * span n ≤ j) → t.data j = m.data j

instance fragment_fixedAccess (L : Ports) : (fragment L).FixedAccess := by
  unfold fragment row power ladder emitOne
  infer_instance

private structure PowerInv (base dst : ℕ) (m : Mem) (safe : ℚ → Prop) (j : ℕ) (t : Mem) : Prop where
  safe : t.AllData safe
  counter : t.index 50 = j
  value : t.data dst = m.data base ^ j
  dataFrame : ∀ r, r ≠ dst → t.data r = m.data r
  indexFrame : ∀ r, r ≠ 50 → t.index r = m.index r

theorem power_run (base dst limit e : ℕ) (m : Mem) (safe : ℚ → Prop) (hs : m.AllData safe)
    (apart : base ≠ dst) (hl : limit ≠ 50) (hlimit : m.index limit = e)
    (arith : ∀ j ≤ e, safe (m.data base ^ j)) :
    ∃ t, (power base dst limit).Run safe m (powCost e) t ∧ t.data dst = m.data base ^ e ∧
      (∀ r, r ≠ dst → t.data r = m.data r) ∧ ∀ r, r ≠ 50 → t.index r = m.index r := by
  let s := m.putData dst 1
  have h1 : safe 1 := by simpa using arith 0 (Nat.zero_le e)
  have hsafe : s.AllData safe := hs.putData dst h1
  have first : (Fragment.ofBlock (.op (.const dst 1))).Run safe m 1 s :=
    Fragment.Run.ofBlock (Block.Eval.op_const m dst 1 hs hsafe)
  have start : PowerInv base dst m safe 0 (s.putIndex 50 0) := by
    exact ⟨hsafe.putIndex _ _, by simp, by simp [s], fun r hr => Memory.putData_ne m hr 1,
      fun r hr => Memory.putIndex_ne s hr 0⟩
  obtain ⟨t, hr, ht⟩ := Fragment.Run.forRange_invariant 50 limit e 1
    (.ofBlock (.op (.mul dst dst base))) (PowerInv base dst m safe) s hsafe start
    (fun _ _ h => ⟨h.safe, h.counter, (h.indexFrame limit hl).trans hlimit⟩) (by
      intro j hj t h
      let u := t.putData dst (t.data dst * t.data base)
      have next : t.data dst * t.data base = m.data base ^ (j+1) := by
        rw [h.value, h.dataFrame base apart, pow_succ]
      have hsu : u.AllData safe := h.safe.putData _ (next.symm ▸ arith (j+1) (by omega))
      refine ⟨u, Fragment.Run.ofBlock (Block.Eval.op_mul t dst dst base h.safe hsu), ?_⟩
      refine ⟨hsu.putIndex _ _, by simp [u, h.counter], by simp [u, next], ?_, ?_⟩
      · intro r hr
        exact (Memory.putData_ne t hr _).trans (h.dataFrame r hr)
      · intro r hr
        exact (Memory.putIndex_ne u hr _).trans (h.indexFrame r hr))
  exact ⟨t, (first.seq hr).mono (by unfold powCost; omega), ht.value, ht.dataFrame, ht.indexFrame⟩

private def emitted (m : Mem) : Mem :=
  (m.putData (m.index 48) (m.data 11)).putIndex 48 (m.index 48 + 1)

private theorem emit_run (m : Mem) (safe : ℚ → Prop) (hs : m.AllData safe) :
    emitOne.Run safe m 2 (emitted m) := by
  let s := m.putData (m.index 48) (m.data 11)
  have hs' : s.AllData safe := hs.putData _ (hs 11)
  exact Fragment.Run.ofBlock ((Block.Eval.op_store m 48 11 hs hs').seq
    (Block.Eval.op_incr s 48 48 hs' (hs'.putIndex _ _)))

private structure LadderInv (m : Mem) (safe : ℚ → Prop) (j : ℕ) (t : Mem) : Prop where
  safe : t.AllData safe
  counter : t.index 51 = j
  ptr : t.index 48 = m.index 48 + (j+1)
  value : t.data 11 = m.data 11 * m.data 6^j
  levels : ∀ a ≤ j, t.data (m.index 48 + a) = m.data 11 * m.data 6^a
  dataFrame : ∀ r, r ≠ 11 → (r < m.index 48 ∨ m.index 48+(j+1) ≤ r) → t.data r = m.data r
  indexFrame : ∀ r, r ≠ 48 → r ≠ 51 → t.index r = m.index r

theorem ladder_run (k : ℕ) (m : Mem) (safe : ℚ → Prop) (hs : m.AllData safe)
    (hlimit : m.index 44 = k) (high : 24 ≤ m.index 48)
    (arith : ∀ j ≤ k, safe (m.data 11 * m.data 6 ^ j)) :
    ∃ t, ladder.Run safe m (ladderCost k) t ∧ t.index 48 = m.index 48 + (k + 1) ∧
      (∀ a ≤ k, t.data (m.index 48 + a) = m.data 11 * m.data 6 ^ a) ∧
      (∀ r, r ≠ 11 → (r < m.index 48 ∨ m.index 48 + (k+1) ≤ r) → t.data r = m.data r) ∧
      ∀ r, r ≠ 48 → r ≠ 51 → t.index r = m.index r := by
  let s := emitted m
  have first := emit_run m safe hs
  have ss : s.AllData safe := first.safe_end
  have start : LadderInv m safe 0 (s.putIndex 51 0) := by
    refine ⟨ss.putIndex _ _, by simp, by simp [s, emitted], ?_, ?_, ?_, ?_⟩
    · change (m.putData (m.index 48) (m.data 11)).data 11 = m.data 11 * m.data 6 ^ 0
      simpa only [pow_zero, mul_one] using Memory.putData_ne m (by omega : 11 ≠ m.index 48) (m.data 11)
    · intro a ha
      have : a = 0 := by omega
      subst a
      simp [s, emitted]
    · intro r _ hr
      have hn : r ≠ m.index 48 := by omega
      exact Memory.putData_ne m hn _
    · intro r he hc
      simp [s, emitted, he, hc]
  obtain ⟨t, later, ht⟩ := Fragment.Run.forRange_invariant 51 44 k 3
    (.seq (.ofBlock (.op (.mul 11 11 6))) emitOne) (LadderInv m safe) s ss start
    (fun _ _ h => ⟨h.safe, h.counter, (h.indexFrame 44 (by decide) (by decide)).trans hlimit⟩) (by
      intro j hj t h
      have phi : t.data 6 = m.data 6 := h.dataFrame 6 (by decide) (Or.inl (by omega))
      have product : t.data 11 * t.data 6 = m.data 11 * m.data 6^(j+1) := by
        rw [h.value, phi, pow_succ, mul_assoc]
      let u := t.putData 11 (t.data 11 * t.data 6)
      let v := emitted u
      have su : u.AllData safe := h.safe.putData _ (product.symm ▸ arith (j+1) (by omega))
      have e := Fragment.Run.ofBlock (Block.Eval.op_mul t 11 11 6 h.safe su)
      have e' := emit_run u safe su
      have sv : v.AllData safe := e'.safe_end
      have ptr : u.index 48 = m.index 48 + (j+1) := h.ptr
      have ctr : v.index 51 = j := by simp [v, u, emitted, h.counter]
      have val : u.data 11 = m.data 11 * m.data 6^(j+1) := by simp [u, product]
      refine ⟨v, e.seq e', sv.putIndex _ _, by simp [ctr], ?_, ?_, ?_, ?_, ?_⟩
      · simp [v, emitted, ptr, Nat.add_assoc]
      · have hn : 11 ≠ u.index 48 := by rw [ptr]; omega
        exact (Memory.putData_ne u hn _).trans val
      · intro a ha
        change v.data (m.index 48 + a) = _
        by_cases he : a = j+1
        · subst a
          simp [v, emitted, ptr, val]
        · have ha' : a ≤ j := by omega
          have hn : m.index 48+a ≠ u.index 48 := by rw [ptr]; omega
          have hm : m.index 48+a ≠ 11 := by omega
          exact (Memory.putData_ne u hn _).trans
            ((Memory.putData_ne t hm _).trans (h.levels a ha'))
      · intro r hr hr'
        have hn : r ≠ u.index 48 := by rw [ptr]; omega
        have old : r < m.index 48 ∨ m.index 48+(j+1) ≤ r := by omega
        exact (Memory.putData_ne u hn _).trans ((Memory.putData_ne t hr _).trans (h.dataFrame r hr old))
      · intro r hr hc
        simpa [v, u, emitted, hr, hc] using h.indexFrame r hr hc)
  exact ⟨t, (first.seq later).mono (by unfold ladderCost; omega), ht.ptr, ht.levels, ht.dataFrame, ht.indexFrame⟩

private structure RowPost (n : ℕ) (m t : Mem) (b p : ℚ) : Prop where
  centerPtr : t.index 47 = m.index 47 + 1
  levelPtr : t.index 48 = m.index 48 + span n
  levels : ∀ a : V5Grid.Index n, t.data (m.index 48 + a.val) = V5Grid.level n b p a
  denominator : t.data 9 = m.data 9
  dataFrame : ∀ j, ¬scratch j →
    (j < m.index 48 ∨ m.index 48 + span n ≤ j) → t.data j = m.data j
  indexFrame : ∀ j, j ≠ 47 → j ≠ 48 → j ≠ 50 → j ≠ 51 → t.index j = m.index j

private theorem row_run (n : ℕ) (m : Mem) (safe : ℚ → Prop) (hs : m.AllData safe)
    (b p : ℚ) (hp : 0 < p) (center : m.data (m.index 47) = b) (phi : m.data 6 = p)
    (den : m.data 9 = p ^ (2*n)) (powerLength : m.index 43 = n+1)
    (ladderLength : m.index 44 = 2*V5Grid.radius n) (high : 24 ≤ m.index 48)
    (lowSafe : safe (V5Grid.low n b p))
    (powerSafe : ∀ e ≤ n+1, safe ((V5Grid.low n b p)^e))
    (levelsSafe : ∀ a : V5Grid.Index n, safe (V5Grid.level n b p a)) :
    ∃ t, row.Run safe m (rowCost n) t ∧ RowPost n m t b p := by
  let s := m.putData 10 b
  let a := s.putData 10 (V5Grid.low n b p)
  have hb : safe b := center ▸ hs (m.index 47)
  have ss : s.AllData safe := hs.putData 10 hb
  have sa : a.AllData safe := ss.putData 10 lowSafe
  have load : Block.Eval (Memory.AllData safe) (.op (.load 10 47)) m 1 s := by
    simpa only [s, center] using Block.Eval.op_load m 10 47 hs (hs.putData 10 (hs (m.index 47)))
  have frame₁ (r : ℕ) (hr : r ≠ 10) : a.data r = m.data r :=
    (Memory.putData_ne s hr _).trans (Memory.putData_ne m hr _)
  have den_s : s.data 9 = p^(2*n) := (Memory.putData_ne m (by decide) _).trans den
  have nz : s.data 9 ≠ 0 := den_s.symm ▸ pow_ne_zero _ hp.ne'
  have lowEq : s.data 10 / s.data 9 = V5Grid.low n b p := by simp [s, den, V5Grid.low]
  have divide : Block.Eval (Memory.AllData safe) (.op (.div 10 10 9)) s 1 a := by
    simpa only [a, lowEq] using Block.Eval.op_div s 10 10 9 nz ss
      (ss.putData 10 (lowEq.symm ▸ lowSafe))
  have aLow : a.data 10 = V5Grid.low n b p := Memory.putData_same _ _ _
  obtain ⟨powOut, powRun, powVal, powD, powI⟩ := power_run 10 11 43 (n+1) a safe sa
    (by decide) (by decide) powerLength (fun e he => by rw [aLow]; exact powerSafe e he)
  have base : powOut.index 48 = m.index 48 := powI 48 (by decide)
  have pval : powOut.data 6 = p := (powD 6 (by decide)).trans ((frame₁ 6 (by decide)).trans phi)
  have lowPow : powOut.data 11 = (V5Grid.low n b p)^(n+1) := by rw [powVal, aLow]
  have arith (j : ℕ) (hj : j ≤ 2*V5Grid.radius n) : safe (powOut.data 11 * powOut.data 6^j) := by
    rw [lowPow, pval]
    exact levelsSafe ⟨j, by omega⟩
  obtain ⟨u, hr, ptr, values, frame₂, iu⟩ := ladder_run (2*V5Grid.radius n) powOut safe powRun.safe_end
    ((powI 44 (by decide)).trans ladderLength) (base.symm ▸ high) arith
  have su : u.AllData safe := hr.safe_end
  let t := u.putIndex 47 (u.index 47 + 1)
  have inc : (Fragment.ofBlock (.op (.incr 47 47))).Run safe u 1 t :=
    Fragment.Run.ofBlock (Block.Eval.op_incr u 47 47 su (su.putIndex _ _))
  refine ⟨t, ((Fragment.Run.ofBlock (load.seq divide)).seq (powRun.seq (hr.seq inc))).mono
    (by unfold rowCost; omega), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [t, iu 47 (by decide) (by decide), powI 47 (by decide), a, s]
  · simpa [t, span, base] using ptr
  · intro j
    have hj : j.val ≤ 2*V5Grid.radius n := Nat.le_of_lt_succ j.isLt
    change u.data (m.index 48+j.val) = _
    rw [← base, values j.val hj, lowPow, pval]
    rfl
  · have old : u.data 9 = powOut.data 9 := frame₂ 9 (by decide) (Or.inl (by omega))
    exact old.trans ((powD 9 (by decide)).trans (frame₁ 9 (by decide)))
  · intro j hj outside
    have clear₁ : j ≠ 10 := fun h => hj (Or.inr (Or.inl h))
    have clear₂ : j ≠ 11 := fun h => hj (Or.inr (Or.inr h))
    have hx : j < powOut.index 48 ∨ powOut.index 48+(2*V5Grid.radius n+1) ≤ j := by
      simpa [base, span] using outside
    exact (frame₂ j clear₂ hx).trans ((powD j clear₂).trans (frame₁ j clear₁))
  · intro j h47 h48 h50 h51
    exact (Memory.putIndex_ne _ h47 _).trans ((iu j h48 h51).trans (powI j h50))

private structure PacketInv (L : Ports) {n : ℕ} (m : Mem) (safe : ℚ → Prop)
    (b : Fin n → ℚ) (p : ℚ) (k : ℕ) (t : Mem) : Prop where
  safe : t.AllData safe
  counter : t.index 49 = k
  centerPtr : t.index 47 = m.index L.centerBase + k
  outPtr : t.index 48 = m.index L.levelBase + k * span n
  denominator : t.data 9 = p^(2*n)
  indexFrame : ∀ j, ¬workIndex j → t.index j = m.index j
  dataFrame : ∀ j, ¬scratch j →
    (j < m.index L.levelBase ∨ m.index L.levelBase + k*span n ≤ j) → t.data j = m.data j
  levels : ∀ (i : Fin n), i.val < k → ∀ a : V5Grid.Index n,
    t.data (levelAddr L m n i.val a.val) = V5Grid.level n (b i) p a

theorem packet_run (L : Ports) {n : ℕ} (m : Mem) (safe : ℚ → Prop) (hs : m.AllData safe)
    (layout : Layout L n m) (b : Fin n → ℚ) (p : ℚ) (hp : 0 < p)
    (hphi : m.data 6 = p) (hb : ∀ i, m.data (m.index L.centerBase+i.val) = b i)
    (arith : Arithmetic safe b p) :
    ∃ t, (fragment L).Run safe m (cost n) t ∧ Packet L m t b p := by
  let a := m.putIndex 47 (m.index L.centerBase)
  let s := a.putIndex 48 (a.index L.levelBase)
  have sa : a.AllData safe := hs.putIndex _ _
  have ss : s.AllData safe := sa.putIndex _ _
  have init : (Fragment.ofBlock (.seq (.op (.addrCopy 47 L.centerBase))
      (.op (.addrCopy 48 L.levelBase)))).Run safe m 2 s :=
    Fragment.Run.ofBlock ((Block.Eval.op_addrCopy m 47 L.centerBase hs sa).seq
      (Block.Eval.op_addrCopy a 48 L.levelBase sa ss))
  have limit : s.index 42 = 2*n := by simp [s, a, layout.denPower]
  obtain ⟨u, denRun, den, denData, denIndex⟩ := power_run 6 9 42 (2*n) s safe ss
    (by decide) (by decide) limit (fun e he => by change safe (m.data 6 ^ e); rw [hphi]; exact arith.denominator e he)
  have rawBase : a.index L.levelBase = m.index L.levelBase :=
    Memory.putIndex_ne m (fun h => layout.levelsHeader (Or.inl h)) _
  have uSafe : u.AllData safe := denRun.safe_end
  have start : PacketInv L m safe b p 0 (u.putIndex 49 0) := by
    refine ⟨uSafe.putIndex _ _, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [denIndex 47 (by decide), s, a]
    · simp [denIndex 48 (by decide), s, rawBase]
    · change u.data 9 = _
      change u.data 9 = m.data 6 ^ (2*n) at den
      exact den.trans (by rw [hphi])
    · intro j hj
      have h47 : j ≠ 47 := fun eq => hj (Or.inl eq)
      have h48 : j ≠ 48 := fun eq => hj (Or.inr (Or.inl eq))
      have h49 : j ≠ 49 := fun eq => hj (Or.inr (Or.inr (Or.inl eq)))
      have h50 : j ≠ 50 := fun eq => hj (Or.inr (Or.inr (Or.inr (Or.inl eq))))
      simp [denIndex j h50, s, a, h47, h48, h49]
    · intro j hj _
      exact denData j (fun eq => hj (Or.inl eq))
    · intro i hi
      exact (Nat.not_lt_zero _ hi).elim
  obtain ⟨t, rows, done⟩ := Fragment.Run.forRange_invariant 49 8 n (rowCost n) row
    (PacketInv L m safe b p) u uSafe start
    (fun _ _ h => ⟨h.safe, h.counter, (h.indexFrame 8 (by simp [workIndex])).trans layout.rows⟩) (by
      intro k hk t h
      let i : Fin n := ⟨k, hk⟩
      have phi : t.data 6 = p := (h.dataFrame 6 (by simp [scratch])
        (Or.inl (by have := layout.levelsHigh; omega))).trans hphi
      have highCenter : 24 ≤ m.index L.centerBase + k := by have := layout.centersHigh; omega
      have apart : m.index L.centerBase + k < m.index L.levelBase ∨
          m.index L.levelBase + k*span n ≤ m.index L.centerBase + k := by
        rcases layout.separated with ha | ha
        · exact Or.inl (by omega)
        · have hm := Nat.mul_le_mul_right (span n) hk.le
          exact Or.inr (by omega)
      have center : t.data (t.index 47) = b i := by
        rw [h.centerPtr]
        exact (h.dataFrame _ (by unfold scratch; omega) apart).trans (hb i)
      have expLen : t.index 43 = n+1 := (h.indexFrame 43 (by simp [workIndex])).trans layout.rowPower
      have rowLen : t.index 44 = 2 * V5Grid.radius n :=
        (h.indexFrame 44 (by simp [workIndex])).trans layout.lastLevel
      have highRow : 24 ≤ t.index 48 := by rw [h.outPtr]; have := layout.levelsHigh; omega
      obtain ⟨z, hrow, post⟩ := row_run n t safe h.safe (b i) p hp center phi h.denominator
        expLen rowLen highRow (arith.low i) (arith.lowPower i) (arith.levels i)
      have hctr : z.index 49 = k := (post.indexFrame 49 (by decide) (by decide) (by decide) (by decide)).trans h.counter
      have sz : z.AllData safe := hrow.safe_end
      have spanNext : (k+1)*span n = k*span n + span n := by simp [Nat.add_mul]
      have rowEnd : t.index 48 + span n = m.index L.levelBase+(k+1)*span n := by
        rw [h.outPtr, spanNext, Nat.add_assoc]
      refine ⟨z, hrow, sz.putIndex _ _, by simp [hctr], ?_, ?_, post.denominator.trans h.denominator, ?_, ?_, ?_⟩
      · simp [post.centerPtr, h.centerPtr, Nat.add_assoc]
      · simpa [rowEnd] using post.levelPtr
      · intro j hj
        have h47 : j ≠ 47 := fun eq => hj (Or.inl eq)
        have h48 : j ≠ 48 := fun eq => hj (Or.inr (Or.inl eq))
        have h49 : j ≠ 49 := fun eq => hj (Or.inr (Or.inr (Or.inl eq)))
        have h50 : j ≠ 50 := fun eq => hj (Or.inr (Or.inr (Or.inr (Or.inl eq))))
        have h51 : j ≠ 51 := fun eq => hj (Or.inr (Or.inr (Or.inr (Or.inr eq))))
        exact (Memory.putIndex_ne z h49 _).trans ((post.indexFrame j h47 h48 h50 h51).trans (h.indexFrame j hj))
      · intro j hj outside
        have newOutside : j < t.index 48 ∨ t.index 48+span n ≤ j := by omega
        have oldOutside : j < m.index L.levelBase ∨ m.index L.levelBase+k*span n ≤ j := by omega
        exact (post.dataFrame j hj newOutside).trans (h.dataFrame j hj oldOutside)
      · intro a ha q
        by_cases eq : a = i
        · subst a
          change z.data (levelAddr L m n k q.val) = V5Grid.level n (b i) p q
          simpa only [h.outPtr, levelAddr] using post.levels q
        · have neq : a.val ≠ k := fun eq' => eq (Fin.ext eq')
          have earlier : a.val < k := by omega
          have mul_le := Nat.mul_le_mul_right (span n) (show a.val+1 ≤ k by omega)
          rw [Nat.add_mul, Nat.one_mul] at mul_le
          have qa : q.val < span n := q.isLt
          have left : levelAddr L m n a.val q.val < t.index 48 := by unfold levelAddr; omega
          have high : 24 ≤ levelAddr L m n a.val q.val := by unfold levelAddr; have := layout.levelsHigh; omega
          exact (post.dataFrame _ (by unfold scratch; omega) (Or.inl left)).trans (h.levels a earlier q))
  exact ⟨t, (init.seq (denRun.seq rows)).mono (by unfold cost; omega),
    ⟨fun i a => done.levels i i.isLt a, done.indexFrame, done.dataFrame⟩⟩

theorem bounded_packet (L : Ports) {J : Instance} {B W : ℕ} (m : Mem)
    (hs : m.AllData (fun q => RAM.ratBits q ≤ W)) (layout : Layout L J.n m)
    (f : V5Forest.Factors J) (T X Y : J.Agent → ℚ) (cert : V5CeilingSize.Scalars B f T X Y)
    (width : B ≤ W) (workWidth : 3 + 2 * (B * (2*J.n+1)) ≤ W)
    (hphi : m.data 6 = f.phi)
    (hb : ∀ i : J.Agent, m.data (m.index L.centerBase+i.val) = V5CeilingSize.center f T i) :
    ∃ t, (fragment L).Run (fun q => RAM.ratBits q ≤ W) m (cost J.n) t ∧
      Packet L m t (V5CeilingSize.center f T) f.phi := by
  have powerSafe {q : ℚ} (hq : RAM.ratBits q ≤ B) (e : ℕ) (he : e ≤ 2*J.n+1) :
      RAM.ratBits (q^e) ≤ W := by
    have hh := ((V5RamSize.height_of_ratBits hq).pow e).ratBits
    have hm := Nat.mul_le_mul_left B he
    omega
  have hp : 0 < f.phi := zero_lt_one.trans_le f.one_le_phi
  refine packet_run L m _ hs layout _ _ hp hphi hb ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [pow_zero] using powerSafe cert.phi 0 (by omega)
  · intro e he
    exact powerSafe cert.phi e (by omega)
  · exact fun i => (cert.gridLow i).trans width
  · intro i e he
    exact powerSafe (cert.gridLow i) e (by omega)
  · intro i a
    exact (cert.gridLeaves (.inl (i, a))).trans width

theorem clip_readout (L : Ports) {J : Instance} {m t : Mem} {b : J.Agent → ℚ} {p : ℚ}
    (packet : Packet L m t b p) :
    (∀ i a, t.data (levelAddr L m J.n i.val a.val) =
      V5Grid.Solver.primitiveValue J b p (V5Grid.Solver.Primitive.level J i a)) ∧
    (∀ i, t.data (levelAddr L m J.n i.val 0) =
      V5Grid.Solver.primitiveValue J b p ((V5Grid.Solver.system J b p).lower i)) ∧
    ∀ i, t.data (levelAddr L m J.n i.val (V5Grid.last J.n).val) =
      V5Grid.Solver.primitiveValue J b p ((V5Grid.Solver.system J b p).upper i) := by
  exact ⟨fun i a => packet.levels i a, fun i => packet.levels i 0,
    fun i => packet.levels i (V5Grid.last J.n)⟩

end EF1FPO.V5GridLevelsRAM
