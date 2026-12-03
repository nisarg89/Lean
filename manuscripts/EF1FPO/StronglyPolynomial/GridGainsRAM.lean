import EF1FPO.StronglyPolynomial.GridLevelsRAM

/-! Native positive-denominator quotient powers and the padded rational gain slice. -/

set_option autoImplicit false
namespace EF1FPO.V5GridGainsRAM
open OAI.Optimization.LinearProgramming RAM RAM.Callable

abbrev Mem := Memory ℚ
abbrev Rival (I : Instance) := I.Agent × I.Agent × I.Good

def offset (I : Instance) (r : Rival I) : ℕ := (r.1.val * I.n + r.2.1.val) * I.m + r.2.2.val

def gainAddr (I : Instance) (base : ℕ) (r : Rival I) : ℕ := base + offset I r

def valAddr (I : Instance) (m : Mem) (i : I.Agent) (g : I.Good) : ℕ := m.index 11 + i.val*I.m+g.val

def primitive (I : Instance) (r : Rival I) : ℚ :=
  V5Grid.Solver.primitiveValue I (fun _ => 1) 1 (.inr r)

def primitiveAt (I : Instance) (extra : ℕ) (r : Rival I) : ℚ :=
  if r.1 ≠ r.2.1 ∧ 0 < I.v r.1 r.2.2 ∧ 0 < I.v r.2.1 r.2.2 then
    (I.v r.2.1 r.2.2 / I.v r.1 r.2.2) ^ (extra+1) else 1

def scratch (r : ℕ) : Prop := 12 ≤ r ∧ r ≤ 16

def workIndex (r : ℕ) : Prop := r = 50 ∨ (52 ≤ r ∧ r ≤ 58)

def pad : Fragment := .ofBlock (.op (.const 15 1))

def divide : Fragment := .seq (.ofBlock (.op (.div 14 13 12))) (V5GridLevelsRAM.power 14 15 43)

def live : Fragment := .branch (.scalarLT 16 12) (.branch (.scalarLT 16 13) divide pad) pad

def choose : Fragment := .branch (.addrLT 52 53) live (.branch (.addrLT 53 52) live pad)

def load : Fragment := .ofBlock (.seq (.op (.load 12 56)) (.op (.load 13 57)))

def store : Fragment := .ofBlock (.seq (.op (.store 58 15)) (.seq (.op (.incr 56 56))
  (.seq (.op (.incr 57 57)) (.op (.incr 58 58)))))

def entry : Fragment := .seq load (.seq choose store)

def rival : Fragment := .seq (.ofBlock (.op (.addrCopy 56 55))) (.forRange 54 6 entry)

def row : Fragment := .seq (.ofBlock (.op (.addrCopy 57 11)))
  (.seq (.forRange 53 8 rival) (.ofBlock (.op (.addrCopy 55 56))))

def fragment (gainBase : ℕ) : Fragment := .seq
  (.ofBlock (.seq (.op (.const 16 0)) (.seq (.op (.addrCopy 55 11)) (.op (.addrCopy 58 gainBase)))))
  (.forRange 52 8 row)

def entryCostAt (extra : ℕ) : ℕ := V5GridLevelsRAM.powCost (extra+1) + 14

def rivalCostAt (m extra : ℕ) : ℕ := m * (entryCostAt extra + 3) + 3

def rowCostAt (n m extra : ℕ) : ℕ := n * (rivalCostAt m extra + 3) + 4

def costAt (n m extra : ℕ) : ℕ := 5 + n * (rowCostAt n m extra + 3)

abbrev entryCost (n : ℕ) : ℕ := entryCostAt n
abbrev rivalCost (n m : ℕ) : ℕ := rivalCostAt m n
abbrev rowCost (n m : ℕ) : ℕ := rowCostAt n m n
abbrev cost (n m : ℕ) : ℕ := costAt n m n

structure LayoutAt (I : Instance) (gainBase extra : ℕ) (m : Mem) : Prop where
  header : ¬workIndex gainBase
  rows : m.index 8 = I.n
  goods : m.index 6 = I.m
  exponent : m.index 43 = extra + 1
  valuesHigh : 24 ≤ m.index 11
  gainsHigh : 24 ≤ m.index gainBase
  separated : m.index 11 + I.n*I.m ≤ m.index gainBase ∨
    m.index gainBase + I.n*I.n*I.m ≤ m.index 11
  values : ∀ i g, m.data (valAddr I m i g) = I.v i g

abbrev Layout (I : Instance) (gainBase : ℕ) (m : Mem) : Prop := LayoutAt I gainBase I.n m

structure ArithmeticAt (I : Instance) (extra : ℕ) (safe : ℚ → Prop) : Prop where
  zero : safe 0
  one : safe 1
  powers : ∀ i j g, i ≠ j → 0 < I.v i g → 0 < I.v j g →
    ∀ e ≤ extra+1, safe ((I.v j g / I.v i g)^e)

abbrev Arithmetic (I : Instance) (safe : ℚ → Prop) : Prop := ArithmeticAt I I.n safe

structure PacketAt (I : Instance) (gainBase extra : ℕ) (m t : Mem) : Prop where
  gains : ∀ r, t.data (gainAddr I (m.index gainBase) r) = primitiveAt I extra r
  indexFrame : ∀ j, ¬workIndex j → t.index j = m.index j
  dataFrame : ∀ j, ¬scratch j →
    (j < m.index gainBase ∨ m.index gainBase + I.n*I.n*I.m ≤ j) → t.data j = m.data j

structure Packet (I : Instance) (gainBase : ℕ) (m t : Mem) : Prop where
  gains : ∀ r, t.data (gainAddr I (m.index gainBase) r) = primitive I r
  indexFrame : ∀ j, ¬workIndex j → t.index j = m.index j
  dataFrame : ∀ j, ¬scratch j →
    (j < m.index gainBase ∨ m.index gainBase + I.n*I.n*I.m ≤ j) → t.data j = m.data j

instance fragment_fixedAccess (gainBase : ℕ) : (fragment gainBase).FixedAccess := by
  unfold fragment row rival entry load choose live divide pad store V5GridLevelsRAM.power
  infer_instance

theorem primitive_eq (I : Instance) (r : Rival I) :
    primitive I r = if r.1 ≠ r.2.1 ∧ 0 < I.v r.1 r.2.2 ∧ 0 < I.v r.2.1 r.2.2
      then V5Grid.gain I r.1 r.2.1 r.2.2 else 1 := by
  obtain ⟨i, j, g⟩ := r
  change (if 0 < V5Grid.gain I i j g then V5Grid.gain I i j g else 1) = _
  by_cases he : i = j
  · subst j
    by_cases hz : I.v i g = 0
    · simp [V5Grid.gain, hz, V5Grid.exponent]
    · simp [V5Grid.gain, div_self hz]
  · by_cases hi : 0 < I.v i g
    · by_cases hj : 0 < I.v j g
      · have pos : 0 < V5Grid.gain I i j g := pow_pos (div_pos hj hi) _
        simp [he, hi, hj, pos]
      · have zero_j : I.v j g = 0 := le_antisymm (le_of_not_gt hj) (I.nonneg j g)
        simp [V5Grid.gain, he, hi, zero_j, V5Grid.exponent]
    · have zero_i : I.v i g = 0 := le_antisymm (le_of_not_gt hi) (I.nonneg i g)
      simp [V5Grid.gain, he, zero_i, V5Grid.exponent]

private structure ChoicePost (m t : Mem) (q : ℚ) : Prop where
  value : t.data 15 = q
  dataFrame : ∀ j, j ≠ 14 → j ≠ 15 → t.data j = m.data j
  indexFrame : ∀ j, j ≠ 50 → t.index j = m.index j

private theorem pad_run (m : Mem) (safe : ℚ → Prop) (hs : m.AllData safe) (one : safe 1) :
    ∃ t, pad.Run safe m 1 t ∧ ChoicePost m t 1 := by
  exact ⟨m.putData 15 1, Fragment.Run.ofBlock (Block.Eval.op_const m 15 1 hs (hs.putData 15 one)),
    Memory.putData_same _ _ _, fun _ _ h => Memory.putData_ne m h _, fun _ _ => rfl⟩

private theorem live_run (I : Instance) (extra : ℕ) (i j : I.Agent) (g : I.Good) (m : Mem)
    (safe : ℚ → Prop) (hs : m.AllData safe) (arith : ArithmeticAt I extra safe)
    (hd : i ≠ j) (exponent : m.index 43 = extra+1) (hz : m.data 16 = 0)
    (hx : m.data 12 = I.v i g) (hy : m.data 13 = I.v j g) :
    ∃ t, live.Run safe m (V5GridLevelsRAM.powCost (extra+1)+5) t ∧ ChoicePost m t (primitiveAt I extra (i,j,g)) := by
  simp only [primitiveAt]
  by_cases hi : 0 < I.v i g
  · have first : (Cond.scalarLT 16 12).test m = true := by simp [Cond.test, hz, hx, hi]
    by_cases hj : 0 < I.v j g
    · rw [ite_eq_left ⟨hd, hi, hj⟩]
      have second : (Cond.scalarLT 16 13).test m = true := by simp [Cond.test, hz, hy, hj]
      let a := m.putData 14 (m.data 13 / m.data 12)
      have nz : m.data 12 ≠ 0 := hx.symm ▸ hi.ne'
      have ratio : safe (m.data 13 / m.data 12) := by
        rw [hx, hy]
        simpa using arith.powers i j g hd hi hj 1 (by omega)
      have sa : a.AllData safe := hs.putData 14 ratio
      have ev := Fragment.Run.ofBlock (Block.Eval.op_div m 14 13 12 nz hs sa)
      have ar (e : ℕ) (he : e ≤ extra+1) : safe (a.data 14 ^ e) := by
        simpa [a, hx, hy] using arith.powers i j g hd hi hj e he
      obtain ⟨t, pw, value, pData, pIndex⟩ := V5GridLevelsRAM.power_run 14 15 43 (extra+1) a safe sa
        (by decide) (by decide) exponent ar
      have final := Fragment.Run.branchTrue first (Fragment.Run.branchTrue second (ev.seq pw) pad) pad
      refine ⟨t, final.mono (by omega), ?_⟩
      exact ⟨by simpa [a, hx, hy] using value,
        fun r h14 h15 => (pData r h15).trans (Memory.putData_ne m h14 _), pIndex⟩
    · rw [ite_eq_right (fun h => hj h.2.2)]
      have second : (Cond.scalarLT 16 13).test m = false := by simp [Cond.test, hz, hy, hj]
      obtain ⟨t, run, frame⟩ := pad_run m safe hs arith.one
      exact ⟨t, (Fragment.Run.branchTrue first (Fragment.Run.branchFalse second divide run) pad).mono (by omega), frame⟩
  · rw [ite_eq_right (fun h => hi h.2.1)]
    have first : (Cond.scalarLT 16 12).test m = false := by simp [Cond.test, hz, hx, hi]
    obtain ⟨t, run, frame⟩ := pad_run m safe hs arith.one
    exact ⟨t, (Fragment.Run.branchFalse first (.branch (.scalarLT 16 13) divide pad) run).mono (by omega), frame⟩

private theorem choose_run (I : Instance) (extra : ℕ) (i j : I.Agent) (g : I.Good) (m : Mem)
    (safe : ℚ → Prop) (hs : m.AllData safe) (arith : ArithmeticAt I extra safe)
    (exponent : m.index 43 = extra+1) (hz : m.data 16 = 0)
    (hx : m.data 12 = I.v i g) (hy : m.data 13 = I.v j g)
    (ii : m.index 52 = i.val) (jj : m.index 53 = j.val) :
    ∃ t, choose.Run safe m (V5GridLevelsRAM.powCost (extra+1)+8) t ∧ ChoicePost m t (primitiveAt I extra (i,j,g)) := by
  rcases lt_trichotomy i.val j.val with h | h | h
  · have test : (Cond.addrLT 52 53).test m = true := by simp [Cond.test, ii, jj, h]
    obtain ⟨t, run, frame⟩ := live_run I extra i j g m safe hs arith (fun eq => by subst j; omega) exponent hz hx hy
    exact ⟨t, (Fragment.Run.branchTrue test run (.branch (.addrLT 53 52) live pad)).mono (by omega), frame⟩
  · have first : (Cond.addrLT 52 53).test m = false := by simp [Cond.test, ii, jj, h]
    have second : (Cond.addrLT 53 52).test m = false := by simp [Cond.test, ii, jj, h]
    have ei : i = j := Fin.ext h
    have q : primitiveAt I extra (i,j,g) = 1 := by simp only [primitiveAt]; simp [ei]
    obtain ⟨t, run, frame⟩ := pad_run m safe hs arith.one
    exact ⟨t, (Fragment.Run.branchFalse first live (Fragment.Run.branchFalse second live run)).mono (by omega), q.symm ▸ frame⟩
  · have first : (Cond.addrLT 52 53).test m = false := by simp [Cond.test, ii, jj, (not_lt_of_ge h.le)]
    have second : (Cond.addrLT 53 52).test m = true := by simp [Cond.test, ii, jj, h]
    obtain ⟨t, run, frame⟩ := live_run I extra i j g m safe hs arith (fun eq => by subst j; omega) exponent hz hx hy
    exact ⟨t, (Fragment.Run.branchFalse first live (Fragment.Run.branchTrue second run pad)).mono (by omega), frame⟩

private structure EntryPost (m t : Mem) (q : ℚ) : Prop where
  output : t.data (m.index 58) = q
  leftPtr : t.index 56 = m.index 56 + 1
  rightPtr : t.index 57 = m.index 57 + 1
  outPtr : t.index 58 = m.index 58 + 1
  zero : t.data 16 = m.data 16
  dataFrame : ∀ j, ¬scratch j → j ≠ m.index 58 → t.data j = m.data j
  indexFrame : ∀ j, j ≠ 50 → j ≠ 56 → j ≠ 57 → j ≠ 58 → t.index j = m.index j

private theorem entry_run (I : Instance) (extra : ℕ) (i j : I.Agent) (g : I.Good) (m : Mem)
    (safe : ℚ → Prop) (hs : m.AllData safe) (arith : ArithmeticAt I extra safe)
    (exponent : m.index 43 = extra+1) (hz : m.data 16 = 0)
    (hx : m.data (m.index 56) = I.v i g) (hy : m.data (m.index 57) = I.v j g)
    (ii : m.index 52 = i.val) (jj : m.index 53 = j.val)
    (rightHigh : 24 ≤ m.index 57) (outHigh : 24 ≤ m.index 58) :
    ∃ t, entry.Run safe m (entryCostAt extra) t ∧ EntryPost m t (primitiveAt I extra (i,j,g)) := by
  let a := m.putData 12 (I.v i g)
  let b := a.putData 13 (I.v j g)
  have ha : a.AllData safe := hs.putData 12 (hx ▸ hs (m.index 56))
  have readY : a.data (a.index 57) = I.v j g :=
    (Memory.putData_ne m (by omega : m.index 57 ≠ 12) _).trans hy
  have hb : b.AllData safe := ha.putData 13 (readY ▸ ha (a.index 57))
  have lo₁ : Block.Eval (Memory.AllData safe) (.op (.load 12 56)) m 1 a := by
    simpa only [a, hx] using Block.Eval.op_load m 12 56 hs (hs.putData 12 (hs (m.index 56)))
  have lo₂ : Block.Eval (Memory.AllData safe) (.op (.load 13 57)) a 1 b := by
    simpa only [b, readY] using Block.Eval.op_load a 13 57 ha (ha.putData 13 (ha (a.index 57)))
  have dx : b.data 12 = I.v i g := by simp [b, a]
  have dy : b.data 13 = I.v j g := by simp [b]
  have dz : b.data 16 = 0 := by simp [b, a, hz]
  obtain ⟨c, choice, post⟩ := choose_run I extra i j g b safe hb arith exponent dz dx dy ii jj
  have c56 : c.index 56 = m.index 56 := post.indexFrame 56 (by decide)
  have c57 : c.index 57 = m.index 57 := post.indexFrame 57 (by decide)
  have c58 : c.index 58 = m.index 58 := post.indexFrame 58 (by decide)
  have hc : c.AllData safe := choice.safe_end
  let d := c.putData (c.index 58) (c.data 15)
  let e := d.putIndex 56 (d.index 56+1)
  let f := e.putIndex 57 (e.index 57+1)
  let t := f.putIndex 58 (f.index 58+1)
  have hd : d.AllData safe := hc.putData _ (hc 15)
  have he : e.AllData safe := hd.putIndex _ _
  have hf : f.AllData safe := he.putIndex _ _
  have ht : t.AllData safe := hf.putIndex _ _
  have run : store.Run safe c 4 t := Fragment.Run.ofBlock ((Block.Eval.op_store c 58 15 hc hd).seq
    ((Block.Eval.op_incr d 56 56 hd he).seq ((Block.Eval.op_incr e 57 57 he hf).seq
      (Block.Eval.op_incr f 58 58 hf ht))))
  refine ⟨t, ((Fragment.Run.ofBlock (lo₁.seq lo₂)).seq (choice.seq run)).mono (by unfold entryCostAt; omega), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change d.data (m.index 58) = _
    rw [← c58]
    exact (Memory.putData_same c _ _).trans post.value
  · simp [t, f, e, d, c56]
  · simp [t, f, e, d, c57]
  · simp [t, f, e, d, c58]
  · have hne : 16 ≠ c.index 58 := by omega
    exact (Memory.putData_ne c hne _).trans ((post.dataFrame 16 (by decide) (by decide)).trans (by simp [a, b]))
  · intro r hr haddr
    have neq (k : ℕ) (hk : 12 ≤ k ∧ k ≤ 16) : r ≠ k := fun eq => hr (eq.symm ▸ hk)
    have haddr' : r ≠ c.index 58 := by rwa [c58]
    exact (Memory.putData_ne c haddr' _).trans ((post.dataFrame r (neq 14 (by decide)) (neq 15 (by decide))).trans
      ((Memory.putData_ne a (neq 13 (by decide)) _).trans (Memory.putData_ne m (neq 12 (by decide)) _)))
  · intro r h50 h56 h57 h58
    exact (Memory.putIndex_ne f h58 _).trans ((Memory.putIndex_ne e h57 _).trans
      ((Memory.putIndex_ne d h56 _).trans (post.indexFrame r h50)))

theorem flatten_lt {i j n m : ℕ} (hi : i < n) (hj : j < m) : i*m+j < n*m := by
  have h := Nat.mul_le_mul_right m (show i+1 ≤ n by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

theorem flatten_eq {i is j js m : ℕ} (hj : j < m) (hjs : js < m)
    (he : i*m+j = is*m+js) : i=is ∧ j=js := by
  have h : i=is := by
    rcases lt_trichotomy i is with hlt | heq | hgt
    · have h := Nat.mul_le_mul_right m (show i+1 ≤ is by omega)
      rw [Nat.add_mul, Nat.one_mul] at h
      omega
    · exact heq
    · have h := Nat.mul_le_mul_right m (show is+1 ≤ i by omega)
      rw [Nat.add_mul, Nat.one_mul] at h
      omega
  subst is
  exact ⟨rfl, by omega⟩

private theorem offset_injective (I : Instance) : Function.Injective (offset I) := by
  rintro ⟨i, j, g⟩ ⟨i', j', g'⟩ he
  obtain ⟨hn, hg⟩ := flatten_eq g.isLt g'.isLt he
  obtain ⟨hi, hj⟩ := flatten_eq j.isLt j'.isLt hn
  exact Prod.ext (Fin.ext hi) (Prod.ext (Fin.ext hj) (Fin.ext hg))

private theorem offset_lt (I : Instance) (r : Rival I) : offset I r < I.n*I.n*I.m :=
  flatten_lt (flatten_lt r.1.isLt r.2.1.isLt) r.2.2.isLt

private structure Stream (I : Instance) (extra base : ℕ) (m : Mem) (safe : ℚ → Prop) (k : ℕ) (t : Mem) : Prop where
  safe : t.AllData safe
  zero : t.data 16 = 0
  cursor : t.index 58 = base + k
  indexFrame : ∀ j, ¬workIndex j → t.index j = m.index j
  dataFrame : ∀ j, ¬scratch j → (j < base ∨ base + k ≤ j) → t.data j = m.data j
  values : ∀ r, offset I r < k → t.data (gainAddr I base r) = primitiveAt I extra r

private theorem Stream.atIndex {I : Instance} {extra : ℕ} {base k : ℕ} {m t : Mem} {safe : ℚ → Prop}
    (h : Stream I extra base m safe k t) {j : ℕ} (hj : workIndex j) (notOut : j ≠ 58) (v : ℕ) :
    Stream I extra base m safe k (t.putIndex j v) := by
  refine ⟨h.safe.putIndex _ _, h.zero, ?_, ?_, h.dataFrame, h.values⟩
  · exact (Memory.putIndex_ne t notOut.symm v).trans h.cursor
  · intro r hr
    have neq : r ≠ j := fun e => by subst r; exact hr hj
    exact (Memory.putIndex_ne t neq v).trans (h.indexFrame r hr)

private theorem Stream.record {I : Instance} {extra : ℕ} {base k : ℕ} {m t u : Mem} {safe : ℚ → Prop}
    (h : Stream I extra base m safe k t) (hi : 24 ≤ base) {r : Rival I} (hk : offset I r = k)
    (next : EntryPost t u (primitiveAt I extra r)) (hs : u.AllData safe) :
    Stream I extra base m safe (k+1) u := by
  refine ⟨hs, next.zero.trans h.zero, ?_, ?_, ?_, ?_⟩
  · simp [next.outPtr, h.cursor, Nat.add_assoc]
  · intro j hj
    have h50 : j ≠ 50 := fun e => hj (Or.inl e)
    have free (x : ℕ) (hx : 52 ≤ x ∧ x ≤ 58) : j ≠ x := fun eq => hj (Or.inr (eq.symm ▸ hx))
    exact (next.indexFrame j h50 (free 56 (by decide)) (free 57 (by decide)) (free 58 (by decide))).trans
      (h.indexFrame j hj)
  · intro j hj outside
    have hne : j ≠ t.index 58 := by rw [h.cursor]; omega
    exact (next.dataFrame j hj hne).trans (h.dataFrame j hj (by omega))
  · intro p hp
    by_cases he : p = r
    · subst p
      simpa only [gainAddr, hk, ← h.cursor] using next.output
    · have hne : offset I p ≠ k := fun eq => he (offset_injective I (eq.trans hk.symm))
      have old : offset I p < k := by omega
      have addr : gainAddr I base p ≠ t.index 58 := by unfold gainAddr; rw [h.cursor]; omega
      have free : ¬scratch (gainAddr I base p) := by unfold gainAddr scratch; omega
      exact (next.dataFrame _ free addr).trans (h.values p old)

private theorem Stream.readVal {I : Instance} {extra : ℕ} {gainBase k : ℕ} {m t : Mem} {safe : ℚ → Prop}
    (layout : LayoutAt I gainBase extra m) (h : Stream I extra (m.index gainBase) m safe k t) (hk : k ≤ I.n*I.n*I.m)
    (i : I.Agent) (g : I.Good) : t.data (valAddr I m i g) = I.v i g := by
  have inside : i.val*I.m+g.val < I.n*I.m := flatten_lt i.isLt g.isLt
  have high : 24 ≤ valAddr I m i g := by unfold valAddr; have := layout.valuesHigh; omega
  have apart : valAddr I m i g < m.index gainBase ∨ m.index gainBase+k ≤ valAddr I m i g := by
    rcases layout.separated with ha | ha
    · exact Or.inl (by unfold valAddr; omega)
    · exact Or.inr (by unfold valAddr; omega)
  exact (h.dataFrame _ (by unfold scratch; omega) apart).trans (layout.values i g)

private structure GoodsInv (I : Instance) (extra base : ℕ) (m : Mem) (safe : ℚ → Prop)
    (i j : I.Agent) (k : ℕ) (t : Mem) : Prop where
  stream : Stream I extra base m safe ((i.val*I.n+j.val)*I.m+k) t
  idx : t.index 52 = i.val
  rivalIdx : t.index 53 = j.val
  goodIdx : t.index 54 = k
  iBase : t.index 55 = m.index 11+i.val*I.m
  left : t.index 56 = m.index 11+i.val*I.m+k
  right : t.index 57 = m.index 11+j.val*I.m+k

private theorem goods_run (I : Instance) (extra : ℕ) (gainBase : ℕ) (m e : Mem) (safe : ℚ → Prop)
    (layout : LayoutAt I gainBase extra m) (arith : ArithmeticAt I extra safe) (i j : I.Agent)
    (s : Stream I extra (m.index gainBase) m safe ((i.val*I.n+j.val)*I.m) e)
    (ii : e.index 52 = i.val) (jj : e.index 53 = j.val) (ibase : e.index 55 = m.index 11+i.val*I.m)
    (left : e.index 56 = m.index 11+i.val*I.m) (right : e.index 57 = m.index 11+j.val*I.m) :
    ∃ t, (Fragment.forRange 54 6 entry).Run safe e (I.m*(entryCostAt extra+3)+2) t ∧
      GoodsInv I extra (m.index gainBase) m safe i j I.m t := by
  have start : GoodsInv I extra (m.index gainBase) m safe i j 0 (e.putIndex 54 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Nat.add_zero] using s.atIndex (j := 54) (Or.inr (by decide)) (by decide) 0
    all_goals simp [ii, jj, ibase, left, right]
  exact Fragment.Run.forRange_invariant 54 6 I.m (entryCostAt extra) entry
    (GoodsInv I extra (m.index gainBase) m safe i j) e s.safe start
    (fun _ _ h => ⟨h.stream.safe, h.goodIdx, (h.stream.indexFrame 6 (by simp [workIndex])).trans layout.goods⟩) (by
      intro k hk t h
      let g : I.Good := ⟨k, hk⟩
      have len : offset I (i,j,g) = (i.val*I.n+j.val)*I.m+k := rfl
      have bound : (i.val*I.n+j.val)*I.m+k ≤ I.n*I.n*I.m := len ▸ (offset_lt I (i,j,g)).le
      have x : t.data (t.index 56) = I.v i g := by
        rw [h.left]
        exact h.stream.readVal layout bound i g
      have y : t.data (t.index 57) = I.v j g := by
        rw [h.right]
        exact h.stream.readVal layout bound j g
      have ex : t.index 43 = extra+1 := (h.stream.indexFrame 43 (by simp [workIndex])).trans layout.exponent
      have high₁ : 24 ≤ t.index 57 := by rw [h.right]; have := layout.valuesHigh; omega
      have high₂ : 24 ≤ t.index 58 := by rw [h.stream.cursor]; have := layout.gainsHigh; omega
      obtain ⟨u, run, post⟩ := entry_run I extra i j g t safe h.stream.safe arith ex h.stream.zero x y h.idx h.rivalIdx high₁ high₂
      have res := h.stream.record layout.gainsHigh len post run.safe_end
      have frozen (a : ℕ) (a50 : a ≠ 50) (a56 : a ≠ 56) (a57 : a ≠ 57) (a58 : a ≠ 58) :
          u.index a = t.index a := post.indexFrame a a50 a56 a57 a58
      have uc : u.index 54 = k := (frozen 54 (by decide) (by decide) (by decide) (by decide)).trans h.goodIdx
      refine ⟨u, run, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [Nat.add_assoc] using res.atIndex (j := 54) (Or.inr (by decide)) (by decide) (u.index 54+1)
      · simp [frozen 52 (by decide) (by decide) (by decide) (by decide), h.idx]
      · simp [frozen 53 (by decide) (by decide) (by decide) (by decide), h.rivalIdx]
      · simp [uc]
      · simp [frozen 55 (by decide) (by decide) (by decide) (by decide), h.iBase]
      · simp [post.leftPtr, h.left, Nat.add_assoc]
      · simp [post.rightPtr, h.right, Nat.add_assoc])

private structure RivalsInv (I : Instance) (extra base : ℕ) (m : Mem) (safe : ℚ → Prop)
    (i : I.Agent) (j : ℕ) (t : Mem) : Prop where
  stream : Stream I extra base m safe ((i.val*I.n+j)*I.m) t
  idx : t.index 52 = i.val
  rivalIdx : t.index 53 = j
  iBase : t.index 55 = m.index 11+i.val*I.m
  right : t.index 57 = m.index 11+j*I.m
  iDone : 0 < j → t.index 56 = m.index 11+i.val*I.m+I.m

private structure RowsInv (I : Instance) (extra base : ℕ) (m : Mem) (safe : ℚ → Prop)
    (i : ℕ) (t : Mem) : Prop where
  stream : Stream I extra base m safe (i*I.n*I.m) t
  idx : t.index 52 = i
  iBase : t.index 55 = m.index 11+i*I.m

theorem packet_run_at (I : Instance) (gainBase extra : ℕ) (m : Mem) (safe : ℚ → Prop) (hs : m.AllData safe)
    (layout : LayoutAt I gainBase extra m) (arith : ArithmeticAt I extra safe) :
    ∃ t, (fragment gainBase).Run safe m (costAt I.n I.m extra) t ∧ PacketAt I gainBase extra m t := by
  have oneRow (k : ℕ) (hk : k < I.n) (t : Mem) (h : RowsInv I extra (m.index gainBase) m safe k t) :
      ∃ u, row.Run safe t (rowCostAt I.n I.m extra) u ∧ RowsInv I extra (m.index gainBase) m safe (k+1) (u.putIndex 52 (u.index 52+1)) := by
    let i : I.Agent := ⟨k,hk⟩
    let start := t.putIndex 57 (t.index 11)
    have s₁ := h.stream.atIndex (j := 57) (Or.inr (by decide)) (by decide) (t.index 11)
    have startRun : (Fragment.ofBlock (.op (.addrCopy 57 11))).Run safe t 1 start :=
      Fragment.Run.ofBlock (Block.Eval.op_addrCopy t 57 11 h.stream.safe s₁.safe)
    have h11 := h.stream.indexFrame 11 (by simp [workIndex])
    have startR : RivalsInv I extra (m.index gainBase) m safe i 0 (start.putIndex 53 0) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, fun hz => (Nat.not_lt_zero _ hz).elim⟩
      · simpa only [i, Nat.add_zero] using s₁.atIndex (j := 53) (Or.inr (by decide)) (by decide) 0
      all_goals simp [start, i, h.idx, h.iBase, h11]
    obtain ⟨z, repeatRun, hz⟩ := Fragment.Run.forRange_invariant 53 8 I.n (rivalCostAt I.m extra) rival
      (RivalsInv I extra (m.index gainBase) m safe i) start s₁.safe startR
      (fun _ _ h => ⟨h.stream.safe, h.rivalIdx, (h.stream.indexFrame 8 (by simp [workIndex])).trans layout.rows⟩) (by
        intro j hj v hv
        let r : I.Agent := ⟨j, hj⟩
        let w := v.putIndex 56 (v.index 55)
        have sw := hv.stream.atIndex (j := 56) (Or.inr (by decide)) (by decide) (v.index 55)
        have setup : (Fragment.ofBlock (.op (.addrCopy 56 55))).Run safe v 1 w :=
          Fragment.Run.ofBlock (Block.Eval.op_addrCopy v 56 55 hv.stream.safe sw.safe)
        obtain ⟨x, goodsRun, hx⟩ := goods_run I extra gainBase m w safe layout arith i r sw
          (by simp [w, hv.idx]) (by simp [w, r, hv.rivalIdx]) (by simp [w, hv.iBase])
          (by simp [w, hv.iBase]) (by simp [w, r, hv.right])
        refine ⟨x, (setup.seq goodsRun).mono (by unfold rivalCostAt; omega), ?_⟩
        have clock := hx.stream.atIndex (j := 53) (Or.inr (by decide)) (by decide) (x.index 53+1)
        have more : (i.val*I.n+j)*I.m+I.m = (i.val*I.n+(j+1))*I.m := by
          simp [Nat.add_mul, Nat.add_assoc]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [← more]
          exact clock
        · simp [hx.idx]
        · simp [hx.rivalIdx, r]
        · simp [hx.iBase]
        · simp [hx.right, r, Nat.add_mul, Nat.add_assoc]
        · intro _
          simp [hx.left])
    let u := z.putIndex 55 (z.index 56)
    have us := hz.stream.atIndex (j := 55) (Or.inr (by decide)) (by decide) (z.index 56)
    have advance : (Fragment.ofBlock (.op (.addrCopy 55 56))).Run safe z 1 u :=
      Fragment.Run.ofBlock (Block.Eval.op_addrCopy z 55 56 hz.stream.safe us.safe)
    refine ⟨u, (startRun.seq (repeatRun.seq advance)).mono (by unfold rowCostAt; omega), ?_⟩
    have clk := us.atIndex (j := 52) (Or.inr (by decide)) (by decide) (u.index 52+1)
    refine ⟨?_, ?_, ?_⟩
    · simpa only [i, Nat.add_mul, Nat.one_mul] using clk
    · simp [u, hz.idx, i]
    · simp [u, hz.iDone I.hn, i, Nat.add_mul, Nat.add_assoc]
  let a := m.putData 16 0
  let b := a.putIndex 55 (a.index 11)
  let e := b.putIndex 58 (b.index gainBase)
  have ha : a.AllData safe := hs.putData 16 arith.zero
  have hb : b.AllData safe := ha.putIndex _ _
  have he : e.AllData safe := hb.putIndex _ _
  have startRun : (Fragment.ofBlock (.seq (.op (.const 16 0)) (.seq (.op (.addrCopy 55 11))
      (.op (.addrCopy 58 gainBase))))).Run safe m 3 e :=
    Fragment.Run.ofBlock ((Block.Eval.op_const m 16 0 hs ha).seq
      ((Block.Eval.op_addrCopy a 55 11 ha hb).seq (Block.Eval.op_addrCopy b 58 gainBase hb he)))
  have odd : gainBase ≠ 55 := fun e => layout.header (Or.inr (e.symm ▸ (by decide : 52 ≤ 55 ∧ 55 ≤ 58)))
  have stream : Stream I extra (m.index gainBase) m safe 0 e := by
    refine ⟨he, by simp [e, b, a], ?_, ?_, ?_, ?_⟩
    · simp [e, b, a, odd]
    · intro j hj
      have h55 : j ≠ 55 := fun eq => hj (Or.inr (eq.symm ▸ (by decide : 52 ≤ 55 ∧ 55 ≤ 58)))
      have h58 : j ≠ 58 := fun eq => hj (Or.inr (eq.symm ▸ (by decide : 52 ≤ 58 ∧ 58 ≤ 58)))
      simp [e, b, a, h55, h58]
    · intro j hj _
      have h16 : j ≠ 16 := fun eq => by subst j; exact hj (by simp [scratch])
      exact Memory.putData_ne m h16 0
    · intro _ h
      omega
  have initial : RowsInv I extra (m.index gainBase) m safe 0 (e.putIndex 52 0) := by
    refine ⟨?_, by simp, ?_⟩
    · simpa only [Nat.zero_mul] using stream.atIndex (j := 52) (Or.inr (by decide)) (by decide) 0
    · simp [e, b, a]
  obtain ⟨t, run, finish⟩ := Fragment.Run.forRange_invariant 52 8 I.n (rowCostAt I.n I.m extra) row
    (RowsInv I extra (m.index gainBase) m safe) e he initial
    (fun _ _ h => ⟨h.stream.safe, h.idx, (h.stream.indexFrame 8 (by simp [workIndex])).trans layout.rows⟩) oneRow
  exact ⟨t, (startRun.seq run).mono (by unfold costAt; omega),
    ⟨fun r => finish.stream.values r (offset_lt I r), finish.stream.indexFrame, finish.stream.dataFrame⟩⟩

theorem packet_run (I : Instance) (gainBase : ℕ) (m : Mem) (safe : ℚ → Prop) (hs : m.AllData safe)
    (layout : Layout I gainBase m) (arith : Arithmetic I safe) :
    ∃ t, (fragment gainBase).Run safe m (cost I.n I.m) t ∧ Packet I gainBase m t := by
  obtain ⟨t, run, packet⟩ := packet_run_at I gainBase I.n m safe hs layout arith
  refine ⟨t, run, ⟨?_, packet.indexFrame, packet.dataFrame⟩⟩
  intro r
  rw [packet.gains r, primitive_eq]
  rfl

theorem bounded_packet {I : Instance} {B W : ℕ} (gainBase : ℕ) (m : Mem)
    (hs : m.AllData (fun q => RAM.ratBits q ≤ W)) (layout : Layout I gainBase m)
    (f : V5Forest.Factors I) (T X Y : I.Agent → ℚ) (cert : V5CeilingSize.Scalars B f T X Y)
    (width : 3 + 2 * ((2*B)*(I.n+1)) ≤ W) :
    ∃ t, (fragment gainBase).Run (fun q => RAM.ratBits q ≤ W) m (cost I.n I.m) t ∧
      Packet I gainBase m t := by
  have hzero : V5RamSize.Height 0 (0 : ℚ) := by unfold V5RamSize.Height; decide
  have hone : V5RamSize.Height 0 (1 : ℚ) := by unfold V5RamSize.Height; decide
  refine packet_run I gainBase m _ hs layout ⟨hzero.ratBits.trans (by omega), hone.ratBits.trans (by omega), ?_⟩
  intro i j g _ _ _ e he
  have ratio : V5RamSize.Height (2*B) (I.v j g / I.v i g) :=
    ((V5RamSize.height_of_ratBits (cert.values j g)).div (V5RamSize.height_of_ratBits (cert.values i g))).mono (by omega)
  have h := (ratio.pow e).ratBits
  have hb := Nat.mul_le_mul_left (2*B) he
  omega

def primitiveAddr (I : Instance) (levelPorts : V5GridLevelsRAM.Ports) (levelStart : Mem) (gainStart : ℕ) :
    V5Grid.Solver.Primitive I → ℕ
  | .inl (i, a) => V5GridLevelsRAM.levelAddr levelPorts levelStart I.n i.val a.val
  | .inr r => gainAddr I gainStart r

theorem combined_readout (I : Instance) (gainBase : ℕ) (L : V5GridLevelsRAM.Ports)
    {s m t : Mem} {b : I.Agent → ℚ} {p : ℚ}
    (levels : V5GridLevelsRAM.Packet L s m b p) (gains : Packet I gainBase m t)
    (separate : ∀ (i : I.Agent) (a : V5Grid.Index I.n), let j := V5GridLevelsRAM.levelAddr L s I.n i.val a.val;
      ¬scratch j ∧ (j < m.index gainBase ∨ m.index gainBase + I.n*I.n*I.m ≤ j)) :
    ∀ k, t.data (primitiveAddr I L s (m.index gainBase) k) = V5Grid.Solver.primitiveValue I b p k := by
  rintro (⟨i,a⟩ | r)
  · exact (gains.dataFrame _ (separate i a).1 (separate i a).2).trans (levels.levels i a)
  · exact gains.gains r

end EF1FPO.V5GridGainsRAM
