import EF1FPO.StronglyPolynomial.ProducerScale
import OAI.Optimization.LinearProgramming.RAM.Array

/-! Scan the producer’s stride-four table by original column. Index slots 30 and 31
are the caller-provided row count and output base; slot 4 is the producer’s width.
The append cursor writes one scalar key per retained column, and index 38 holds
the retained count. Scalars 20 and 24 hold the positive count and the maximum
(0 when there are no positive entries). Shorter runs can skip writes, but all
accesses use the fixed RAM instruction set. Stride uses increments, since the
address bank has no addition instruction. -/

set_option autoImplicit false

namespace EF1FPO.V5PrepareRosterRAM

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open scoped BigOperators

abbrev cell := V5RowsRAM.addr 6

def keys (T : ℕ → ℕ → ℕ) (n m : ℕ) : List ℕ :=
  (List.range m).filter (fun g => decide (∃ i : Fin n, 0 < T i.val g))

def columnCount (T : ℕ → ℕ → ℕ) (g r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, if 0 < T i g then 1 else 0

def columnMax (T : ℕ → ℕ → ℕ) (g r : ℕ) : ℕ :=
  (Finset.range r).sup (fun i => T i g)

def positiveCount (T : ℕ → ℕ → ℕ) (n m : ℕ) : ℕ :=
  ∑ g ∈ Finset.range m, columnCount T g n

def maximum (T : ℕ → ℕ → ℕ) (n m : ℕ) : ℕ :=
  (Finset.range m).sup (fun g => columnMax T g n)

def scaled (n m : ℕ) (a b : V5Preparation.Table n m) (i g : ℕ) : ℕ :=
  if hi : i < n then if hg : g < m then V5Preparation.integerValue a b ⟨i, hi⟩ ⟨g, hg⟩ else 0
  else 0

def Entry (s : Memory ℚ) (n m : ℕ) : Prop :=
  s.index 30 = n ∧ s.index 4 = m ∧ 25 ≤ s.index 31 ∧ cell m n 0 ≤ s.index 31

def scalarScratch (q : ℕ) : Prop := q = 0 ∨ q = 4 ∨ q = 8 ∨ q = 12 ∨
  q = 16 ∨ q = 20 ∨ q = 24

def DataFrame (s t : Memory ℚ) (base len : ℕ) : Prop :=
  ∀ q, ¬ scalarScratch q → (q < base ∨ base + len ≤ q) → t.data q = s.data q

def Output (T : ℕ → ℕ → ℕ) (n m : ℕ) (s t : Memory ℚ) : Prop :=
  t.index 38 = (keys T n m).length ∧
  (∀ j, (hj : j < (keys T n m).length) →
    t.data (s.index 31 + j) = ((keys T n m)[j] : ℚ)) ∧
  t.data 20 = (positiveCount T n m : ℚ) ∧ t.data 24 = (maximum T n m : ℚ) ∧
  DataFrame s t (s.index 31) (keys T n m).length ∧
  (∀ q, q < 32 ∨ 38 < q → t.index q = s.index q)

def stride : Block := .forRange 34 4 (Block.straight
  [.incr 36 36, .incr 36 36, .incr 36 36, .incr 36 36])

def visit : Block := .seq (.op (.load 8 36)) <| .seq
  (.branch (.scalarLT 0 8) (Block.straight [.copy 12 4, .add 20 20 4]) .skip)
  (.branch (.scalarLT 24 8) (.op (.copy 24 8)) .skip)

def column : Block := .seq (Block.straight [.copy 12 0, .addrCopy 36 35]) <| .seq
  (.forRange 33 30 (.seq visit stride)) <| .seq
  (.branch (.scalarLT 0 12) (Block.straight [.store 37 16, .incr 37 37, .incr 38 38]) .skip)
  (Block.straight [.add 16 16 4, .incr 35 35, .incr 35 35, .incr 35 35, .incr 35 35])

def setup : Block := Block.straight
  [.const 0 0, .const 4 1, .const 16 0, .const 20 0, .const 24 0,
   .addrConst 35 6, .addrCopy 37 31, .addrConst 38 0]

def block : Block := .seq setup (.forRange 32 4 column)
def fragment : Fragment := .ofBlock block

def cost (n m : ℕ) : ℕ := 10 + m * (17 + n * (13 + 7 * m))

instance : fragment.FixedAccess := by
  unfold fragment
  infer_instance

private theorem stride_correct (s : Memory ℚ) (P : ℚ → Prop) (hs : s.AllData P)
    (m : ℕ) (hm : s.index 4 = m) :
    ∃ t k, k ≤ 7 * m + 2 ∧ Block.Eval (Memory.AllData P) stride s k t ∧
      t.data = s.data ∧ t.index 36 = s.index 36 + 4 * m ∧
      ∀ q, q ≠ 34 → q ≠ 36 → t.index q = s.index q := by
  let I (j : ℕ) (t : Memory ℚ) := t.data = s.data ∧ t.index 34 = j ∧
    t.index 36 = s.index 36 + 4 * j ∧
    ∀ q, q ≠ 34 → q ≠ 36 → t.index q = s.index q
  have hi : I 0 (s.putIndex 34 0) := by
    refine ⟨rfl, by simp, by simp, ?_⟩
    intro q hq _
    simp [hq]
  have hI (j : ℕ) (t : Memory ℚ) (ht : I j t) :
      t.AllData P ∧ t.index 34 = j ∧ t.index 4 = m :=
    ⟨by simpa [Memory.AllData, ht.1] using hs, ht.2.1, (ht.2.2.2 4 (by decide) (by decide)).trans hm⟩
  obtain ⟨t, k, hk, hrun, hf⟩ := Block.Eval.forRange_invariant 34 4 m 4 I s hs hi hI (by
    intro j _ u hu
    let u₁ := u.putIndex 36 (u.index 36 + 1)
    let u₂ := u₁.putIndex 36 (u₁.index 36 + 1)
    let u₃ := u₂.putIndex 36 (u₂.index 36 + 1)
    let u₄ := u₃.putIndex 36 (u₃.index 36 + 1)
    have h₀ := (hI j u hu).1
    have h₁ : u₁.AllData P := h₀.putIndex _ _
    have h₂ : u₂.AllData P := h₁.putIndex _ _
    have h₃ : u₃.AllData P := h₂.putIndex _ _
    have h₄ : u₄.AllData P := h₃.putIndex _ _
    refine ⟨u₄, 4, le_rfl, ?_, ?_⟩
    · exact (Block.Eval.op_incr u 36 36 h₀ h₁).seq ((Block.Eval.op_incr u₁ 36 36 h₁ h₂).seq
        ((Block.Eval.op_incr u₂ 36 36 h₂ h₃).seq ((Block.Eval.op_incr u₃ 36 36 h₃ h₄).seq (.skip h₄))))
    · refine ⟨hu.1, by simp [u₄, u₃, u₂, u₁, hu.2.1], ?_, ?_⟩
      · simp [u₄, u₃, u₂, u₁, hu.2.2.1]; omega
      · intro q hq hq'
        simpa [u₄, u₃, u₂, u₁, hq, hq'] using hu.2.2.2 q hq hq')
  exact ⟨t, k, by omega, hrun, hf.1, hf.2.2.1, hf.2.2.2⟩

private def loaded (s : Memory ℚ) := s.putData 8 (s.data (s.index 36))
private def bump (s : Memory ℚ) :=
  if s.data 0 < s.data 8 then (s.putData 12 (s.data 4)).putData 20 (s.data 20 + s.data 4) else s
private def raiseMax (s : Memory ℚ) := if s.data 24 < s.data 8 then s.putData 24 (s.data 8) else s

private theorem visit_correct (s : Memory ℚ) (P : ℚ → Prop) (hs : s.AllData P)
    (addSafe : s.data 0 < s.data (s.index 36) → P (s.data 20 + s.data 4)) :
    ∃ k ≤ 8, Block.Eval (Memory.AllData P) visit s k (raiseMax (bump (loaded s))) := by
  let l := loaded s
  let b := bump l
  have hl : l.AllData P := hs.putData 8 (hs _)
  have load := Block.Eval.op_load s 8 36 hs hl
  have e₁ : ∃ k ≤ 4, Block.Eval (Memory.AllData P)
      (.branch (.scalarLT 0 8) (Block.straight [.copy 12 4, .add 20 20 4]) .skip) l k b := by
    by_cases h : l.data 0 < l.data 8
    · have hp := addSafe (by simpa [l, loaded] using h)
      let a := l.putData 12 (l.data 4)
      have ha : a.AllData P := hl.putData 12 (hl _)
      have hz : (a.putData 20 (a.data 20 + a.data 4)).AllData P :=
        ha.putData 20 (by simpa [a, l, loaded] using hp)
      have eq : b = a.putData 20 (a.data 20 + a.data 4) := by simp [b, bump, h, a]
      rw [eq]
      exact ⟨4, le_rfl, .branchTrue (by simp [Cond.test, h])
        ((Block.Eval.op_copy l 12 4 hl ha).seq ((Block.Eval.op_add a 20 20 4 ha hz).seq (.skip hz)))⟩
    · have eq : b = l := ite_eq_right h
      rw [eq]
      exact ⟨1, by decide, .branchFalse (by simp [Cond.test, h]) (.skip hl)⟩
  obtain ⟨j, hj, ej⟩ := e₁
  have hb := ej.safe_end
  have e₂ : ∃ k ≤ 3, Block.Eval (Memory.AllData P)
      (.branch (.scalarLT 24 8) (.op (.copy 24 8)) .skip) b k (raiseMax b) := by
    by_cases h : b.data 24 < b.data 8
    · rw [raiseMax, ite_eq_left h]
      exact ⟨3, le_rfl, .branchTrue (by simp [Cond.test, h])
        (Block.Eval.op_copy b 24 8 hb (hb.putData _ (hb _)))⟩
    · rw [raiseMax, ite_eq_right h]
      exact ⟨1, by decide, .branchFalse (by simp [Cond.test, h]) (.skip hb)⟩
  obtain ⟨k, hk, ek⟩ := e₂
  exact ⟨1 + (j + k), by omega, load.seq (ej.seq ek)⟩

private theorem columnCount_le (T : ℕ → ℕ → ℕ) (g r : ℕ) : columnCount T g r ≤ r := by
  calc
    _ ≤ ∑ _ ∈ Finset.range r, (1 : ℕ) := Finset.sum_le_sum (fun _ _ => by split <;> decide)
    _ = r := by simp

private theorem positiveCount_le (T : ℕ → ℕ → ℕ) (n m : ℕ) : positiveCount T n m ≤ n * m := by
  calc
    _ ≤ ∑ _ ∈ Finset.range m, n := Finset.sum_le_sum (fun g _ => columnCount_le T g n)
    _ = n * m := by simp [Nat.mul_comm]

private theorem columnCount_pos (T : ℕ → ℕ → ℕ) (g r : ℕ) :
    0 < columnCount T g r ↔ ∃ i : Fin r, 0 < T i.val g := by
  simp only [columnCount, Nat.pos_iff_ne_zero, Ne, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [Finset.mem_range, Fin.exists_iff]

private structure RowInv (T : ℕ → ℕ → ℕ) (m g c v : ℕ) (s : Memory ℚ)
    (P : ℚ → Prop) (i : ℕ) (t : Memory ℚ) : Prop where
  safe : t.AllData P
  row : t.index 33 = i
  ptr : t.index 36 = cell m i g
  indexFrame : ∀ q, q ≠ 33 → q ≠ 34 → q ≠ 36 → t.index q = s.index q
  dataFrame : ∀ q, q ≠ 8 → q ≠ 12 → q ≠ 20 → q ≠ 24 → t.data q = s.data q
  mark : t.data 12 = (if 0 < columnCount T g i then 1 else 0)
  count : t.data 20 = ((c + columnCount T g i : ℕ) : ℚ)
  peak : t.data 24 = ((max v (columnMax T g i) : ℕ) : ℚ)

private theorem cell_not_scratch (m i g : ℕ) : ¬ scalarScratch (cell m i g) := by
  simp only [scalarScratch, cell, V5RowsRAM.addr]; omega

private theorem cell_lt_end (m n i g : ℕ) (hi : i < n) (hg : g < m) :
    cell m i g < cell m n 0 := by
  have h := Nat.mul_le_mul_right m (show i + 1 ≤ n by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  simp only [cell, V5RowsRAM.addr]; omega

private theorem cell_next (m i g : ℕ) : cell m (i + 1) g = cell m i g + 4 * m := by
  simp only [cell, V5RowsRAM.addr, Nat.add_mul, Nat.one_mul]; omega

private theorem rows_correct (T : ℕ → ℕ → ℕ) (n m g c v : ℕ) (s : Memory ℚ)
    (P : ℚ → Prop) (safe : s.AllData P) (rows : s.index 30 = n) (cols : s.index 4 = m)
    (ptr : s.index 36 = cell m 0 g) (zero : s.data 0 = 0) (one : s.data 4 = 1)
    (mark : s.data 12 = 0) (count : s.data 20 = (c : ℚ)) (peak : s.data 24 = (v : ℚ))
    (small : ∀ k ≤ c + n, P (k : ℚ)) (read : ∀ i < n, s.data (cell m i g) = (T i g : ℚ)) :
    ∃ t k, k ≤ n * (13 + 7 * m) + 2 ∧
      Block.Eval (Memory.AllData P) (.forRange 33 30 (.seq visit stride)) s k t ∧
      RowInv T m g c v s P n t := by
  let I := RowInv T m g c v s P
  have hI (i : ℕ) (t : Memory ℚ) (ht : I i t) :
      t.AllData P ∧ t.index 33 = i ∧ t.index 30 = n :=
    ⟨ht.safe, ht.row, (ht.indexFrame 30 (by decide) (by decide) (by decide)).trans rows⟩
  have init : I 0 (s.putIndex 33 0) := by
    constructor <;> simp_all [I, columnCount, columnMax, safe.putIndex]
  rw [show 13 + 7 * m = 8 + (7 * m + 2) + 3 by omega]
  apply Block.Eval.forRange_invariant 33 30 n (8 + (7 * m + 2)) I s safe init hI
  intro i hi u hu
  have hu0 := (hu.dataFrame 0 (by decide) (by decide) (by decide) (by decide)).trans zero
  have hu4 := (hu.dataFrame 4 (by decide) (by decide) (by decide) (by decide)).trans one
  have hval : u.data (u.index 36) = (T i g : ℚ) := by
    rw [hu.ptr]
    have h := cell_not_scratch m i g
    simp only [scalarScratch, not_or] at h
    exact (hu.dataFrame _ h.2.2.1 h.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2).trans (read i hi)
  have addSafe : u.data 0 < u.data (u.index 36) → P (u.data 20 + u.data 4) := by
    intro _
    rw [hu.count, hu4, ← Nat.cast_one, ← Nat.cast_add]
    exact small _ (by have := columnCount_le T g i; omega)
  obtain ⟨j, hj, visitRun⟩ := visit_correct u P hu.safe addSafe
  let w := raiseMax (bump (loaded u))
  change Block.Eval _ _ _ _ w at visitRun
  have wi : w.index = u.index := by
    unfold w raiseMax
    split <;> (try simp only [Memory.putData_index]) <;> unfold bump <;> split <;> rfl
  have wc : w.index 4 = m := by
    rw [wi, hu.indexFrame 4 (by decide) (by decide) (by decide), cols]
  obtain ⟨z, k, hk, strideRun, zd, zp, zi⟩ := stride_correct w P visitRun.safe_end m wc
  refine ⟨z, j + k, by omega, visitRun.seq strideRun, ?_⟩
  have hp : (0 : ℚ) < (T i g : ℚ) ↔ 0 < T i g := by exact_mod_cast Iff.rfl
  have step : columnCount T g (i + 1) = columnCount T g i + (if 0 < T i g then 1 else 0) :=
    Finset.sum_range_succ _ _
  have maxStep : columnMax T g (i + 1) = max (columnMax T g i) (T i g) := by
    simp [columnMax, Finset.range_add_one, Finset.sup_insert, max_comm]
  have peakCompare : u.data 24 < (T i g : ℚ) ↔ max v (columnMax T g i) < T i g := by
    rw [hu.peak]; norm_cast
  refine ⟨strideRun.safe_end.putIndex _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [zi 33 (by decide) (by decide), wi, hu.row]
  · simpa [zp, wi, hu.ptr] using (cell_next m i g).symm
  · intro q h33 h34 h36
    simpa [h33, zi q h34 h36, wi] using hu.indexFrame q h33 h34 h36
  · intro q h8 h12 h20 h24
    by_cases h : 0 < T i g <;> by_cases hm : u.data 24 < (T i g : ℚ) <;>
      simpa [zd, w, raiseMax, bump, loaded, hval, hu0, hp, h, hm, h8, h12, h20, h24] using
        hu.dataFrame q h8 h12 h20 h24
  · by_cases h : 0 < T i g <;> by_cases hm : u.data 24 < (T i g : ℚ) <;>
      simp [zd, w, raiseMax, bump, loaded, hval, hu0, hu4, hu.mark, hp, h, hm, step]
  · by_cases h : 0 < T i g <;> by_cases hm : u.data 24 < (T i g : ℚ) <;>
      simp [zd, w, raiseMax, bump, loaded, hval, hu0, hu4, hu.count, hp, h, hm, step, Nat.cast_add, add_assoc]
  · rw [maxStep, ← max_assoc]
    by_cases hm : u.data 24 < (T i g : ℚ)
    · have hmax := max_eq_right (le_of_lt (peakCompare.mp hm))
      by_cases h : 0 < T i g <;>
        simp [zd, w, raiseMax, bump, loaded, hval, hu0, hp, h, hm, hmax]
    · have hmax := max_eq_left (le_of_not_gt (mt peakCompare.mpr hm))
      by_cases h : 0 < T i g <;>
        simp [zd, w, raiseMax, bump, loaded, hval, hu0, hp, h, hm, hmax] <;> simpa using hu.peak

private def initialized (s : Memory ℚ) : Memory ℚ :=
  let a := ((((s.putData 0 0).putData 4 1).putData 16 0).putData 20 0).putData 24 0
  ((a.putIndex 35 6).putIndex 37 (s.index 31)).putIndex 38 0

private theorem setup_correct (s : Memory ℚ) (P : ℚ → Prop) (hs : s.AllData P)
    (h0 : P 0) (h1 : P 1) : Block.Eval (Memory.AllData P) setup s 8 (initialized s) := by
  let a := s.putData 0 0
  let b := a.putData 4 1
  let c := b.putData 16 0
  let d := c.putData 20 0
  let e := d.putData 24 0
  let f := e.putIndex 35 6
  let g := f.putIndex 37 (f.index 31)
  let h := g.putIndex 38 0
  have sa : a.AllData P := hs.putData 0 h0
  have sb : b.AllData P := sa.putData 4 h1
  have sc : c.AllData P := sb.putData 16 h0
  have sd : d.AllData P := sc.putData 20 h0
  have se : e.AllData P := sd.putData 24 h0
  have sf : f.AllData P := se.putIndex _ _
  have sg : g.AllData P := sf.putIndex _ _
  have sh : h.AllData P := sg.putIndex _ _
  have eq : h = initialized s := by simp [h, g, f, e, d, c, b, a, initialized]
  rw [← eq]
  exact (Block.Eval.op_const s 0 0 hs sa).seq ((Block.Eval.op_const a 4 1 sa sb).seq
    ((Block.Eval.op_const b 16 0 sb sc).seq ((Block.Eval.op_const c 20 0 sc sd).seq
    ((Block.Eval.op_const d 24 0 sd se).seq ((Block.Eval.op_addrConst e 35 6 se sf).seq
    ((Block.Eval.op_addrCopy f 37 31 sf sg).seq ((Block.Eval.op_addrConst g 38 0 sg sh).seq (.skip sh))))))))

private def emitted (s : Memory ℚ) : Memory ℚ :=
  ((s.putData (s.index 37) (s.data 16)).putIndex 37 (s.index 37 + 1)).putIndex 38 (s.index 38 + 1)

private theorem emit_correct (s : Memory ℚ) (P : ℚ → Prop) (hs : s.AllData P) :
    ∃ k ≤ 5, Block.Eval (Memory.AllData P)
      (.branch (.scalarLT 0 12) (Block.straight [.store 37 16, .incr 37 37, .incr 38 38]) .skip)
      s k (if s.data 0 < s.data 12 then emitted s else s) := by
  by_cases h : s.data 0 < s.data 12
  · rw [ite_eq_left h]
    let a := s.putData (s.index 37) (s.data 16)
    let b := a.putIndex 37 (a.index 37 + 1)
    let c := b.putIndex 38 (b.index 38 + 1)
    have ha : a.AllData P := hs.putData _ (hs _)
    have hb : b.AllData P := ha.putIndex _ _
    have hc : c.AllData P := hb.putIndex _ _
    have eq : c = emitted s := by simp [c, b, a, emitted]
    rw [← eq]
    exact ⟨5, le_rfl, .branchTrue (by simp [Cond.test, h]) ((Block.Eval.op_store s 37 16 hs ha).seq
      ((Block.Eval.op_incr a 37 37 ha hb).seq ((Block.Eval.op_incr b 38 38 hb hc).seq (.skip hc))))⟩
  · rw [ite_eq_right h]
    exact ⟨1, by decide, .branchFalse (by simp [Cond.test, h]) (.skip hs)⟩

private def advanced (s : Memory ℚ) :=
  (s.putData 16 (s.data 16 + s.data 4)).putIndex 35 (s.index 35 + 4)

private theorem advance_correct (s : Memory ℚ) (P : ℚ → Prop) (hs : s.AllData P)
    (hadd : P (s.data 16 + s.data 4)) : Block.Eval (Memory.AllData P)
      (Block.straight [.add 16 16 4, .incr 35 35, .incr 35 35, .incr 35 35, .incr 35 35])
      s 5 (advanced s) := by
  let a := s.putData 16 (s.data 16 + s.data 4)
  let b := a.putIndex 35 (a.index 35 + 1)
  let c := b.putIndex 35 (b.index 35 + 1)
  let d := c.putIndex 35 (c.index 35 + 1)
  let e := d.putIndex 35 (d.index 35 + 1)
  have ha : a.AllData P := hs.putData _ hadd
  have hb : b.AllData P := ha.putIndex _ _
  have hc : c.AllData P := hb.putIndex _ _
  have hd : d.AllData P := hc.putIndex _ _
  have he : e.AllData P := hd.putIndex _ _
  have eq : e = advanced s := by
    simp [e, d, c, b, a, advanced, Memory.putIndex, Function.update_idem, Nat.add_assoc]
  rw [← eq]
  exact (Block.Eval.op_add s 16 16 4 hs ha).seq ((Block.Eval.op_incr a 35 35 ha hb).seq
    ((Block.Eval.op_incr b 35 35 hb hc).seq ((Block.Eval.op_incr c 35 35 hc hd).seq
    ((Block.Eval.op_incr d 35 35 hd he).seq (.skip he)))))

private structure ColInv (T : ℕ → ℕ → ℕ) (n : ℕ) (s : Memory ℚ) (P : ℚ → Prop)
    (g : ℕ) (t : Memory ℚ) : Prop where
  safe : t.AllData P
  cursor : t.index 32 = g
  start : t.index 35 = 6 + 4 * g
  dst : t.index 37 = s.index 31 + (keys T n g).length
  retained : t.index 38 = (keys T n g).length
  indexFrame : ∀ q, q < 32 ∨ 38 < q → t.index q = s.index q
  zero : t.data 0 = 0
  one : t.data 4 = 1
  key : t.data 16 = (g : ℚ)
  count : t.data 20 = (positiveCount T n g : ℚ)
  peak : t.data 24 = (maximum T n g : ℚ)
  written : ∀ j, (hj : j < (keys T n g).length) →
    t.data (s.index 31 + j) = ((keys T n g)[j] : ℚ)
  frame : DataFrame s t (s.index 31) (keys T n g).length

private theorem keys_step (T : ℕ → ℕ → ℕ) (n g : ℕ) :
    keys T n (g + 1) = keys T n g ++ (if 0 < columnCount T g n then [g] else []) := by
  rw [keys, List.range_succ, List.filter_append]
  by_cases h : 0 < columnCount T g n
  · have hp := (columnCount_pos T g n).mp h
    simp [keys, h, hp]
  · have hp := mt (columnCount_pos T g n).mpr h
    simp [keys, h, hp]

private theorem columns_step (T : ℕ → ℕ → ℕ) (n m g : ℕ) (s u : Memory ℚ) (P : ℚ → Prop)
    (entry : Entry s n m) (small : ∀ k ≤ n * m + m + 1, P (k : ℚ))
    (read : ∀ i < n, ∀ j < m, s.data (cell m i j) = (T i j : ℚ))
    (hg : g < m) (hu : ColInv T n s P g u) :
    ∃ t k, k ≤ 14 + n * (13 + 7 * m) ∧ Block.Eval (Memory.AllData P) column u k t ∧
      ColInv T n s P (g + 1) (t.putIndex 32 (t.index 32 + 1)) := by
  obtain ⟨rows, cols, room, separate⟩ := entry
  let a := u.putData 12 (u.data 0)
  let b := a.putIndex 36 (a.index 35)
  have sa : a.AllData P := hu.safe.putData _ (hu.safe _)
  have sb : b.AllData P := sa.putIndex _ _
  have init := (Block.Eval.op_copy u 12 0 hu.safe sa).seq
    ((Block.Eval.op_addrCopy a 36 35 sa sb).seq (.skip sb))
  have hread (i : ℕ) (hi : i < n) : b.data (cell m i g) = (T i g : ℚ) := by
    have h₁ := cell_not_scratch m i g
    have hne : cell m i g ≠ 12 := fun e => h₁ (by simp [scalarScratch, e])
    have h₂ := (cell_lt_end m n i g hi hg).trans_le separate
    simpa [b, a, hne, hu.frame _ h₁ (.inl h₂)] using read i hi g hg
  have hsmall (k : ℕ) (hk : k ≤ positiveCount T n g + n) : P (k : ℚ) := by
    apply small
    have h := positiveCount_le T n g
    have h' := Nat.mul_le_mul_left n (show g + 1 ≤ m by omega)
    rw [Nat.mul_add, Nat.mul_one] at h'
    omega
  obtain ⟨w, l, hl, rowRun, hw⟩ := rows_correct T n m g (positiveCount T n g) (maximum T n g) b P sb
    (by simpa [b, a, hu.indexFrame 30 (.inl (by decide))] using rows)
    (by simpa [b, a, hu.indexFrame 4 (.inl (by decide))] using cols)
    (by simp [b, a, hu.start])
    (by simp [b, a, hu.zero]) (by simp [b, a, hu.one]) (by simp [b, a, hu.zero])
    (by simp [b, a, hu.count]) (by simp [b, a, hu.peak]) hsmall hread
  have wi (q : ℕ) (h33 : q ≠ 33) (h34 : q ≠ 34) (h36 : q ≠ 36) : w.index q = u.index q := by
    simpa [b, a, h36] using hw.indexFrame q h33 h34 h36
  have wd (q : ℕ) (h8 : q ≠ 8) (h12 : q ≠ 12) (h20 : q ≠ 20) (h24 : q ≠ 24) :
      w.data q = u.data q := by simpa [b, a, h12] using hw.dataFrame q h8 h12 h20 h24
  have w0 : w.data 0 = 0 := (wd 0 (by decide) (by decide) (by decide) (by decide)).trans hu.zero
  have w4 : w.data 4 = 1 := (wd 4 (by decide) (by decide) (by decide) (by decide)).trans hu.one
  have w16 : w.data 16 = (g : ℚ) := (wd 16 (by decide) (by decide) (by decide) (by decide)).trans hu.key
  have w35 := (wi 35 (by decide) (by decide) (by decide)).trans hu.start
  have w37 := (wi 37 (by decide) (by decide) (by decide)).trans hu.dst
  have w38 := (wi 38 (by decide) (by decide) (by decide)).trans hu.retained
  have options : w.data 0 < w.data 12 ↔ 0 < columnCount T g n := by
    rw [w0, hw.mark]
    split <;> simp_all
  obtain ⟨j, hj, emitRun⟩ := emit_correct w P hw.safe
  let z := if w.data 0 < w.data 12 then emitted w else w
  change Block.Eval _ _ _ _ z at emitRun
  have zindex (q : ℕ) (h37 : q ≠ 37) (h38 : q ≠ 38) : z.index q = w.index q := by
    unfold z
    split <;> simp [emitted, h37, h38]
  have zdata (q : ℕ) (hne : q ≠ w.index 37) : z.data q = w.data q := by
    unfold z
    split <;> simp [emitted, hne]
  have zsmall (q : ℕ) (hq : q < 25) : z.data q = w.data q :=
    zdata q (by rw [w37]; omega)
  have addSafe : P (z.data 16 + z.data 4) := by
    rw [zsmall 16 (by decide), zsmall 4 (by decide), w16, w4, ← Nat.cast_one, ← Nat.cast_add]
    exact small _ (by omega)
  have advanceRun := advance_correct z P emitRun.safe_end addSafe
  let t := advanced z
  change Block.Eval _ _ _ _ t at advanceRun
  refine ⟨t, 2 + (l + (j + 5)), by omega, init.seq (rowRun.seq (emitRun.seq advanceRun)), ?_⟩
  have ss := keys_step T n g
  have finalIndex (q : ℕ) (h32 : q ≠ 32) (h35 : q ≠ 35) :
      ((t.putIndex 32 (t.index 32 + 1)).index q) = z.index q := by simp [t, advanced, h32, h35]
  have finalData (q : ℕ) (h16 : q ≠ 16) : (t.putIndex 32 (t.index 32 + 1)).data q = z.data q := by
    simp [t, advanced, h16]
  refine ⟨advanceRun.safe_end.putIndex _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [t, advanced, zindex 32 (by decide) (by decide), wi 32 (by decide) (by decide) (by decide), hu.cursor]
  · simp [t, advanced, zindex 35 (by decide) (by decide), w35]; omega
  · rw [finalIndex 37 (by decide) (by decide), ss]
    by_cases h : 0 < columnCount T g n <;>
      simp [z, emitted, options, h, w37, Nat.add_assoc]
  · rw [finalIndex 38 (by decide) (by decide), ss]
    by_cases h : 0 < columnCount T g n <;> simp [z, emitted, options, h, w38]
  · intro q hq
    rw [finalIndex q (by omega) (by omega), zindex q (by omega) (by omega), wi q (by omega) (by omega) (by omega)]
    exact hu.indexFrame q hq
  · rw [finalData 0 (by decide), zsmall 0 (by decide), w0]
  · rw [finalData 4 (by decide), zsmall 4 (by decide), w4]
  · simp [t, advanced, zsmall 16 (by decide), zsmall 4 (by decide), w16, w4, Nat.cast_add]
  · rw [finalData 20 (by decide), zsmall 20 (by decide), hw.count]
    simp only [positiveCount, Finset.sum_range_succ]
  · rw [finalData 24 (by decide), zsmall 24 (by decide), hw.peak]
    have hstep : maximum T n (g + 1) = max (maximum T n g) (columnMax T g n) := by
      simp [maximum, Finset.range_add_one, Finset.sup_insert, max_comm]
    rw [hstep]
  · intro p hp
    have h16 : s.index 31 + p ≠ 16 := by omega
    rw [finalData _ h16]
    by_cases h : 0 < columnCount T g n
    · have eq : keys T n (g + 1) = keys T n g ++ [g] := by simpa [h] using ss
      have hlen : (keys T n (g + 1)).length = (keys T n g).length + 1 := by simp [eq]
      by_cases hp' : p < (keys T n g).length
      · rw [zdata _ (by rw [w37]; omega), wd _ (by omega) (by omega) (by omega) (by omega), hu.written p hp']
        congr 1
        exact (List.getElem_of_eq eq hp).trans (List.getElem_append_left hp') |>.symm
      · have e : p = (keys T n g).length := by omega
        subst p
        have hk : (keys T n (g + 1))[(keys T n g).length] = g := by
          exact (List.getElem_of_eq eq hp).trans (by simp [List.getElem_append_right])
        simp [z, emitted, options, h, w37, w16, hk]
    · have eq : keys T n (g + 1) = keys T n g := by simpa [h] using ss
      have hp' : p < (keys T n g).length := by simpa [eq] using hp
      rw [zdata _ (by rw [w37]; omega), wd _ (by omega) (by omega) (by omega) (by omega), hu.written p hp']
      congr 1
      exact (List.getElem_of_eq eq hp).symm
  · intro q hq outside
    simp only [scalarScratch, not_or] at hq
    have hlen : (keys T n g).length ≤ (keys T n (g + 1)).length := by rw [ss]; simp
    have old : q < s.index 31 ∨ s.index 31 + (keys T n g).length ≤ q := by omega
    rw [finalData q hq.2.2.2.2.1]
    have equal : z.data q = w.data q := by
      by_cases h : 0 < columnCount T g n
      · apply zdata
        rw [w37]
        have hl' : (keys T n (g + 1)).length = (keys T n g).length + 1 := by simp [ss, h]
        omega
      · simp [z, options, h]
    rw [equal, wd q hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.2.1 hq.2.2.2.2.2.2]
    exact hu.frame q (by simpa only [scalarScratch, not_or]) old

theorem block_correct (T : ℕ → ℕ → ℕ) (n m : ℕ) (s : Memory ℚ) (P : ℚ → Prop)
    (safe : s.AllData P) (entry : Entry s n m)
    (small : ∀ k ≤ n * m + m + 1, P (k : ℚ))
    (read : ∀ i < n, ∀ g < m, s.data (cell m i g) = (T i g : ℚ)) :
    ∃ t k, k ≤ cost n m ∧ Block.Eval (Memory.AllData P) block s k t ∧ Output T n m s t := by
  have h0 : P 0 := by simpa using small 0 (by omega)
  have h1 : P 1 := by simpa using small 1 (by omega)
  have setupRun := setup_correct s P safe h0 h1
  let I := ColInv T n s P
  have hI (j : ℕ) (t : Memory ℚ) (ht : I j t) :
      t.AllData P ∧ t.index 32 = j ∧ t.index 4 = m :=
    ⟨ht.safe, ht.cursor, (ht.indexFrame 4 (.inl (by decide))).trans entry.2.1⟩
  have hi : I 0 ((initialized s).putIndex 32 0) := by
    constructor
    · exact setupRun.safe_end.putIndex _ _
    · simp
    · simp [initialized]
    · simp [initialized, keys]
    · simp [initialized, keys]
    · intro q hq
      simp [initialized, show q ≠ 32 by omega, show q ≠ 35 by omega,
        show q ≠ 37 by omega, show q ≠ 38 by omega]
    · simp [initialized]
    · simp [initialized]
    · simp [initialized]
    · simp [initialized, positiveCount]
    · simp [initialized, maximum]
    · simp [keys]
    · intro q hq _
      simp only [scalarScratch, not_or] at hq
      simp [initialized, hq.1, hq.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2]
  obtain ⟨t, k, hk, run, ht⟩ := Block.Eval.forRange_invariant 32 4 m (14 + n * (13 + 7 * m))
    I (initialized s) setupRun.safe_end hi hI (fun j hj u hu => columns_step T n m j s u P entry small read hj hu)
  refine ⟨t, 8 + k, ?_, setupRun.seq run, ht.retained, ht.written, ht.count, ht.peak, ht.frame, ht.indexFrame⟩
  unfold cost
  rw [show 17 + n * (13 + 7 * m) = 14 + n * (13 + 7 * m) + 3 by omega]
  omega

theorem keys_agree {n m : ℕ} (hn : 0 < n) (a b : V5Preparation.Table n m)
    (hb : ∀ i g, 0 < b i g) (Q : Preparation (V5Preparation.integral hn a b) true)
    (hQ : Q.IsPreparation) :
    keys (scaled n m a b) n m = List.ofFn (fun k => (Q.keptGood k).val) := by
  have hk : (keys (scaled n m a b) n m).SortedLT :=
    ((List.sortedLT_range m).pairwise.filter _).sortedLT
  have hq : (List.ofFn (fun k => (Q.keptGood k).val)).SortedLT :=
    List.sortedLT_ofFn_iff.mpr (fun _ _ h => hQ.1 h)
  apply List.Perm.eq_of_sortedLE hk.sortedLE hq.sortedLE
  apply (List.perm_ext_iff_of_nodup hk.nodup hq.nodup).mpr
  intro g
  have positive (hg : g < m) :
      (∃ i : Fin n, 0 < scaled n m a b i.val g) ↔ ∃ i : Fin n, 0 < a i ⟨g, hg⟩ := by
    refine exists_congr fun i => ?_
    have hden : (0 : ℚ) < b i ⟨g, hg⟩ := by exact_mod_cast hb i ⟨g, hg⟩
    have hrow : (0 : ℚ) < V5Preparation.rowDen b i := by exact_mod_cast V5Preparation.rowDen_pos hb i
    simp only [scaled, dite_eq_left i.isLt, dite_eq_left hg, Fin.eta]
    rw [← Nat.cast_pos (α := ℚ)]
    change 0 < (V5Preparation.integral hn a b).v i ⟨g, hg⟩ ↔ _
    rw [V5Preparation.integral_eq hb]
    change 0 < (V5Preparation.rowDen b i : ℚ) * ((a i ⟨g, hg⟩ : ℚ) / (b i ⟨g, hg⟩ : ℚ)) ↔ _
    rw [mul_pos_iff_of_pos_left hrow, div_pos_iff_of_pos_right hden, Nat.cast_pos]
  constructor
  · intro h
    obtain ⟨hg, hp⟩ := List.mem_filter.mp h
    have hgm := List.mem_range.mp hg
    obtain ⟨k, e⟩ := (V5Preparation.keptGood_iff Q hb hQ ⟨g, hgm⟩).mpr
      ((positive hgm).mp (of_decide_eq_true hp))
    exact List.mem_ofFn.mpr ⟨k, congrArg Fin.val e⟩
  · intro h
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp h
    have hg := (Q.keptGood k).isLt
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hg, decide_eq_true ?_⟩
    exact (positive hg).mpr ((V5Preparation.keptGood_iff Q hb hQ (Q.keptGood k)).mp ⟨k, rfl⟩)

theorem from_producer {n m : ℕ} (hn : 0 < n) (a b : V5Preparation.Table n m)
    (ports : V5ProducerScale.Ports) (s : Memory ℚ) (P : ℚ → Prop)
    (safe : s.AllData P) (rows : s.index 30 = n) (room : 25 ≤ s.index 31)
    (separate : cell m n 0 ≤ s.index 31)
    (small : ∀ k ≤ n * m + m + 1, P (k : ℚ))
    (atScale : V5ProducerComposition.IntegralAt (V5ProducerScale.representation ports)
      (V5Preparation.integral hn a b) s) :
    ∃ t k, k ≤ cost n m ∧ Block.Eval (Memory.AllData P) block s k t ∧
      Output (scaled n m a b) n m s t := by
  apply block_correct (scaled n m a b) n m s P safe ⟨rows, atScale.1, room, separate⟩ small
  intro i hi g hg
  simpa only [scaled, dite_eq_left hi, dite_eq_left hg, V5ProducerScale.representation] using atScale.2 ⟨i, hi⟩ ⟨g, hg⟩

end EF1FPO.V5PrepareRosterRAM
