import EF1FPO.StronglyPolynomial.RowsRAMSpec
import EF1FPO.StronglyPolynomial.RowRAM

/-! The native outer scan for clearing all valuation rows. -/

namespace EF1FPO.V5RowsRAM

open OAI.Optimization.LinearProgramming.RAM
open Callable Block.Eval
open scoped BigOperators

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {P : K → Prop} {initial : Memory K} {rows cols : ℕ}

private inductive AOp where
  | set (r v : ℕ)
  | copy (r source : ℕ)
  | inc (r : ℕ)

private def AOp.instr : AOp → Instr
  | .set r v => .addrConst r v
  | .copy r source => .addrCopy r source
  | .inc r => .incr r r

private def AOp.apply (m : Memory K) : AOp → Memory K
  | .set r v => m.putIndex r v
  | .copy r source => m.putIndex r (m.index source)
  | .inc r => m.putIndex r (m.index r + 1)

private theorem addrEval (ops : List AOp) (t : Memory K) (safe : t.AllData P) :
    Block.Eval (Memory.AllData P) (Block.straight (ops.map AOp.instr)) t ops.length
      (ops.foldl AOp.apply t) := by
  induction ops generalizing t with
  | nil => exact .skip safe
  | cons op ops ih =>
      have hs : (op.apply t).AllData P := by cases op <;> exact safe
      have ha : Block.Eval (Memory.AllData P) (.op op.instr) t 1 (op.apply t) := by
        cases op with
        | set r v => exact op_addrConst t r v safe hs
        | copy r source => exact op_addrCopy t r source safe hs
        | inc r => exact op_incr t r r safe hs
      simpa only [List.map_cons, List.foldl_cons, List.length_cons, Block.straight, Nat.one_add]
        using ha.seq (ih _ hs)

private theorem setup_correct (entry : Entry initial rows cols) (safe : initial.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) setup initial (2 + (cols * (3 + 2) + 1) + 5) t ∧
      RowsAt P initial rows cols 0 t := by
  let a := initial.putIndex 4 0
  let b := a.putIndex 10 1
  let I (j : ℕ) (m : Memory K) := m.index 4 = j ∧ m.index 10 = 2*j+1 ∧
    m.index 3 = 2*cols+1 ∧ m.index 1 = 2*rows+1 ∧ m.data = initial.data
  have e₁ := op_addrConst initial 4 0 safe (safe.putIndex 4 0)
  have e₂ := op_addrConst a 10 1 (safe.putIndex 4 0) (safe.putIndex 4 0 |>.putIndex 10 1)
  have init : I 0 b := by simp [I, b, a, entry.rows_odd, entry.cols_odd]
  obtain ⟨t, ev, ht⟩ := loop_invariant_exact (safe := Memory.AllData P)
    (c := .addrLT 10 3) (body := widthBody) I b cols 3 init (by
      intro j hj u hu
      let ops : List AOp := [.inc 4, .inc 10, .inc 10]
      obtain ⟨h4, h10, h3, h1, hd⟩ := hu
      have hs : u.AllData P := fun r => hd ▸ safe r
      refine ⟨by simp [Cond.test, h10, h3]; omega, ops.foldl AOp.apply u, addrEval ops u hs, ?_⟩
      simp [ops, I, AOp.apply, h4, h10, h3, h1, hd]
      omega) (by
      intro u hu
      obtain ⟨_, h10, h3, _, hd⟩ := hu
      exact ⟨by simp [Cond.test, h10, h3], fun r => hd ▸ safe r⟩)
  let ops : List AOp := [.copy 9 1, .set 8 1, .set 5 1, .set 6 3, .set 7 6]
  let u := ops.foldl AOp.apply t
  obtain ⟨h4, _, _, h1, hd⟩ := ht
  have e₃ := addrEval ops t ev.safe_end
  refine ⟨u, ?_, ⟨e₃.safe_end, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hr := e₁.seq (e₂.seq ev)
    change Block.Eval (Memory.AllData P) widthSetup initial (1 + (1 + (cols*(3+2)+1))) t at hr
    exact (by simpa only [← Nat.add_assoc] using hr :
      Block.Eval (Memory.AllData P) widthSetup initial (2 + (cols*(3+2)+1)) t).seq e₃
  all_goals simp [u, ops, AOp.apply, h4, h1, hd]

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem cell_eq {t : Memory K} {i b o j : ℕ}
    (h : t.index b = addr o cols i 0) : V5RowRAM.cell 4 t b j = addr o cols i j := by
  simp only [V5RowRAM.cell, h, addr, Nat.add_zero]
  omega

private theorem before {i k j l : ℕ} (hk : k < i) (hj : j < cols) :
    addr 6 cols k j < addr 6 cols i l := by
  have h := Nat.mul_le_mul_right cols (Nat.succ_le_of_lt hk)
  rw [Nat.succ_mul] at h
  unfold addr
  omega

private theorem source_out_ne (o i j k l : ℕ) (ho : o = 1 ∨ o = 3) :
    addr o cols i j ≠ addr 6 cols k l := by
  rcases ho with rfl | rfl <;> unfold addr <;> omega

private theorem source_scratch (o i j : ℕ) (ho : o = 1 ∨ o = 3) :
    V5RowRAM.OutsideScratch (addr o cols i j) := by
  unfold V5RowRAM.OutsideScratch addr
  rcases ho with rfl | rfl <;> omega

private theorem body_correct {i : ℕ} {t : Memory K} (hi : i < rows)
    (h : RowsAt P initial rows cols i t) (safety : ScalarSafety P initial rows cols) :
    ∃ u, body.Run P t (V5RowRAM.cost 4 cols + 5) u ∧ RowsAt P initial rows cols (i + 1) u := by
  let old := sourceView initial cols i
  have numCell (j : ℕ) : V5RowRAM.cell 4 t 5 j = addr 1 cols i j := cell_eq h.num_ptr
  have denCell (j : ℕ) : V5RowRAM.cell 4 t 6 j = addr 3 cols i j := cell_eq h.den_ptr
  have outCell (j : ℕ) : V5RowRAM.cell 4 t 7 j = addr 6 cols i j := cell_eq h.out_ptr
  have oldNum (j : ℕ) : V5RowRAM.cell 4 old 5 j = addr 1 cols i j :=
    cell_eq (by simp [old, sourceView])
  have oldDen (j : ℕ) : V5RowRAM.cell 4 old 6 j = addr 3 cols i j :=
    cell_eq (by simp [old, sourceView])
  have hnum (j : ℕ) : V5RowRAM.num 4 t j = V5RowRAM.num 4 old j := by
    simp only [V5RowRAM.num, numCell, oldNum]
    exact h.frame _ (source_scratch 1 i j (.inl rfl))
      (fun k _ l _ => source_out_ne 1 i j k l (.inl rfl))
  have hden (j : ℕ) : V5RowRAM.den 4 t j = V5RowRAM.den 4 old j := by
    simp only [V5RowRAM.den, denCell, oldDen]
    exact h.frame _ (source_scratch 3 i j (.inr rfl))
      (fun k _ l _ => source_out_ne 3 i j k l (.inr rfl))
  have hprod (j : ℕ) : V5RowRAM.product 4 t j = V5RowRAM.product 4 old j :=
    Finset.prod_congr rfl (fun k _ => hden k)
  have hval (j : ℕ) : V5RowRAM.value 4 t cols j = value initial cols i j := by
    simp only [V5RowRAM.value, hnum, hprod, hden, value, old]
  have layout : V5RowRAM.Layout 4 t cols := by
    refine ⟨h.width, by decide, ?_, ?_, ?_, ?_, ?_⟩
    · intro j _; rw [numCell]; exact source_scratch 1 i j (.inl rfl)
    · intro j _; rw [denCell]; exact source_scratch 3 i j (.inr rfl)
    · intro j _; rw [outCell]; unfold V5RowRAM.OutsideScratch addr; omega
    · intro j _ l _; rw [numCell, outCell]; exact source_out_ne 1 i j i l (.inl rfl)
    · intro j _ l _; rw [denCell, outCell]; exact source_out_ne 3 i j i l (.inr rfl)
  have hs := safety.row i hi
  have localSafe : V5RowRAM.ScalarSafety P 4 t cols := by
    refine ⟨h.safe, ?_, ?_, ?_, ?_⟩
    · intro j hj; rw [hprod]; exact hs.prefix_safe j hj
    · intro j hj; rw [hden]; exact hs.nonzero j hj
    · intro j hj; rw [hprod, hden]; exact hs.quotient j hj
    · intro j hj; rw [hval]; exact hs.result j hj
  obtain ⟨mid, run, scaled⟩ := V5RowRAM.row_correct layout localSafe
  let ops : List AOp := [.copy 5 2, .copy 6 1, .copy 7 3, .inc 8, .inc 8]
  let u := ops.foldl AOp.apply mid
  have finish := addrEval ops mid scaled.safe
  have h5 : mid.index 2 = addr 1 cols (i + 1) 0 := by
    rw [scaled.num_ptr, numCell]; simp [Nat.succ_mul]
  have h6 : mid.index 1 = addr 3 cols (i + 1) 0 := by
    rw [scaled.den_ptr, denCell]; simp [Nat.succ_mul]
  have h7 : mid.index 3 = addr 6 cols (i + 1) 0 := by
    rw [scaled.out_ptr, outCell]; simp [Nat.succ_mul]
  have h8 := (scaled.index_frame 8 (by decide)).trans h.row_ptr
  have h9 := (scaled.index_frame 9 (by decide)).trans h.limit
  have h4 := (scaled.index_frame 4 (by decide)).trans h.width
  refine ⟨u, run.seq (Fragment.Run.ofBlock finish), ⟨finish.safe_end, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [u, ops, AOp.apply, h8]; omega
  · simp [u, ops, AOp.apply, h9]
  · simp [u, ops, AOp.apply, h4]
  · simp [u, ops, AOp.apply, h5]
  · simp [u, ops, AOp.apply, h6]
  · simp [u, ops, AOp.apply, h7]
  · intro k hk j hj
    change mid.data (addr 6 cols k j) = value initial cols k j
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hki | rfl
    · rw [scaled.frame _ (by unfold V5RowRAM.OutsideScratch addr; omega) (by
        intro l _; rw [outCell]; exact (before (l := l) hki hj).ne), h.written k hki j hj]
    · rw [← outCell j, scaled.written j hj, hval]
  · intro q hq ho
    change mid.data q = initial.data q
    exact (scaled.frame q hq (by
      intro j hj; rw [outCell]; exact ho i (Nat.lt_succ_self _) j hj)).trans
      (h.frame q hq (fun k hk j hj => ho k (hk.trans (Nat.lt_succ_self _)) j hj))

/-- Scale all rows using an address-only outer loop; the entire scalar source stays live. -/
theorem rows_correct (entry : Entry initial rows cols) (safety : ScalarSafety P initial rows cols) :
    ∃ out, fragment.Run P initial (cost rows cols) out ∧ RowsAt P initial rows cols rows out := by
  obtain ⟨t, setupRun, ht⟩ := setup_correct entry safety.initial_safe
  obtain ⟨out, run, hout⟩ := Fragment.Run.loop_invariant (.addrLT 8 9) body
    (RowsAt P initial rows cols) rows (V5RowRAM.cost 4 cols + 5) t ht (by
      intro i hi u hu
      exact ⟨by simp [Cond.test, hu.row_ptr, hu.limit]; omega, body_correct hi hu safety⟩) (by
      intro u hu
      exact ⟨by simp [Cond.test, hu.row_ptr, hu.limit], hu.safe⟩)
  refine ⟨out, ((Fragment.Run.ofBlock setupRun).seq run).mono ?_, hout⟩
  simp only [cost, V5RowRAM.cost_eq]
  simp only [show 13 + 4 * 4 = 29 by decide]
  ring_nf
  exact le_rfl

end EF1FPO.V5RowsRAM
