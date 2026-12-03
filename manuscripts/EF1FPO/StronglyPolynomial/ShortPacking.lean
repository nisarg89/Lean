import EF1FPO.StronglyPolynomial.ShortScratch
import OAI.Optimization.LinearProgramming.RAM.CallableBootOps
import OAI.Optimization.LinearProgramming.RAM.RAMFrame

/-! Prepare the low numeric geometry arena for the next ellipsoid step. Keep the
matrix and signed normal in [A,u) and the center in [c,C). Spill or keep all
long-lived raw inputs above the dimension-only cap before calling this stage. -/

set_option autoImplicit false

namespace EF1FPO.StronglyPolynomial.ShortPacking

open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable

abbrev Mem := Memory ℚ

def geometrySave : List (ℕ × ℕ) :=
  [(0,320),(3,322),(4,324),(5,326),(6,328),(7,330),(8,332),(40,334),
   (41,336),(42,338),(43,340),(44,342),(71,344),(69,346)]

def saveOps : List Boot.AddressOp := geometrySave.map fun (src, dst) => .copy dst src
def dead (j : ℕ) : Prop := j=1 ∨ j=2 ∨ (9 ≤ j ∧ j < 40)

def deadPorts : List ℕ := [1,2] ++ (List.range 31).map (9 + ·)

def restoreOps : List Boot.AddressOp :=
  deadPorts.map (fun j => .set j 0) ++ geometrySave.map (fun (dst, src) => .copy dst src)

def preparedHeaders (s : Mem) : Mem := Boot.applyOps saveOps s
def restoredHeaders (s : Mem) : Mem := Boot.applyOps restoreOps s

private theorem zero_read (cells : List ℕ) (m : Mem) (i : ℕ) :
    (Boot.applyOps (cells.map (fun j => .set j 0)) m).index i = if i ∈ cells then 0 else m.index i := by
  induction cells generalizing m with
  | nil => rfl
  | cons j cells ih =>
    change (Boot.applyOps (cells.map (fun j => .set j 0)) (m.putIndex j 0)).index i = _
    rw [ih]
    by_cases inside : i ∈ cells
    · simp [inside]
    · by_cases same : i = j <;> simp [inside,same]

theorem restored_dead (m : Mem) (i : ℕ) (hi : dead i) : (restoredHeaders m).index i = 0 := by
  let zeroed := Boot.applyOps (deadPorts.map (fun j => .set j 0)) m
  have member : i ∈ deadPorts := by
    rcases hi with e | e | ⟨lo,hi⟩
    · subst i; decide
    · subst i; decide
    · unfold deadPorts
      apply List.mem_append_right _
      exact List.mem_map.mpr ⟨i-9,List.mem_range.mpr (by omega),by omega⟩
  have hZero : zeroed.index i=0 := by
    change (Boot.applyOps (deadPorts.map (fun j => .set j 0)) m).index i=0
    rw [zero_read]
    simp [member]
  have hn : i ≠ 0 ∧ i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧
      i ≠ 40 ∧ i ≠ 41 ∧ i ≠ 42 ∧ i ≠ 43 ∧ i ≠ 44 ∧ i ≠ 69 ∧ i ≠ 71 := by
    unfold dead at hi
    omega
  obtain ⟨h0,h3,h4,h5,h6,h7,h8,h40,h41,h42,h43,h44,h69,h71⟩ := hn
  have same : restoredHeaders m = Boot.applyOps
      (geometrySave.map (fun (dst, src) => .copy dst src)) zeroed := by
    unfold restoredHeaders restoreOps Boot.applyOps
    rw [List.foldl_append]
    rfl
  simp [same,geometrySave,Boot.applyOps,Boot.AddressOp.apply,h0,h3,h4,h5,h6,h7,h8,h40,h41,h42,h43,h44,h69,h71,hZero]

def live (s : Mem) (i : ℕ) : Prop :=
  (s.index 3 ≤ i ∧ i < s.index 5) ∨ (s.index 6 ≤ i ∧ i < s.index 7)

structure LowLayout (s : Mem) (cap : ℕ) : Prop where
  first : 0 < s.index 3
  matrixEnd : s.index 3 ≤ s.index 5
  directionEnd : s.index 5 ≤ s.index 6
  centerEnd : s.index 6 ≤ s.index 7
  room : s.index 7 ≤ cap+1
  cap : s.index 344 = cap

def wipe : Block := .seq (Block.straight [.const 0 0, .addrConst 348 0]) <|
  .seq (ShortScratch.clearWindow 348 3 0) <|
  .seq (.op (.addrCopy 348 5)) <|
  .seq (ShortScratch.clearWindow 348 6 0) <|
  .seq (Block.straight [.addrCopy 348 7, .incr 350 344]) (ShortScratch.clearWindow 348 350 0)

theorem wipe_correct_tight (P : ℚ → Prop) (s : Mem) (safe : s.AllData P) (zero : P 0)
    {cap : ℕ} (layout : LowLayout s cap) :
    ∃ t k, k ≤ 12*cap+20 ∧ Block.Eval (Memory.AllData P) wipe s k t ∧
      (∀ j, cap < j ∨ live s j → t.data j = s.data j) ∧
      (∀ j, j ≤ cap → ¬ live s j → t.data j = 0) ∧
      (∀ j, j ≠ 348 → j ≠ 350 → t.index j = s.index j) := by
  let A := s.index 3
  let U := s.index 5
  let C := s.index 6
  let E := s.index 7
  have hA : 0 < A := layout.first
  have au : A ≤ U := layout.matrixEnd
  have uc : U ≤ C := layout.directionEnd
  have ce : C ≤ E := layout.centerEnd
  have ec : E ≤ cap+1 := layout.room
  let s₀ := s.putData 0 0
  let s₁ := s₀.putIndex 348 0
  have s₀safe : s₀.AllData P := safe.putData _ zero
  have s₁safe : s₁.AllData P := s₀safe
  have start : Block.Eval (Memory.AllData P) (Block.straight [.const 0 0,.addrConst 348 0]) s 2 s₁ := by
    have cz := Block.Eval.op_const s 0 0 safe s₀safe
    have ca := Block.Eval.op_addrConst s₀ 348 0 s₀safe s₁safe
    exact cz.seq (ca.seq (.skip s₁safe))
  obtain ⟨a, runA, outA, frameA, _, addrA⟩ := ShortScratch.clear_correct P 348 3 0 s₁ s₁safe
    (by decide) (by simp [s₁,s₀]) (by simp [s₁,s₀])
  have addrA' (j : ℕ) (hj : j ≠ 348) : a.index j = s.index j := by
    simpa [s₁,s₀,hj] using addrA j hj
  have zeroA : a.data 0 = 0 := outA 0 (by simp [s₁]) (by simpa [s₁,s₀] using hA)
  let a₁ := a.putIndex 348 (a.index 5)
  have moveU : Block.Eval (Memory.AllData P) (.op (.addrCopy 348 5)) a 1 a₁ :=
    Block.Eval.op_addrCopy a 348 5 runA.safe_end runA.safe_end
  have atU : a₁.index 348 = U := by simp [a₁,U,addrA' 5 (by decide)]
  have atC : a₁.index 6 = C := by simp [a₁,C,addrA' 6 (by decide)]
  obtain ⟨b, runU, outU, frameU, _, addrU⟩ := ShortScratch.clear_correct P 348 6 0 a₁ moveU.safe_end
    (by decide) zeroA (by rw [atU,atC]; exact uc)
  have addrU' (j : ℕ) (hj : j ≠ 348) : b.index j = s.index j := by
    exact (addrU j hj).trans ((Memory.putIndex_ne a hj _).trans (addrA' j hj))
  have zeroB : b.data 0 = 0 := by
    have hz := frameU 0 (.inl (by rw [atU]; omega))
    exact hz.trans zeroA
  let tail := [Boot.AddressOp.copy 348 7,.incr 350 344]
  let b₁ := Boot.applyOps tail b
  have tailRun : Block.Eval (Memory.AllData P) (Block.straight [.addrCopy 348 7,.incr 350 344]) b 2 b₁ :=
    Boot.ops_spec P tail b runU.safe_end
  have atE : b₁.index 348 = E := by
    simp [b₁,tail,Boot.applyOps,Boot.AddressOp.apply,E,addrU' 7 (by decide)]
  have atStop : b₁.index 350 = cap+1 := by
    simp [b₁,tail,Boot.applyOps,Boot.AddressOp.apply,addrU' 344 (by decide),layout.cap]
  have zeroB' : b₁.data 0 = 0 := by simp [b₁,zeroB]
  obtain ⟨t, runE, outE, frameE, _, addrE⟩ := ShortScratch.clear_correct P 348 350 0 b₁ tailRun.safe_end
    (by decide) zeroB' (by rw [atE,atStop]; exact ec)
  have holdsA (j : ℕ) (hj : A ≤ j) : a.data j = s.data j := by
    have eq := frameA j (.inr (by simpa [s₁,s₀,A] using hj))
    have hn : j ≠ 0 := by omega
    simpa [s₁,s₀,Memory.putData_ne _ hn] using eq
  have holdsU (j : ℕ) (hj : j < U ∨ C ≤ j) : b.data j = a.data j := by
    exact frameU j (by simpa only [atU,atC] using hj)
  have holdsE (j : ℕ) (hj : j < E ∨ cap < j) : t.data j = b.data j := by
    have h' : j < b₁.index 348 ∨ b₁.index 350 ≤ j := by rw [atE,atStop]; omega
    simpa [b₁] using frameE j h'
  have clockA : 4*(s₁.index 3-s₁.index 348)+1 ≤ 4*(cap+1)+1 := by
    simp [s₁,s₀, ← show A = s.index 3 from rfl]
    omega
  have clockU : 4*(a₁.index 6-a₁.index 348)+1 ≤ 4*(cap+1)+1 := by rw [atC,atU]; omega
  have clockE : 4*(b₁.index 350-b₁.index 348)+1 ≤ 4*(cap+1)+1 := by rw [atStop,atE]; omega
  refine ⟨t, _, ?_, start.seq (runA.seq (moveU.seq (runU.seq (tailRun.seq runE)))), ?_, ?_, ?_⟩
  · omega
  · intro j hj
    have hj' : cap < j ∨ (A ≤ j ∧ j < U) ∨ (C ≤ j ∧ j < E) := hj
    have ffA : A ≤ j := by omega
    have ffU : j < U ∨ C ≤ j := by omega
    have ffE : j < E ∨ cap < j := by omega
    exact (holdsE j ffE).trans ((holdsU j ffU).trans (holdsA j ffA))
  · intro j hj outside
    have hn : ¬ ((A ≤ j ∧ j < U) ∨ (C ≤ j ∧ j < E)) := outside
    by_cases low : j < A
    · rw [holdsE j (.inl (by omega)), holdsU j (.inl (by omega))]
      exact outA j (by simp [s₁]) (by simpa [s₁,s₀,A] using low)
    · by_cases mid : j < C
      · have above : U ≤ j := by omega
        rw [holdsE j (.inl (by omega))]
        exact outU j (by simpa only [atU] using above) (by simpa only [atC] using mid)
      · have above : E ≤ j := by omega
        exact outE j (by simpa only [atE] using above) (by rwa [atStop, Nat.lt_succ_iff])
  · intro j hj hstop
    exact (addrE j hj).trans (by
      simpa [b₁,tail,Boot.applyOps,Boot.AddressOp.apply,Memory.putIndex_ne _ hj,Memory.putIndex_ne _ hstop]
        using addrU' j hj)


theorem wipe_correct (P : ℚ → Prop) (s : Mem) (safe : s.AllData P) (zero : P 0)
    {cap : ℕ} (layout : LowLayout s cap) :
    ∃ t k, k ≤ 12*cap+100 ∧ Block.Eval (Memory.AllData P) wipe s k t ∧
      (∀ j, cap < j ∨ live s j → t.data j = s.data j) ∧
      (∀ j, j ≤ cap → ¬ live s j → t.data j = 0) ∧
      (∀ j, j ≠ 348 → j ≠ 350 → t.index j = s.index j) := by
  obtain ⟨t,k,hk,run,frame,zeroed,addresses⟩ := wipe_correct_tight P s safe zero layout
  exact ⟨t,k,by omega,run,frame,zeroed,addresses⟩

end EF1FPO.StronglyPolynomial.ShortPacking
