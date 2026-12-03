import OAI.Optimization.LinearProgramming.RAM.Array
import OAI.Optimization.LinearProgramming.RAM.CallableScopedAccess

/-! Clearing an interval whose endpoints are already on the address tape.
Reuse the pinned exact counted `Block.Eval.loop_invariant_exact`; the scalar
zero register may itself be in the interval. Only the ellipsoid matrix, cut
normal and center remain live in the lower address range. -/
set_option autoImplicit false

namespace EF1FPO.StronglyPolynomial.ShortScratch

open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable

abbrev Mem := Memory ℚ

def clearBody (cursor zero : ℕ) : Block :=
  .seq (.op (.store cursor zero)) (.op (.incr cursor cursor))

def clearWindow (cursor stop zero : ℕ) : Block :=
  .loop (.addrLT cursor stop) (clearBody cursor zero)

theorem clear_correct (safe : ℚ → Prop) (cursor stop zero : ℕ) (m : Mem) (safe_m : m.AllData safe)
    (distinct : cursor ≠ stop) (hzero : m.data zero = 0) (bounds : m.index cursor ≤ m.index stop) :
    ∃ t, Block.Eval (Memory.AllData safe) (clearWindow cursor stop zero) m
      (4 * (m.index stop - m.index cursor) + 1) t ∧
      (∀ j, m.index cursor ≤ j → j < m.index stop → t.data j = 0) ∧
      (∀ j, j < m.index cursor ∨ m.index stop ≤ j → t.data j = m.data j) ∧
      t.index cursor = m.index stop ∧ (∀ j, j ≠ cursor → t.index j = m.index j) := by
  let lo := m.index cursor
  let len := m.index stop - lo
  have last : lo + len = m.index stop := by dsimp [lo, len]; omega
  let J (k : ℕ) (u : Mem) := u.AllData safe ∧ u.data zero = 0 ∧ u.index cursor = lo+k ∧
    (∀ j, lo ≤ j → j < lo+k → u.data j = 0) ∧
    (∀ j, j < lo ∨ lo+k ≤ j → u.data j = m.data j) ∧
    (∀ j, j ≠ cursor → u.index j = m.index j)
  have init : J 0 m := ⟨safe_m, hzero, by simp [lo], (fun j h hj => by omega),
    (fun _ _ => rfl), (fun _ _ => rfl)⟩
  obtain ⟨u, run, hu⟩ := Block.Eval.loop_invariant_exact (safe := Memory.AllData safe)
    (c := .addrLT cursor stop) (body := clearBody cursor zero) J m len 2 init (by
      intro k hk t ht
      obtain ⟨ok, z, cur, cleared, frame, idx⟩ := ht
      have stopAt := idx stop distinct.symm
      have go : (Cond.addrLT cursor stop).test t = true := by
        simp only [Cond.test, cur, stopAt, decide_eq_true_eq, ← last]
        omega
      let v := t.putData (t.index cursor) 0
      let w := v.putIndex cursor (v.index cursor+1)
      have good : safe 0 := z ▸ ok zero
      have safe_v : v.AllData safe := ok.putData _ good
      have write : Block.Eval (Memory.AllData safe) (.op (.store cursor zero)) t 1 v := by
        simpa only [z, v] using Block.Eval.op_store t cursor zero ok
          (ok.putData (t.index cursor) (ok zero))
      have step : Block.Eval (Memory.AllData safe) (clearBody cursor zero) t 2 w :=
        write.seq (Block.Eval.op_incr v cursor cursor safe_v safe_v)
      refine ⟨go, w, step, safe_v, ?_, ?_, ?_, ?_, ?_⟩
      · change v.data zero = 0
        by_cases eq : zero = t.index cursor
        · rw [eq]; exact Memory.putData_same _ _ _
        · rw [Memory.putData_ne _ eq]; exact z
      · change w.index cursor = lo+(k+1)
        simp [w, v, cur, Nat.add_assoc]
      · intro j hj hlo
        by_cases eq : j = t.index cursor
        · change v.data j = _
          simpa [v, eq]
        · change v.data j = _
          rw [Memory.putData_ne _ eq]
          exact cleared j hj (by omega)
      · intro j hj
        change v.data j = _
        have away : j ≠ t.index cursor := by omega
        rw [Memory.putData_ne _ away]
        exact frame j (by omega)
      · intro j hj
        simpa only [w, v, Memory.putIndex_ne _ hj, Memory.putData_index] using idx j hj) (by
      intro t ht
      have hstop : t.index stop = m.index stop := ht.2.2.2.2.2 stop distinct.symm
      exact ⟨by simp [Cond.test, ht.2.2.1, hstop, last], ht.1⟩)
  refine ⟨u, ?_, ?_, ?_, hu.2.2.1.trans last, hu.2.2.2.2.2⟩
  · simpa [clearWindow, len, lo, Nat.mul_comm] using run
  · simpa only [last] using hu.2.2.2.1
  · simpa only [last] using hu.2.2.2.2.1

end EF1FPO.StronglyPolynomial.ShortScratch
