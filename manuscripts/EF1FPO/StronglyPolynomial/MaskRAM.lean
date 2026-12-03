import EF1FPO.StronglyPolynomial.Eliminate
import OAI.Optimization.LinearProgramming.RAM.Array
import OAI.Optimization.LinearProgramming.RAM.CallableScopedAccess

/-! Native erasure of one selected valuation in the working row-major table. -/

set_option autoImplicit false

namespace EF1FPO.V5MaskRAM

open OAI.Optimization.LinearProgramming RAM
open V5Eliminate (Pair Mask initial working)

abbrev Mem := Memory ℚ

/-- Forest RAM's valuation cursor starts from address register 11, at stride one. -/
def cell (I : Instance) (m : Mem) (p : Pair I) : ℕ :=
  m.index 11 + p.1.val * I.m + p.2.val

def Rep (I : Instance) (s : Mask I) (m : Mem) : Prop :=
  ∀ p, m.data (cell I m p) = (working I s).v p.1 p.2

/-- `ptr` carries the selected address; scalar register `zero` already contains zero. -/
def eraseBlock (ptr zero : ℕ) : Block := .op (.store ptr zero)

def eraseFragment (ptr zero : ℕ) : Callable.Fragment := .ofBlock (eraseBlock ptr zero)

instance erase_fixedAccess (ptr zero : ℕ) : (eraseFragment ptr zero).FixedAccess := by
  unfold eraseFragment
  infer_instance

structure ErasePost (I : Instance) (s : Mask I) (p : Pair I) (m out : Mem) : Prop where
  rep : Rep I (s.erase p) out
  live : s.erase p ⊆ initial I
  count : (s.erase p).card = s.card - 1
  indices : out.index = m.index
  oldPositive : 0 < m.data (cell I m p)
  erased : out.data (cell I m p) = 0
  dataFrame : ∀ j, j ≠ cell I m p → out.data j = m.data j

theorem cell_injective (I : Instance) (m : Mem) : Function.Injective (cell I m) := by
  let e : Pair I ≃ Fin (I.n * I.m) := finProdFinEquiv
  have hcell (q : Pair I) : cell I m q = m.index 11 + (e q).val := by
    change m.index 11 + q.1.val * I.m + q.2.val = m.index 11 + (q.2.val + I.m * q.1.val)
    ac_rfl
  intro p q h
  apply e.injective
  apply Fin.ext
  simp only [hcell] at h
  exact Nat.add_left_cancel h

theorem rep_live_iff {I : Instance} {s : Mask I} {m : Mem} (rep : Rep I s m)
    (live : s ⊆ initial I) (p : Pair I) : 0 < m.data (cell I m p) ↔ p ∈ s := by
  rw [rep p]
  change 0 < (if p ∈ s then I.v p.1 p.2 else 0) ↔ p ∈ s
  by_cases hp : p ∈ s
  · have hv := (Finset.mem_filter.mp (live hp)).2
    simp [hp, hv]
  · simp [hp]

theorem erase_charge {P : ℚ → Prop} {m out : Mem} {ptr zero k : ℕ}
    (run : Block.Eval (Memory.AllData P) (eraseBlock ptr zero) m k out) : k = 1 := by
  change Block.Eval (Memory.AllData P) (.op (.store ptr zero)) m k out at run
  cases run
  rfl

theorem erase_correct {I : Instance} {s : Mask I} {m : Mem} (p : Pair I)
    (ptr zero : ℕ) (P : ℚ → Prop) (safe : m.AllData P) (rep : Rep I s m)
    (live : s ⊆ initial I) (hp : p ∈ s) (target : m.index ptr = cell I m p)
    (source : m.data zero = 0) :
    let out := m.putData (cell I m p) 0
    Block.Eval (Memory.AllData P) (eraseBlock ptr zero) m 1 out ∧
    (eraseFragment ptr zero).Run P m 1 out ∧ ErasePost I s p m out := by
  let out := m.putData (cell I m p) 0
  have hstep : Block.Eval (Memory.AllData P) (eraseBlock ptr zero) m 1 out := by
    have next := safe.putData (m.index ptr) (safe zero)
    simpa only [eraseBlock, out, target, source] using
      Block.Eval.op_store m ptr zero safe next
  have frame (j : ℕ) (hj : j ≠ cell I m p) : out.data j = m.data j :=
    Memory.putData_ne m hj 0
  refine ⟨hstep, Callable.Fragment.Run.ofBlock hstep, ⟨?_,
    (Finset.erase_subset _ _).trans live, Finset.card_erase_of_mem hp, rfl,
    (rep_live_iff rep live p).mpr hp, Memory.putData_same _ _ _, frame⟩⟩
  intro q
  rw [show cell I out q = cell I m q from rfl, V5Eliminate.working_erase_value]
  by_cases h : q = p
  · subst q
    simp [out]
  · have hpair : ¬ (q.1 = p.1 ∧ q.2 = p.2) := fun he => h (Prod.ext he.1 he.2)
    rw [ite_eq_right hpair]
    exact (frame _ (fun ha => h (cell_injective I m ha))).trans (rep q)

theorem erase_preserves_private {I : Instance} {s : Mask I} {p : Pair I} {m out : Mem}
    (post : ErasePost I s p m out) (good : I.Agent → I.Good)
    (kept : ∀ i, (i, good i) ∈ s) (different : ∀ i, (i, good i) ≠ p)
    (quarter : ∀ i, I.v i (good i) = 1 / 4)
    (exclusive : ∀ i j, j ≠ i → I.v j (good i) = 0) :
    ∀ i, (i, good i) ∈ s.erase p ∧ out.data (cell I out (i, good i)) = 1 / 4 ∧
      ∀ j, j ≠ i → out.data (cell I out (j, good i)) = 0 := by
  intro i
  have hm := Finset.mem_erase.mpr ⟨different i, kept i⟩
  refine ⟨hm, ?_, ?_⟩
  · rw [post.rep (i, good i)]
    change (if (i, good i) ∈ s.erase p then I.v i (good i) else 0) = _
    simpa only [ite_eq_left hm] using quarter i
  · intro j hj
    rw [post.rep (j, good i)]
    change (if (j, good i) ∈ s.erase p then I.v j (good i) else 0) = 0
    simp [exclusive i j hj]

end EF1FPO.V5MaskRAM
