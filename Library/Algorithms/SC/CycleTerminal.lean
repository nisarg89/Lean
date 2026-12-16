import Algorithms.SC.CycleDirection
import Algorithms.SC.Residual

/-! The sink of a split network can be visited at most once in a
simple cycle. The affected coordinates form an opposite pair. -/
noncomputable section
namespace SantaClaus

variable {V E : Type*} {N : UnitNetwork V E} {D : ℤ} {x : E → ℤ}

def UnitNetwork.terminalSwap (N : UnitNetwork V E) (z : E → ℤ) : Prop :=
  (∀ e, N.dst e = N.sink → z e = 0) ∨
    ∃ a b, a ≠ b ∧ N.dst a = N.sink ∧ N.dst b = N.sink ∧ z a = 1 ∧ z b = -1 ∧
      ∀ e, N.dst e = N.sink → e ≠ a → e ≠ b → z e = 0

variable [DecidableEq V] [DecidableEq E] (C : FractionalCycle N D x)

theorem FractionalCycle.is_movable : movable D x C.direction := by
  constructor
  · refine ⟨C.arc C.start, ?_⟩
    rw [C.direction_at (Finset.mem_Ico.mpr ⟨le_rfl, C.nonempty⟩), FractionalCycle.sign]
    split <;> norm_num
  · intro e he
    obtain ⟨k,hk,rfl⟩ := C.direction_support he
    refine ⟨C.frac k, ?_⟩
    rw [C.direction_at hk, FractionalCycle.sign]
    split <;> simp

theorem FractionalCycle.terminal_unique {e f : E}
    (he : N.dst e = N.sink) (hf : N.dst f = N.sink)
    (h : C.direction e = C.direction f) (hn : C.direction e ≠ 0) : e = f := by
  have hn' : C.direction f ≠ 0 := h ▸ hn
  obtain ⟨k,hk,rfl⟩ := C.direction_support hn
  obtain ⟨l,hl,rfl⟩ := C.direction_support hn'
  rw [C.direction_at hk, C.direction_at hl] at h
  exact congrArg C.arc (C.terminal_index hk hl he hf h)

omit [DecidableEq E] in
theorem UnitNetwork.other_terminal [Fintype E] (N : UnitNetwork V E)
    {z : E → ℤ} (hz : N.net z N.sink = 0)
    {e : E} (he : N.dst e = N.sink) (hn : z e ≠ 0) :
    ∃ f, f ≠ e ∧ N.dst f = N.sink ∧ z f ≠ 0 := by
  by_contra! h
  unfold UnitNetwork.net at hz
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ _)] at hz
  · simp [UnitNetwork.arrival, he, N.terminal, hn] at hz
  · intro f _ hfe
    by_cases hf : N.dst f = N.sink
    · simp [h f hfe hf]
    · simp [UnitNetwork.arrival, hf, N.terminal]

end SantaClaus
