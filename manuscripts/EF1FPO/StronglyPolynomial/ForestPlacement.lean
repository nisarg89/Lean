import EF1FPO.StronglyPolynomial.NativeProducer

/-! Fixed pass geometry from the now-separated prepared banks. A mask mutation
changes only one scalar cell, whereas readiness pins only the address header.
The new forest drivers supply the native cursor sites and width from mask
values, with no constraints on unrelated solver scratch. -/

set_option autoImplicit false

namespace EF1FPO.StronglyPolynomial.ForestPlacement

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5Eliminate V5RamSize

abbrev Mem := Memory ℚ

def held : Set ℕ := {9, 12, 15, 38, 41, 42, 43, 44, 45, 46}

def protectedData (s : Mem) : Set ℕ := {j | s.index 44 ≤ j ∧ j < s.index 11}

def Ready (s t : Mem) : Prop :=
  ∀ j, V5CeilingPassRAM.staysIndex held j → j ≠ 24 → t.index j = s.index j

private theorem stays_small {j : ℕ} (h : V5CeilingPassRAM.staysIndex held j) :
    (j = 6 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 15) ∨
      (24 ≤ j ∧ j ≤ 46 ∧ j ≠ 25) := by
  simp only [V5CeilingPassRAM.staysIndex, held, Set.mem_insert_iff, Set.mem_singleton_iff,
    List.mem_cons, List.not_mem_nil, or_false] at h
  omega

theorem initial_ready (s : Mem) :
    Ready s (V5CeilingLoopRAM.initialized (V5CeilingPassRAM.ports (V5NativeProducer.readWeight s)) s) := by
  intro j hj h24
  have h25 : j ≠ 25 := by have := stays_small hj; omega
  simp [V5CeilingLoopRAM.initialized, V5CeilingPassRAM.ports, h24, h25]

theorem ready_ranges {I : Instance} (P : Preparation I true) {start booted m : Mem}
    (h : V5NativeProducer.BootAt P start booted) (hm : Ready booted m) :
    m.index 13 + P.prepared.n ≤ m.index 45 ∧ m.index 46 = m.index 45 + P.prepared.n ∧
    m.index 11 + P.prepared.n * P.prepared.m ≤ m.index 45 ∧
    ∀ j ∈ protectedData booted, 24 ≤ j ∧ j < m.index 45 := by
  have h13 := hm 13 (by simp [V5CeilingPassRAM.staysIndex]) (by decide)
  have h45 := hm 45 (by simp [V5CeilingPassRAM.staysIndex, held]) (by decide)
  have h46 := hm 46 (by simp [V5CeilingPassRAM.staysIndex, held]) (by decide)
  have h11 := hm 11 (by simp [V5CeilingPassRAM.staysIndex]) (by decide)
  rw [h13, h45, h46, h11]
  have hh := h.placement.keysHigh
  have e12 := h.flags
  have e13 := h.factors
  have e45 := h.weights
  have e11 := h.mask
  refine ⟨by omega, h.rootTape, by omega, ?_⟩
  intro j hj
  change booted.index 44 ≤ j ∧ j < booted.index 11 at hj
  omega

private theorem offset_lt {n m : ℕ} (i : Fin n) (g : Fin m) : i.val*m+g.val < n*m := by
  have h := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at h
  have hg := g.isLt
  omega

theorem covers_static {I : Instance} (P : Preparation I true) {start booted : Mem}
    (h : V5NativeProducer.BootAt P start booted) :
    V5ProducerWeight.CoversStatic V5NativeProducer.ports P booted (protectedData booted) held := by
  have low := h.placement.keysBeforeImmutable
  have high := h.placement.immutableBeforeWorking
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    simp only [V5NativeProducer.ports, V5ProducerPrepare.ports] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [held]
  · intro i g
    have hlt := offset_lt i g
    change booted.index 44 ≤ booted.index 43 + i.val*P.prepared.m + g.val ∧
      booted.index 43 + i.val*P.prepared.m + g.val < booted.index 11
    omega
  · intro k
    have hlt := k.isLt
    change booted.index 44 ≤ booted.index 44 + k.val ∧ booted.index 44 + k.val < booted.index 11
    omega

theorem table_free {I : Instance} (P : Preparation I true) (s : Mem) (high : 24 ≤ s.index 11) :
    V5CeilingLoopRAM.TableFree P.prepared (V5CeilingPassRAM.ports (V5NativeProducer.readWeight s))
      (protectedData s) s := by
  intro p
  change ¬(s.index 44 ≤ V5MaskRAM.cell P.prepared s p ∧
    V5MaskRAM.cell P.prepared s p < s.index 11) ∧ V5MaskRAM.cell P.prepared s p ≠ 7
  unfold V5MaskRAM.cell
  omega

private def vertexOffset {J : Instance} : V5Forest.Vertex J → ℕ
  | .inl i => i.val
  | .inr g => J.n+g.val

private theorem vertexOffset_lt {J : Instance} (v : V5Forest.Vertex J) : vertexOffset v < J.n+J.m := by
  cases v with
  | inl i => exact lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
  | inr g => exact Nat.add_lt_add_left g.isLt _

private theorem vertexOffset_inj (J : Instance) : Function.Injective (vertexOffset (J := J)) := by
  intro x y h
  cases x with
  | inl i =>
    cases y with
    | inl j => exact congrArg Sum.inl (Fin.ext h)
    | inr g => exact (by have := i.isLt; simp only [vertexOffset] at h; omega : False).elim
  | inr g =>
    cases y with
    | inl i => exact (by have := i.isLt; simp only [vertexOffset] at h; omega : False).elim
    | inr k => exact congrArg Sum.inr (Fin.ext (by simp only [vertexOffset] at h; omega))

private theorem header {s m : Mem} (h : Ready s m) (j : ℕ)
    (hj : V5CeilingPassRAM.staysIndex held j) (hne : j ≠ 24) : m.index j = s.index j := h j hj hne

theorem geometry {I : Instance} (P : Preparation I true) {start booted : Mem} {L W : ℕ}
    (h : V5NativeProducer.BootAt P start booted) (height : ∀ i g, Height L (P.prepared.v i g))
    (room : 3 + 2 * (2 * V5ForestDriverRAM.heightBudget P.prepared 0 L + L) ≤ W) :
    V5CeilingPassRAM.Geometry P (protectedData booted) held (Ready booted) (fun q => RAM.ratBits q ≤ W) := by
  have zero : Height 0 (0 : ℚ) := by unfold Height; decide
  have one : Height 0 (1 : ℚ) := by unfold Height; decide
  have h0 : RAM.ratBits 0 ≤ W := zero.ratBits.trans (by omega)
  have h1 : RAM.ratBits 1 ≤ W := one.ratBits.trans (by omega)
  refine ⟨?_, ?_, ?_, ?_, h0, h1, ?_⟩
  · intro m t hm ht r hr hne
    exact (ht r hr).trans (hm r hr hne)
  · intro m hm
    exact (hm 28 (by simp [V5CeilingPassRAM.staysIndex]) (by decide)).trans h.placement.cells
  · intro j hj
    simp only [held, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [V5ImbalanceRAM.KeptIndex, V5DeleteScanRAM.protectedIndex]
  · intro j hj
    have := h.placement.keysHigh
    change booted.index 44 ≤ j ∧ j < booted.index 11 at hj
    omega
  · intro mask m hm hvalues
    dsimp only
    let J := working P.prepared mask
    have dataHigh : 41 ≤ booted.index 11 := by
      have := h.placement.keysHigh
      have := h.placement.keysBeforeImmutable
      have := h.placement.immutableBeforeWorking
      omega
    have m6 := hm 6 (by simp [V5CeilingPassRAM.staysIndex]) (by decide)
    have m8 := hm 8 (by simp [V5CeilingPassRAM.staysIndex]) (by decide)
    have m9 := hm 9 (by simp [V5CeilingPassRAM.staysIndex, held]) (by decide)
    have m10 := hm 10 (by simp [V5CeilingPassRAM.staysIndex]) (by decide)
    have m11 := hm 11 (by simp [V5CeilingPassRAM.staysIndex]) (by decide)
    have m12 := hm 12 (by simp [V5CeilingPassRAM.staysIndex, held]) (by decide)
    have m13 := hm 13 (by simp [V5CeilingPassRAM.staysIndex]) (by decide)
    have m15 := hm 15 (by simp [V5CeilingPassRAM.staysIndex, held]) (by decide)
    have mval : 24 ≤ m.index 11 := by omega
    have flagStart : m.index 12 = m.index 11 + J.n*J.m + 1024 := by
      simpa only [m12, m11, h.mask, J, V5Eliminate.working] using h.flags
    have factorStart : m.index 13 = m.index 12 + (J.n+J.m) := by
      simpa only [m13, m12, J, V5Eliminate.working] using h.factors
    have goodFlags : m.index 9 = m.index 12 + J.n := by
      simpa only [m9, m12, J, V5Eliminate.working] using h.goodFlags
    have goodFactors : m.index 10 = m.index 13 + J.n := by
      simpa only [m10, m13, J, V5Eliminate.working] using h.goodFactors
    let a : V5ForestRAM.Cells J :=
      ⟨fun x => m.index 12+vertexOffset x, fun x => m.index 13+vertexOffset x,
        fun x y eq => vertexOffset_inj J (Nat.add_left_cancel eq),
        fun x y eq => vertexOffset_inj J (Nat.add_left_cancel eq),
        (fun x y eq => by have hx := vertexOffset_lt x; omega),
        (fun x => by omega), (fun x => by omega)⟩
    have layout : V5ForestDriverRAM.Layout J a m :=
      ⟨m6.trans h.placement.cols, m8.trans h.placement.rows, m15.trans h.vertices,
        by omega, by omega, fun _ => rfl, fun _ => rfl,
        fun g => by simp only [a, vertexOffset, Nat.add_assoc],
        fun g => by simp only [a, vertexOffset, Nat.add_assoc]⟩
    have away (i : J.Agent) (g : J.Good) (x : V5Forest.Vertex J) :
        m.index 11 + i.val * J.m + g.val ≠ a.flag x ∧
          m.index 11 + i.val * J.m + g.val ≠ a.weight x := by
      have hj := offset_lt i g
      dsimp [a]
      omega
    have values (i : J.Agent) (g : J.Good) : m.data (m.index 11+i.val*J.m+g.val) = J.v i g := hvalues (i,g)
    have align : V5ImbalanceRAM.Alignment J a m := ⟨mval, goodFactors, values, away⟩
    have sites := V5ForestDriverRAM.driver_sites layout mval goodFlags goodFactors values away
    have bounds : ∀ (i : J.Agent) (g : J.Good), Height L (J.v i g) :=
      V5CeilingSize.masked_value_height height mask
    let B := V5ForestDriverRAM.heightBudget J 0 L
    have hArith : V5ForestDriverRAM.Arithmetic (fun q => RAM.ratBits q ≤ W) J m := by
      intro r hr hskip k hk i hi g hg
      have hA := V5ForestDriverRAM.driver_arithmetic layout sites bounds r hr hskip k hk i hi g hg
      have lim : 3 + 2 * B ≤ W := by change 3+2*B ≤ W; change 3+2*(2*B+L) ≤ W at room; omega
      exact ⟨hA.zero.trans lim, hA.one.trans lim,
        fun ha hb hc => (hA.good ha hb hc).trans lim, fun ha hb hc => (hA.agent ha hb hc).trans lim⟩
    let f := V5ForestBuild.factors J
    have factorHeights := V5ForestDriverRAM.driver_factor_height layout sites bounds
    have modelFactors := V5ForestDriverRAM.driver_factors layout sites
    have hρ (i : J.Agent) : Height B (f.rho i) := (modelFactors.1 i) ▸ (factorHeights (.inl i))
    have hκ (g : J.Good) : Height B (f.kappa g) := (modelFactors.2 g) ▸ (factorHeights (.inr g))
    have szMul : 3+2*(B+L) ≤ W := by change 3+2*(2*B+L) ≤ W at room; omega
    have szRatio : 3+2*(B+L+B) ≤ W := by change 3+2*(2*B+L) ≤ W at room; omega
    have rat (i : J.Agent) (g : J.Good) : Height (B+L+B) (f.ratio i g) :=
      ((hρ i).mul (bounds i g)).div (hκ g)
    have hImbalance : V5ImbalanceRAM.Arithmetic (fun q => RAM.ratBits q ≤ W) f :=
      ⟨h0, h1, fun i g _ => ((hρ i).mul (bounds i g)).ratBits.trans szMul,
        fun i g _ => (rat i g).ratBits.trans szRatio, fun i g _ => (rat i g).inv.ratBits.trans szRatio⟩
    refine ⟨a, layout, sites, align, hArith, hImbalance, ?_, ?_⟩
    · intro r hr x
      change booted.index 44 ≤ r ∧ r < booted.index 11 at hr
      dsimp [a]
      omega
    · intro r hr
      obtain hsmall | ⟨h24, h46, h25⟩ := stays_small hr
      · by_cases r6 : r = 6
        · subst r
          exact (V5ImbalanceRAM.driver_input layout sites align).cols.trans layout.cols.symm
        · apply V5ForestDriverRAM.driver_header_frame layout sites
          all_goals omega
      · apply V5ForestDriverRAM.driver_high_frame layout sites h24
        intro x
        dsimp [a]
        omega

end EF1FPO.StronglyPolynomial.ForestPlacement
