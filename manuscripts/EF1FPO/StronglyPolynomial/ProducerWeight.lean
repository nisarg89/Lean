import EF1FPO.StronglyPolynomial.ProducerScale
import EF1FPO.StronglyPolynomial.CeilingLoopRAM

/-! Adapter from a supplied per-mask native pass to the producer weight stage. -/

set_option autoImplicit false

namespace EF1FPO.V5ProducerWeight

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5ProducerComposition (Table Safe Width Stage WeightSound)

abbrev Ports := V5ProducerScale.Ports
abbrev LoopPorts := V5CeilingLoopRAM.Ports

/-- The caller may protect a superset of the immutable prepared table and kept keys. -/
def CoversStatic (ports : Ports) {I : Instance} (P : Preparation I true) (s : Memory ℚ)
    (D A : Set ℕ) : Prop :=
  (∀ r, r = ports.agents ∨ r = ports.originalGoods ∨ r = ports.kept ∨
    r = ports.immutableBase ∨ r = ports.keptBase → r ∈ A) ∧
  (∀ (i : P.prepared.Agent) (g : P.prepared.Good),
    V5ProducerScale.immutableCell ports s P.prepared.m i.val g.val ∈ D) ∧
  ∀ (k : Fin P.keptCount), V5ProducerScale.keyCell ports s k.val ∈ D

structure AlignedPass {I : Instance} (P : Preparation I true) (ports : Ports) (loop : LoopPorts)
    (pass : Fragment) (endpoints : V5CeilingStep.Endpoints) (grid : V5CeilingStep.PoweredGrid)
    (W C : ℕ) (s : Memory ℚ) (D A : Set ℕ)
    (ready : V5Eliminate.Mask P.prepared → Memory ℚ → Prop) : Prop where
  covers : CoversStatic ports P s D A
  registers : V5CeilingLoopRAM.StaticPorts loop A
  tableFree : V5CeilingLoopRAM.TableFree P.prepared loop D s
  zero : s.data loop.zero = 0
  startReady : ready (V5Eliminate.initial P.prepared) (V5CeilingLoopRAM.initialized loop s)
  spec : V5CeilingLoopRAM.PassSpec P loop D A ready (fun q => RAM.ratBits q ≤ W) C
    (V5CeilingStep.step P.prepared endpoints grid) pass

/-- One fixed pass fragment supplies a bounded execution for every realized mask,
under the ambient scalar envelope and the incoming table/frame alignment. -/
def PassSupplier (ports : Ports) (loop : LoopPorts) (pass : Fragment)
    (endpoints : V5CeilingStep.Endpoints) (grid : V5CeilingStep.PoweredGrid)
    (C E : ℕ) (Q : Polynomial ℕ) : Prop :=
  ∀ (n m : ℕ) (hn : 0 < n) (a b : Table n m) (_hb : ∀ i g, 0 < b i g)
    (W : ℕ) (s : Memory ℚ) (P : Preparation (V5Preparation.integral hn a b) true),
    Width Q a b ≤ W → Safe W s → P.IsPreparation →
    (V5ProducerScale.representation ports).prepared P s →
    V5MaskRAM.Rep P.prepared (V5Eliminate.initial P.prepared) s →
    ∃ (D A : Set ℕ) (ready : V5Eliminate.Mask P.prepared → Memory ℚ → Prop),
      AlignedPass P ports loop pass endpoints grid W (RAM.polyBound C E (n + m)) s D A ready

def stage (loop : LoopPorts) (pass : Fragment) [pass.FixedAccess] (C E : ℕ)
    (Q : Polynomial ℕ) : Stage :=
  ⟨V5CeilingLoopRAM.fragment loop pass, C + 8, E + 2, Q, inferInstance⟩


theorem initial_mask {I : Instance} (P : Preparation I true) (s : Memory ℚ)
    (h : V5ProducerScale.WorkingAt P s) :
    V5MaskRAM.Rep P.prepared (V5Eliminate.initial P.prepared) s := by
  intro p
  change s.data (V5ProducerScale.workingCell s P.prepared.m p.1.val p.2.val) =
    if p ∈ V5Eliminate.initial P.prepared then P.prepared.v p.1 p.2 else 0
  rw [h p.1 p.2]
  by_cases hp : p ∈ V5Eliminate.initial P.prepared
  · simp [hp]
  · have hz : P.prepared.v p.1 p.2 = 0 := le_antisymm
      (le_of_not_gt (fun hv => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hv⟩)))
      (P.prepared.nonneg _ _)
    simp [hp, hz]

theorem static_of_frame (ports : Ports) {I : Instance} (P : Preparation I true)
    (s t : Memory ℚ) (D A : Set ℕ) (h : CoversStatic ports P s D A)
    (frame : V5CeilingLoopRAM.Frame D A s t) : V5ProducerScale.StaticFrame ports P s t :=
  ⟨fun r hr => frame.index r (h.1 r hr), fun i g => frame.data _ (h.2.1 i g),
    fun k => frame.data _ (h.2.2 k)⟩

theorem cost_bound (C E n m d : ℕ) (h : d ≤ n * (n + m)) :
    V5CeilingLoopRAM.cost (RAM.polyBound C E (n + m)) d ≤ RAM.polyBound (C + 8) (E + 2) (n + m) := by
  let N := n + m
  let X := N + 1
  have hn : n ≤ N := by dsimp [N]; omega
  have hd : d ≤ N * N := h.trans (Nat.mul_le_mul_right N hn)
  have he : X ^ 2 = N * N + 2 * N + 1 := by dsimp [X]; ring
  have hd' : d + 1 ≤ X ^ 2 := by rw [he]; omega
  have hp : 0 < X := by dsimp [X]; omega
  have hpos : 1 ≤ X ^ E := Nat.one_le_pow E X hp
  have hpass : RAM.polyBound C E N + 5 ≤ (C + 5) * X ^ E := by
    change C * X ^ E + 5 ≤ (C + 5) * X ^ E
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left 5 hpos) _
  unfold V5CeilingLoopRAM.cost V5CeilingLoopRAM.loopCost
  change 2 + ((d + 1) * (RAM.polyBound C E N + 5) + 1) ≤ (C + 8) * X ^ (E + 2)
  calc
    _ = (d + 1) * (RAM.polyBound C E N + 5) + 3 := by omega
    _ ≤ X ^ 2 * ((C + 5) * X ^ E) + 3 := Nat.add_le_add_right (Nat.mul_le_mul hd' hpass) _
    _ = (C + 5) * X ^ (E + 2) + 3 := by rw [pow_add]; ac_rfl
    _ ≤ (C + 8) * X ^ (E + 2) := by
      have hthree : 3 ≤ 3 * X ^ (E + 2) := by
        simpa using Nat.mul_le_mul_left 3 (Nat.one_le_pow (E + 2) X hp)
      rw [show C + 8 = (C + 5) + 3 by omega, Nat.add_mul (C + 5) 3]
      exact Nat.add_le_add_left hthree _

/-- The audited loop yields the original greatest weights, even after deleting
    entries in its scratch table. Only the protected table and keys go to rounding. -/
theorem weightSound_of_passes (ports : Ports) (loop : LoopPorts) (pass : Fragment) [pass.FixedAccess]
    (endpoints : V5CeilingStep.Endpoints) (grid : V5CeilingStep.PoweredGrid)
    (C E : ℕ) (Q : Polynomial ℕ) (halign : loop.weight = ports.weightCell)
    (he : V5CeilingStep.EndpointSound endpoints) (hg : V5CeilingStep.GridSound grid)
    (supply : PassSupplier ports loop pass endpoints grid C E Q) :
    WeightSound (V5ProducerScale.representation ports) (stage loop pass C E Q) := by
  intro n m hn a b hb W s P hQ hs hP hrep
  have hin := initial_mask P s hrep.2
  obtain ⟨D, A, ready, aligned⟩ := supply n m hn a b hb W s P hQ hs hP hrep hin
  obtain ⟨r, t, _, hrun, finished, _, hinv⟩ := V5CeilingLoopRAM.ceiling_correct P hP loop D A ready
    (fun q => RAM.ratBits q ≤ W) (RAM.polyBound C E (n + m)) endpoints grid he hg pass aligned.spec
    s aligned.registers hs hin aligned.tableFree aligned.zero aligned.startReady
  have hd : P.prepared.n * P.prepared.m ≤ n * (n + m) := by
    change n * (P.keptCount + n) ≤ n * (n + m)
    have hk : P.keptCount ≤ m := V5Preparation.keptCount_le P hP
    exact Nat.mul_le_mul_left n (by omega)
  have hstatic := static_of_frame ports P s t D A aligned.covers finished.frame
  have hweights (i : P.prepared.Agent) : t.data (ports.weightCell i.val) = r.weights i := by
    simpa only [halign] using finished.weights i
  exact ⟨t, r.weights, hrun.mono (cost_bound C E n m _ hd), hinv.original,
    V5ProducerScale.weighted_of_frame ports P r.weights s t hrep hstatic hweights⟩

end EF1FPO.V5ProducerWeight
