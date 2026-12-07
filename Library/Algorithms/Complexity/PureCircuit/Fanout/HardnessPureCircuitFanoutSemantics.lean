import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitProducerWellFormed
import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitIndexedPurification

/-!
# Semantic core of DFHM's fanout reduction

DFHM Appendix A.2 Step 1 replaces each occurrence of a wire as gate input
by a distinct leaf of a PURIFY tree rooted at the old wire. A pure root
forces every leaf to carry the same bit. The gate constraints only impose
outputs when their inputs are pure, so satisfaction of the rewired gate
implies satisfaction of the original gate on the old wires.

The finite allocation of fresh wires, the one-consumer incidence proof,
and the later sink-closing construction are separate obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

namespace PureGate

/-- Rewire all input positions to designated copies while keeping the
original output wires. The copy map can be chosen separately for each gate,
so different uses of one old wire can receive different PURIFY leaves. -/
def rewireInputs {n m : ℕ} (old copy : Fin n → Fin m) :
    PureGate n → PureGate m
  | .neg u v => .neg (copy u) (old v)
  | .nor u v w => .nor (copy u) (copy v) (old w)
  | .purify u v w => .purify (copy u) (old v) (old w)

/-- The exact semantic step in DFHM Appendix A.2 Step 1: a rewritten gate
that receives purity-preserving copies enforces the original gate. -/
theorem satisfied_original_of_rewired {n m : ℕ}
    (g : PureGate n) (old copy : Fin n → Fin m)
    (x : Fin m → PureValue)
    (hcopy : ∀ u, (x (old u)).IsPure → x (copy u) = x (old u))
    (hgate : (g.rewireInputs old copy).IsSatisfied x) :
    g.IsSatisfied (fun u => x (old u)) := by
  cases g with
  | neg u v =>
      dsimp [rewireInputs, IsSatisfied] at hgate ⊢
      constructor
      · intro hu
        have hc : x (copy u) = .zero :=
          (hcopy u (Or.inl hu)).trans hu
        exact hgate.1 hc
      · intro hu
        have hc : x (copy u) = .one :=
          (hcopy u (Or.inr hu)).trans hu
        exact hgate.2 hc
  | nor u v w =>
      dsimp [rewireInputs, IsSatisfied] at hgate ⊢
      constructor
      · intro hu hv
        have hcu : x (copy u) = .zero :=
          (hcopy u (Or.inl hu)).trans hu
        have hcv : x (copy v) = .zero :=
          (hcopy v (Or.inl hv)).trans hv
        exact hgate.1 hcu hcv
      · intro h
        apply hgate.2
        rcases h with hu | hv
        · exact Or.inl ((hcopy u (Or.inr hu)).trans hu)
        · exact Or.inr ((hcopy v (Or.inr hv)).trans hv)
  | purify u v w =>
      dsimp [rewireInputs, IsSatisfied] at hgate ⊢
      refine ⟨hgate.1, ?_, ?_⟩
      · intro hu
        have hc : x (copy u) = .zero :=
          (hcopy u (Or.inl hu)).trans hu
        exact hgate.2.1 hc
      · intro hu
        have hc : x (copy u) = .one :=
          (hcopy u (Or.inr hu)).trans hu
        exact hgate.2.2 hc

end PureGate

namespace PurifyNodeTree

/-- Any named leaf of a satisfying, gated PURIFY tree preserves a pure root.
This is the concrete source of `PureGate.satisfied_original_of_rewired`'s
input-copy premise. -/
theorem leaf_eq_of_pure_root {n gates : ℕ}
    (C : PureCircuit n gates) (x : Fin n → PureValue)
    (hsol : C.IsSolution x) (t : PurifyNodeTree n)
    (hgate : t.Gated C) (leaf : Fin n) (hleaf : leaf ∈ t.leaves)
    (hpure : (x t.root).IsPure) :
    x leaf = x t.root := by
  have hvalid := values_valid C x hsol t hgate
  have hall := PurifyTree.allLeavesEqual_of_pure_root
    (t.values x) (x t.root) hvalid hpure (by simp)
  have hleaf_mem : x leaf ∈ (t.values x).leaves := by
    rw [t.values_leaves x]
    exact List.mem_map.mpr ⟨leaf, hleaf, rfl⟩
  exact PurifyTree.allLeavesEqual_mem
    (t.values x) (x t.root) (x leaf) hall hleaf_mem

end PurifyNodeTree

namespace PureCircuit

/-- A gate-indexed rewire map is sound for *any* satisfying assignment to
an expanded circuit, provided each raw gate occurs in rewritten form and
each copy is a pure-root-preserving PURIFY leaf. This is the semantic
correctness checkpoint; the finite constructive expansion is still needed. -/
theorem decode_solution_of_rewired_gates {n m gates expandedGates : ℕ}
    (raw : PureCircuit n gates) (expanded : PureCircuit m expandedGates)
    (old : Fin n → Fin m)
    (copy : Fin gates → Fin n → Fin m)
    (hgate : ∀ g : Fin gates, ∃ h : Fin expandedGates,
      expanded.gate h = (raw.gate g).rewireInputs old (copy g))
    (x : Fin m → PureValue) (hx : expanded.IsSolution x)
    (hcopy : ∀ (g : Fin gates) (u : Fin n),
      (x (old u)).IsPure → x (copy g u) = x (old u)) :
    raw.IsSolution (fun u => x (old u)) := by
  intro g
  obtain ⟨h, heq⟩ := hgate g
  have hrew : ((raw.gate g).rewireInputs old (copy g)).IsSatisfied x := by
    simpa [heq] using hx h
  exact PureGate.satisfied_original_of_rewired
    (raw.gate g) old (copy g) x (hcopy g) hrew

end PureCircuit
end FairDivision.FE.Hardness
