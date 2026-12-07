import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitTotalPhysicalGraphRAM
import Mathlib.Tactic

/-!
# Uniform zeroed memory for the all-word graph producer

The logical IMP+ extents are selected from the decoded dimensions
only when both fit the physical source-length cap. Oversized headers
receive empty banks and are rejected before the graph pass. Thus the
same compiled program has polynomially bounded memory on every source
word. Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitTotalGraphInitial

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitTotalPhysicalGraphRAM
open LiteralBitEmitterRAM

/-- Logical array extents for the fixed all-word source program. -/
def totalCircuitGraphExt
    (bits : List Bool) (a : String) : ℕ :=
  if a = "edge.indices" then
    (initialSparseBank bits).length
  else if a = "graph.edges" then
    (initialDenseBank bits).length
  else 0

/-- The sparse capacity is linear in source length on every word. -/
theorem initialSparseBank_length_le
    (bits : List Bool) :
    (initialSparseBank bits).length ≤
      112 * (bits.length + 1) := by
  unfold initialSparseBank
  cases h :
      FairDivision.FE.decodeRationalDimensionsPrefix
        bits with
  | none => simp [h]
  | some pair =>
      rcases pair with ⟨⟨n, m⟩, tail⟩
      by_cases hcap :
          n < 16 * (bits.length + 1) ∧
          m < 16 * (bits.length + 1)
      · simp [h, hcap]
        omega
      · simp [h, hcap]

/-- The dense capacity is quadratic in source length on every word. -/
theorem initialDenseBank_length_le
    (bits : List Bool) :
    (initialDenseBank bits).length ≤
      6400 * (bits.length + 1) ^ 2 := by
  unfold initialDenseBank
  cases h :
      FairDivision.FE.decodeRationalDimensionsPrefix
        bits with
  | none => simp [h]
  | some pair =>
      rcases pair with ⟨⟨n, m⟩, tail⟩
      by_cases hcap :
          n < 16 * (bits.length + 1) ∧
          m < 16 * (bits.length + 1)
      · have hN :
            n + m * 4 ≤
              80 * (bits.length + 1) := by
          omega
        have hSquare :=
          Nat.mul_le_mul hN hN
        simp [h, hcap]
        nlinarith
      · simp [h, hcap]

/-- Every logical array capacity fits the quadratic word bound. -/
theorem totalCircuitGraphExt_le
    (bits : List Bool) (a : String) :
    totalCircuitGraphExt bits a ≤
      10000 * (bits.length + 1) ^ 2 := by
  unfold totalCircuitGraphExt
  split_ifs with hfirst hsecond
  · have hlen :=
      initialSparseBank_length_le bits
    have hX :
        1 ≤ bits.length + 1 := by omega
    nlinarith
  · have hlen :=
      initialDenseBank_length_le bits
    nlinarith
  · omega

/-- The canonical all-word initial environment has exactly the two
zero banks used by the guarded source proof. -/
theorem totalCircuitGraph_initEnv
    (bits : List Bool) :
    (initEnv (totalCircuitGraphExt bits)
      (bits.length :: bitWords bits)).arrs
        "edge.indices" =
          initialSparseBank bits ∧
    (initEnv (totalCircuitGraphExt bits)
      (bits.length :: bitWords bits)).arrs
        "graph.edges" =
          initialDenseBank bits := by
  cases h : decodeRationalDimensionsPrefix bits with
  | none =>
      simp [initEnv, totalCircuitGraphExt, initialSparseBank, initialDenseBank, h]
  | some decoded =>
      obtain ⟨⟨n, m⟩, rest⟩ := decoded
      by_cases hcap : n < 16 * (bits.length + 1) ∧ m < 16 * (bits.length + 1)
      · simp [initEnv, totalCircuitGraphExt, initialSparseBank, initialDenseBank, h, hcap]
      · simp [initEnv, totalCircuitGraphExt, initialSparseBank, initialDenseBank, h, hcap]

end CircuitTotalGraphInitial
end FairDivision.FE.Hardness
