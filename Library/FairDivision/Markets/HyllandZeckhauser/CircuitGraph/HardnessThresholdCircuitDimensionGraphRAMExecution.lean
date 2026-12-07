import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitTotalDimensionGraphRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitTotalGraphInitial
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessIMPWordBoundMonotone
import Lax109476Proofs.RamTransfer
import Lax109476Proofs.RamAutomaticLayout
import Mathlib.Tactic

/-!
# Fixed compiled RAM for all Boolean Pure-Circuit source words

The guarded IMP+ program has a run on every source word. Its logical
zero-memory extents are source-length bounded and do not require a
physical allocation command. The pinned compiler transfers each run
to one fixed word-RAM program. Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitDimensionGraphRAMExecution

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax808846Proofs.Compile
open CircuitTotalDimensionGraphRAM
open CircuitTotalGraphInitial
open CircuitTotalGraphCostBound
open LiteralBitEmitterRAM

/-- Uniform numeric word bound for any public Boolean source word. -/
def totalGraphWordBound
    (bits : List Bool) : ℕ :=
  10000 * (bits.length + 1) ^ 2 + 1

/-- Uniform IMP+ execution allowance for the fixed source program. -/
def totalGraphRunCost
    (bits : List Bool) : ℕ :=
  1000 * (bits.length + 1) + 1100 +
    10000000 * (bits.length + 1) ^ 2 +
    100

/-- The fixed compiler layout of the all-word producer. -/
def totalGraphLayout : Layout :=
  Lax109476Proofs.RamAutomaticLayout.layout
    totalCircuitDimensionGraphProgram

private theorem totalGraphInput_bounded (bits : List Bool) :
    ∀ u ∈ bits.length :: bitWords bits, u < totalGraphWordBound bits := by
  have hOne : 1 < totalGraphWordBound bits := by
    have hs : 0 < (bits.length + 1) ^ 2 := Nat.pow_pos (Nat.zero_lt_succ _)
    dsimp [totalGraphWordBound]
    omega
  have hLen : bits.length < totalGraphWordBound bits := by
    dsimp [totalGraphWordBound]
    nlinarith
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact hLen
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hu
    cases b
    · exact (show 0 < 1 by decide).trans hOne
    · exact hOne

/-- Every source word has a bounded run from its zeroed logical
memory. The semantic success branch is the public circuit graph. -/
theorem totalCircuitDimensionGraph_initial_run
    (bits : List Bool) :
    ∃ τ,
      Run (totalGraphWordBound bits)
        totalCircuitDimensionGraphProgram
        (initEnv (totalCircuitGraphExt bits)
          (bits.length :: bitWords bits))
        τ (totalGraphRunCost bits) ∧
      ((τ.vars "input.valid" = 0 ∧
        τ.out = [0, 0, 0]) ∨
        ∃ (n m : ℕ)
            (C : PureCircuit n m),
          n < 16 * (bits.length + 1) ∧
          m < 16 * (bits.length + 1) ∧
          decodePureCircuitWord bits =
            some (⟨n, m, C⟩ :
              PackedPureCircuit) ∧
          τ.inp = [] ∧
          τ.out =
            n :: (n + m * 4) :: 0 ::
            bitWords
              (thresholdGraphBits
                (thresholdGraphOfPureCircuit C))) := by
  let B := totalGraphWordBound bits
  let σ := initEnv
    (totalCircuitGraphExt bits)
    (bits.length :: bitWords bits)
  have hB :
      10000 * (bits.length + 1) ^ 2 < B := by
    dsimp [B, totalGraphWordBound]
    omega
  have hinputBound : σ.InpBounded B := totalGraphInput_bounded bits
  have hzeroBanks :=
    totalCircuitGraph_initEnv bits
  have hSparse : CircuitTotalPhysicalGraphRAM.initialSparseBank bits = initialSparseBank bits := by
    cases h : decodeRationalDimensionsPrefix bits with
    | none => simp [CircuitTotalPhysicalGraphRAM.initialSparseBank, initialSparseBank, h]
    | some d =>
        obtain ⟨⟨n, m⟩, rest⟩ := d
        simp [CircuitTotalPhysicalGraphRAM.initialSparseBank, initialSparseBank, h]
  have hDense : CircuitTotalPhysicalGraphRAM.initialDenseBank bits = initialDenseBank bits := by
    cases h : decodeRationalDimensionsPrefix bits with
    | none => simp [CircuitTotalPhysicalGraphRAM.initialDenseBank, initialDenseBank, h]
    | some d =>
        obtain ⟨⟨n, m⟩, rest⟩ := d
        simp [CircuitTotalPhysicalGraphRAM.initialDenseBank, initialDenseBank, h]
  have hpre :
      σ.inp = bits.length ::
          bitWords bits ∧
      σ.arrs "edge.indices" =
        initialSparseBank bits ∧
      σ.arrs "graph.edges" =
        initialDenseBank bits ∧
      σ.InpBounded B := by
    exact ⟨by simp [σ, initEnv],
      hzeroBanks.1.trans hSparse,
      hzeroBanks.2.trans hDense,
      hinputBound⟩
  obtain ⟨τ, hr, hresult⟩ :=
    (totalCircuitDimensionGraphProgram_spec
      B bits hB) σ hpre
  refine ⟨τ, ?_, ?_⟩
  · simpa [B, totalGraphRunCost]
      using hr
  · rcases hresult with hbad | hgood
    · exact Or.inl ⟨hbad.1,
        by simpa [σ, initEnv] using hbad.2⟩
    · rcases hgood with
        ⟨n, m, C, hnCap, hmCap, hdecode,
          hin, hout⟩
      exact Or.inr
        ⟨n, m, C, hnCap, hmCap, hdecode,
          hin, by simpa [σ, initEnv]
            using hout⟩

/-- Deterministic numeric graph output of the total source run. -/
noncomputable def totalDimensionGraphOutputWords
    (bits : List Bool) : List ℕ :=
  (Classical.choose
    (totalCircuitDimensionGraph_initial_run bits)).out

/-- The same fixed word-RAM program has a bounded execution on every
source word at any adequate machine width. -/
theorem totalCircuitDimensionGraphRAM_runsTo_atWidth
    (bits : List Bool) (w : ℕ)
    (hw :
      Nat.size (totalGraphWordBound bits) +
        Lax109476Proofs.RamTransfer.layoutAllowance
          totalGraphLayout ≤ w) :
    ∃ t : ℕ,
      t ≤ totalGraphLayout.const *
        totalGraphRunCost bits + 1 ∧
      Lax808846.Ram.RunsTo w
        (compileProgram totalGraphLayout
          totalCircuitDimensionGraphProgram)
        (bits.length :: bitWords bits)
        (totalDimensionGraphOutputWords bits) t := by
  let B := totalGraphWordBound bits
  let W := Nat.size B
  let τ := Classical.choose
    (totalCircuitDimensionGraph_initial_run bits)
  have hrun : Run B
      totalCircuitDimensionGraphProgram
      (initEnv (totalCircuitGraphExt bits)
        (bits.length :: bitWords bits))
      τ (totalGraphRunCost bits) :=
    (Classical.choose_spec
      (totalCircuitDimensionGraph_initial_run bits)).1
  have hpow : B < 2 ^ W :=
    Nat.lt_size_self B
  have hW : 0 < W := Nat.size_pos.mpr (Nat.zero_lt_succ _)
  have hfit : totalGraphLayout.FitsWords
      (2 ^ W) w :=
    Lax109476Proofs.RamTransfer.layout_fits
      hW hw
  have hinputB : ∀ u ∈ bits.length :: bitWords bits, u < B := totalGraphInput_bounded bits
  have hrunW : Run (2 ^ W)
      totalCircuitDimensionGraphProgram
      (initEnv
        (totalCircuitGraphExt bits)
        (bits.length :: bitWords bits))
      τ (totalGraphRunCost bits) :=
    IMPWordBoundMonotone.Run.monoBound
      hpow.le hrun
  obtain ⟨k, hk, hbs⟩ := hrunW
  obtain ⟨t, ht, hmachine⟩ :=
    Lax808846Proofs.Simulation.compileProgram_runsTo
      hfit
      (Lax109476Proofs.RamAutomaticLayout.layout_ok
        totalCircuitDimensionGraphProgram)
      (fun u hu =>
        (hinputB u hu).trans_le hpow.le)
      hbs
  refine ⟨t, ?_, ?_⟩
  · exact ht.trans
      (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ hk) 1)
  · simpa [totalGraphLayout,
      totalDimensionGraphOutputWords, τ]
      using hmachine

end CircuitDimensionGraphRAMExecution
end FairDivision.FE.Hardness
