import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketInitialWorkspace
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessIMPWordBoundMonotone
import Lax109476Proofs.RamTransfer
import Lax109476Proofs.RamAutomaticLayout
import Mathlib.Tactic

/-!
# Physical input and compiled RAM for the fixed graph-to-market writer

The source writer reads an unframed public graph word. The RAM-to-TM2
interface supplies one outer length cell; `startInput` consumes that
cell, then the graph-independent market writer reads the graph. The
initial logical arrays are exactly the zeroed workspace required by
that writer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax808846Proofs.Compile
open Lax109476Proofs.RamInput
open LiteralBitEmitterRAM MarketLocalCountExpr

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- The length cell and graph bits fit strictly below this source bound. -/
def marketWriterPhysicalWordBound : ℕ :=
  s.marketWriterWordBound G +
    (thresholdGraphBits G).length + 10

/-- One fixed command at a fixed market scale. -/
def physicalMarketWriterProgram : Com :=
  .seq startInput s.marketReductionProgram

theorem marketWriterPhysicalWordBound_conditions :
    let B := s.marketWriterPhysicalWordBound G
    (thresholdGraphBits G).length < B ∧
    2 ^ (Nat.size n + 1) < B ∧
    n * n + n + 1 < B ∧
    6 < B ∧
    uniformCountBound s ≤ B ∧
    s.marketSize G < B ∧
    s.marketSize G * s.marketSize G < B ∧
    s.wireMultiplicity * 2 < B := by
  have h := s.marketWriterWordBound_fits G
  rcases h with
    ⟨hbin, hgraph, h6, huniform, hsize,
      hsquare, hwire⟩
  let B := s.marketWriterPhysicalWordBound G
  have hM : s.marketWriterWordBound G ≤ B := by
    unfold B marketWriterPhysicalWordBound
    omega
  have hlen : (thresholdGraphBits G).length < B := by
    unfold B marketWriterPhysicalWordBound
    omega
  exact ⟨hlen, hbin.trans_le hM, hgraph.trans_le hM, h6.trans_le hM, huniform.trans hM,
    hsize.trans_le hM, hsquare.trans_le hM, hwire.trans_le hM⟩

theorem marketWriterPhysicalInput_bounded :
    let x := bitWords (thresholdGraphBits G)
    let B := s.marketWriterPhysicalWordBound G
    (initEnv (s.marketWriterExt G)
      (x.length :: x)).InpBounded B := by
  let x := bitWords (thresholdGraphBits G)
  let B := s.marketWriterPhysicalWordBound G
  have hlen := (s.marketWriterPhysicalWordBound_conditions G).1
  have hB : 1 < B := (by decide : 1 < 6).trans (s.marketWriterPhysicalWordBound_conditions G).2.2.2.1
  change ∀ v ∈ x.length :: x, v < B
  intro v hv
  simp only [List.mem_cons] at hv
  rcases hv with rfl | hbit
  · simpa [x, bitWords] using hlen
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hbit
    cases b
    · exact (by decide : 0 < 1).trans hB
    · exact hB

include hG in
/-- The workspace contract concerns arrays only, so the outer length
cell does not change it. -/
theorem marketWriter_lengthFramed_workspace :
    s.GraphWordWorkspace G
      (initEnv (s.marketWriterExt G)
        ((bitWords (thresholdGraphBits G)).length ::
          bitWords (thresholdGraphBits G))) := by
  have hw := s.marketWriter_init_workspace G hG []
  simpa [GraphWordWorkspace, MarketScratchCapacities,
    MarketGlobalArrayLengths, FlatDescriptorLengths,
    initEnv] using hw

/-- Exact source execution from one length-framed graph word. -/
theorem physicalMarketWriter_initial_run :
    let x := bitWords (thresholdGraphBits G)
    let B := s.marketWriterPhysicalWordBound G
    ∃ τ,
      Run B (s.physicalMarketWriterProgram)
        (initEnv (s.marketWriterExt G)
          (x.length :: x)) τ
        (3 + s.marketWriterPolynomialCost (n := n)) ∧
      τ.inp = [] ∧
      τ.out = bitWords
        (FairDivision.FE.rationalInstanceBits
          (s.marketValueFinOffset G hG)) := by
  let x := bitWords (thresholdGraphBits G)
  let B := s.marketWriterPhysicalWordBound G
  let σ := initEnv (s.marketWriterExt G)
    (x.length :: x)
  rcases s.marketWriterPhysicalWordBound_conditions G with
    ⟨hlen, hbin, hgraph, h6, huniform,
      hmarket, hsquare, hwire⟩
  have hpre : σ.inp = x.length :: x ∧
      σ.InpBounded B := by
    exact ⟨rfl, s.marketWriterPhysicalInput_bounded G⟩
  obtain ⟨υ, hrStart, hinυ, _, _, _, _⟩ :=
    startInput_spec B x ((by decide : 1 < 6).trans h6) σ hpre
  have hwυ : s.GraphWordWorkspace G υ :=
    s.GraphWordWorkspace_of_run G hrStart
      (s.marketWriter_lengthFramed_workspace G hG)
  obtain ⟨τ, hrMarket, hinτ, houtτ⟩ :=
    (s.marketReductionProgram_polynomial_spec
      G hG B hbin hgraph h6 huniform
      hmarket hsquare hwire []) υ
      ⟨by simpa [x] using hinυ, hwυ⟩
  refine ⟨τ, ?_, hinτ, ?_⟩
  · exact hrStart.seq hrMarket
  · rw [houtτ, hrStart.out_eq (by decide)]
    simp [σ, initEnv]

/-- A single compiler layout and a single compiled program. -/
def physicalMarketWriterLayout : Layout :=
  Lax109476Proofs.RamAutomaticLayout.layout
    (s.physicalMarketWriterProgram)

theorem physicalMarketWriterLayout_ok :
    Com.Ok (s.physicalMarketWriterLayout)
      (s.physicalMarketWriterProgram) := by
  exact Lax109476Proofs.RamAutomaticLayout.layout_ok
    (s.physicalMarketWriterProgram)

def physicalMarketWriterRAM : Lax808846.Ram.Program :=
  compileProgram (s.physicalMarketWriterLayout)
    (s.physicalMarketWriterProgram)

/-- The fixed physical writer transfers to its compiled RAM at every
sufficient numeric width. -/
theorem physicalMarketWriterRAM_runsTo_atWidth
    (w : ℕ)
    (hw : Nat.size
        (s.marketWriterPhysicalWordBound G) +
      Lax109476Proofs.RamTransfer.layoutAllowance
        (s.physicalMarketWriterLayout) ≤ w) :
    let x := bitWords (thresholdGraphBits G)
    ∃ t ≤ (s.physicalMarketWriterLayout).const *
        (3 + s.marketWriterPolynomialCost (n := n)) + 1,
      Lax808846.Ram.RunsTo w
        (s.physicalMarketWriterRAM)
        (x.length :: x)
        (bitWords
          (FairDivision.FE.rationalInstanceBits
            (s.marketValueFinOffset G hG))) t := by
  let x := bitWords (thresholdGraphBits G)
  let B := s.marketWriterPhysicalWordBound G
  let W := Nat.size B
  obtain ⟨τ, hrun, _, hout⟩ :=
    s.physicalMarketWriter_initial_run G hG
  have hpow : B < 2 ^ W := Nat.lt_size_self B
  have hW : 0 < W := by
    exact Nat.size_pos.mpr ((by decide : 0 < 6).trans (s.marketWriterPhysicalWordBound_conditions G).2.2.2.1)
  have hfit : (s.physicalMarketWriterLayout).FitsWords
      (2 ^ W) w :=
    Lax109476Proofs.RamTransfer.layout_fits hW hw
  have hinputB : ∀ u ∈ x.length :: x, u < B := s.marketWriterPhysicalInput_bounded G
  have hrunW : Run (2 ^ W)
      (s.physicalMarketWriterProgram)
      (initEnv (s.marketWriterExt G)
        (x.length :: x)) τ
      (3 + s.marketWriterPolynomialCost (n := n)) :=
    IMPWordBoundMonotone.Run.monoBound
      hpow.le hrun
  obtain ⟨k, hk, hbs⟩ := hrunW
  obtain ⟨t, ht, hmachine⟩ :=
    Lax808846Proofs.Simulation.compileProgram_runsTo
      hfit (s.physicalMarketWriterLayout_ok)
      (fun u hu => (hinputB u hu).trans_le hpow.le)
      hbs
  refine ⟨t, ?_, ?_⟩
  · exact ht.trans
      (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ hk) 1)
  · simpa [physicalMarketWriterRAM, hout]
      using hmachine

end ThresholdMarketScale
end FairDivision.FE.Hardness
