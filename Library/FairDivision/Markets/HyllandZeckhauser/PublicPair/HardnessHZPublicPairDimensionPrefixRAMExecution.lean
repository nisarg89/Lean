import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairDimensionPrefixPhysicalRun
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessIMPWordBoundMonotone
import Lax109476Proofs.RamTransfer
import Lax109476Proofs.RamAutomaticLayout
import Lax759944Proofs.Encoding
import Mathlib.Tactic

/-!
# Compiled RAM execution of the dimension-guarded postprocessor

The numerical dimensions can be arbitrarily large on this general
input class. Their binary input size supplies the polynomial machine
word width. Both zeroed arrays have the physical input length as a
fixed initial logical extent.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicPairDimensionPrefixRAMExecution

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax808846Proofs.Compile
open Lax759944.BinaryWordEncoding
open LiteralBitEmitterRAM
open HZPublicPairDimensionGuardCodec
open HZPublicPairDimensionPrefixPhysicalProgram
open HZPublicPairDimensionPrefixPhysicalRun

structure Job where
  source : List Bool
  graph : List Bool
  answer : List Bool
  n : ℕ
  N : ℕ

def inputWords (j : Job) : List ℕ :=
  guardedTripleWords j.source j.graph
    j.answer j.n j.N

def outputWords (j : Job) : List ℕ :=
  j.n :: j.N :: j.graph.length ::
    bitWords j.graph ++
      (j.answer.length :: bitWords j.answer)

/-- The finite layout depends only on the fixed command syntax. -/
def layout : Layout :=
  Lax109476Proofs.RamAutomaticLayout.layout
    dimensionPrefixToHZPayload

def program : Lax808846.Ram.Program :=
  compileProgram layout dimensionPrefixToHZPayload

/-- The exponent is linear in the ordinary finite word encoding. -/
def physicalWordBound (j : Job) : ℕ :=
  2 ^ (bitSize (inputWords j) + 20)

private def ext (j : Job) : String → ℕ :=
  fun a =>
    if a = "segment.source" ∨ a = "segment.graph"
    then (inputWords j).length else 0

theorem input_length (j : Job) :
    (inputWords j).length =
      j.source.length + j.graph.length +
        j.answer.length + 5 := by
  simp [inputWords, guardedTripleWords,
    bitWords, List.length_append]
  omega

private theorem physical_bound (j : Job) :
    let B := physicalWordBound j
    5 < B ∧
    j.n < B ∧ j.N < B ∧
    (inputWords j).length < B := by
  let x := inputWords j
  let P := bitSize x
  let B := physicalWordBound j
  have hlen : x.length ≤ P :=
    Lax759944Proofs.Encoding.length_le_bitSize x
  have hpow : 2 ^ (P + 1) ≤ B := by
    change 2 ^ (P + 1) ≤ (2 : ℕ) ^ (P + 20)
    exact Nat.pow_le_pow_right (by decide)
      (by omega)
  have hnumber : ∀ u ∈ x, u < B := by
    intro u hu
    exact
      (Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one
        hu).trans_le hpow
  have hn : j.n ∈ x := by
    simp [x, inputWords, guardedTripleWords]
  have hN : j.N ∈ x := by
    simp [x, inputWords, guardedTripleWords]
  have hlenB : x.length < B := by
    have hself := Nat.lt_two_pow_self
      (n := P + 1)
    have hlarge : P + 1 < B :=
      hself.trans_le hpow
    omega
  have hfive : 5 < B := by
    have hbase : (5 : ℕ) < 2 ^ 3 := by norm_num
    exact hbase.trans_le
      (Nat.pow_le_pow_right (by decide)
        (show 3 ≤ P + 20 by omega))
  exact ⟨hfive, hnumber j.n hn,
    hnumber j.N hN, hlenB⟩

private theorem initial_bounded (j : Job) :
    (initEnv (ext j)
      ((inputWords j).length :: inputWords j)).InpBounded
        (physicalWordBound j) := by
  let x := inputWords j
  obtain ⟨_, _, _, hlen⟩ := physical_bound j
  have hpow : 2 ^ (bitSize x + 1) ≤
      physicalWordBound j := by
    change 2 ^ (bitSize x + 1) ≤ (2 : ℕ) ^ (bitSize x + 20)
    exact Nat.pow_le_pow_right (by decide)
      (by omega)
  intro u hu
  simp only [initEnv, List.mem_cons] at hu
  rcases hu with rfl | hv
  · exact hlen
  · exact
      (Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one
        hv).trans_le hpow

/-- One concrete physical execution on every guarded triple shape,
including the rejected-source zero dimensions and empty graph. -/
theorem initial_run (j : Job) :
    ∃ τ, Run (physicalWordBound j)
      dimensionPrefixToHZPayload
      (initEnv (ext j)
        ((inputWords j).length :: inputWords j))
      τ
      (12 * j.source.length +
        23 * j.graph.length +
        11 * j.answer.length + 48) ∧
      τ.out = outputWords j ∧ τ.inp = [] := by
  let x := inputWords j
  let B := physicalWordBound j
  let σ := initEnv (ext j) (x.length :: x)
  obtain ⟨hB, hnB, hNB, hlen⟩ :=
    physical_bound j
  have harraySource : j.source.length ≤
      (σ.arrs "segment.source").length := by
    have h : j.source.length ≤ (inputWords j).length := by
      rw [input_length]
      omega
    simpa [σ, x, initEnv, ext] using h
  have harrayGraph : j.graph.length ≤
      (σ.arrs "segment.graph").length := by
    have h : j.graph.length ≤ (inputWords j).length := by
      rw [input_length]
      omega
    simpa [σ, x, initEnv, ext] using h
  obtain ⟨τ, hr, hout, hinτ⟩ :=
    (dimensionPrefixToHZPayload_spec B
      j.n j.N j.source j.graph j.answer
      hB hnB hNB
      (by simpa [x, input_length] using hlen))
      σ ⟨rfl,
        harraySource, harrayGraph,
        initial_bounded j⟩
  exact ⟨τ, hr, by simpa [outputWords, σ,
    initEnv] using hout, hinτ⟩

/-- The pinned compiler turns the fixed IMP+ program into one fixed
RAM program with the same exact numeric output. -/
theorem compiled_runsTo_atWidth
    (j : Job) (w : ℕ)
    (hw : Nat.size (physicalWordBound j) +
      Lax109476Proofs.RamTransfer.layoutAllowance
        layout ≤ w) :
    ∃ t ≤ layout.const *
        (12 * j.source.length +
          23 * j.graph.length +
          11 * j.answer.length + 48) + 1,
      Lax808846.Ram.RunsTo w program
        ((inputWords j).length :: inputWords j)
        (outputWords j) t := by
  let B := physicalWordBound j
  let W := Nat.size B
  let x := inputWords j
  let σ := initEnv (ext j) (x.length :: x)
  obtain ⟨τ, hr, hout, _⟩ := initial_run j
  have hpow : B < 2 ^ W := Nat.lt_size_self B
  have hW : 0 < W := by
    have hB : 5 < B := (physical_bound j).1
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero, pow_zero] at hpow
    omega
  have hfit : layout.FitsWords (2 ^ W) w :=
    Lax109476Proofs.RamTransfer.layout_fits hW hw
  have hinputW : ∀ u ∈ x.length :: x,
      u < 2 ^ W := by
    intro u hu
    exact (initial_bounded j u
      (by simpa [σ, x, initEnv] using hu)).trans_le
        hpow.le
  have hrW : Run (2 ^ W)
      dimensionPrefixToHZPayload σ τ
      (12 * j.source.length +
        23 * j.graph.length +
        11 * j.answer.length + 48) :=
    IMPWordBoundMonotone.Run.monoBound
      hpow.le (by simpa [σ, B] using hr)
  obtain ⟨k, hk, hbs⟩ := hrW
  obtain ⟨t, ht, hmachine⟩ :=
    Lax808846Proofs.Simulation.compileProgram_runsTo
      hfit
      (Lax109476Proofs.RamAutomaticLayout.layout_ok
        dimensionPrefixToHZPayload)
      hinputW hbs
  refine ⟨t, ?_, ?_⟩
  · exact ht.trans
      (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ hk) 1)
  · simpa [program, layout, x, hout] using
      hmachine

end HZPublicPairDimensionPrefixRAMExecution
end FairDivision.FE.Hardness
