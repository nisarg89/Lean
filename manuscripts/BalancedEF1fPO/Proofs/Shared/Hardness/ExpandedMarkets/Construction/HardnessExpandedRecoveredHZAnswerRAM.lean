import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonPriceInputRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalTableWriterRAM
import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZRationalAnswerCodec
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalMatrixRows
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawRationalTableFlatten
import Mathlib.Tactic

/-!
# Emit the actual recovered source equilibrium in the public HZ codec

The input is the actual shared recovery record. Its second matrix and
first vector are the computed source allocation and price vector. A
fresh parser reads that record, and the existing rational-entry writer
emits only these coordinates, in the exact public answer format.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.RecoveredHZAnswerRAM

open Lax109476.RationalEncoding
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamFrame
open Lax109476Proofs.RationalArithmeticBounds
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

abbrev Input := CommonPriceInputRAM.Input

def squareArrays := ["fe.recovery.w.s", "fe.recovery.w.n", "fe.recovery.w.d",
  "fe.recovery.x.s", "fe.recovery.x.n", "fe.recovery.x.d"]
def vectorArrays := ["fe.common.alpha.s", "fe.common.alpha.n", "fe.common.alpha.d",
  "fe.common.xi.s", "fe.common.xi.n", "fe.common.xi.d"]

def extent (a : Input) (name : String) :=
  if name ∈ squareArrays then a.market.1.agents * a.market.1.agents
  else if name ∈ vectorArrays then a.market.1.agents else 0

def answer (a : Input) : List Bool :=
  rationalHZAnswerBits a.market.1.allocation a.alpha

def words (a : Input) : List ℕ := LiteralBitEmitterRAM.bitWords (answer a)

def program : Com :=
  .seq CommonPriceInputRAM.program
    (.seq (.assign "table.count" (.var "fe.a2"))
      (.seq (RationalTableWriterRAM.emitTablePrefix "fe.recovery.x")
        (.seq (.assign "table.count" (.var "fe.a"))
          (RationalTableWriterRAM.emitTablePrefix "fe.common.alpha"))))

def programCost (n H S : ℕ) := CommonPriceInputRAM.programCost n H +
  2 + ((41 + 23 * S) * (n * n) + 6) + 2 + ((41 + 23 * S) * n + 6)

theorem tableBitWords_flat {n m : ℕ} (x : Fin n → Fin m → ℚ) :
    RationalTableWriterRAM.tableBitWords (RationalMatrixRows.flat x) =
      LiteralBitEmitterRAM.bitWords (FairDivision.FE.rationalTableBits x) := by
  rw [FairDivision.FE.rationalTableBits_eq_entriesBits,
    SpernerRawRationalTableFlatten.rationalTableEntries_eq_flatten,
    ← RationalMatrixRows.flat_eq_flatten]
  simp [RationalTableWriterRAM.tableBitWords, FairDivision.FE.rationalEntriesBits,
    LiteralBitEmitterRAM.bitWords, List.map_flatMap]

theorem vectorBitWords {n : ℕ} (p : Fin n → ℚ) :
    RationalTableWriterRAM.tableBitWords (List.ofFn p) =
      LiteralBitEmitterRAM.bitWords (FairDivision.FE.rationalEntriesBits (List.ofFn p)) := by
  simp [RationalTableWriterRAM.tableBitWords, FairDivision.FE.rationalEntriesBits,
    LiteralBitEmitterRAM.bitWords, List.map_flatMap, Function.comp_def]

/-- Every emitted coordinate comes from the actual parsed recovery record. -/
theorem from_initEnv (a : Input) (B H S : ℕ)
    (hB : 2 < B) (hHB : H < B) (hH : 1 ≤ H)
    (hDim : a.market.1.agents * a.market.1.agents + a.market.1.agents + 1 < B)
    (hLength : (CommonPriceInputRAM.words a).length < B)
    (hWords : ∀ u ∈ CommonPriceInputRAM.words a, u ≤ H)
    (hFields : ∀ q, Height q H → 2 * q.num.natAbs + 1 < B ∧ q.den < B)
    (hSize : ∀ q, Height q H → (Equiv.intEquivNat q.num).size + q.den.size ≤ S) :
    Spec B
      (fun σ => σ = initEnv (extent a)
        ((CommonPriceInputRAM.words a).length :: CommonPriceInputRAM.words a))
      program (fun _ τ => τ.out = words a)
      (programCost a.market.1.agents H S) := by
  rcases CommonPriceInputRAM.heights a H hWords with ⟨_, hx, hp, _⟩
  have hTableHeight : ∀ q ∈ RationalMatrixRows.flat a.market.1.allocation, Height q H := by
    intro q hq
    simp only [RationalMatrixRows.flat, List.mem_ofFn] at hq
    obtain ⟨t, rfl⟩ := hq
    exact hx (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  have hPriceHeight : ∀ q ∈ List.ofFn a.alpha, Height q H := by
    intro q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact hp i
  have hXBase := RationalTableWriterRAM.emitTablePrefix_spec B
    (a.market.1.agents * a.market.1.agents) S "fe.recovery.x"
    (RationalMatrixRows.flat a.market.1.allocation) hB (by omega) (by simp [RationalMatrixRows.flat])
    (fun q hq => hFields q (hTableHeight q hq)) (fun q hq => hSize q (hTableHeight q hq))
  have hX := spec_with_write_frame ["fe.a"] hXBase (by
    intro x hx
    simp at hx
    subst x
    decide)
  have hP := RationalTableWriterRAM.emitTablePrefix_spec B a.market.1.agents S
    "fe.common.alpha" (List.ofFn a.alpha) hB (by omega) (by simp)
    (fun q hq => hFields q (hPriceHeight q hq)) (fun q hq => hSize q (hPriceHeight q hq))
  have hLoad := CommonPriceInputRAM.program_spec a B H hB hHB hH hDim hLength hWords
  intro σ hInit
  have hInput : σ.InpBounded B := by
    subst σ
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hLength
    · exact (hWords u hu).trans_lt hHB
  unfold programCost
  run_vcg [hLoad, hX, hP]
  all_goals clear hLoad hX hP hXBase
  all_goals simp_all [CommonPriceInputRAM.Data, extent,
    squareArrays, vectorArrays, initEnv, Represents, FieldsAgree, RationalMatrixRows.flat_length,
    words, answer, rationalHZAnswerBits, tableBitWords_flat, vectorBitWords,
    LiteralBitEmitterRAM.bitWords, List.map_append, List.append_assoc]
  have hMatrix : (RationalMatrixRows.flat a.market.1.allocation).take
      (a.market.1.agents * a.market.1.agents) = RationalMatrixRows.flat a.market.1.allocation := by
    rw [← RationalMatrixRows.flat_length, List.take_length]
  have hPriceSize : (List.ofFn a.alpha).length = a.market.1.agents := List.length_ofFn
  have hPrice : (List.ofFn a.alpha).take a.market.1.agents = List.ofFn a.alpha := by
    exact List.take_of_length_le hPriceSize.le
  · rw [hMatrix, hPrice, tableBitWords_flat, vectorBitWords]
    rfl
  all_goals omega

end FairDivision.FE.Hardness.RecoveredHZAnswerRAM
