import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedCanonicalSourceValuationReaderRAM
import Algorithms.Complexity.BooleanCircuits.HardnessBooleanBitIOCoreTM2
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawGridDirectStreamWordBound
import ArithmeticPrograms.Machines.PolynomialBaseProgramTM2
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalMatrixRows
import ArithmeticPrograms.Machines.TM2HeterogeneousComposition
import Lax109476Proofs.RamWriteVector
import Lax109476Proofs.RamReadMatrix
import Mathlib.Tactic

/-!
# Canonical public rational square to ordinary reduced-rational words

One initialized reader consumes the literal `rationalInstanceBits` source,
including both public dimension fields, and stores its exact canonical
rational entries. The existing rational-vector writer emits the dimension
followed by the reduced row-major table. Arbitrary rational entries and the
empty square are included. No supplied parser, height, or runtime premise is
needed; every guard follows from the actual input's binary length.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.CanonicalRationalSourceReaderTM2

open LiteralBitEmitterRAM BooleanPairFrameTM2
open Lax759944.BinaryWordEncoding Lax109476.RationalEncoding Lax109476Proofs.WordDecoding
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.Optimization.FiniteTM2
open FairDivision.Optimization.PolytimeDomainTransport
open FairDivision.Optimization.TM2HeterogeneousComposition
open Polynomial

structure Input where
  n : ℕ
  values : Fin n → Fin n → ℚ

def inputBits (a : Input) : List Bool := FairDivision.FE.rationalInstanceBits a.values

def inputWords (a : Input) : List ℕ := bitWords (inputBits a)

def outputWords (a : Input) : List ℕ := a.n :: encodeRows a.values

def extent (a : Input) (name : String) : ℕ :=
  if name = "fe.v.s" ∨ name = "fe.v.n" ∨ name = "fe.v.d" then a.n * a.n else 0

def program : Com :=
  .seq ExpandedCanonicalSourceValuationReaderRAM.readCanonicalSourceValuations
    (.seq (.write (.var "fe.n"))
      (.seq (.assign "output.count" (.var "raw.entryCount"))
        (Lax109476Proofs.RamWriteVector.writePrefix "fe.v")))

def readerCost (a : Input) : ℕ :=
  let n := a.n
  (((1 + FairDivision.FE.SpernerRawGridDimensionHeadersRAM.headerCost n + 2 +
      FairDivision.FE.SpernerRawGridDimensionHeadersRAM.headerCost n + 2) +
      (24 * n.size + 100) + 4) + (33 * (n * n) + 18) +
      ((136 * (FairDivision.FE.rationalTableBits a.values).length + 143) * (n * n) + 6))

def programCost (a : Input) : ℕ := readerCost a + 35 * (a.n * a.n) + 10

noncomputable def exponentPolynomial : Polynomial ℕ := 8 * (X + 1) + 100

noncomputable def instructionPolynomial : Polynomial ℕ := 10000 * (X + 1) ^ 3

noncomputable def wordBase (a : Input) : ℕ :=
  FairDivision.FE.PolynomialBaseProgramTM2.base exponentPolynomial (inputWords a)

def entryHeight (a : Input) : ℕ := 2 ^ (bitSize (inputWords a) + 1)

/-- The literal table pays for all entries and hence its square dimension. -/
theorem source_components (a : Input) :
    a.n ≤ bitSize (inputWords a) ∧ a.n * a.n ≤ bitSize (inputWords a) ∧
    (inputBits a).length ≤ bitSize (inputWords a) ∧
    (FairDivision.FE.rationalTableBits a.values).length ≤ bitSize (inputWords a) := by
  have hWordLen := Lax759944Proofs.Encoding.length_le_bitSize (inputWords a)
  have hCount := SpernerRawGridDirectStreamWordBound.table_count_le_bits a.values
  have hTable : (FairDivision.FE.rationalTableBits a.values).length ≤ (inputBits a).length := by
    simp [inputBits, FairDivision.FE.rationalInstanceBits, List.length_append]
    omega
  have hN : a.n ≤ a.n * a.n := Nat.le_mul_self a.n
  have hL : (inputBits a).length ≤ bitSize (inputWords a) := by
    simpa [inputWords, bitWords] using hWordLen
  exact ⟨hN.trans (hCount.trans (hTable.trans hL)),
    hCount.trans (hTable.trans hL), hL, hTable.trans hL⟩

/-- Every stored reduced-rational field has a linear number of binary bits. -/
theorem entry_height (a : Input) :
    ∀ q ∈ FairDivision.FE.rationalTableEntries a.values, Height q (entryHeight a) := by
  intro q hq
  rw [FairDivision.FE.rationalTableEntries_eq_ofFn] at hq
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
  let i := (finProdFinEquiv.symm j).1
  let g := (finProdFinEquiv.symm j).2
  change Height (a.values i g) (entryHeight a)
  have hSingle : Nat.size (a.values i g).num.natAbs + Nat.size (a.values i g).den ≤
      FairDivision.FE.rationalTableInputBits a.values := by
    unfold FairDivision.FE.rationalTableInputBits
    exact Finset.single_le_sum
      (f := fun p : Fin a.n × Fin a.n =>
        (a.values p.1 p.2).num.natAbs.size + (a.values p.1 p.2).den.size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, g))
  have hTable : FairDivision.FE.rationalTableInputBits a.values ≤ (inputBits a).length :=
    FairDivision.FE.rationalTableInputBits_le_instanceBits_length a.values
  have hL := (source_components a).2.2.1
  have hN : Nat.size (a.values i g).num.natAbs ≤ bitSize (inputWords a) := by omega
  have hD : Nat.size (a.values i g).den ≤ bitSize (inputWords a) := by omega
  constructor
  · exact (Nat.lt_size_self _).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  · exact (Nat.lt_size_self _).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))

/-- All reader guards and writer height guards are derived from the same
literal tape; the bound's value is exponential but its binary width is linear. -/
theorem numeric (a : Input) :
    let B := wordBase a
    let L := bitSize (inputWords a)
    3 < B ∧ entryHeight a < B ∧ a.n < B ∧ a.n * a.n < B ∧
    (inputBits a).length < B ∧ a.n.size < B ∧
    2 * a.n.size + 1 < B ∧ 2 * (2 * a.n.size + 1) < B ∧
    (FairDivision.FE.rationalTableBits a.values).length < B ∧
    2 ^ (a.n.size + 1) < B ∧
    2 ^ ((FairDivision.FE.rationalTableBits a.values).length + 1) < B ∧
    (∀ u ∈ (inputWords a).length :: inputWords a, u < B) := by
  dsimp only
  let L := bitSize (inputWords a)
  let B := wordBase a
  have h := source_components a
  have hSize : a.n.size ≤ L :=
    (Lax109476Proofs.RationalSizeBounds.size_le_self a.n).trans h.1
  have hExponent : exponentPolynomial.eval L = 8 * (L + 1) + 100 := by
    simp [exponentPolynomial]
  have hSmall (z : ℕ) (hz : z ≤ 8 * (L + 1) + 20) : z < B := by
    apply (Nat.lt_size_self z).trans_le
    apply Nat.pow_le_pow_right (by decide)
    have hs := Lax109476Proofs.RationalSizeBounds.size_le_self z
    change Nat.size z ≤ exponentPolynomial.eval L
    rw [hExponent]
    omega
  have hPow (k : ℕ) (hk : k ≤ L + 2) : 2 ^ k < B := by
    apply Nat.pow_lt_pow_right (by decide)
    change k < exponentPolynomial.eval L
    rw [hExponent]
    omega
  have hEntry : entryHeight a < B := hPow (L + 1) (by omega)
  refine ⟨hSmall 3 (by omega), hEntry,
    hSmall _ (by omega), hSmall _ (by omega), hSmall _ (by omega),
    hSmall _ (by omega), hSmall _ (by omega), hSmall _ (by omega),
    hSmall _ (by omega), hPow _ (by omega), hPow _ (by omega), ?_⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · apply hSmall
    simpa [inputWords, bitWords] using h.2.2.1.trans (by omega)
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hu
    cases b <;> apply hSmall <;> simp [bitWord] <;> omega

set_option maxHeartbeats 800000 in
/-- Complete actual zero-memory source reader and canonical vector writer. -/
theorem program_spec (a : Input) :
    Spec (wordBase a)
      (fun σ => σ = initEnv (extent a) ((inputWords a).length :: inputWords a))
      program (fun _ τ => τ.out = outputWords a) (programCost a) := by
  obtain ⟨h3, hM, hn, hCount, hBody, hWidth, hHeader, hHeaders,
    hTable, hNpow, hTablePow, hInput⟩ := numeric a
  let B := wordBase a
  intro σ hInit
  obtain ⟨υ, hRead, hRep, hN, _, hEntries, _, _, _, _, hOυ, _⟩ :=
    (ExpandedCanonicalSourceValuationReaderRAM.readCanonicalSourceValuations_spec B a.values
      hNpow (by omega) hn hBody hWidth hHeader hHeaders hCount hTable hTablePow) σ
      ⟨by simp [hInit, initEnv, extent], by simp [hInit, initEnv, extent],
        by simp [hInit, initEnv, extent], (by simp [hInit, initEnv, inputWords, inputBits, bitWords]),
        by rw [hInit]; exact hInput⟩
  let ρ : Env := { υ with out := υ.out ++ [a.n] }
  have hEmitN : Run B (.write (.var "fe.n")) υ ρ 2 := by
    simpa only [ρ, hN, Expr.size] using Run.write
      (evalB_var (B := B) (σ := υ) (x := "fe.n") (hN ▸ hn))
  let η := ρ.setVar "output.count" (a.n * a.n)
  have hRawCount : ρ.vars "raw.entryCount" = a.n * a.n := hEntries
  have hSet : Run B (.assign "output.count" (.var "raw.entryCount")) ρ η 2 := by
    simpa only [η, hRawCount, Expr.size] using Run.assign
      (evalB_var (B := B) (σ := ρ) (x := "raw.entryCount") (hRawCount ▸ hCount))
  have hRepη : Represents "fe.v" (FairDivision.FE.rationalTableEntries a.values) η := by
    simpa [η, ρ, Represents] using hRep
  obtain ⟨τ, hWrite, hOut⟩ :=
    (Lax109476Proofs.RamWriteVector.writePrefix_spec B (entryHeight a) (a.n * a.n)
      "fe.v" (FairDivision.FE.rationalTableEntries a.values) (by omega) hM hCount
      (by simp [FairDivision.FE.rationalTableEntries_length]) (entry_height a)) η
      ⟨hRepη, by simp [η]⟩
  refine ⟨τ, ?_, ?_⟩
  · convert hRead.seq (hEmitN.seq (hSet.seq hWrite)) using 1 <;>
      simp only [program, programCost, readerCost] <;> omega
  · change τ.out = outputWords a
    rw [hOut]
    simp only [η, ρ, Env.setVar, hOυ, hInit, initEnv, List.nil_append]
    rw [List.take_of_length_le (by simp [FairDivision.FE.rationalTableEntries_length])]
    have hEncode := congrArg (List.flatMap encodeRational) (RationalMatrixRows.flat_eq_flatten a.values).symm
    rw [SpernerRawRationalTableFlatten.rationalTableEntries_eq_flatten, hEncode,
      RationalMatrixRows.flat_encodeRows]
    rfl

theorem cost_le (a : Input) :
    programCost a ≤ instructionPolynomial.eval (bitSize (inputWords a)) := by
  have h := source_components a
  have hs := (Lax109476Proofs.RationalSizeBounds.size_le_self a.n).trans h.1
  have hProduct := Nat.mul_le_mul h.2.2.2 h.2.1
  simp only [programCost, readerCost, instructionPolynomial,
    FairDivision.FE.SpernerRawGridDimensionHeadersRAM.headerCost,
    eval_mul, eval_ofNat, eval_pow, eval_add, eval_X, eval_one]
  nlinarith

/-- Finite numeric-input endpoint; no promise on the rational signs or values. -/
theorem numeric_finitePolytime :
    FinitePolytime (fun a => encode (inputWords a))
      (fun a => encode (outputWords a)) (id : Input → Input) := by
  apply FairDivision.FE.PolynomialBaseProgramTM2.finitePolytime_of_spec
    inputWords outputWords (id : Input → Input) program extent
    exponentPolynomial instructionPolynomial programCost
  · intro a
    simp [exponentPolynomial]
  · exact program_spec
  · intro a
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hInput⟩ := numeric a
    exact hInput
  · exact cost_le

/-- The requested public input endpoint: the ordinary canonical Boolean
valuation file is read directly and outputs n followed by reduced rationals. -/
theorem finitePolytime :
    FinitePolytime inputBits (fun a => encode (outputWords a)) (id : Input → Input) := by
  simpa [inputWords, Function.comp_def, id] using finite_comp
    (encode_bits_finitePolytime inputBits) numeric_finitePolytime

end FairDivision.FE.Hardness.CanonicalRationalSourceReaderTM2
