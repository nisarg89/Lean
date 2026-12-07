import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.ExistingCanonicalEntryProgramParent
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZUniformInputInitCoreRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalTableWriterRAM
import ArithmeticPrograms.Rational.RationalEntryFraming
import Lax109476Proofs.RationalArithmeticBounds

/-!
# The native entry normalizer's actual initialized run

This retains the existing count-one initialization, guarded rational parser,
and rational writer. The proof body is the native initialized run argument.
Only the parser command's exact one-entry all-word counted specification and
its existing pure decoded-height estimate are explicit children. The already
verified initializer and writer are called directly, not postulated again.

Specializing the generic price-parser trace to one entry does not change
its program or malformed-input behavior; the child describes precisely that
specialization without importing unrelated allocation/price-table proofs.
-/

set_option autoImplicit false

namespace FEBlueprint.ExistingCanonicalEntryRunParent

open FairDivision.FE FairDivision.FE.Hardness
open FairDivision.FE.Hardness.LiteralBitEmitterRAM
open FairDivision.Optimization FairDivision.Optimization.FiniteTM2
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds
open Lax759944.BinaryWordEncoding
open ExistingCanonicalEntryProgramParent
open ExistingCanonicalEntryParent (normalized)

abbrev Word := List Bool

private theorem inputWords_eq (bits : Word) : inputWords bits = bitWords bits := rfl

def extent (_ : Word) (name : String) : ℕ :=
  if name = "hz.price.s" ∨ name = "hz.price.n" ∨ name = "hz.price.d" then 1 else 0

structure Children where
  parser : Com
  parser_spec : ∀ (B : ℕ) (bits : Word),
    2 ^ (bits.length + 1) < B → 1 < B →
    Spec B
      (fun σ => Represents "hz.price" (List.replicate 1 0) σ ∧
        σ.vars "hz.price.count" = 1 ∧ σ.inp = bitWords bits ∧
        σ.vars "input.remaining" = (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B)
      parser
      (fun σ τ =>
        (match parseRationalEntryPrefix bits with
        | none => τ.inp = [] ∧ τ.vars "input.remaining" = 0 ∧ τ.vars "input.valid" = 0
        | some (symbols, tail) =>
          Represents "hz.price" [decodeRationalSymbolsDirect symbols] τ ∧
          τ.inp = bitWords tail ∧ τ.vars "input.remaining" = (bitWords tail).length ∧
          τ.vars "input.valid" = 1) ∧ τ.out = σ.out)
      (250 * bits.length + 312)
  decoded_height : ∀ (bits : Word) (symbols : List (Bool ⊕ Bool)) (tail : Word),
    parseRationalEntryPrefix bits = some (symbols, tail) →
    Height (decodeRationalSymbolsDirect symbols) (2 ^ (bits.length + 1))

def finish : Com :=
  .seq (.assign "vec.i" (.lit 0))
    (.seq (RationalTableWriterRAM.loadEntry "hz.price")
      RationalEntryWriterRAM.emitRationalEntry)

def program (children : Children) : Com :=
  .seq (.assign "hz.price.count" (.lit 1))
    (.seq HZAnswerUniformSetupRAM.uniformPriceAndInputInit
      (.seq children.parser
        (.ite (.eq (.var "input.valid") (.lit 1)) finish .skip)))

theorem program_spec (children : Children) (bits : Word) :
    Spec (base bits)
      (fun σ => σ = initEnv (extent bits)
        ((inputWords bits).length :: inputWords bits)) (program children)
      (fun _ τ => τ.out = bitWords (normalized bits)) (cost bits) := by
  let B := base bits
  let L := bitSize (inputWords bits)
  have hLen : bits.length ≤ L := by
    simpa [L, inputWords_eq, bitWords] using
      Lax759944Proofs.Encoding.length_le_bitSize (inputWords bits)
  have hPow : 2 ^ (bits.length + 3) < B := by
    apply Nat.pow_lt_pow_right (by decide)
    simp only [exponentPolynomial, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
    omega
  have hB : 3 < B := by
    have : 4 ≤ 2 ^ (bits.length + 3) := by
      exact (by decide : 4 ≤ 2 ^ 2).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hInput : ∀ u ∈ (inputWords bits).length :: inputWords bits, u < B := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · have := Nat.lt_two_pow_self (n := bits.length)
      simpa [inputWords_eq, bitWords] using
        this.trans (Nat.pow_le_pow_right (by decide) (by omega) |>.trans_lt hPow)
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hu
      cases b <;> simp [bitWord] <;> omega
  intro σ hInit
  let ρ := σ.setVar "hz.price.count" 1
  have hSet : Run B (.assign "hz.price.count" (.lit 1)) σ ρ 2 := by
    exact Run.assign (evalB_lit (by omega))
  obtain ⟨η, hInitParser, hRep, hInp, hRemaining, hValid, hCount, hBounded, hOut⟩ :=
    HZAnswerUniformSetupRAM.uniformPriceAndInputInit_spec B 1 bits (by omega)
      (by omega) ρ ⟨by simp [ρ], by simp [ρ, hInit, initEnv, extent],
      by simp [ρ, hInit, initEnv, extent], by simp [ρ, hInit, initEnv, extent],
      by simp [ρ, hInit, initEnv, inputWords_eq, bitWords],
      by simpa [ρ, hInit, initEnv, Env.InpBounded] using hInput⟩
  obtain ⟨υ, hRead, hParsed, hOutRead⟩ :=
    children.parser_spec B bits
      ((Nat.pow_le_pow_right (by decide) (by omega)).trans_lt hPow) (by omega)
      η ⟨hRep, hCount, hInp, hRemaining, hValid, hBounded⟩
  have hOutZero : υ.out = [] := by
    rw [hOutRead, hOut]
    simp [ρ, hInit, initEnv]
  cases hEntry : parseRationalEntryPrefix bits with
  | none =>
      simp only [hEntry] at hParsed
      have hCond : (Cond.eq (.var "input.valid") (.lit 1)).evalB B υ = some false := by
        simpa [hParsed.2.2] using evalB_condEq
          (evalB_var (B := B) (σ := υ) (x := "input.valid") (by simp [hParsed.2.2]; omega))
          (evalB_lit (by omega))
      have hStop := Run.ite_false (c := finish) hCond (Run.skip (B := B) (σ := υ))
      refine ⟨υ, ?_, ?_⟩
      · exact (hSet.seq (hInitParser.seq (hRead.seq hStop))).mono (K':=cost bits)
          (by simp only [cost,Cond.size,Expr.size];omega)
      · change υ.out = bitWords (normalized bits)
        simp [normalized, hEntry, hOutZero, bitWords]
  | some entry =>
      rcases entry with ⟨symbols, tail⟩
      let q := decodeRationalSymbolsDirect symbols
      simp only [hEntry] at hParsed
      have hQ : Represents "hz.price" [q] υ := by simpa [q] using hParsed.1
      have hHeight : Height q (2 ^ (bits.length + 1)) :=
        children.decoded_height bits symbols tail hEntry
      have hNum : 2 * q.num.natAbs + 1 < B := by
        have hSmall : 2 * 2 ^ (bits.length + 1) + 1 < 2 ^ (bits.length + 3) := by
          have hPower : 2 ^ (bits.length + 3) = 4 * 2 ^ (bits.length + 1) := by
            rw [show bits.length + 3 = (bits.length + 1) + 2 by omega, pow_add]
            simp only [show (2 : ℕ) ^ 2 = 4 by decide, Nat.mul_comm]
          rw [hPower]
          have : 0 < 2 ^ (bits.length + 1) := by positivity
          omega
        exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hHeight.1) 1).trans_lt
          (hSmall.trans hPow)
      have hDen : q.den < B := hHeight.2.trans_lt
        ((Nat.pow_le_pow_right (by decide) (by omega)).trans_lt hPow)
      let θ := υ.setVar "vec.i" 0
      have hIndex : Run B (.assign "vec.i" (.lit 0)) υ θ 2 :=
        Run.assign (evalB_lit (by omega))
      obtain ⟨κ, hLoad, hS, hN, hD, _, _, hOutLoad⟩ :=
        RationalTableWriterRAM.loadEntry_spec B "hz.price" [q] 0
          (by simp) (by omega) (by omega) (by simp; omega) (by simpa using hDen)
          θ ⟨by simpa [θ, Represents] using hQ, by simp [θ]⟩
      obtain ⟨τ, hEmit, hOutEmit⟩ :=
        RationalEntryWriterRAM.emitRationalEntry_spec B q (by omega) hNum hDen
          κ ⟨by simpa using hS, by simpa using hN, by simpa using hD⟩
      have hCond : (Cond.eq (.var "input.valid") (.lit 1)).evalB B υ = some true := by
        simpa [hParsed.2.2.2] using evalB_condEq
          (evalB_var (B := B) (σ := υ) (x := "input.valid")
            (by rw [hParsed.2.2.2]; omega))
          (evalB_lit (B := B) (σ := υ) (n := 1) (by omega))
      have hSizeN : (Equiv.intEquivNat q.num).size ≤ bits.length + 4 := by
        apply Nat.size_le.2
        have hCode : Equiv.intEquivNat q.num ≤ 2 * 2 ^ (bits.length + 1) :=
          (intEquivNat_le_twice_natAbs q.num).trans (Nat.mul_le_mul_left 2 hHeight.1)
        have hPower : 2 ^ (bits.length + 4) = 8 * 2 ^ (bits.length + 1) := by
          rw [show bits.length + 4 = (bits.length + 1) + 3 by omega, pow_add]
          simp only [show (2 : ℕ) ^ 3 = 8 by decide, Nat.mul_comm]
        rw [hPower]
        have : 0 < 2 ^ (bits.length + 1) := by positivity
        omega
      have hSizeD : q.den.size ≤ bits.length + 2 :=
        Nat.size_le.2 (hHeight.2.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
      have hFinish := Run.ite_true (d := .skip) hCond
        (hIndex.seq (hLoad.seq hEmit))
      refine ⟨τ, (hSet.seq (hInitParser.seq (hRead.seq hFinish))).mono (K':=cost bits)
        (by simp only [cost,Cond.size,Expr.size];omega), ?_⟩
      change τ.out = bitWords (normalized bits)
      rw [hOutEmit, hOutLoad]
      simp [θ, hOutZero, normalized, hEntry, q]

/-- Supplies exactly the already checked compiler/FP parent's child. -/
noncomputable def programChildren (children : Children) :
    ExistingCanonicalEntryProgramParent.Children where
  program := program children
  extent := extent
  counted_run := program_spec children

noncomputable def entryChildren (children : Children) : ExistingCanonicalEntryParent.Children :=
  ExistingCanonicalEntryProgramParent.entryChildren (programChildren children)

end FEBlueprint.ExistingCanonicalEntryRunParent

#print axioms FEBlueprint.ExistingCanonicalEntryRunParent.program_spec
#print axioms FEBlueprint.ExistingCanonicalEntryRunParent.entryChildren
