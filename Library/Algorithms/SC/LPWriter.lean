import Algorithms.SC.FP
import ArithmeticPrograms.LinearProgramming.OptimalPrimalWordFP
import ArithmeticPrograms.LinearProgramming.UniformLaxSolverFP
import ArithmeticPrograms.Rational.RationalWordOrderFP
import Lax109476Proofs.Certificates
import Algorithms.SC.InverseFrame

/-! Uniform rational LP construction and exact primal extraction.
The functions are total. The optimality guarantees require a correctly written
feasible bounded LP. Dimensions are unary-bounded, coefficients are binary. -/
noncomputable section
namespace SantaClaus
open Complexity Complexity.Tactic.PolyTime FairDivision.Optimization
open UniformLaxProgramFP RationalWordOpsFP
open Lax109476.RationalCertificates Lax109476.RationalEncoding
open Lax109476.LinearProgram

structure LPWriter where
  rows : Word → ℕ
  cols : Word → ℕ
  A : Word → Word
  b : Word → Word
  c : Word → Word
  rows_fp : UnaryFn rows
  cols_fp : UnaryFn cols
  A_fp : A ∈ FP
  b_fp : b ∈ FP
  c_fp : c ∈ FP

variable (W : LPWriter) {m n : ℕ}

def LPWriter.Represents (z : Word) (P : Lax109476.LinearProgram.Program ℚ m n) : Prop :=
  W.rows z = m ∧ W.cols z = n ∧
  (∀ i : Fin m, ∀ j : Fin n, W.A (child (child z i) j) = rat (P.A i j)) ∧
  (∀ i : Fin m, W.b (child z i) = rat (P.b i)) ∧
  (∀ j : Fin n, W.c (child z j) = rat (P.c j))

def LPWriter.reply : Word → Word := UniformLaxSolverFP.run ∘ table W.rows W.cols W.A W.b W.c
def LPWriter.coord (f : Word → ℕ) : Word → Word := OptimalPrimalWordFP.read f W.reply
def LPWriter.primal : Word → Word :=
  emit W.cols (OptimalPrimalWordFP.read (fun u => (pairSnd u).length) (W.reply ∘ pairFst))

private theorem rationalFields_spelling (q : ℚ) :
    rationalFields (ratBits q) =
      binaryField (natBits (if q.num < 0 then 1 else 0)) ++
      binaryField (natBits q.num.natAbs) ++ binaryField (natBits q.den) := by
  let s := decide (q < 0)
  let b := natBits q.num.natAbs
  let c := natBits q.den
  have h0 : fieldAt (ratBits q) 0 = [s] := fieldAt_pack [[s], b, c] 0 (by simp)
  have h1 : fieldAt (ratBits q) 1 = b := fieldAt_pack [[s], b, c] 1 (by simp)
  have h2 : fieldAt (ratBits q) 2 = c := fieldAt_pack [[s], b, c] 2 (by simp)
  have hs : q.num < 0 ↔ q < 0 := by rw [← not_le, Rat.num_nonneg, not_le]
  rw [rationalFields, h0, h1, h2]
  by_cases h : q < 0
  · rw [ite_eq_left (hs.mpr h)]
    have he : s = true := decide_eq_true h
    rw [he]
    rfl
  · rw [ite_eq_right (mt hs.mp h)]
    have he : s = false := decide_eq_false h
    rw [he]
    rfl

theorem binaryField_bits (n : ℕ) : binaryField (natBits n) = chunk [n] := by
  have hb (b : Bool) :
      BooleanWordCodecsTM2.symbolBits
        (if b then Lax759944.BinaryWordEncoding.Symbol.one else .zero) = symbolDigit b := by
    cases b <;> rfl
  simp only [chunk, BooleanWordCodecsTM2.encodeSymbols, Lax759944.BinaryWordEncoding.encode,
    Lax759944.BinaryWordEncoding.encodeNat, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.flatMap_map, Function.comp_def, hb]
  rfl

theorem rationalFields_ratBits (q : ℚ) : rationalFields (ratBits q) = rat q := by
  rw [rationalFields_spelling, binaryField_bits, binaryField_bits, binaryField_bits]
  simp [chunk, rat, block, encodeRational, BooleanWordCodecsTM2.encodeSymbols,
    Lax759944.BinaryWordEncoding.encode, List.flatMap_append, List.append_assoc]

theorem recoverRat_rat (q : ℚ) : recoverRat (rat q) = ratBits q := by
  rw [← rationalFields_ratBits, recoverRat_rationalFields]

theorem LPWriter.table_exact {z : Word} {P : Lax109476.LinearProgram.Program ℚ m n}
    (h : W.Represents z P) : table W.rows W.cols W.A W.b W.c z = chunk (encodeProgram P) := by
  exact table_agrees _ _ _ _ _ z P h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem LPWriter.table_fp :
    table W.rows W.cols W.A W.b W.c ∈ FP := by
  exact UniformLaxProgramFP.table_fp W.rows_fp W.cols_fp W.A_fp W.b_fp W.c_fp

theorem LPWriter.reply_fp : W.reply ∈ FP := by
  exact mem_FP_comp W.table_fp UniformLaxSolverFP.run_fp

theorem LPWriter.coord_fp {f : Word → ℕ} (hf : UnaryFn f) : W.coord f ∈ FP := by
  exact OptimalPrimalWordFP.read_fp hf W.reply_fp

theorem LPWriter.primal_fp : W.primal ∈ FP := by
  exact emit_fp W.cols_fp
    (OptimalPrimalWordFP.read_fp UnaryFn.index (mem_FP_comp Cobham.fstBlock_mem_FP W.reply_fp))

theorem LPWriter.primal_runs :
    ∃ (M : Machine) (C d : ℕ), ∀ z : Word,
      Runs M z (W.primal z) ((C : ℝ) * (z.length + 1 : ℝ) ^ d) := by
  exact runs_of_fp W.primal_fp

theorem LPWriter.test_fp {f : Word → ℕ} {v : Word → Word} (hf : UnaryFn f) (hv : v ∈ FP) :
    FPPred (fun z => RationalWordOrderFP.le (v z) (W.coord f z)) := by
  exact RationalWordOrderFP.le_pred hv (W.coord_fp hf)

variable {z : Word} {P : Lax109476.LinearProgram.Program ℚ m n}

theorem LPWriter.primal_exact (h : W.Represents z P) {x : Fin n → ℚ} {dual : Fin m → ℚ}
    (he : Lax109476Proofs.RamUniformSolver.solve (encodeProgram P) =
      encodeCertificate (.optimal x dual)) :
    W.primal z = chunk (encodeVector x) ∧
      ∀ f : Word → ℕ, ∀ j : Fin n, f z = j.val → W.coord f z = rat (x j) := by
  have hr : W.reply z = chunk (encodeCertificate (.optimal x dual)) := by
    rw [LPWriter.reply, Function.comp_apply, W.table_exact h, chunk, UniformLaxSolverFP.run_exact, he]
    rfl
  constructor
  · apply OptimalPrimalWordFP.emit_vector _ _ _ x h.2.1
    intro i
    exact OptimalPrimalWordFP.read_correct x dual i _ _ _ (by simp [child])
      (by simpa [child] using hr)
  · intro f j hj
    exact OptimalPrimalWordFP.read_correct x dual j f W.reply z hj hr

theorem LPWriter.primal_optimal (h : W.Represents z P)
    (hf : IsFeasible (toReal P)) (hb : IsBoundedAbove (toReal P)) :
    ∃ x, W.primal z = chunk (encodeVector x) ∧ IsPrimalOptimal (toReal P) (realVector x) ∧
      ∀ f : Word → ℕ, ∀ j : Fin n, f z = j.val → W.coord f z = rat (x j) := by
  obtain ⟨cert, hw, hv⟩ := Lax109476Proofs.RamUniformSolver.correct m n P
  have hc := Lax109476Proofs.Certificates.certificate_soundness m n P cert hv
  cases cert with
  | optimal x dual =>
    obtain ⟨hp, he⟩ := W.primal_exact h hw
    exact ⟨x, hp, hc, he⟩
  | infeasible y => exact False.elim (hc hf)
  | unbounded x d => exact False.elim (hc.2 hb)

end SantaClaus
