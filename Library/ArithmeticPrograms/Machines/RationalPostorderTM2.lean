import ArithmeticPrograms.Rational.RationalPostorderInputRAM
import ArithmeticPrograms.Machines.PolynomialBaseProgramTM2
import Lax109476Proofs.RationalSizeBounds
import Lax109476Proofs.WordSolverSize
import Lax759944Proofs.Encoding

/-!
# Actual finite polynomial machine for literal rational expression trees

The word/running-time bounds follow from the literal six-word source.
If its binary length is L, there are at most L expression occurrences and
every literal has height below 2^(L+1). Every intermediate reduced rational
therefore has at most (L+2)*L+1 bits. The same fixed RAM program runs at a
fourth-degree word exponent and instruction bound. No interpreter, runtime,
or source-domain validity premise is supplied by an application.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalPostorderRAM

open RationalPostorderExpressions
open Lax109476Proofs.RationalArithmeticBounds Lax109476Proofs.RationalSizeBounds
open Lax759944.BinaryWordEncoding Polynomial
open FairDivision.Optimization.FiniteTM2

private theorem literals_of_instructions (e : Tree) (start H : ℕ)
    (h : ∀ op ∈ e.instructions start, ∀ q, op=Instruction.literal q → Height q H) :
    e.LiteralsBounded H := by
  induction e generalizing start with
  | literal q => exact h (.literal q) (by simp [RationalPostorderExpressions.Expr.instructions]) q rfl
  | «variable» j => trivial
  | neg e ih =>
      exact ih start (fun op hop q he=>h op (List.mem_append_left _ hop) q he)
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
      refine ⟨iha start ?_,ihb (start+a.size) ?_⟩
      · intro op hop q he
        exact h op (List.mem_append_left _ (List.mem_append_left _ hop)) q he
      · intro op hop q he
        exact h op (List.mem_append_left _ (List.mem_append_right _ hop)) q he

def inputHeight (a : TreeInput) : ℕ := 2^(bitSize (words a)+1)
def intermediateHeight (a : TreeInput) : ℕ := heightBase (inputHeight a)^a.1.size

noncomputable def exponentPolynomial : Polynomial ℕ := C 100*(X+1)^4

noncomputable def instructionPolynomial : Polynomial ℕ := C 10000*(X+1)^4

noncomputable def wordBase (a : TreeInput) : ℕ := FairDivision.FE.PolynomialBaseProgramTM2.base exponentPolynomial (words a)

private theorem power_le_quartic (L k : ℕ) (hk : k ≤ 4) :
    (L+1)^k ≤ (L+1)^4 :=
  Nat.pow_le_pow_right (Nat.succ_pos L) hk

theorem input_numeric (a : TreeInput) :
    a.1.size ≤ bitSize (words a) ∧
      (words a).length ≤ bitSize (words a) ∧
      (∀ w ∈ words a, w < 2^bitSize (words a)) ∧
      a.1.LiteralsBounded (inputHeight a) := by
  have hLen:=Lax759944Proofs.Encoding.length_le_bitSize (words a)
  have hSize : a.1.size ≤ (words a).length:=by
    simp [words,RationalPostorderExpressions.Expr.inputWords,inputWords,code_length]
    omega
  have hWord : ∀ w ∈ words a, w < 2^bitSize (words a):=by
    intro w hw
    exact (Nat.lt_size_self w).trans_le
      (Nat.pow_le_pow_right (by decide) (Lax109476Proofs.WordSolverSize.member_size_le hw))
  refine ⟨hSize.trans hLen,hLen,hWord,?_⟩
  apply literals_of_instructions a.1 0
  intro op hop q he
  have hRecord : ∀ w ∈ op.words, w ∈ words a:=by
    intro w hw
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨op,hop,hw⟩
  have hn:=hWord q.num.natAbs (hRecord _ (by simp [he,Instruction.words,Lax109476.RationalEncoding.encodeRational]))
  have hd:=hWord q.den (hRecord _ (by simp [he,Instruction.words,Lax109476.RationalEncoding.encodeRational]))
  exact ⟨hn.le.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    hd.le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

/-- The exact intermediate envelope is itself a power of two with a
quadratic source-length exponent. -/
theorem intermediateHeight_eq (a : TreeInput) :
    intermediateHeight a=2^((bitSize (words a)+2)*a.1.size) := by
  have hH : 1 ≤ inputHeight a := Nat.one_le_pow _ 2 (by decide)
  have hBase : heightBase (inputHeight a) = 2^(bitSize (words a)+2) := by
    calc
      heightBase (inputHeight a) = 2*2^(bitSize (words a)+1) := by
        rw [heightBase,max_eq_left hH,inputHeight]
      _ = 2^((bitSize (words a)+1)+1) := by
        simpa only [Nat.mul_comm] using
          (pow_succ (2 : ℕ) (bitSize (words a)+1)).symm
      _ = 2^(bitSize (words a)+2) := rfl
  rw [intermediateHeight,hBase,← pow_mul]

theorem intermediateHeight_size (a : TreeInput) :
    (intermediateHeight a).size ≤ (bitSize (words a)+2)*bitSize (words a)+1 := by
  rw [intermediateHeight_eq,Nat.size_pow]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (input_numeric a).1) 1

/-- Every literal read, loop index, basis increment, and actual rational
arithmetic guard follows from the original encoded expression length. -/
theorem wordBase_numeric (a : TreeInput) :
    2*(intermediateHeight a)^2+3 < wordBase a ∧
      6*a.1.size+6 < wordBase a ∧
      (∀ w ∈ words a, w+1 < wordBase a) := by
  let L:=bitSize (words a)
  have hN : a.1.size ≤ L := (input_numeric a).1
  have hM : 1 ≤ intermediateHeight a := by
    rw [intermediateHeight_eq]
    exact Nat.one_le_pow _ 2 (by decide)
  have hSquare := power_le_quartic L 2 (by decide)
  have hLinear : L+1 ≤ (L+1)^4 := by
    simpa only [pow_one] using power_le_quartic L 1 (by decide)
  have hQuartic : 1 ≤ (L+1)^4 := Nat.one_le_pow 4 (L+1) (by omega)
  have hProduct := Nat.mul_le_mul_left (L+2) hN
  have hExponent : 2*(L+2)*a.1.size+4 ≤ 100*(L+1)^4 := by
    calc
      2*(L+2)*a.1.size+4 ≤ 4*(L+1)^2 := by nlinarith only [hProduct]
      _ ≤ 4*(L+1)^4 := Nat.mul_le_mul_left 4 hSquare
      _ ≤ 100*(L+1)^4 := Nat.mul_le_mul_right _ (by decide : 4 ≤ 100)
  have hNExponent : 6*a.1.size+6 ≤ 100*(L+1)^4 := by
    calc
      6*a.1.size+6 ≤ 6*(L+1) := by omega
      _ ≤ 6*(L+1)^4 := Nat.mul_le_mul_left 6 hLinear
      _ ≤ 100*(L+1)^4 := Nat.mul_le_mul_right _ (by decide : 6 ≤ 100)
  have hLExponent : L+1 < 100*(L+1)^4 := by omega
  refine ⟨?_,?_,?_⟩
  · calc
      2*(intermediateHeight a)^2+3 < 16*(intermediateHeight a)^2:=by nlinarith
      _ = 2^(2*(L+2)*a.1.size+4) := by
        calc
          16*(intermediateHeight a)^2 =
              (2 : ℕ)^4 * ((2 : ℕ)^((L+2)*a.1.size))^2 := by
            rw [intermediateHeight_eq]
            rfl
          _ = 2^(4+((L+2)*a.1.size)*2) := by
            calc
              (2 : ℕ)^4 * ((2 : ℕ)^((L+2)*a.1.size))^2 =
                  (2 : ℕ)^4 * (2 : ℕ)^(((L+2)*a.1.size)*2) :=
                congrArg (fun z : ℕ => (2 : ℕ)^4*z)
                  (pow_mul (2 : ℕ) ((L+2)*a.1.size) 2).symm
              _ = 2^(4+((L+2)*a.1.size)*2) :=
                (pow_add (2 : ℕ) 4 (((L+2)*a.1.size)*2)).symm
          _ = 2^(2*(L+2)*a.1.size+4) := by congr 1; ring
      _ ≤ wordBase a:=by
        unfold wordBase FairDivision.FE.PolynomialBaseProgramTM2.base exponentPolynomial
        simpa [L] using Nat.pow_le_pow_right (by decide) hExponent
  · exact (Nat.lt_two_pow_self (n:=6*a.1.size+6)).trans_le (by
      unfold wordBase FairDivision.FE.PolynomialBaseProgramTM2.base exponentPolynomial
      simpa [L] using Nat.pow_le_pow_right (by decide) hNExponent)
  · intro w hw
    have hW : w+1 ≤ 2^L :=
      Nat.succ_le_of_lt ((input_numeric a).2.2.1 w hw)
    exact hW.trans_lt (by
      unfold wordBase FairDivision.FE.PolynomialBaseProgramTM2.base exponentPolynomial
      simpa [L] using Nat.pow_lt_pow_right (by decide : 1<2) (by omega : L<100*(L+1)^4))

theorem cost_le_polynomial (a : TreeInput) :
    cost a.1.size (intermediateHeight a)+12*(words a).length+100 ≤
      instructionPolynomial.eval (bitSize (words a)) := by
  let L := bitSize (words a)
  have hN : a.1.size ≤ L+1 := (input_numeric a).1.trans (Nat.le_succ L)
  have hLength : (words a).length ≤ L+1 :=
    (input_numeric a).2.1.trans (Nat.le_succ L)
  have hM : (intermediateHeight a).size ≤ (L+1)^2 := by
    have h := intermediateHeight_size a
    change (intermediateHeight a).size ≤ (L+2)*L+1 at h
    nlinarith only [h]
  have hProduct :
      (200*(intermediateHeight a).size+1500)*a.1.size ≤
        (200*(L+1)^2+1500)*(L+1) :=
    Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 200 hM) 1500) hN
  have hCube := Nat.mul_le_mul_left 200 (power_le_quartic L 3 (by decide))
  have hLinear : 1512*(L+1) ≤ 1512*(L+1)^4 := by
    simpa only [pow_one] using
      Nat.mul_le_mul_left 1512 (power_le_quartic L 1 (by decide))
  have hConstant : 300 ≤ 300*(L+1)^4 := by
    exact Nat.mul_le_mul_left 300 (Nat.one_le_pow 4 (L+1) (by omega))
  have hFirst :
      cost a.1.size (intermediateHeight a)+12*(words a).length+100 ≤
        200*(L+1)^3+1512*(L+1)+300 := by
    unfold cost
    nlinarith only [hProduct, hLength]
  have hLast : 200*(L+1)^3+1512*(L+1)+300 ≤ 10000*(L+1)^4 := by
    calc
      200*(L+1)^3+1512*(L+1)+300 ≤
          200*(L+1)^4+1512*(L+1)^4+300*(L+1)^4 :=
        Nat.add_le_add (Nat.add_le_add hCube hLinear) hConstant
      _ = 2012*(L+1)^4 := by ring
      _ ≤ 10000*(L+1)^4 :=
        Nat.mul_le_mul_right _ (by decide : 2012 ≤ 10000)
  simpa only [instructionPolynomial, eval_mul, eval_C, eval_pow,
    eval_add, eval_X, eval_one, L] using hFirst.trans hLast

/-- The fixed actual numerical evaluator, with its complete finite alphabet
witness, is polynomial on all literal expression trees and basis choices. -/
theorem finitePolytime :
    FinitePolytime (fun a : TreeInput => encode (words a))
      (fun q : ℚ => encode (Lax109476.RationalEncoding.encodeRational q))
      (fun a : TreeInput => a.1.eval a.2) := by
  apply FairDivision.FE.PolynomialBaseProgramTM2.finitePolytime_of_spec
    words Lax109476.RationalEncoding.encodeRational (fun a : TreeInput=>a.1.eval a.2)
    program extent exponentPolynomial instructionPolynomial
    (fun a=>cost a.1.size (intermediateHeight a)+12*(words a).length+100)
  · intro a
    simp only [exponentPolynomial, eval_mul, eval_C, eval_pow,
      eval_add, eval_X, eval_one]
    exact Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos _) _)
  · intro a
    obtain ⟨hArithmetic,hCount,hWords⟩:=wordBase_numeric a
    exact program_spec (wordBase a) (inputHeight a) a hArithmetic
      (Nat.one_le_pow _ 2 (by decide)) hCount hWords (input_numeric a).2.2.2
  · intro a w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · have hLength:=(input_numeric a).2.1
      have hEx : (words a).length < wordBase a:=by
        apply (Nat.lt_two_pow_self (n:=(words a).length)).trans_le
        apply Nat.pow_le_pow_right (by decide)
        have hLinear : bitSize (words a)+1 ≤ (bitSize (words a)+1)^4 := by
          simpa only [pow_one] using
            power_le_quartic (bitSize (words a)) 1 (by decide)
        simp only [exponentPolynomial, eval_mul, eval_C, eval_pow,
          eval_add, eval_X, eval_one]
        omega
      exact hEx
    · exact Nat.lt_of_succ_lt ((wordBase_numeric a).2.2 w hw)
  · exact cost_le_polynomial

end FairDivision.Optimization.RationalPostorderRAM
