import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.WordPrograms.SpernerKuhnCandidateAttemptRAM
import ArithmeticPrograms.Machines.PolynomialBaseProgramTM2
import Lax109476Proofs.WordSolverSize
import Mathlib.Tactic

/-! Numeric closure for the actual raw-candidate machine. The binary q is
charged by its bit width; no unary grid enumeration occurs. The dimension
is charged to the literal common-width state word. -/

set_option autoImplicit false

namespace FairDivision.FE.SpernerKuhnCandidateAttemptTM2

open FairDivision.FE FairDivision.Optimization
open SpernerKuhnCandidateAttemptRAM
open Lax759944.BinaryWordEncoding FiniteTM2 Polynomial
open Lax109476Proofs.RationalSizeBounds

private theorem sum_size_le (xs : List ℕ) :
    xs.sum.size ≤ (xs.map Nat.size).sum + xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hs := size_add_le x xs.sum
      simp only [List.sum_cons,List.map_cons,List.length_cons] at *
      omega

noncomputable def exponent : Polynomial ℕ := C 10000 * (X + 1) ^ 2
noncomputable def instructions : Polynomial ℕ := C 10000000 * (X + 1) ^ 3

noncomputable def wordBound (a : Case) : ℕ := PolynomialBaseProgramTM2.base exponent (inputWords a)

theorem physical_parameters (a : Case) :
    let R := bitSize (inputWords a)
    a.dimension ≤ R ∧ a.dimension.size ≤ R ∧ a.scale.size ≤ R ∧ a.slot.size ≤ R ∧
      kuhnNestedWordBits a.dimension a.scale ≤ R ∧ (inputWords a).length ≤ R := by
  dsimp only
  let R := bitSize (inputWords a)
  have hl := Lax759944Proofs.Encoding.length_le_bitSize (inputWords a)
  have hstate : kuhnNestedWordBits a.dimension a.scale ≤ R := by
    have hs : kuhnNestedWordBits a.dimension a.scale ≤ (inputWords a).length := by
      simp [inputWords,Hardness.LiteralBitEmitterRAM.bitWords,eolWordToList_length]
      omega
    exact hs.trans hl
  have hn : a.dimension ≤ R := by
    by_cases hzero : a.dimension = 0
    · omega
    · have hsize : 1 ≤ a.dimension.size := Nat.size_pos.mpr (by omega)
      unfold kuhnNestedWordBits at hstate
      nlinarith
  have hns := (size_le_self a.dimension).trans hn
  have hq : a.scale.size ≤ R :=
    Lax109476Proofs.WordSolverSize.member_size_le (by simp [inputWords])
  have hs : a.slot.size ≤ R :=
    Lax109476Proofs.WordSolverSize.member_size_le (by simp [inputWords])
  exact ⟨hn,hns,hq,hs,hstate,hl⟩

theorem budget_width (a : Case) :
    (budget a.dimension a.scale a.slot).size ≤ 1000 * (bitSize (inputWords a) + 1) := by
  obtain ⟨hn,hns,hq,hs,hstate,hlen⟩ := physical_parameters a
  let R := bitSize (inputWords a)
  have hn1 := size_add_one_le a.dimension
  have hpow : (2 ^ a.scale.size).size = a.scale.size + 1 := by simp [Nat.size_pow]
  have hpow1 := size_add_one_le (2 ^ a.scale.size)
  have hprod := size_mul_le (a.dimension + 1) (2 ^ a.scale.size + 1)
  have hdimPow : (2 ^ (a.dimension.size + 1)).size = a.dimension.size + 2 := by
    simp [Nat.size_pow]
  have hqValue : a.scale.size ≤ R := hq
  have hS := (size_le_self (kuhnNestedWordBits a.dimension a.scale)).trans hstate
  have hsum := sum_size_le [a.dimension,(a.dimension + 1) * (2 ^ a.scale.size + 1),
    2 ^ (a.dimension.size + 1),a.scale,kuhnNestedWordBits a.dimension a.scale,512]
  have hparser : (SpernerKuhnNestedStateReadRAM.wordBound a.dimension a.scale).size ≤
      32 * (R + 1) := by
    norm_num only [List.sum_cons,List.sum_nil,List.map_cons,List.map_nil,
      List.length_cons,List.length_nil,Nat.add_zero] at hsum
    rw [show (512 : ℕ).size = 10 by decide] at hsum
    have bound : (a.dimension + (a.dimension + 1) * (2 ^ a.scale.size + 1) +
        2 ^ (a.dimension.size + 1) + a.scale + kuhnNestedWordBits a.dimension a.scale + 512).size ≤
        32 * (R + 1) := by
      simp only [Nat.add_assoc] at hsum ⊢
      have hS' : ((a.dimension + 1) * (2 ^ a.scale.size + 1)).size ≤
          a.dimension.size + a.scale.size + 3 := by omega
      apply hsum.trans
      omega
    exact bound
  have hmul := size_mul_le 8 (SpernerKuhnNestedStateReadRAM.wordBound a.dimension a.scale)
  have hs2 := sum_size_le
    [8 * SpernerKuhnNestedStateReadRAM.wordBound a.dimension a.scale,a.slot,4096]
  simp only [List.sum_cons,List.sum_nil,List.map_cons,List.map_nil,
    List.length_cons,List.length_nil,Nat.add_zero] at hs2
  rw [show (4096 : ℕ).size = 13 by decide] at hs2
  rw [show (8 : ℕ).size = 4 by decide] at hmul
  simpa only [budget,Nat.add_assoc] using hs2.trans (by omega : _ ≤ 1000 * (R + 1))

theorem resources (a : Case) :
    budget a.dimension a.scale a.slot < wordBound a ∧
      (inputWords a).length < wordBound a ∧ ∀ u ∈ inputWords a, u < wordBound a := by
  let R := bitSize (inputWords a)
  have hb := budget_width a
  obtain ⟨hn,hns,hq,hs,hstate,hlen⟩ := physical_parameters a
  have hexp : 1000 * (R + 1) ≤ exponent.eval R := by simp [exponent]; nlinarith
  refine ⟨?_,?_,?_⟩
  · exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide)
      (by simpa [wordBound,PolynomialBaseProgramTM2.base,R] using hb.trans hexp))
  · have hslen := (size_le_self (inputWords a).length).trans hlen
    exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide)
      (by simp [wordBound,PolynomialBaseProgramTM2.base,exponent,R]; nlinarith))
  · intro u hu
    have hsword := Lax109476Proofs.WordSolverSize.member_size_le hu
    exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide)
      (by simp [wordBound,PolynomialBaseProgramTM2.base,exponent,R]; nlinarith))

/-- The actual geometry/parser/word-writer leaf is uniformly finite and
polynomial time, including malformed fixed-width vertex words. -/
theorem finitePolytime : FinitePolytime
    (fun a : Case => encode (inputWords a)) encode outputWords := by
  apply PolynomialBaseProgramTM2.finitePolytime_of_spec inputWords id outputWords program
    extent exponent instructions (fun a => 3 * cost a.dimension a.scale + 64)
  · intro a; simp [exponent] <;> positivity
  · intro a
    obtain ⟨hb,hlen,_⟩ := resources a
    exact program_spec a (wordBound a) hb hlen
  · intro a u hu
    obtain ⟨hb,hlen,hwords⟩ := resources a
    exact (List.mem_cons.mp hu).elim (fun h => h ▸ hlen) (hwords u)
  · intro a
    let R := bitSize (inputWords a) + 1
    obtain ⟨hn,hns,hq,hs,hstate,hlen⟩ := physical_parameters a
    have hR : 1 ≤ R := by dsimp [R]; omega
    have hp := Nat.pow_le_pow_right hR (by decide : 2 ≤ 3)
    unfold cost SpernerKuhnNestedStateRawRAM.runCost
    simp only [instructions,eval_mul,eval_C,eval_pow,eval_add,eval_X,eval_one]
    dsimp [R] at *
    nlinarith

end FairDivision.FE.SpernerKuhnCandidateAttemptTM2
