import ArithmeticPrograms.WordPrograms.CanonicalNaturalWords
import ArithmeticPrograms.Machines.UniformMixedRulerReservoirTM2
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.UniformBinaryLengthExport

/-! A single machine writes the full physical search budget, with all fixed exponents independent of its dimension fields. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.UniformBudgetWord
open Optimization CanonicalWordTime UniformMixedRulerTokensRAM FixedAgentUniformWorkBounds Lax759944.BinaryWordEncoding Polynomial
variable {ni mi : ℕ}
def wordCount (C A D : ℕ) (x : Input ni mi) := ruler C A D x
abbrev Size (f : Input ni mi→ℕ) := HasInstanceBound agents items length f
theorem count_bound (C A D : ℕ) : Size (ni:=ni) (mi:=mi) (wordCount C A D) := by
  refine ⟨C,2*A,D,?_⟩
  intro x
  let n := agents x
  let m := items x
  let B := FixedAgentUniformWorkBounds.base n m
  have b : 2≤B := base_two_le n m
  have b1 : 1≤B := by omega
  have e : (n+2)*(m+1)≤B*B := by
    have c : (n+2)*(m+1)≤2*B := by dsimp [B,FixedAgentUniformWorkBounds.base]; nlinarith
    exact c.trans (Nat.mul_le_mul_right B b)
  have powers : ((n+2)*(m+1))^(A*(n+1))≤B^((2*A)*(n+1)) := by
    apply (Nat.pow_le_pow_left e _).trans
    rw [←pow_two,←pow_mul]
    exact Nat.le_of_eq (by congr 1; ring)
  unfold wordCount ruler envelope
  exact Nat.mul_le_mul (Nat.mul_le_mul_left C powers) (Nat.pow_le_pow_left (by omega) D)

theorem machine (ni mi C A D : ℕ) :
    ∃ time : Input ni mi→ℕ, Size time ∧ CanonicalWordTime.Computer Subtype.val
      (UniformMixedRulerReservoirTM2.outputWords ni mi C A D) time := by
  let n := @agents ni mi
  let m := @items ni mi
  let L := @length ni mi
  let W := @wordCount ni mi C A D
  let out := UniformMixedRulerReservoirTM2.outputWords ni mi C A D
  let u := UniformMixedRulerTokensTM2.parameter ni mi C A D
  let T (x : Input ni mi) := UniformMixedRulerReservoirTM2.bound u (W x) (L x)
  have hl : Size L := HasInstanceBound.input n m L
  have hw : Size W := count_bound C A D
  let const := HasInstanceBound.const n m L
  have main := ((const (UniformMixedRulerTokensTM2.runtimeConstant*u^8)).mul ((hw.add (const 1)).polynomial (X^2))).mul ((hl.add (const 2)).polynomial (X^14))
  have linear := ((hl.polynomial (40*X)).add (hw.polynomial (20*X))).add (const 100)
  have header := ((hl.add hw).add (const 2)).polynomial MixedRulerReservoirTM2.headerPolynomial
  have time : Size T := by
    apply ((main.add linear).add header).mono
    intro x
    simp only [T,UniformMixedRulerReservoirTM2.bound,eval_add,eval_mul,eval_pow,eval_X,eval_ofNat]
    omega
  have os : Size (fun x=>bitSize (out x)) := by
    apply (((hl.add hw).add (const 3)).polynomial (4*X)).mono
    intro x
    simpa only [out,L,length,W,wordCount,UniformMixedRulerReservoirTM2.outputWords,eval_mul,eval_ofNat,eval_X] using ImpInputReservoir.bitSize_padded_le x.1 (W x)
  obtain ⟨p,actual⟩ := CanonicalNaturalWords.transfer (UniformMixedRulerReservoirTM2.boundedComputer ni mi C A D)
  exact ⟨_,(((hl.add os).add time).add (const 1)).polynomial p,actual⟩

end FairDivision.FE.MixedManna.UniformBudgetWord
