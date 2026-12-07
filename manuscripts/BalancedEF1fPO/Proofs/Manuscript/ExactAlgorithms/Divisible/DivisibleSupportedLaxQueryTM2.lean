import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleSupportedLaxQueryRAM
import ArithmeticPrograms.Machines.PolynomialBaseProgramTM2

/-! Uniform finite-alphabet bit runtime of the literal divisible LP writer.
The count of agents is part of the word, and the nonempty valuation table
pays for both dimensions. None of the polynomial exponents depends on n. -/

set_option autoImplicit false

namespace FairDivision.FE.DivisibleSupportedLaxQueryTM2

open DivisibleSupportedLaxProgram
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax759944.BinaryWordEncoding
open FairDivision.Optimization.FiniteTM2
open Polynomial

abbrev inputWords := DivisibleSupportedLaxProgram.words

def queryWords (a : Input) := Lax109476.RationalEncoding.encodeProgram (program a)

noncomputable def exponentPolynomial : Polynomial ℕ := 1000000 * (X + 1) ^ 12

noncomputable def instructionPolynomial : Polynomial ℕ := 100000 * (X + 1) ^ 4

noncomputable def base (a : Input) := 2 ^ (exponentPolynomial.eval (bitSize (inputWords a)))

theorem dimensions (a : Input) : a.n ≤ bitSize (inputWords a) ∧
    a.m ≤ bitSize (inputWords a) ∧ columnCount a ≤ bitSize (inputWords a) ∧
    rowCount a ≤ 8 * (bitSize (inputWords a) + 1) ^ 2 ∧
    DivisibleSupportedLaxQueryRAM.entries a ≤ 20 * (bitSize (inputWords a) + 1) ^ 3 := by
  let L := bitSize (inputWords a)
  have hLength : (inputWords a).length≤L :=
    Lax759944Proofs.Encoding.length_le_bitSize (inputWords a)
  have hWords : (inputWords a).length=5+4*(a.n*a.m) := by
    simpa only [inputWords,Nat.mul_assoc] using DivisibleSupportedLaxProgram.words_length a
  have hnN : a.n≤a.n*a.m := Nat.le_mul_of_pos_right _ a.nonempty
  have hmN : a.m≤a.n*a.m := Nat.le_mul_of_pos_left _ a.positive
  have hNLength : columnCount a≤(inputWords a).length := by
    rw [hWords]
    dsimp only [columnCount]
    omega
  have hN : columnCount a≤L := hNLength.trans hLength
  have hnL : a.n≤L := hnN.trans hN
  have hmL : a.m≤L := hmN.trans hN
  have hR : rowCount a≤8*(L+1)^2 := by
    rw [rowCount_eq]
    have hSquare:=Nat.mul_le_mul hnL hnL
    change a.n*a.m≤L at hN
    nlinarith only [hSquare,hN,hnL,hmL]
  refine ⟨hnL,hmL,hN,hR,?_⟩
  have hProduct:=Nat.mul_le_mul hR
    (show columnCount a+1≤L+1 by omega)
  have hCube : L+1≤(L+1)^3 := Nat.le_self_pow (n:=3) (by decide) (L+1)
  calc
    DivisibleSupportedLaxQueryRAM.entries a =
        rowCount a*(columnCount a+1)+columnCount a := by
      dsimp only [DivisibleSupportedLaxQueryRAM.entries]
      ring
    _ ≤ 8*(L+1)^2*(L+1)+L := Nat.add_le_add hProduct hN
    _ = 8*(L+1)^3+L := by ring
    _ ≤ 20*(L+1)^3 := by omega

theorem numeric (a : Input) : DivisibleSupportedLaxQueryRAM.numericBound a < base a ∧
    (inputWords a).length < base a ∧ (∀ u ∈ inputWords a, u < base a) ∧ 3 < base a := by
  let L := bitSize (inputWords a)
  obtain ⟨hn,hm,hN,hR,hEntries⟩:=dimensions a
  change a.n≤L at hn
  change a.m≤L at hm
  change DivisibleSupportedLaxQueryRAM.entries a≤20*(L+1)^3 at hEntries
  have hLength : (inputWords a).length≤L :=
    Lax759944Proofs.Encoding.length_le_bitSize (inputWords a)
  have hEval : exponentPolynomial.eval L=1000000*(L+1)^12 := by
    simp only [exponentPolynomial,eval_mul,eval_pow,eval_add,eval_X,eval_one,eval_ofNat]
  have hLinear3 : L+1≤(L+1)^3 := Nat.le_self_pow (n:=3) (by decide) (L+1)
  have hSmall : (inputWords a).length+DivisibleSupportedLaxQueryRAM.entries a+
      a.n+a.m+20≤50*(L+1)^3 := by omega
  have hIndex : DivisibleSupportedLaxQueryRAM.numericBound a≤exponentPolynomial.eval L := by
    change ((inputWords a).length+DivisibleSupportedLaxQueryRAM.entries a+
      a.n+a.m+20)^3≤exponentPolynomial.eval L
    rw [hEval]
    calc
      ((inputWords a).length+DivisibleSupportedLaxQueryRAM.entries a+
          a.n+a.m+20)^3 ≤ (50*(L+1)^3)^3 := Nat.pow_le_pow_left hSmall 3
      _ = 125000*(L+1)^9 := by ring
      _ ≤ 1000000*(L+1)^12 := Nat.mul_le_mul (by decide)
        (Nat.pow_le_pow_right (by omega) (by decide : 9≤12))
  have hLinear12 : L+1≤(L+1)^12 := Nat.le_self_pow (n:=12) (by decide) (L+1)
  have hP : L+3≤exponentPolynomial.eval L := by rw [hEval];omega
  have hLT (k : ℕ) (hk : k≤exponentPolynomial.eval L) : k<base a := by
    change k<2^exponentPolynomial.eval L
    exact (Nat.lt_two_pow_self (n:=k)).trans_le
      (Nat.pow_le_pow_right (by decide) hk)
  refine ⟨hLT _ hIndex,hLT _ (by omega),?_,hLT 3 (by omega)⟩
  intro u hu
  change u<2^exponentPolynomial.eval L
  exact (Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one hu).trans_le
    (Nat.pow_le_pow_right (by decide) (show L+1≤exponentPolynomial.eval L by omega))

theorem cost_le (a : Input) : DivisibleSupportedLaxQueryRAM.cost a ≤
    instructionPolynomial.eval (bitSize (inputWords a)) := by
  let L := bitSize (inputWords a)
  have hEntries : DivisibleSupportedLaxQueryRAM.entries a≤20*(L+1)^3 :=
    (dimensions a).2.2.2.2
  have hLength : (inputWords a).length≤L :=
    Lax759944Proofs.Encoding.length_le_bitSize (inputWords a)
  have hCube : (L+1)^3≤(L+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hLinear : L+1≤(L+1)^4 := Nat.le_self_pow (n:=4) (by decide) (L+1)
  change 12*(inputWords a).length+2000*DivisibleSupportedLaxQueryRAM.entries a+300≤
    instructionPolynomial.eval L
  simp only [instructionPolynomial,eval_mul,eval_pow,eval_add,eval_X,eval_one,eval_ofNat]
  omega

noncomputable def wordPolynomial : Polynomial ℕ := exponentPolynomial +
  C (1 + Lax109476Proofs.RamTransfer.layoutAllowance
    (Lax109476Proofs.RamAutomaticLayout.layout DivisibleSupportedLaxQueryRAM.program))

noncomputable def timePolynomial : Polynomial ℕ :=
  C (Lax109476Proofs.RamAutomaticLayout.layout DivisibleSupportedLaxQueryRAM.program).const *
    instructionPolynomial + 1

theorem finitePolytime : FinitePolytime (fun a : Input => encode (inputWords a)) encode queryWords := by
  apply PolynomialBaseProgramTM2.finitePolytime_of_spec inputWords id queryWords
    DivisibleSupportedLaxQueryRAM.program DivisibleSupportedLaxQueryRAM.extent
    exponentPolynomial instructionPolynomial DivisibleSupportedLaxQueryRAM.cost
  · intro a
    simp only [exponentPolynomial,eval_mul,eval_pow,eval_add,eval_X,eval_one,eval_ofNat]
    positivity
  · intro a
    simpa only [queryWords,inputWords,id_eq,PolynomialBaseProgramTM2.base,base] using
      DivisibleSupportedLaxQueryRAM.program_spec a (base a)
        (numeric a).1 (numeric a).2.2.1
  · intro a u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact (numeric a).2.1
    · exact (numeric a).2.2.1 u hu
  · exact cost_le

end FairDivision.FE.DivisibleSupportedLaxQueryTM2
