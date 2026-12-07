import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.ExistingCanonicalEntryParent
import ArithmeticPrograms.Machines.PolynomialBaseProgramTM2
import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnPublicFPCodecs

/-!
# The existing entry normalizer: counted program to the validator child

This is the native `SpernerCanonicalEntryRAM.finitePolytime`/`run_mem_FP`
adapter, with only its concrete initialized counted run left as a child.
The child supplies a finite RAM command, its array extents, and an all-word
counted execution with the original output and original linear instruction
budget. It is not an oracle for rational decoding or FP membership.

The semantic normalizer, base exponent, instruction polynomial, zero/one
input convention, and finite-machine compiler are the existing owners.
After the adapter is checked, the next obligation is the existing literal
parser-and-writer command's counted run, not a new normalizing algorithm.
-/

set_option autoImplicit false

namespace FEBlueprint.ExistingCanonicalEntryProgramParent

open Complexity
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax759944.BinaryWordEncoding
open FairDivision.FE FairDivision.Optimization FairDivision.Optimization.FiniteTM2
open FairDivision.Optimization.BooleanWordCodecsTM2
open Polynomial

abbrev Word := List Bool

def inputWords (bits : Word) : List ℕ := naturalBits bits

noncomputable def exponentPolynomial : Polynomial ℕ := 10 * (X + 1) + 100
noncomputable def instructionPolynomial : Polynomial ℕ := 10000 * (X + 1) ^ 2
noncomputable def base (bits : Word) : ℕ :=
  PolynomialBaseProgramTM2.base exponentPolynomial (inputWords bits)

def cost (bits : Word) : ℕ := 1000 * (bits.length + 1) + 1000

/-- Exactly the remaining native program-specification obligation. -/
structure Children where
  program : Com
  extent : Word → String → ℕ
  counted_run : ∀ bits : Word,
    Spec (base bits)
      (fun σ => σ = initEnv (extent bits) ((inputWords bits).length :: inputWords bits))
      program
      (fun _ τ => τ.out = naturalBits (ExistingCanonicalEntryParent.normalized bits))
      (cost bits)

/-- The same restricted-RAM compiler used by the native implementation. -/
theorem finitePolytime (children : Children) :
    FinitePolytime (fun bits : Word => encode (inputWords bits)) encode
      (fun bits => naturalBits (ExistingCanonicalEntryParent.normalized bits)) := by
  apply PolynomialBaseProgramTM2.finitePolytime_of_spec inputWords id
    (fun bits => naturalBits (ExistingCanonicalEntryParent.normalized bits))
    children.program children.extent exponentPolynomial instructionPolynomial cost
  · intro bits
    simp [exponentPolynomial]
  · exact children.counted_run
  · intro bits u hu
    have hLen : bits.length ≤ bitSize (inputWords bits) := by
      simpa [inputWords, naturalBits] using
        Lax759944Proofs.Encoding.length_le_bitSize (inputWords bits)
    rcases List.mem_cons.mp hu with rfl | hu
    · have hPhysicalLength : (inputWords bits).length = bits.length := by
        simp [inputWords, naturalBits]
      rw [hPhysicalLength]
      apply (Nat.lt_two_pow_self (n := bits.length)).trans_le
      apply Nat.pow_le_pow_right (by decide)
      simp only [exponentPolynomial, eval_add, eval_mul, eval_ofNat, eval_X, eval_one]
      omega
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hu
      cases b <;> simp [base, PolynomialBaseProgramTM2.base, exponentPolynomial]
  · intro bits
    have hLen : bits.length ≤ bitSize (inputWords bits) := by
      simpa [inputWords, naturalBits] using
        Lax759944Proofs.Encoding.length_le_bitSize (inputWords bits)
    simp [cost, instructionPolynomial]
    nlinarith

noncomputable def computer (children : Children) := Classical.choice (finitePolytime children)

noncomputable def run (children : Children) (bits : Word) : Word :=
  FiniteNaturalWordFP.bitsRun (computer children)
    (SpernerKuhnPublicFPCodecs.bitWordCode bits)

theorem run_mem_FP (children : Children) : run children ∈ FP := by
  exact mem_FP_comp SpernerKuhnPublicFPCodecs.bitWordCode_mem_FP
    (FiniteNaturalWordFP.bitsRun_mem_FP (computer children))

theorem run_eq (children : Children) (bits : Word) :
    run children bits = ExistingCanonicalEntryParent.normalized bits := by
  exact FiniteNaturalWordFP.bitsRun_agreement (computer children) bits _ rfl

/-- Supplies the exact already checked canonicality/validator interface. -/
noncomputable def entryChildren (children : Children) : ExistingCanonicalEntryParent.Children where
  run := run children
  run_mem_FP := run_mem_FP children
  run_eq := run_eq children

end FEBlueprint.ExistingCanonicalEntryProgramParent

#print axioms FEBlueprint.ExistingCanonicalEntryProgramParent.finitePolytime
#print axioms FEBlueprint.ExistingCanonicalEntryProgramParent.run_mem_FP
#print axioms FEBlueprint.ExistingCanonicalEntryProgramParent.entryChildren
