import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRationalZigzagRAM
import ArithmeticPrograms.Rational.RationalEntryOutputBits

/-!
# Costed complete rational-entry writer for FE Boolean words

This command is the general-rational counterpart of the fixed three-value
market entry writer. From canonical reduced numerator, denominator, and sign
registers it emits exactly the public self-delimiting FE rational code on
the IMP+ natural-word tape. The word bound and instruction count are explicit.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalEntryWriterRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open LiteralBitEmitterRAM

def emitRationalEntry : Com :=
  .seq RationalZigzagRAM.prepareZigzag
    RationalEntryTrackWriterRAM.emitRationalEntryTracks

theorem emitRationalEntry_spec (B : ℕ) (q : ℚ)
    (hB : 2 < B)
    (hnum : 2 * q.num.natAbs + 1 < B)
    (hden : q.den < B) :
    Spec B
      (fun σ =>
        σ.vars "rat.s" = rationalSign q ∧
        σ.vars "rat.n" = q.num.natAbs ∧
        σ.vars "rat.d" = q.den)
      emitRationalEntry
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (FairDivision.FE.rationalEntryBits q))
      (23 * ((Equiv.intEquivNat q.num).size + q.den.size) + 24) := by
  intro σ hσ
  obtain ⟨υ, hprep, hzigzag, hdenυ⟩ :=
    RationalZigzagRAM.prepareZigzag_spec B q hB hnum σ hσ
  have hzigzagB : Equiv.intEquivNat q.num < B := by
    exact (FairDivision.FE.intEquivNat_le_twice_natAbs q.num).trans_lt
      (by omega)
  obtain ⟨τ, htracks, hout⟩ :=
    RationalEntryTrackWriterRAM.emitRationalEntryTracks_spec
      B q hB hzigzagB hden υ ⟨hzigzag, hdenυ⟩
  have hprepOut : υ.out = σ.out :=
    hprep.out_eq (by decide)
  refine ⟨τ, ?_, ?_⟩
  · simpa [emitRationalEntry] using
      (hprep.seq htracks).mono
        (K':=23*((Equiv.intEquivNat q.num).size+q.den.size)+24) (by omega)
  · simpa only [hprepOut] using hout

end RationalEntryWriterRAM
end FairDivision.FE.Hardness
