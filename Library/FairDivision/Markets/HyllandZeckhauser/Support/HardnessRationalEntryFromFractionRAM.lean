import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRationalEntryWriterRAM
import Lax109476Proofs.RamEncoding

/-!
# Public FE rational-entry writer from ordinary arithmetic result registers

Lax's exact arithmetic permits either sign bit for zero. The public FE
zigzag code has one canonical sign for zero, so a fixed conditional first
resets the zero sign. The resulting writer accepts the ordinary verified
`FractionOutput` postcondition and emits exactly the FE Boolean entry code.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalEntryFromFractionRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalArrays
open LiteralBitEmitterRAM

/-- Canonicalize the allowed negative sign of zero. -/
def canonicalizeZeroSign : Com :=
  .ite (.eq (.var "rat.n") (.lit 0))
    (.assign "rat.s" (.lit 0)) .skip

theorem canonicalizeZeroSign_spec (B : ℕ) (q : ℚ)
    (hB : 2 < B) (hnum : q.num.natAbs < B) :
    Spec B (FractionOutput q) canonicalizeZeroSign
      (fun _ τ =>
        τ.vars "rat.s" = rationalSign q ∧
        τ.vars "rat.n" = q.num.natAbs ∧
        τ.vars "rat.d" = q.den)
      6 := by
  intro σ ⟨hval, hσnum, hσden, hσsign⟩
  have hcond :
      (Cond.eq (.var "rat.n") (.lit 0)).evalB B σ =
        some (σ.vars "rat.n" == 0) :=
    evalB_condEq
      (evalB_var (by simpa [hσnum] using hnum))
      (evalB_lit (by omega : 0 < B))
  have hcanonical :=
    Lax109476Proofs.RamEncoding.fractionValue_sign
      (σ.vars "rat.s") (σ.vars "rat.n")
      (σ.vars "rat.d") hσsign
      (hσden ▸ q.den_pos)
  rw [hval] at hcanonical
  by_cases hzero : q.num.natAbs = 0
  · have htrue :
        (Cond.eq (.var "rat.n") (.lit 0)).evalB B σ =
          some true := by simpa [hσnum, hzero] using hcond
    let τ := σ.setVar "rat.s" 0
    have hrun : Run B (.assign "rat.s" (.lit 0)) σ τ 2 := by
      simpa [τ, Expr.size] using
        Run.assign (evalB_lit (by omega : 0 < B))
    have hsign : rationalSign q = 0 := by
      have hz : q.num = 0 := Int.natAbs_eq_zero.mp hzero
      simp [rationalSign, hz]
    refine ⟨τ, ?_, ?_, ?_, ?_⟩
    · simpa [canonicalizeZeroSign] using
        (Run.ite_true (d := Com.skip) htrue hrun).mono (K':=6)
          (by simp only [Cond.size,Expr.size];omega)
    · simp [τ, hsign]
    · simpa [τ] using hσnum
    · simpa [τ] using hσden
  · have hfalse :
        (Cond.eq (.var "rat.n") (.lit 0)).evalB B σ =
          some false := by simpa [hσnum, hzero] using hcond
    have hsign : σ.vars "rat.s" = rationalSign q := by
      have hrhs :
          (if σ.vars "rat.n" = 0 then 0 else σ.vars "rat.s") =
            σ.vars "rat.s" := by simp [hσnum, hzero]
      rw [hrhs] at hcanonical
      simpa [rationalSign] using hcanonical.symm
    refine ⟨σ, ?_, hsign, hσnum, hσden⟩
    simpa [canonicalizeZeroSign] using
      (Run.ite_false
        (c := .assign "rat.s" (.lit 0))
        hfalse (Run.skip (B := B) (σ := σ))).mono (K':=6)
          (by simp only [Cond.size,Expr.size];omega)

/-- One fixed IMP+ command accepts an ordinary reduced rational result
and writes its exact FE self-delimiting Boolean entry. -/
def emitRationalEntryFromFraction : Com :=
  .seq canonicalizeZeroSign
    RationalEntryWriterRAM.emitRationalEntry

theorem emitRationalEntryFromFraction_spec (B : ℕ) (q : ℚ)
    (hB : 2 < B)
    (hnum : 2 * q.num.natAbs + 1 < B)
    (hden : q.den < B) :
    Spec B (FractionOutput q) emitRationalEntryFromFraction
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (FairDivision.FE.rationalEntryBits q))
      (23 * ((Equiv.intEquivNat q.num).size + q.den.size) + 30) := by
  intro σ hσ
  obtain ⟨υ, hcanon, hsign, hnat, hdenυ⟩ :=
    canonicalizeZeroSign_spec B q hB (by omega) σ hσ
  obtain ⟨τ, hwrite, hout⟩ :=
    RationalEntryWriterRAM.emitRationalEntry_spec
      B q hB hnum hden υ ⟨hsign, hnat, hdenυ⟩
  have hcanonOut : υ.out = σ.out :=
    hcanon.out_eq (by decide)
  refine ⟨τ, ?_, ?_⟩
  · simpa [emitRationalEntryFromFraction] using
      (hcanon.seq hwrite).mono
        (K':=23*((Equiv.intEquivNat q.num).size+q.den.size)+30) (by omega)
  · simpa only [hcanonOut] using hout

end RationalEntryFromFractionRAM
end FairDivision.FE.Hardness
