import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRationalEntryTrackWriterRAM
import Lax109476Proofs.RamRationalArrays

/-!
# Costed signed-numerator preparation for the public FE rational code

The FE entry format uses Mathlib's zigzag integer code. A fixed IMP+
command turns canonical sign and absolute-numerator registers into that
natural number, then the tagged writer emits its binary digits.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalZigzagRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays

/-- Zigzag sends nonnegative `z` to twice its magnitude and negative `z`
to one less than twice its magnitude. -/
theorem intEquivNat_eq_signMagnitude (z : ℤ) :
    Equiv.intEquivNat z =
      if z < 0 then 2 * z.natAbs - 1 else 2 * z.natAbs := by
  cases z with
  | ofNat k =>
      change 2 * k = if (k : ℤ) < 0 then 2 * k - 1 else 2 * k
      simp
  | negSucc k =>
      change 2 * k + 1 =
        if (Int.negSucc k : ℤ) < 0 then
          2 * (k + 1) - 1 else 2 * (k + 1)
      have hneg : (Int.negSucc k : ℤ) < 0 := by omega
      simp [hneg]
      omega

/-- A fixed four-way arithmetic and sign branch computes the binary
numerator input for `emitRationalEntryTracks`. -/
def prepareZigzag : Com :=
  .seq (.assign "hdr.v" (.mul (.lit 2) (.var "rat.n")))
    (.ite (.eq (.var "rat.s") (.lit 1))
      (.assign "hdr.v" (.sub (.var "hdr.v") (.lit 1)))
      .skip)

/-- Exact zigzag preparation from canonical reduced numerator registers.
The denominator register is preserved for the second tagged track. -/
theorem prepareZigzag_spec (B : ℕ) (q : ℚ)
    (hB : 2 < B)
    (hwidth : 2 * q.num.natAbs + 1 < B) :
    Spec B
      (fun σ =>
        σ.vars "rat.s" = rationalSign q ∧
        σ.vars "rat.n" = q.num.natAbs ∧
        σ.vars "rat.d" = q.den)
      prepareZigzag
      (fun _ τ =>
        τ.vars "hdr.v" = Equiv.intEquivNat q.num ∧
        τ.vars "rat.d" = q.den)
      12 := by
  intro σ ⟨hσsign, hσnum, hσden⟩
  have hnumB : q.num.natAbs < B := by omega
  have hdoubleB : 2 * q.num.natAbs < B := by omega
  have hnumEval : (Expr.var "rat.n").evalB B σ=some q.num.natAbs := by
    simpa only [hσnum] using
      (evalB_var (B:=B) (σ:=σ) (x:="rat.n")
        (by simpa only [hσnum] using hnumB))
  have hmul :
      (Expr.mul (.lit 2) (.var "rat.n")).evalB B σ =
        some (2 * q.num.natAbs) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op:=.mul) (evalB_lit hB) hnumEval
        (by simpa only [Bop.apply_mul] using hdoubleB))
  let υ := σ.setVar "hdr.v" (2 * q.num.natAbs)
  have hassign : Run B
      (.assign "hdr.v" (.mul (.lit 2) (.var "rat.n")))
      σ υ 4 := by
    simpa [υ, Expr.size] using Run.assign hmul
  have hυsign : υ.vars "rat.s" = rationalSign q := by
    simpa [υ] using hσsign
  have hυden : υ.vars "rat.d" = q.den := by
    simpa [υ] using hσden
  have hsignB : υ.vars "rat.s" < B := by
    rw [hυsign]
    exact (rationalSign_le_one q).trans_lt (by omega)
  have hcond :
      (Cond.eq (.var "rat.s") (.lit 1)).evalB B υ =
        some (υ.vars "rat.s" == 1) :=
    evalB_condEq (evalB_var hsignB)
      (evalB_lit (by omega : 1 < B))
  by_cases hnegative : q.num < 0
  · have hsign : υ.vars "rat.s" = 1 := by
      simp [hυsign, rationalSign, hnegative]
    have htrue :
        (Cond.eq (.var "rat.s") (.lit 1)).evalB B υ =
          some true := by simpa [hsign] using hcond
    have hdoubleEval : (Expr.var "hdr.v").evalB B υ=
        some (2*q.num.natAbs) := by
      simpa [υ] using
        (evalB_var (B:=B) (σ:=υ) (x:="hdr.v")
          (by simpa [υ] using hdoubleB))
    have hsubEval :
        (Expr.sub (.var "hdr.v") (.lit 1)).evalB B υ =
          some (2 * q.num.natAbs - 1) := by
      simpa only [Bop.apply_sub] using
        (evalB_bin (op:=.sub) hdoubleEval
          (evalB_lit (by omega : 1 < B))
          (by simpa only [Bop.apply_sub] using
            (show 2*q.num.natAbs-1<B by omega)))
    let τ := υ.setVar "hdr.v" (2 * q.num.natAbs - 1)
    have hsubRun : Run B
        (.assign "hdr.v" (.sub (.var "hdr.v") (.lit 1)))
        υ τ 4 := by
      simpa [τ, Expr.size] using Run.assign hsubEval
    have hzigzag := intEquivNat_eq_signMagnitude q.num
    simp only [if_pos hnegative] at hzigzag
    refine ⟨τ, ?_, ?_, ?_⟩
    · simpa [prepareZigzag] using
        (hassign.seq (Run.ite_true (d := Com.skip)
          htrue hsubRun)).mono (K':=12) (by
            simp only [Cond.size,Expr.size]
            omega)
    · simpa [τ, hzigzag]
    · simpa [τ] using hυden
  · have hsign : υ.vars "rat.s" = 0 := by
      simp [hυsign, rationalSign, hnegative]
    have hfalse :
        (Cond.eq (.var "rat.s") (.lit 1)).evalB B υ =
          some false := by simpa [hsign] using hcond
    have hzigzag := intEquivNat_eq_signMagnitude q.num
    simp only [if_neg hnegative] at hzigzag
    refine ⟨υ, ?_, ?_, hυden⟩
    · simpa [prepareZigzag] using
        (hassign.seq (Run.ite_false
          (c := .assign "hdr.v"
            (.sub (.var "hdr.v") (.lit 1)))
          hfalse Run.skip)).mono (K':=12) (by
            simp only [Cond.size,Expr.size]
            omega)
    · simpa [υ, hzigzag]

end RationalZigzagRAM
end FairDivision.FE.Hardness
