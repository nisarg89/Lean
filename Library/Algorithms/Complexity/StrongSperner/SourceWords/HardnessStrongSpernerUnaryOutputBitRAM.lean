import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryOutputBitArithmetic
import Lax808846Proofs.Spec
import Mathlib.Tactic

/-!
# Fixed RAM extractor for one unary-decoder output bit

The machine computes `count-1`, right shifts it by the bit index,
divides by two, and subtracts twice that quotient. The final scalar
is precisely the bit used by the exact-count OR-chain gate. All five
instructions are fixed; no input-specific Lean computation is placed
inside the command.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryOutputBitRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerUnaryOutputBitArithmetic

def extractUnaryOutputBit : Com :=
  .seq
    (.assign "unary.coord"
      (.sub (.var "unary.count") (.lit 1)))
    (.seq
      (.assign "unary.shifted"
        (.shiftr (.var "unary.coord")
          (.var "unary.bit")))
      (.seq
        (.assign "unary.half"
          (.div (.var "unary.shifted") (.lit 2)))
        (.seq
          (.assign "unary.twiceHalf"
            (.mul (.lit 2) (.var "unary.half")))
          (.assign "unary.bitValue"
            (.sub (.var "unary.shifted")
              (.var "unary.twiceHalf"))))))

theorem extractUnaryOutputBit_spec
    (B count bit : ℕ)
    (hB : 2 < B)
    (hcount : count < B)
    (hbit : bit < B) :
    Spec B
      (fun σ =>
        σ.vars "unary.count" = count ∧
        σ.vars "unary.bit" = bit)
      extractUnaryOutputBit
      (fun σ τ =>
        τ.vars "unary.bitValue" =
          outputBitRemainder count bit ∧
        τ.vars "unary.count" = count ∧
        τ.vars "unary.bit" = bit ∧
        τ.vars "unary.coord" = count - 1 ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      20 := by
  intro σ ⟨hcountσ, hbitσ⟩
  let coord := count - 1
  let shifted := coord / 2 ^ bit
  let half := shifted / 2
  let twice := 2 * half
  have hcoordB : coord < B := by
    dsimp [coord]
    omega
  have hshiftedB : shifted < B := by
    dsimp [shifted]
    have hpow : 0 < 2 ^ bit := pow_pos (by omega) _
    have hle := Nat.div_le_self coord (2 ^ bit)
    omega
  have hhalfB : half < B := by
    dsimp [half]
    have hle := Nat.div_le_self shifted 2
    omega
  have htwiceB : twice < B := by
    dsimp [twice, half]
    have hmod := Nat.mod_add_div shifted 2
    omega
  have hremB : shifted - twice < B := by
    omega
  have eCount : (Expr.var "unary.count").evalB B σ =
      some count := by
    simpa [hcountσ] using
      (evalB_var (B := B) (σ := σ)
        (x := "unary.count")
        (by simpa [hcountσ] using hcount))
  have eOne : (Expr.lit 1).evalB B σ =
      some 1 := evalB_lit (by omega)
  have eCoord :
      (Expr.sub (.var "unary.count") (.lit 1)).evalB B σ =
        some coord := by
    simpa only [Bop.apply_sub] using
      (evalB_bin (op := .sub) eCount eOne
        (by simpa only [hcountσ,
          Bop.apply_sub] using hcoordB))
  let σ1 := σ.setVar "unary.coord" coord
  have rCoord : Run B
      (.assign "unary.coord"
        (.sub (.var "unary.count") (.lit 1)))
      σ σ1 4 := by
    simpa [σ1, Expr.size] using
      Run.assign eCoord
  have hbit1 : σ1.vars "unary.bit" = bit := by
    simp [σ1, hbitσ]
  have eCoord1 :
      (Expr.var "unary.coord").evalB B σ1 =
        some coord := by
    simpa [σ1] using
      (evalB_var (B := B) (σ := σ1)
        (x := "unary.coord")
        (by simp [σ1, hcoordB]))
  have eBit1 : (Expr.var "unary.bit").evalB B σ1 =
      some bit := by
    simpa [hbit1] using
      (evalB_var (B := B) (σ := σ1)
        (x := "unary.bit")
        (by simpa [hbit1] using hbit))
  have eShifted :
      (Expr.shiftr (.var "unary.coord")
        (.var "unary.bit")).evalB B σ1 =
          some shifted := by
    simpa only [Bop.apply_shiftr] using
      (evalB_bin (op := .shiftr) eCoord1 eBit1
        (by simpa only [σ1,
          Bop.apply_shiftr] using hshiftedB))
  let σ2 := σ1.setVar "unary.shifted" shifted
  have rShifted : Run B
      (.assign "unary.shifted"
        (.shiftr (.var "unary.coord")
          (.var "unary.bit")))
      σ1 σ2 4 := by
    simpa [σ2, Expr.size] using
      Run.assign eShifted
  have eShifted2 :
      (Expr.var "unary.shifted").evalB B σ2 =
        some shifted := by
    simpa [σ2] using
      (evalB_var (B := B) (σ := σ2)
        (x := "unary.shifted")
        (by simp [σ2, hshiftedB]))
  have eTwo : (Expr.lit 2).evalB B σ2 =
      some 2 := evalB_lit hB
  have eHalf :
      (Expr.div (.var "unary.shifted") (.lit 2)).evalB B σ2 =
        some half := by
    simpa only [Bop.apply_div] using
      (evalB_bin (op := .div) eShifted2 eTwo
        (by simpa only [σ2,
          Bop.apply_div] using hhalfB))
  let σ3 := σ2.setVar "unary.half" half
  have rHalf : Run B
      (.assign "unary.half"
        (.div (.var "unary.shifted") (.lit 2)))
      σ2 σ3 4 := by
    simpa [σ3, Expr.size] using Run.assign eHalf
  have eHalf3 : (Expr.var "unary.half").evalB B σ3 =
      some half := by
    simpa [σ3] using
      (evalB_var (B := B) (σ := σ3)
        (x := "unary.half")
        (by simp [σ3, hhalfB]))
  have eTwo3 : (Expr.lit 2).evalB B σ3 =
      some 2 := evalB_lit hB
  have eTwice :
      (Expr.mul (.lit 2)
        (.var "unary.half")).evalB B σ3 =
          some twice := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) eTwo3 eHalf3
        (by simpa only [σ3,
          Bop.apply_mul] using htwiceB))
  let σ4 := σ3.setVar "unary.twiceHalf" twice
  have rTwice : Run B
      (.assign "unary.twiceHalf"
        (.mul (.lit 2) (.var "unary.half")))
      σ3 σ4 4 := by
    simpa [σ4, Expr.size] using
      Run.assign eTwice
  have eShifted4 :
      (Expr.var "unary.shifted").evalB B σ4 =
        some shifted := by
    have hval : σ4.vars "unary.shifted" = shifted := by
      simp [σ4, σ3, σ2]
    simpa [hval] using
      (evalB_var (B := B) (σ := σ4)
        (x := "unary.shifted")
        (by simpa [hval] using hshiftedB))
  have eTwice4 :
      (Expr.var "unary.twiceHalf").evalB B σ4 =
        some twice := by
    simpa [σ4] using
      (evalB_var (B := B) (σ := σ4)
        (x := "unary.twiceHalf")
        (by simp [σ4, htwiceB]))
  have eRemainder :
      (Expr.sub (.var "unary.shifted")
        (.var "unary.twiceHalf")).evalB B σ4 =
          some (shifted - twice) := by
    simpa only [Bop.apply_sub] using
      (evalB_bin (op := .sub) eShifted4 eTwice4
        (by simpa only [σ4,
          Bop.apply_sub] using hremB))
  let τ := σ4.setVar "unary.bitValue"
    (shifted - twice)
  have rRem : Run B
      (.assign "unary.bitValue"
        (.sub (.var "unary.shifted")
          (.var "unary.twiceHalf")))
      σ4 τ 4 := by
    simpa [τ, Expr.size] using
      Run.assign eRemainder
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [extractUnaryOutputBit] using
      rCoord.seq (rShifted.seq
        (rHalf.seq (rTwice.seq rRem)))
  · simp [τ, σ4, σ3, σ2, σ1,
      outputBitRemainder, coord,
      shifted, half, twice]
  · simp [τ, σ4, σ3, σ2, σ1, hcountσ]
  · simp [τ, σ4, σ3, σ2, σ1, hbitσ]
  · simp [τ, σ4, σ3, σ2, σ1, coord]
  · simp [τ, σ4, σ3, σ2, σ1]
  · simp [τ, σ4, σ3, σ2, σ1]
  · simp [τ, σ4, σ3, σ2, σ1]

/-- Specialization to the exact Boolean bit in the paper decoder. -/
theorem extractUnaryOutputBit_typed
    {M B : ℕ} (hM : 2 ≤ M)
    (count : Fin (M + 1))
    (bit : Fin (Nat.size M))
    (hB : 2 < B)
    (hcount : count.val < B)
    (hbit : bit.val < B) :
    Spec B
      (fun σ =>
        σ.vars "unary.count" = count.val ∧
        σ.vars "unary.bit" = bit.val)
      extractUnaryOutputBit
      (fun σ τ =>
        decide (τ.vars "unary.bitValue" = 1) =
          unaryDecoderCountBit hM count bit ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      20 := by
  intro σ hσ
  obtain ⟨τ, hr, hvalue, _, _, _, harr,
    hin, hout⟩ :=
    (extractUnaryOutputBit_spec
      B count.val bit.val hB hcount hbit)
      σ hσ
  exact ⟨τ, hr,
    by rw [hvalue]
       exact (unaryDecoderCountBit_remainder
         hM count bit).symm,
    harr, hin, hout⟩

end StrongSpernerUnaryOutputBitRAM
end FairDivision.FE.Hardness
