import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZInverseZigzag
import Lax109476Proofs.RamRationalArrays
import Lax109476Proofs.RationalArithmeticBounds

/-!
# Canonicalize one decoded HZ answer price

The two binary tracks provide a zigzag-coded numerator and a natural
denominator. The fixed preparation command computes sign, magnitude, and
denominator. If the latter is zero, the public `mkRat` decoder returns zero;
otherwise the imported Euclidean normalization program reduces the triple.
This supplies the exact `FractionOutput` interface needed by the Lax rational
array store.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZDecodedFractionRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamArithmetic
open Lax109476Proofs.RamRationalArrays
open HZInverseZigzag

/-- Compute the parity sign and half-plus-parity magnitude. -/
def prepareDecodedFraction : Com :=
  .seq (.assign "rat.s"
    (.sub (.var "hz.num.decoded")
      (.mul (.lit 2)
        (.div (.var "hz.num.decoded") (.lit 2)))))
    (.seq (.assign "rat.n"
      (.add (.div (.var "hz.num.decoded") (.lit 2))
        (.var "rat.s")))
      (.assign "rat.d" (.var "hz.den.decoded")))

private theorem zigzagMagnitude_le_self (n : ℕ) :
    zigzagMagnitude n ≤ n := by
  have hdiv := Nat.mod_add_div n 2
  unfold zigzagMagnitude
  omega

/-- The preparation stage uses only three assignments, with the natural
quotient and parity evaluated inside bounded expressions. -/
theorem prepareDecodedFraction_spec
    (B n d : ℕ) (hB : 2 < B)
    (hn : n < B) (hd : d < B) :
    Spec B
      (fun σ =>
        σ.vars "hz.num.decoded" = n ∧
        σ.vars "hz.den.decoded" = d)
      prepareDecodedFraction
      (fun σ τ =>
        τ.vars "rat.s" = zigzagSign n ∧
        τ.vars "rat.n" = zigzagMagnitude n ∧
        τ.vars "rat.d" = d ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      16 := by
  intro σ ⟨hnum, hden⟩
  have hdiv := Nat.mod_add_div n 2
  have hparity : n - 2 * (n / 2) = n % 2 := by omega
  have hhalfB : n / 2 < B := by omega
  have htwiceB : 2 * (n / 2) < B := by omega
  have hsignB : n % 2 < B := by
    have hmod := Nat.mod_lt n (by decide : 0 < 2)
    omega
  have hmagB : zigzagMagnitude n < B :=
    (zigzagMagnitude_le_self n).trans_lt hn
  have hnumEval : (Expr.var "hz.num.decoded").evalB B σ = some n := by
    simpa only [hnum] using
      (evalB_var (B := B) (σ := σ) (x := "hz.num.decoded")
        (by simpa only [hnum] using hn))
  have hdivEval :
      (Expr.div (.var "hz.num.decoded") (.lit 2)).evalB B σ =
        some (n / 2) := by
    simpa only [Bop.apply_div] using
      (evalB_bin (op := .div) hnumEval
        (evalB_lit (by omega : 2 < B))
        (by simpa only [Bop.apply_div] using hhalfB))
  have hmulEval :
      (Expr.mul (.lit 2)
        (.div (.var "hz.num.decoded") (.lit 2))).evalB B σ =
        some (2 * (n / 2)) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) (evalB_lit (by omega : 2 < B))
        hdivEval (by simpa only [Bop.apply_mul] using htwiceB))
  have hsignEval :
      (Expr.sub (.var "hz.num.decoded")
        (.mul (.lit 2)
          (.div (.var "hz.num.decoded") (.lit 2)))).evalB B σ =
        some (zigzagSign n) := by
    simpa only [Bop.apply_sub, hparity, zigzagSign] using
      (evalB_bin (op := .sub) hnumEval hmulEval
        (by simpa only [Bop.apply_sub, hparity] using hsignB))
  let υ := σ.setVar "rat.s" (zigzagSign n)
  have hsignRun : Run B
      (.assign "rat.s"
        (.sub (.var "hz.num.decoded")
          (.mul (.lit 2)
            (.div (.var "hz.num.decoded") (.lit 2)))))
      σ υ 8 := by
    simpa [υ, Expr.size] using Run.assign hsignEval
  have hnumυ : υ.vars "hz.num.decoded" = n := by
    simpa [υ] using hnum
  have hsignυ : υ.vars "rat.s" = zigzagSign n := by
    simp [υ]
  have hnumEvalυ : (Expr.var "hz.num.decoded").evalB B υ = some n := by
    simpa only [hnumυ] using
      (evalB_var (B := B) (σ := υ) (x := "hz.num.decoded")
        (by simpa only [hnumυ] using hn))
  have hsignEvalυ : (Expr.var "rat.s").evalB B υ = some (zigzagSign n) := by
    simpa only [hsignυ] using
      (evalB_var (B := B) (σ := υ) (x := "rat.s")
        (by simpa only [hsignυ, zigzagSign] using hsignB))
  have hdivEvalυ :
      (Expr.div (.var "hz.num.decoded") (.lit 2)).evalB B υ =
        some (n / 2) := by
    simpa only [Bop.apply_div] using
      (evalB_bin (op := .div) hnumEvalυ
        (evalB_lit (by omega : 2 < B))
        (by simpa only [Bop.apply_div] using hhalfB))
  have hmagEval :
      (Expr.add
        (.div (.var "hz.num.decoded") (.lit 2))
        (.var "rat.s")).evalB B υ =
          some (zigzagMagnitude n) := by
    simpa only [Bop.apply_add, zigzagMagnitude, zigzagSign] using
      (evalB_bin (op := .add) hdivEvalυ hsignEvalυ
        (by simpa only [Bop.apply_add, zigzagMagnitude, zigzagSign] using hmagB))
  let θ := υ.setVar "rat.n" (zigzagMagnitude n)
  have hmagRun : Run B
      (.assign "rat.n"
        (.add (.div (.var "hz.num.decoded") (.lit 2))
          (.var "rat.s"))) υ θ 6 := by
    simpa [θ, Expr.size] using Run.assign hmagEval
  have hdenθ : θ.vars "hz.den.decoded" = d := by
    simpa [θ, υ] using hden
  have hdenEval :
      (Expr.var "hz.den.decoded").evalB B θ = some d := by
    simpa only [hdenθ] using
      (evalB_var (B := B) (σ := θ) (x := "hz.den.decoded")
        (by simpa only [hdenθ] using hd))
  let τ := θ.setVar "rat.d" d
  have hdenRun : Run B
      (.assign "rat.d" (.var "hz.den.decoded"))
      θ τ 2 := by
    simpa [τ, Expr.size] using Run.assign hdenEval
  have hr : Run B prepareDecodedFraction σ τ 16 := by
    simpa [prepareDecodedFraction] using
      hsignRun.seq (hmagRun.seq hdenRun)
  refine ⟨τ, hr, ?_, ?_, ?_, ?_, ?_⟩
  · simp [τ, θ, υ]
  · simp [τ, θ]
  · simp [τ]
  · exact hr.frame_inp (by decide)
  · exact hr.out_eq (by decide)

/-- Canonical zero triple, used when the public rational decoder sees a
zero denominator. -/
def resetDecodedZero : Com :=
  .seq (.assign "rat.s" (.lit 0))
    (.seq (.assign "rat.n" (.lit 0))
      (.assign "rat.d" (.lit 1)))

theorem resetDecodedZero_spec (B : ℕ) (hB : 1 < B) :
    Spec B (fun _ => True) resetDecodedZero
      (fun _ τ => FractionOutput 0 τ) 6 := by
  intro σ _
  run_vcg
  all_goals simp [resetDecodedZero, FractionOutput,
    fractionValue, Env.setVar]

/-- The total canonicalizer includes Mathlib's zero-denominator behavior. -/
def canonicalizeDecodedFraction : Com :=
  .seq prepareDecodedFraction
    (.ite (.eq (.var "rat.d") (.lit 0))
      resetDecodedZero normalizeFraction)

/-- A decoded numerator and denominator become a canonical rational
fraction at bit cost governed by the imported Euclidean normalization. -/
theorem canonicalizeDecodedFraction_spec
    (B n d : ℕ) (hB : 2 < B)
    (hn : n < B) (hd : d < B) :
    Spec B
      (fun σ =>
        σ.vars "hz.num.decoded" = n ∧
        σ.vars "hz.den.decoded" = d)
      canonicalizeDecodedFraction
      (fun _ τ =>
        FractionOutput
          (mkRat (Equiv.intEquivNat.symm n) d) τ)
      (36 * d.size + 40) := by
  intro σ hσ
  obtain ⟨υ, hprepare, hs, hm, hdυ, _, _⟩ :=
    prepareDecodedFraction_spec B n d hB hn hd σ hσ
  have hsignBound : zigzagSign n ≤ 1 :=
    (zigzag_register_bounds n).1
  have hmagBound : zigzagMagnitude n < B :=
    (zigzagMagnitude_le_self n).trans_lt hn
  have hcond :
      (Cond.eq (.var "rat.d") (.lit 0)).evalB B υ =
        some (d == 0) := by
    simpa [hdυ] using
      (evalB_condEq
        (evalB_var (B := B) (σ := υ)
          (x := "rat.d")
          (by simpa [hdυ] using hd))
        (evalB_lit (by omega : 0 < B)))
  by_cases hz : d = 0
  · have htrue :
        (Cond.eq (.var "rat.d") (.lit 0)).evalB B υ =
          some true := by simpa [hz] using hcond
    obtain ⟨τ, hreset, hzero⟩ :=
      resetDecodedZero_spec B (by omega) υ trivial
    have hrun : Run B canonicalizeDecodedFraction
        σ τ (36 * d.size + 40) := by
      have hbranch := Run.ite_true
        (d := normalizeFraction) htrue hreset
      exact (hprepare.seq hbranch).mono (K' := 36 * d.size + 40) (by
        simp only [Cond.size, Expr.size]
        omega)
    refine ⟨τ, hrun, ?_⟩
    have hqzero := (zero_denominator_value n).1
    simpa [hz, hqzero] using hzero
  · have hpositive : 0 < d := Nat.pos_of_ne_zero hz
    obtain ⟨τ, hnormalize, hfrac⟩ :=
      normalizeFraction_output_spec B
        (zigzagSign n) (zigzagMagnitude n) d
        hsignBound hmagBound hd hpositive
        υ ⟨hm, hdυ, hs⟩
    have hfalse :
        (Cond.eq (.var "rat.d") (.lit 0)).evalB B υ =
          some false := by simpa [hz] using hcond
    have hbranch := Run.ite_false
      (c := resetDecodedZero) hfalse hnormalize
    have hrun : Run B canonicalizeDecodedFraction
        σ τ (36 * d.size + 40) := by
      exact (hprepare.seq hbranch).mono (K' := 36 * d.size + 40) (by
        simp only [Cond.size, Expr.size]
        omega)
    refine ⟨τ, hrun, ?_⟩
    simpa [fractionValue_inverseZigzag] using hfrac


/-- The canonical numerator and denominator never exceed the raw values
read from the two tracks (apart from denominator one for a zero raw
denominator). These bounds justify storage in the same IMP+ word type. -/
theorem decodedRational_register_bounds
    (B n d : ℕ) (hB : 1 < B)
    (hn : n < B) (hd : d < B) :
    (mkRat (Equiv.intEquivNat.symm n) d).num.natAbs < B ∧
    (mkRat (Equiv.intEquivNat.symm n) d).den < B := by
  by_cases hz : d = 0
  · subst d
    have hqzero := (zero_denominator_value n).1
    rw [hqzero]
    simp
    omega
  · have hpositive : 0 < d := Nat.pos_of_ne_zero hz
    have hmag := zigzagMagnitude_le_self n
    have hfields := fractionValue_num_den
      (zigzagSign n) (zigzagMagnitude n) d hpositive
    rw [fractionValue_inverseZigzag] at hfields
    rcases hfields with ⟨hnumField, hdenField⟩
    constructor
    · rw [hnumField]
      exact lt_of_le_of_lt
        (Nat.div_le_self _ _) (hmag.trans_lt hn)
    · rw [hdenField]
      exact lt_of_le_of_lt
        (Nat.div_le_self _ _) hd


/-- The height of the decoded rational is controlled directly by the two
natural-code values, including the zero-denominator branch. -/
theorem decodedRational_height
    (n d M : ℕ)
    (hn : n ≤ M) (hd : d ≤ M)
    (hM : 1 ≤ M) :
    Lax109476Proofs.RationalArithmeticBounds.Height
      (mkRat (Equiv.intEquivNat.symm n) d) M := by
  unfold Lax109476Proofs.RationalArithmeticBounds.Height
  by_cases hz : d = 0
  · subst d
    have hzero := (zero_denominator_value n).1
    rw [hzero]
    simp
    omega
  · have hpositive : 0 < d := Nat.pos_of_ne_zero hz
    have hfields := fractionValue_num_den
      (zigzagSign n) (zigzagMagnitude n) d hpositive
    rw [fractionValue_inverseZigzag] at hfields
    rcases hfields with ⟨hnumField, hdenField⟩
    constructor
    · rw [hnumField]
      exact (Nat.div_le_self _ _).trans
        ((zigzagMagnitude_le_self n).trans hn)
    · rw [hdenField]
      exact (Nat.div_le_self _ _).trans hd

/-- Normalize the raw decoded rational and write one canonical price in
the Lax three-array representation. -/
def canonicalizeAndStorePrice (a : String) : Com :=
  .seq canonicalizeDecodedFraction (storeReduced a)

theorem canonicalizeAndStorePrice_spec
    (B n d i : ℕ) (a : String)
    (prices : List ℚ)
    (hi : i < prices.length)
    (hB : 2 < B)
    (hn : n < B) (hd : d < B)
    (hiB : i < B) :
    let q := mkRat (Equiv.intEquivNat.symm n) d
    Spec B
      (fun σ =>
        Represents a prices σ ∧
        σ.vars "vec.i" = i ∧
        σ.vars "hz.num.decoded" = n ∧
        σ.vars "hz.den.decoded" = d)
      (canonicalizeAndStorePrice a)
      (fun _ τ => Represents a (prices.set i q) τ)
      (36 * d.size + 53) := by
  dsimp
  intro σ ⟨hrep, hindex, hnum, hden⟩
  let q := mkRat (Equiv.intEquivNat.symm n) d
  obtain ⟨υ, hcanon, hfrac⟩ :=
    canonicalizeDecodedFraction_spec B n d
      hB hn hd σ ⟨hnum, hden⟩
  have hrepυ : Represents a prices υ := by
    have harr : υ.arrs = σ.arrs :=
      hcanon.frame_arrs_eqOn (by decide)
    simpa [Represents, harr] using hrep
  have hindexυ : υ.vars "vec.i" = i := by
    rw [hcanon.frame_var "vec.i" (by decide)]
    exact hindex
  obtain ⟨τ, hstore, hstored⟩ :=
    storeReduced_spec B a prices q i hi
      (by omega) hiB
      (decodedRational_register_bounds B n d
        (by omega) hn hd).1
      (decodedRational_register_bounds B n d
        (by omega) hn hd).2
      υ ⟨hrepυ, hindexυ, hfrac⟩
  refine ⟨τ, ?_, hstored⟩
  simpa [canonicalizeAndStorePrice, q] using
    hcanon.seq hstore

end HZDecodedFractionRAM
end FairDivision.FE.Hardness
