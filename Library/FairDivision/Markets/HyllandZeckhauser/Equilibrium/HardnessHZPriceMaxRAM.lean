import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPriceMinRAM

/-!
# Exact-rational maximum for unit clipping

The manuscript clips the affine price coordinate to `[0,1]`. After taking
its minimum with one, this fixed comparator and conditional copy take its
maximum with zero.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPriceMaxRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds

/-- Compare two reduced rationals and keep the greater in `left`. -/
def maximumStep : Com :=
  .seq Lax109476Proofs.RamComparison.compareFraction
    (.ite (.eq (.var "cmp.le") (.lit 1))
      (Lax109476Proofs.RamScalarCopy.copy "right" "left")
      .skip)

/-- The exact maximum uses one rational comparison and at most one
three-register copy. -/
theorem maximumStep_spec (B M : ℕ) (a b : ℚ)
    (hB : 2 * M ^ 2 + 3 < B)
    (ha : Height a M) (hb : Height b M) :
    Spec B
      (fun σ => Value "left" a σ ∧ Value "right" b σ)
      maximumStep
      (fun _ τ => Value "left" (max a b) τ ∧
        Value "right" b τ)
      60 := by
  intro σ ⟨hleft, hright⟩
  let s₁ := σ.vars "left.s"
  let n₁ := σ.vars "left.n"
  let d₁ := σ.vars "left.d"
  let s₂ := σ.vars "right.s"
  let n₂ := σ.vars "right.n"
  let d₂ := σ.vars "right.d"
  have hsign₁ : s₁ ≤ 1 := hleft.2.2.2
  have hsign₂ : s₂ ≤ 1 := hright.2.2.2
  have hn₁eq : n₁ = a.num.natAbs := hleft.2.1
  have hd₁eq : d₁ = a.den := hleft.2.2.1
  have hn₂eq : n₂ = b.num.natAbs := hright.2.1
  have hd₂eq : d₂ = b.den := hright.2.2.1
  have hleftValue :
      Lax109476Proofs.RamRational.fractionValue s₁ n₁ d₁ = a := hleft.1
  have hrightValue :
      Lax109476Proofs.RamRational.fractionValue s₂ n₂ d₂ = b := hright.1
  have hn₁ : n₁ ≤ M := by rw [hn₁eq]; exact ha.1
  have hd₁ : d₁ ≤ M := by rw [hd₁eq]; exact ha.2
  have hn₂ : n₂ ≤ M := by rw [hn₂eq]; exact hb.1
  have hd₂ : d₂ ≤ M := by rw [hd₂eq]; exact hb.2
  have hd₁pos : 0 < d₁ := by rw [hd₁eq]; exact a.den_pos
  have hd₂pos : 0 < d₂ := by rw [hd₂eq]; exact b.den_pos
  obtain ⟨τ, hcmp, hflagbound, hflag⟩ :=
    Lax109476Proofs.RamComparison.compareFraction_spec
      B M s₁ n₁ d₁ s₂ n₂ d₂ hB
      hsign₁ hsign₂ hn₁ hd₁ hn₂ hd₂ hd₁pos hd₂pos
      σ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hleftτ : Value "left" a τ := by
    unfold Value at hleft ⊢
    simpa only [hcmp.frame_var ("left" ++ ".s") (by decide),
      hcmp.frame_var ("left" ++ ".n") (by decide),
      hcmp.frame_var ("left" ++ ".d") (by decide)] using hleft
  have hrightτ : Value "right" b τ := by
    unfold Value at hright ⊢
    simpa only [hcmp.frame_var ("right" ++ ".s") (by decide),
      hcmp.frame_var ("right" ++ ".n") (by decide),
      hcmp.frame_var ("right" ++ ".d") (by decide)] using hright
  have hcompare : τ.vars "cmp.le" = 1 ↔ a ≤ b := by
    simpa only [hleftValue, hrightValue] using hflag
  have hflagB : τ.vars "cmp.le" < B := by
    have hsmall : 1 < B := by nlinarith
    exact hflagbound.trans_lt hsmall
  have honeB : 1 < B := by nlinarith
  have hcond :
      (Cond.eq (.var "cmp.le") (.lit 1)).evalB B τ =
        some (τ.vars "cmp.le" == 1) :=
    evalB_condEq (evalB_var hflagB) (evalB_lit honeB)
  by_cases hab : a ≤ b
  · have hflagOne : τ.vars "cmp.le" = 1 := hcompare.mpr hab
    have htrue :
        (Cond.eq (.var "cmp.le") (.lit 1)).evalB B τ =
          some true := by simpa [hflagOne] using hcond
    have hdisjoint : Lax109476Proofs.RamCopy.Disjoint
        "right" "left" := by
      simp [Lax109476Proofs.RamCopy.Disjoint, Lax109476Proofs.RamCopy.suffixes]
    obtain ⟨υ, hcopy, hleftυ⟩ :=
      Lax109476Proofs.RamScalarCopy.copy_spec
        B "right" "left" b honeB
        (hb.1.trans_lt (by nlinarith : M < B))
        (hb.2.trans_lt (by nlinarith : M < B))
        hdisjoint τ hrightτ
    have hrightυ : Value "right" b υ := by
      unfold Value at hrightτ ⊢
      simpa only [hcopy.frame_var ("right" ++ ".s") (by decide),
        hcopy.frame_var ("right" ++ ".n") (by decide),
        hcopy.frame_var ("right" ++ ".d") (by decide)] using hrightτ
    have hrun : Run B maximumStep σ υ 60 := by
      have hbranch : Run B
          (.ite (.eq (.var "cmp.le") (.lit 1))
            (Lax109476Proofs.RamScalarCopy.copy "right" "left") .skip) τ υ 10 := by
        simpa only [Cond.size, Expr.size] using
          Run.ite_true (d := Com.skip) htrue hcopy
      simpa only [maximumStep] using
        (hcmp.seq hbranch).mono (K' := 60) (by omega)
    refine ⟨υ, hrun, ?_, hrightυ⟩
    simpa [max_eq_right hab] using hleftυ
  · have hflagZero : τ.vars "cmp.le" ≠ 1 := by
      intro h
      exact hab (hcompare.mp h)
    have hfalse :
        (Cond.eq (.var "cmp.le") (.lit 1)).evalB B τ =
          some false := by simpa [hflagZero] using hcond
    have hrun : Run B maximumStep σ τ 60 := by
      have hskip : Run B Com.skip τ τ 1 := Run.skip
      have hbranch : Run B
          (.ite (.eq (.var "cmp.le") (.lit 1))
            (Lax109476Proofs.RamScalarCopy.copy "right" "left") .skip) τ τ 5 := by
        simpa only [Cond.size, Expr.size] using
          Run.ite_false
            (c := Lax109476Proofs.RamScalarCopy.copy "right" "left")
            hfalse hskip
      simpa only [maximumStep] using
        (hcmp.seq hbranch).mono (K' := 60) (by omega)
    have hba : b ≤ a := le_of_lt (lt_of_not_ge hab)
    refine ⟨τ, hrun, ?_, hrightτ⟩
    simpa [max_eq_left hba] using hleftτ

end HZPriceMaxRAM
end FairDivision.FE.Hardness
