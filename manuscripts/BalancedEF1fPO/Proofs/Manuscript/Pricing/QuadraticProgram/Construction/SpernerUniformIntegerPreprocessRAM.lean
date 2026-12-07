import BalancedEF1fPO.Proofs.Manuscript.Pricing.Labels.Geometry.SpernerSelectedIntegerData
import BalancedEF1fPO.Proofs.Manuscript.Pricing.QuadraticProgram.KKT.SpernerGramDenominatorRAM
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentProductPreprocessor
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentProductScaleFEPolynomial
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentProductValueScanFE
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentProductValueBits
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentProductInputWordBits
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentGroupedRationalWriter
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.UtilitySpaceParetoGap
import Mathlib.Tactic

/-!
# Uniform original-valuation scaling, V scan and Pareto-gap preprocessing

This is one source command for all n and m in the n<=m membership branch.
It reads n and the original grouped rational table, reuses the upstream
product-of-denominators scaling command, scans V=max(1,max |integer value|),
and computes the uniform utility-space Gram denominator D. It emits only
computed numerical data and the original integerized valuation table.

The Gram bound is the certificate's already recorded weaker denominator,
so choosing delta with it is valid and has polynomial encoding length.
The common-label separation denominator and mesh remain a distinct stage.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FairDivision.FE.SpernerUniformIntegerPreprocessRAM

open FairDivision.FE
open SpernerGramDenominatorRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.RationalSizeBounds
open Lax759944.BinaryWordEncoding

def scaledHeight (L : ℕ) : ℕ := 2 ^ (2 + 2 * L)

def wordBound (a : Case) : ℕ :=
  let L := rationalTableInputBits a.values
  let M := fixedAgentProductScaleM L
  2 * M ^ 2 + scaledHeight L + 4 * (n a * a.m) + n a + a.m + V a +
    gramBase (n a + 1) (coefficient a) + 2 * a.m + 100

/-- The gap LP has n+1 equality rows and coefficient envelope 2mV+1. -/
def setupGap : Com :=
  .seq (.assign "gap.rows" (.add (.var "instance.n") (.lit 1)))
    (.assign "gap.coeff"
      (.add (.mul (.mul (.lit 2) (.var "family.m")) (.var "value.max")) (.lit 1)))

def emitHeader : Com :=
  .seq (.write (.var "instance.n")) (.seq (.write (.var "value.max"))
    (.seq (.write (.var "gap.D")) (.seq (.write (.var "family.m"))
      (.write (.var "coordinate.n")))))

def program : Com :=
  .seq (.read "instance.n") (.seq fixedAgentProductPreprocessor
    (.seq fixedAgentProductValueScanProgram (.seq setupGap
      (.seq makeGram (.seq emitHeader (fixedAgentWriteGroupedRationals "fe.scaled"))))))

def runCost (a : Case) : ℕ :=
  let N := n a * a.m
  let M := fixedAgentProductScaleM (rationalTableInputBits a.values)
  1 + ((36 * N + 32) + 2 + ((13 * N + 8) + 2 + ((72 * M.size + 135) * N + 26))) +
    (16 * N + 10) + 12 + (24 * (n a + 1) + 34) + 10 + (33 * N + 25)

theorem resources (a : Case) :
    let L := rationalTableInputBits a.values
    let M := fixedAgentProductScaleM L
    let B := wordBound a
    1 < B ∧ M < B ∧ a.m < B ∧ n a * a.m < B ∧ n a < B ∧
      2 * M ^ 2 + 3 < B ∧ scaledHeight L < B ∧ V a < B ∧
      gramBase (n a + 1) (coefficient a) < B ∧
      2 * a.m < B := by
  dsimp only
  have hM : fixedAgentProductScaleM (rationalTableInputBits a.values) ≤
      fixedAgentProductScaleM (rationalTableInputBits a.values) ^ 2 := Nat.le_self_pow (by decide) _
  dsimp only [wordBound]
  omega

theorem scaled_height (a : Case) :
    ∀ q ∈ List.ofFn (fixedAgentFlatRationalValues (scaled a)),
      Height q (scaledHeight (rationalTableInputBits a.values)) := by
  intro q hq
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hq
  let p : Fin (a.d + 1) × Fin a.m := finProdFinEquiv.symm t
  have hbits := fixedAgentProductIntegerValues_bits_le a.values p.1 p.2
  have hmag : (fixedAgentProductIntegerValues a.values p.1 p.2).natAbs ≤
      scaledHeight (rationalTableInputBits a.values) := by
    apply le_of_lt
    exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide)
      (by omega))
  change Height (fixedAgentProductScaledValues a.values p.1 p.2) (scaledHeight (rationalTableInputBits a.values))
  rw [fixedAgentProductScaledValues_eq_integer a.values p.1 p.2]
  refine ⟨by simpa only [Rat.num_intCast] using hmag,?_⟩
  exact Nat.one_le_pow _ _ (by decide)

theorem scaled_word (a : Case) (t : Fin (n a * a.m)) :
    let p := finProdFinEquiv.symm t
    (fixedAgentProductIntegerValues a.values p.1 p.2).natAbs < wordBound a := by
  have hheight := scaled_height a
    (fixedAgentFlatRationalValues (scaled a) t) (List.mem_ofFn.mpr ⟨t, rfl⟩)
  have hs : scaledHeight (rationalTableInputBits a.values) < wordBound a :=
    (resources a).2.2.2.2.2.2.1
  let p : Fin (a.d + 1) × Fin a.m := finProdFinEquiv.symm t
  have hmag := hheight.1
  change (fixedAgentProductScaledValues a.values p.1 p.2).num.natAbs ≤ _ at hmag
  rw [fixedAgentProductScaledValues_eq_integer a.values p.1 p.2,Rat.num_intCast] at hmag
  exact hmag.trans_lt hs

/-- The exact scaled value maximum has its original-input bit bound. -/
theorem V_size (a : Case) : (V a).size ≤ 2 + 2 * rationalTableInputBits a.values :=
  fixedAgentProductValueBound_bits_le_inputBits a.values

theorem setupGap_spec (a : Case) :
    Spec (wordBound a)
      (fun σ => σ.vars "instance.n" = n a ∧ σ.vars "family.m" = a.m ∧
        σ.vars "value.max" = V a)
      setupGap
      (fun σ τ => τ.vars "gap.rows" = n a + 1 ∧
        τ.vars "gap.coeff" = coefficient a ∧ τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out) 12 := by
  obtain ⟨h1, _, hm, _, hn, _, _, hV, hg, h2m⟩ := resources a
  dsimp only [gramBase] at hg
  have hrows : n a + 1 < wordBound a := by omega
  have hcoeff : coefficient a < wordBound a := by omega
  have hproduct : 2 * a.m * V a < wordBound a := by
    unfold coefficient at hcoeff
    omega
  intro σ hσ
  unfold setupGap
  run_vcg <;> simp_all [coefficient, Expr.size]

theorem program_spec (a : Case) :
    Spec (wordBound a)
      (fun σ => σ = initEnv
        (fun name => if name ∈ ["fe.reference.s", "fe.reference.n", "fe.reference.d",
          "fe.scaled.s", "fe.scaled.n", "fe.scaled.d"] then n a * a.m else 0)
        (inputWords a))
      program (fun _ τ => τ.out = outputWords a) (runCost a) := by
  let L := rationalTableInputBits a.values
  let M := fixedAgentProductScaleM L
  let B := wordBound a
  let xs := List.ofFn (fixedAgentFlatRationalValues (scaled a))
  obtain ⟨h1, hM, hm, hN, hn, hArith, hS, hV, hGram, _⟩ := resources a
  have hInputHeight : ∀ t, Height (fixedAgentFlatRationalValues a.values t) M :=
    fixedAgentFlatRational_height_le_inputBits a.values L le_rfl
  have hProduct : fixedAgentProductDenominator a.values ≤ M :=
    fixedAgentProductDenominator_le_inputBound a.values L le_rfl
  have hScale := fixedAgentProductPreprocessor_spec a.values B M h1 hM hm hN
    (Nat.one_le_pow _ _ (by decide)) hArith
    (by intro q hq; obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hq; exact hInputHeight t)
    hInputHeight hProduct
  have hScan := fixedAgentProductValueScanProgram_spec a.values B h1 hN (scaled_word a)
  intro σ hinit
  let σn : Env := {σ.setVar "instance.n" (n a) with
    inp := fixedAgentValuationWordTape a.values}
  have hread : Run B (.read "instance.n") σ σn 1 := by
    apply Run.read
    simp [hinit, inputWords, initEnv]
  obtain ⟨υ, hscale, hscaled, hitems, hcount, _⟩ := hScale σn
    ⟨rfl, by simp [σn, hinit, initEnv,n], by simp [σn, hinit, initEnv,n],
      by simp [σn, hinit, initEnv,n], by simp [σn, hinit, initEnv,n],
      by simp [σn, hinit, initEnv,n], by simp [σn, hinit, initEnv,n]⟩
  obtain ⟨ρ, hscan, hvalue, harr, hcountρ⟩ := hScan υ ⟨hscaled, hcount⟩
  have hnρ : ρ.vars "instance.n" = n a := by
    rw [(hscale.seq hscan).frame_var _ (by decide)]
    simp [σn, Env.setVar]
  have hmρ : ρ.vars "family.m" = a.m :=
    (hscan.frame_var _ (by decide)).trans hitems
  obtain ⟨ξ, hsetup, hrows, hcoeff, _, _, _⟩ :=
    setupGap_spec a ρ ⟨hnρ, hmρ, hvalue⟩
  obtain ⟨η, hgram, hD, _, _, _, _, _⟩ :=
    (makeGram_spec (n a + 1) (coefficient a) B hGram) ξ ⟨hrows, hcoeff⟩
  have hpre := hread.seq (hscale.seq (hscan.seq (hsetup.seq hgram)))
  have hscaledη : Represents "fe.scaled" xs η := by
    have values : xs = List.ofFn (fun t : Fin ((a.d + 1) * a.m) =>
        let p := finProdFinEquiv.symm t
        (fixedAgentProductIntegerValues a.values p.1 p.2 : ℚ)) := by
      apply congrArg List.ofFn
      funext t
      let p : Fin (a.d + 1) × Fin a.m := finProdFinEquiv.symm t
      exact fixedAgentProductScaledValues_eq_integer a.values p.1 p.2
    unfold Represents
    rw [(hscan.seq (hsetup.seq hgram)).frame_arrs_eqOn (by decide),values]
    exact hscaled
  have hnη : η.vars "instance.n" = n a :=
    ((hscan.seq (hsetup.seq hgram)).frame_var _ (by decide)).trans
      ((hscale.frame_var _ (by decide)).trans (by simp [σn, Env.setVar]))
  have hmη : η.vars "family.m" = a.m :=
    ((hscan.seq (hsetup.seq hgram)).frame_var _ (by decide)).trans hitems
  have hVη : η.vars "value.max" = V a :=
    ((hsetup.seq hgram).frame_var _ (by decide)).trans hvalue
  have hNη : η.vars "coordinate.n" = n a * a.m :=
    ((hsetup.seq hgram).frame_var _ (by decide)).trans hcountρ
  have hDword : D a < B := by
    unfold D
    dsimp only [gramBase] at hGram
    omega
  obtain ⟨κ, hheader, houtHeader, hvarsHeader, harrHeader⟩ :
      ∃ κ, Run B emitHeader η κ 10 ∧
        κ.out = η.out ++ [n a, V a, D a, a.m, n a * a.m] ∧
        κ.vars = η.vars ∧ κ.arrs = η.arrs := by
    unfold emitHeader
    run_vcg <;> simp_all [D, Expr.size, List.append_assoc]
  obtain ⟨τ, hgroup, houtGroup, _, _⟩ :=
    (fixedAgentWriteGroupedRationals_spec B (scaledHeight L) "fe.scaled" xs
      h1 hS (by simpa [xs] using hN) (scaled_height a))
      κ ⟨by unfold Represents at *; rw [harrHeader]; exact hscaledη,
        by simpa [hvarsHeader, xs] using hNη⟩
  refine ⟨τ, ?_, ?_⟩
  · exact (hread.seq (hscale.seq (hscan.seq (hsetup.seq (hgram.seq (hheader.seq hgroup)))))).mono
      (by simp [runCost,L,M,xs,n] <;> omega)
  · change τ.out = outputWords a
    rw [houtGroup, houtHeader, hpre.out_eq (by decide), hinit]
    simp [outputWords, fixedAgentValuationWordTape, xs, initEnv, List.append_assoc]

end FairDivision.FE.SpernerUniformIntegerPreprocessRAM
