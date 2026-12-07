import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentProductPreprocessor
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentProductCenterData
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentProductValueScanFE
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentEtaMachine
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentProductOrdinaryWriter

/-!
# Counted ordinary product-preprocessing command

The command and its exact counted source specification are moved unchanged
from `FixedAgentFullOrdinaryPreprocessor`. That original facade imports this
module and retains the separate comparison-algorithm interpretation lemmas.
No algorithm or numerical bound is changed by this data/source boundary.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds

/-- The single preprocessor command uses the fixed agent count as
program syntax and reads every item-dependent count from the tape. -/
def fixedAgentFullOrdinaryPreprocessor (n : ℕ) : Com :=
  .seq fixedAgentProductPreprocessor
    (.seq fixedAgentProductValueScanProgram
      (.seq (fixedAgentEtaProgram n)
        fixedAgentWriteOrdinaryInput))

/-- Conditional counted RAM specification of the complete ordinary
preprocessor. The hypotheses are numeric word-fit facts, not semantic
oracles: the machine computes the product, integer table, value bound,
radius, and output words itself. -/
theorem fixedAgentFullOrdinaryPreprocessor_spec
    {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℚ)
    (B M MScaled : ℕ)
    (h1 : 1 < B) (hMB : M < B)
    (hmB : m < B) (hNB : n * m < B)
    (hM : 1 ≤ M) (hScaleB : 2 * M ^ 2 + 3 < B)
    (hInputHeight : ∀ q ∈
      List.ofFn (fixedAgentFlatRationalValues v), Height q M)
    (hInputIndexHeight : ∀ t,
      Height (fixedAgentFlatRationalValues v t) M)
    (hProduct : fixedAgentProductDenominator v ≤ M)
    (hScaledM : MScaled < B)
    (hScaledHeight : ∀ q ∈
      List.ofFn (fixedAgentProductCenter v),
      Height q MScaled)
    (hScaledWords : ∀ t : Fin (n * m),
      let p : Fin n × Fin m := finProdFinEquiv.symm t
      (fixedAgentProductIntegerValues v p.1 p.2).natAbs < B)
    (hEtaFit : FixedAgentEtaWordFit B n m
      (rationalTableValueBound
        (fixedAgentProductScaledValues v))) :
    Spec B
      (fun σ =>
        σ.inp = fixedAgentValuationWordTape v ∧
        σ.arrs "fe.reference.s" = List.replicate (n * m) 0 ∧
        σ.arrs "fe.reference.n" = List.replicate (n * m) 0 ∧
        σ.arrs "fe.reference.d" = List.replicate (n * m) 0 ∧
        (σ.arrs "fe.scaled.s").length = n * m ∧
        (σ.arrs "fe.scaled.n").length = n * m ∧
        (σ.arrs "fe.scaled.d").length = n * m)
      (fixedAgentFullOrdinaryPreprocessor n)
      (fun σ τ =>
        τ.out = σ.out ++
          sparseFEOrdinaryWordTape
            (fixedAgentProductCenter v)
            (fixedAgentEtaQ n m
              (rationalTableValueBound
                (fixedAgentProductScaledValues v))) ∧
        τ.inp = [])
      (((36 * (n * m) + 32) + 2 +
        ((13 * (n * m) + 8) + 2 +
          ((72 * M.size + 135) * (n * m) + 26))) +
        (16 * (n * m) + 10) +
        (24 * (n + 1) + 206) +
        (33 * (n * m) + 45)) := by
  let w := fixedAgentProductScaledValues v
  let V := rationalTableValueBound w
  let center := fixedAgentProductCenter v
  let xs := List.ofFn center
  let radius := fixedAgentEtaQ n m V
  have hPre := fixedAgentProductPreprocessor_spec
    v B M h1 hMB hmB hNB hM hScaleB
    hInputHeight hInputIndexHeight hProduct
  have hScan := fixedAgentProductValueScanProgram_spec
    v B h1 hNB hScaledWords
  have hEta := fixedAgentEtaProgram_spec
    B n m V hn hEtaFit
  have hWriter := fixedAgentWriteOrdinaryInput_spec
    B MScaled m xs radius h1 hScaledM hmB
    (by simpa [xs] using hNB) hScaledHeight
    (by simpa [radius, V,
      fixedAgentEtaQ_num_eq_one hn] using h1)
    (by simpa [radius, V,
      fixedAgentEtaQ_den_eq hn] using hEtaFit.denominator)
  intro σ hInput
  obtain ⟨υ, hrPre, hRepυ, hmυ, hNυ, hInpυ⟩ :=
    hPre σ hInput
  have hRepScan : Represents "fe.scaled"
      (List.ofFn fun t : Fin (n * m) =>
        let p : Fin n × Fin m := finProdFinEquiv.symm t
        (fixedAgentProductIntegerValues v p.1 p.2 : ℚ)) υ := hRepυ
  obtain ⟨ρ, hrScan, hVρ, hArrρ, hNρ⟩ :=
    hScan υ ⟨hRepScan, hNυ⟩
  have hmρ : ρ.vars "family.m" = m := by
    rw [hrScan.frame_var "family.m" (by decide)]
    exact hmυ
  obtain ⟨κ, hrEta, hRadiusκ, hmκ, _, hArrκ⟩ :=
    hEta ρ ⟨hmρ, by simpa [V, w] using hVρ⟩
  have hRepκ : Represents "fe.scaled" xs κ := by
    have hRepρ : Represents "fe.scaled" xs ρ := by
      simpa [xs, center, fixedAgentProductCenter, Represents,
        Function.comp_def, hArrρ] using hRepυ
    simpa [Represents, hArrκ] using hRepρ
  have hNκ : κ.vars "coordinate.n" = xs.length := by
    rw [hrEta.frame_var "coordinate.n" (by
      simp [fixedAgentEtaProgram, fixedAgentEtaDenominatorProgram,
        fixedAgentEtaRadiusRegisterProgram,
        Lax109476Proofs.RamNaturalPower.factorial,
        Lax109476Proofs.RamNaturalPower.factorialStep,
        Lax109476Proofs.RamNaturalPower.power,
        Lax109476Proofs.RamNaturalPower.powerStep, Com.wvars])]
    simpa [xs, center] using hNρ
  obtain ⟨τ, hrWriter, houtWriter⟩ :=
    hWriter κ ⟨hRepκ,
      by simpa [radius, V, w] using hRadiusκ,
      hmκ, hNκ⟩
  have hOutκ : κ.out = σ.out := by
    rw [hrEta.out_eq (by
      simp [fixedAgentEtaProgram, fixedAgentEtaDenominatorProgram,
        fixedAgentEtaRadiusRegisterProgram,
        Lax109476Proofs.RamNaturalPower.factorial,
        Lax109476Proofs.RamNaturalPower.factorialStep,
        Lax109476Proofs.RamNaturalPower.power,
        Lax109476Proofs.RamNaturalPower.powerStep, Com.NoWrite]),
      hrScan.out_eq (by decide),
      hrPre.out_eq (by decide)]
  have hInpτ : τ.inp = [] := by
    rw [hrWriter.frame_inp (by decide),
      hrEta.frame_inp (by
        simp [fixedAgentEtaProgram, fixedAgentEtaDenominatorProgram,
          fixedAgentEtaRadiusRegisterProgram,
          Lax109476Proofs.RamNaturalPower.factorial,
          Lax109476Proofs.RamNaturalPower.factorialStep,
          Lax109476Proofs.RamNaturalPower.power,
          Lax109476Proofs.RamNaturalPower.powerStep, Com.reads]),
      hrScan.frame_inp (by decide)]
    exact hInpυ
  refine ⟨τ, ?_, ?_, hInpτ⟩
  · have hLength : xs.length = n * m := by simp [xs, center]
    apply (hrPre.seq (hrScan.seq (hrEta.seq hrWriter))).mono
    rw [hLength]
    omega
  · rw [houtWriter, hOutκ]
    simpa [sparseFEOrdinaryWordTape,
      xs, center, radius, V, w, List.append_assoc]


end FairDivision.FE
