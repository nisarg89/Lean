import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentGroupedRationalWriter
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Witnesses.SparseExplicitMinorSection5OrdinaryInputData
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.SparseExplicitMinorWriterCore
import Lax109476Proofs.RamRationalScalars

/-!
# Emit the ordinary selected-minor input from a computed FE table

The preprocessor's scaled integer table is represented in `fe.scaled`.
After the explicit radius is stored in `fe.radius`, this fixed IMP+
command emits exactly the ordinary selected-minor logical word tape.
The two-word header and three grouped rational blocks match the
existing input reader.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds

/-- The two-word ordinary-input header. -/
def fixedAgentWriteOrdinaryHeader : Com :=
  .seq (.write (.var "family.m"))
    (.write (.var "coordinate.n"))

/-- The fixed output program uses no dimensions in its syntax. -/
def fixedAgentWriteOrdinaryInput : Com :=
  .seq fixedAgentWriteOrdinaryHeader
    (.seq (fixedAgentWriteGroupedRationals "fe.scaled")
      sparseFEWriteExpandedRadius)

/-- A rational scalar survives any command that does not write its
three physical representation registers. -/
theorem fixedAgentValue_frame
    {B K : ℕ} {c : Com} {σ τ : Env}
    (hRun : Run B c σ τ K) (name : String) (q : ℚ)
    (hs : name ++ ".s" ∉ c.wvars)
    (hn : name ++ ".n" ∉ c.wvars)
    (hd : name ++ ".d" ∉ c.wvars)
    (hValue : Value name q σ) : Value name q τ := by
  rcases hValue with ⟨hFraction, hNum, hDen, hSign⟩
  have hS := hRun.frame_var (name ++ ".s") hs
  have hN := hRun.frame_var (name ++ ".n") hn
  have hD := hRun.frame_var (name ++ ".d") hd
  exact ⟨by simpa [hS, hN, hD] using hFraction,
    by simpa [hN] using hNum,
    by simpa [hD] using hDen,
    by simpa [hS] using hSign⟩

/-- The header writes precisely `[m, N]` and leaves RAM storage alone. -/
theorem fixedAgentWriteOrdinaryHeader_spec
    (B m N : ℕ) (hmB : m < B) (hNB : N < B) :
    Spec B
      (fun σ => σ.vars "family.m" = m ∧
        σ.vars "coordinate.n" = N)
      fixedAgentWriteOrdinaryHeader
      (fun σ τ => τ.out = σ.out ++ [m, N] ∧
        τ.vars = σ.vars ∧ τ.arrs = σ.arrs)
      4 := by
  intro σ ⟨hm, hN⟩
  run_vcg
  all_goals simp_all [fixedAgentWriteOrdinaryHeader,
    Env.setVar, List.append_assoc]

/-- A counted writer for the ordinary logical tape. -/
theorem fixedAgentWriteOrdinaryInput_spec
    (B M m : ℕ) (xs : List ℚ) (radius : ℚ)
    (h1 : 1 < B) (hMB : M < B)
    (hmB : m < B) (hNB : xs.length < B)
    (hHeight : ∀ q ∈ xs, Height q M)
    (hRadiusNum : radius.num.natAbs < B)
    (hRadiusDen : radius.den < B) :
    Spec B
      (fun σ =>
        Represents "fe.scaled" xs σ ∧
        Value "fe.radius" radius σ ∧
        σ.vars "family.m" = m ∧
        σ.vars "coordinate.n" = xs.length)
      fixedAgentWriteOrdinaryInput
      (fun σ τ =>
        τ.out = σ.out ++ [m, xs.length] ++
          xs.map rationalSign ++
          xs.map (fun q => q.num.natAbs) ++
          xs.map (fun q => q.den) ++
          Lax109476.RationalEncoding.encodeRational radius)
      (33 * xs.length + 45) := by
  have hHeader := fixedAgentWriteOrdinaryHeader_spec
    B m xs.length hmB hNB
  have hGroup := fixedAgentWriteGroupedRationals_spec
    B M "fe.scaled" xs h1 hMB hNB hHeight
  have hRadius := sparseFEWriteExpandedRadius_spec
    B radius h1 hRadiusNum hRadiusDen
  intro σ ⟨hRep, hValue, hm, hCount⟩
  obtain ⟨υ, hrHeader, houtHeader, hVarsHeader,
    hArrHeader⟩ := hHeader σ ⟨hm, hCount⟩
  have hRepυ : Represents "fe.scaled" xs υ := by
    simpa [Represents, hArrHeader] using hRep
  have hCountυ : υ.vars "coordinate.n" = xs.length := by
    rw [hVarsHeader]
    exact hCount
  obtain ⟨ρ, hrGroup, houtGroup, hArrGroup,
    _⟩ := hGroup υ ⟨hRepυ, hCountυ⟩
  have hValueυ : Value "fe.radius" radius υ := by
    simpa [Value, hVarsHeader] using hValue
  have hValueρ : Value "fe.radius" radius ρ :=
    fixedAgentValue_frame hrGroup "fe.radius" radius
      (by decide) (by decide) (by decide) hValueυ
  obtain ⟨τ, hrRadius, houtRadius, _, _⟩ :=
    hRadius ρ hValueρ
  refine ⟨τ, ?_, ?_⟩
  · have hClock : 4 + ((33 * xs.length + 25) + 16) =
        33 * xs.length + 45 := by omega
    simpa only [fixedAgentWriteOrdinaryInput, hClock] using
      hrHeader.seq (hrGroup.seq hrRadius)
  · dsimp only
    rw [houtRadius, houtGroup, houtHeader]

end FairDivision.FE
