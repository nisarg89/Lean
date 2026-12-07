import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGuardedPhysicalRAM
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphAdmissibilityGuardPolynomial
import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGraphWordAnswerPolynomial
import Mathlib.Tactic

/-!
# One physical RAM program and source-time bound for both graph branches

The public graph/HZ answer program is fixed. It terminates on every
canonical dense graph word, emitting the threshold answer when the
graph is admissible and the empty default otherwise.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZGuardedGraphWorkspaceSelector

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open HZGraphWordPreprocessorRAM
open HZGuardedGraphBackendRAM
open GraphWordAdmissibilityGuardRAM LiteralBitEmitterRAM
open Polynomial

variable (s : ThresholdMarketScale)

/-- A common source-step count for either graph-promise outcome. -/
noncomputable def guardedPhysicalGraphHZTime
    {n : ℕ} (G : ThresholdGraph n)
    (bits : List Bool) : ℕ :=
  if G.IsAdmissible then
    3 + readGraphWordAndCheckCost n +
      acceptedGraphHZBackendCost s G bits + 5
  else 3 + readGraphWordAndCheckCost n + 5

theorem guardedPhysicalGraphHZAnswer_initial_run
    {n : ℕ} (G : ThresholdGraph n)
    (bits : List Bool) :
    let x := graphHZPhysicalPayload G bits
    let B := s.totalGraphHZWordBound
      (thresholdGraphBits G) bits
    ∃ τ, Run B s.guardedPhysicalGraphHZAnswerRAM
        (initEnv
          (s.totalGraphHZExt (thresholdGraphBits G))
          (x.length :: x)) τ
        (guardedPhysicalGraphHZTime s G bits) ∧
      τ.out = guardedThresholdAnswerWords s G bits := by
  classical
  by_cases hG : G.IsAdmissible
  · obtain ⟨τ, hr, hout⟩ :=
      s.guardedPhysicalGraphHZAnswer_accept_initial
        G hG bits
    refine ⟨τ, ?_, ?_⟩
    · simpa [guardedPhysicalGraphHZTime, hG,
        Nat.add_assoc] using hr
    · simpa [guardedThresholdAnswerWords, hG]
        using hout
  · obtain ⟨τ, hr, hout⟩ :=
      s.guardedPhysicalGraphHZAnswer_reject_initial
        G hG bits
    refine ⟨τ, ?_, ?_⟩
    · simpa [guardedPhysicalGraphHZTime, hG] using hr
    · simpa [guardedThresholdAnswerWords, hG]
        using hout

/-- The accepted path uses the existing HZ cubic bound; the
rejected path is only the quadratic graph scan. -/
theorem guardedPhysicalGraphHZTime_polynomial
    {n : ℕ} (G : ThresholdGraph n)
    (bits : List Bool) :
    let P := (graphHZPhysicalPayload G bits).length
    guardedPhysicalGraphHZTime s G bits ≤
      (graphHZResourceCoefficient s + 1000) *
        (P + 1) ^ 3 := by
  let P := (graphHZPhysicalPayload G bits).length
  have hguard :=
    readGraphWordAndCheckCost_quadratic n
  have hn := (graphHZInput_dimensions G bits).1
  have hQ : (n + 1) ^ 2 ≤ (P + 1) ^ 2 := by
    have hm := Nat.mul_le_mul
      (show n + 1 ≤ P + 1 by omega)
      (show n + 1 ≤ P + 1 by omega)
    simpa only [pow_two] using hm
  have hQ3 : (P + 1) ^ 2 ≤ (P + 1) ^ 3 := by
    nlinarith
  have hguardMono := Nat.mul_le_mul_left 300 hQ
  by_cases hG : G.IsAdmissible
  · have hmain := graphHZAnswerSourceCost_polynomial
      s G hG bits
    have hcostBridge :
        guardedPhysicalGraphHZTime s G bits ≤
          graphHZAnswerSourceCost s G bits +
            readGraphWordAndCheckCost n + 20 := by
      simp only [guardedPhysicalGraphHZTime, hG,
        ↓reduceIte]
      dsimp [acceptedGraphHZBackendCost,
        graphHZAnswerSourceCost]
      omega
    nlinarith
  · have hcost :
        guardedPhysicalGraphHZTime s G bits =
          3 + readGraphWordAndCheckCost n + 5 := by
      simp [guardedPhysicalGraphHZTime, hG]
    rw [hcost]
    nlinarith

/-- Every canonical physical graph/HZ input word fits the selected
numeric bound, including degree-invalid graph words. -/
theorem totalGraphHZInitialInput_bounded
    {n : ℕ} (G : ThresholdGraph n)
    (bits : List Bool) :
    let x := graphHZPhysicalPayload G bits
    let B := s.totalGraphHZWordBound
      (thresholdGraphBits G) bits
    (initEnv
      (s.totalGraphHZExt (thresholdGraphBits G))
      (x.length :: x)).InpBounded B := by
  classical
  by_cases hG : G.IsAdmissible
  · have hExt : s.totalGraphHZExt
        (thresholdGraphBits G) = graphHZAnswerExt s G := by
      funext a
      exact s.totalGraphHZExt_on_admissible G hG a
    rw [s.totalGraphHZWordBound_on_admissible
      G hG bits, hExt]
    exact graphHZInitialInput_bounded s G hG bits
  · let L := (thresholdGraphBits G).length
    let A := bits.length
    let B := s.totalGraphHZWordBound (thresholdGraphBits G) bits
    let payload := graphHZPhysicalPayload G bits
    let k := L + A + 2
    have hB : B = 10 * k ^ 2 + 11 :=
      s.totalGraphHZWordBound_on_rejected G hG bits
    have hOne : 1 ≤ k := by dsimp [k]; omega
    have hLinear : k ≤ k ^ 2 := by
      simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left k hOne
    have hlen : payload.length ≤ k := by
      simp only [payload, k, L, A, graphHZPhysicalPayload, bitWords, List.length_cons,
        List.length_append, List.length_map]
      omega
    change ∀ v ∈ payload.length :: payload, v < B
    intro v hv
    rw [hB]
    rcases List.mem_cons.mp hv with rfl | hword
    · omega
    dsimp [payload, graphHZPhysicalPayload] at hword
    rcases List.mem_append.mp hword with hgraph | htail
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hgraph
      cases b <;> simp [bitWord] <;> omega
    · rcases List.mem_cons.mp htail with rfl | hbit
      · have hAnswerLen : bits.length ≤ k := by dsimp [k, A]; omega
        omega
      · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hbit
        cases b <;> simp [bitWord] <;> omega

end HZGuardedGraphWorkspaceSelector

namespace ThresholdMarketScale
export HZGuardedGraphWorkspaceSelector
  (guardedPhysicalGraphHZTime guardedPhysicalGraphHZTime_polynomial
    guardedPhysicalGraphHZAnswer_initial_run totalGraphHZInitialInput_bounded)
end ThresholdMarketScale

end FairDivision.FE.Hardness
