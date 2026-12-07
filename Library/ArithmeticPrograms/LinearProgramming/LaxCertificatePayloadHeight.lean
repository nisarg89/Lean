import ArithmeticPrograms.LinearProgramming.LaxOptimalCertificateFlatPayload
import Lax109476Proofs.RationalArithmeticBounds

/-!
# Canonical LP payload heights from its literal words

These two generic certificate-encoding lemmas are moved once from
`FE.FixedAgentParetoReplyHeight`, preserving their original names and proofs.
No Pareto program or solver call is needed to read a literal numerator or
denominator from an encoded rational vector.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.RationalEncoding Lax109476.RationalCertificates
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.Optimization

theorem rationalPareto_encodeVector_height
    {N : ℕ} (x : Fin N → ℚ) (M : ℕ)
    (hWords : ∀ u ∈ encodeVector x, u ≤ M) :
    ∀ j : Fin N, Height (x j) M := by
  intro j
  have hx : x j ∈ List.ofFn x :=
    List.mem_ofFn.mpr ⟨j, rfl⟩
  have hnum : (x j).num.natAbs ∈ encodeVector x := by
    simp only [encodeVector, List.mem_flatMap]
    exact ⟨x j, hx, by simp [encodeRational]⟩
  have hden : (x j).den ∈ encodeVector x := by
    simp only [encodeVector, List.mem_flatMap]
    exact ⟨x j, hx, by simp [encodeRational]⟩
  exact ⟨hWords _ hnum, hWords _ hden⟩

theorem rationalPareto_optimalPayload_height_of_reply_words
    {R S : ℕ} (x : Fin S → ℚ) (y : Fin R → ℚ)
    (M : ℕ)
    (hWords : ∀ u ∈ encodeCertificate (.optimal x y), u ≤ M) :
    ∀ j : Fin (S + R),
      Height (flatOptimalPayload x y j) M := by
  have hPayloadWords :
      ∀ u ∈ encodeVector (flatOptimalPayload x y), u ≤ M := by
    intro u hu
    exact hWords u (by
      rw [encodeOptimalCertificate_flat]
      simp [hu])
  exact rationalPareto_encodeVector_height
    (flatOptimalPayload x y) M hPayloadWords

end FairDivision.FE
