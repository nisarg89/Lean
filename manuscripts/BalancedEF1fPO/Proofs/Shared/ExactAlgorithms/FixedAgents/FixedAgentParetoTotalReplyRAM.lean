import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoLaxDecision
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoOptimalReplyRAM
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoNonoptimalReplyRAM
import ArithmeticPrograms.LinearProgramming.LaxOptimalCertificateFlatPayload
import Mathlib.Tactic

/-!
# All three rational LP certificate tags give one Boolean Pareto answer

The exact solver returns a canonical certificate. The same physical
reader handles optimal, infeasible, and unbounded tags; the last two
emit false. The boxed FE LP mathematically rules out an unbounded
valid certificate, but the command remains total on that tag.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.RationalEncoding
open Lax109476.RationalCertificates
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.Optimization

/-- One command and one polynomial parser budget work for every valid
canonical solver reply. The payload-height premise is needed only on
the optimal branch, where the represented vector is actually read. -/
theorem rationalParetoTotalReply_spec
    {n m : ℕ}
    (cert : Certificate
      (rationalParetoLaxRows n m)
      (rationalParetoLaxColumns n m))
    (B M : ℕ) (source : String)
    (hB : 2 < B) (hM : M < B) (hMOne : 1 ≤ M)
    (hN : rationalParetoLaxColumns n m +
      rationalParetoLaxRows n m < B)
    (hInput : (encodeCertificate cert).length < B)
    (hWords : ∀ u ∈ encodeCertificate cert, u ≤ M)
    (hPayload : ∀ (x : Fin (rationalParetoLaxColumns n m) → ℚ)
      (y : Fin (rationalParetoLaxRows n m) → ℚ),
      cert = .optimal x y →
        ∀ j : Fin (rationalParetoLaxColumns n m +
          rationalParetoLaxRows n m),
          Height (flatOptimalPayload x y j) M) :
    let N := rationalParetoLaxColumns n m +
      rationalParetoLaxRows n m
    Spec B
      (fun σ => Represents source (List.replicate N 0) σ ∧
        σ.inp = encodeCertificate cert ∧
        σ.vars "input.remaining" =
          (encodeCertificate cert).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B ∧ σ.vars "vec.n" = N ∧
        σ.vars "fe.margin.index" =
          (rationalParetoColumnCode n m (.inr ())).val)
      (rationalParetoOptimalReplyCommand source)
      (fun σ τ => τ.out = σ.out ++
        [rationalParetoCertificateBit cert])
      (((36 * M.size + 82) * N + 40) + 30) := by
  dsimp
  cases cert with
  | optimal x y =>
      have hVector : ∀ u ∈ encodeVector
          (flatOptimalPayload x y), u ≤ M := by
        intro u hu
        exact hWords u (by
          rw [encodeOptimalCertificate_flat]
          simp [hu])
      have hOptimal :=
        rationalParetoOptimalReplyCommand_optimal_spec
          x y B M source hB hM hMOne
          (by simpa [rationalParetoLaxRows,
            rationalParetoLaxColumns] using hN)
          hInput hVector (hPayload x y rfl)
      intro σ hσ
      obtain ⟨τ, hr, hout⟩ := hOptimal σ hσ
      refine ⟨τ, hr.mono (by
        dsimp only [rationalParetoLaxRows, rationalParetoLaxColumns]
        omega), ?_⟩
      simpa [rationalParetoCertificateBit] using hout
  | infeasible y =>
      have hRest : encodeCertificate
          (Certificate.infeasible y : Certificate
            (rationalParetoLaxRows n m) (rationalParetoLaxColumns n m)) =
          1 :: encodeVector y := by rfl
      have hNonoptimal :=
        rationalParetoOptimalReplyCommand_nonoptimal_spec
          B M (rationalParetoLaxColumns n m +
            rationalParetoLaxRows n m)
          source 1 (encodeVector y) hB hM
          (by decide) (by omega)
          (by simpa [hRest] using hInput)
          (by simpa [hRest] using hWords)
      intro σ hσ
      obtain ⟨hRep, hinp, hremain, hvalid,
        hbounded, hvec, hmargin⟩ := hσ
      obtain ⟨τ, hr, hout⟩ := hNonoptimal σ
        ⟨by simpa [hRest] using hinp,
          by simpa [hRest] using hremain,
          hvalid, hbounded⟩
      refine ⟨τ, hr.mono (by omega), ?_⟩
      simpa [rationalParetoCertificateBit] using hout
  | unbounded x d =>
      have hRest : encodeCertificate
          (Certificate.unbounded x d : Certificate
            (rationalParetoLaxRows n m) (rationalParetoLaxColumns n m)) =
          2 :: (encodeVector x ++ encodeVector d) := by rfl
      have hNonoptimal :=
        rationalParetoOptimalReplyCommand_nonoptimal_spec
          B M (rationalParetoLaxColumns n m +
            rationalParetoLaxRows n m)
          source 2 (encodeVector x ++ encodeVector d)
          hB hM (by decide) (by
            apply hWords
            simp [hRest])
          (by simpa [hRest] using hInput)
          (by simpa [hRest] using hWords)
      intro σ hσ
      obtain ⟨hRep, hinp, hremain, hvalid,
        hbounded, hvec, hmargin⟩ := hσ
      obtain ⟨τ, hr, hout⟩ := hNonoptimal σ
        ⟨by simpa [hRest] using hinp,
          by simpa [hRest] using hremain,
          hvalid, hbounded⟩
      refine ⟨τ, hr.mono (by omega), ?_⟩
      simpa [rationalParetoCertificateBit] using hout

end FairDivision.FE
