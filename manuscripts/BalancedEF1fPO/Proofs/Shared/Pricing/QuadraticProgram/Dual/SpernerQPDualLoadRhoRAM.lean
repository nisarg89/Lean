import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryMemory
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPWeightSlopeRAM
import Lax109476Proofs.RamReadBody
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Costed FE query setup for the common shifted-weight slope

The reader has already normalized `rho` into a singleton triple. This
fixed command loads that triple into the left arithmetic registers and
copies `n` to the scalar-factor register used by the slope command.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPDualLoadRhoRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE

def loadRhoAndN : Com :=
  .seq (.assign "vec.i" (.lit 0))
    (.seq (loadLeft "fe.rho")
      (.assign "scale.factor" (.var "fe.n")))

theorem loadRhoAndN_spec (B M : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (h1 : 1 < B) (hMB : M < B) (hnB : q.n < B)
    (hrho : Height q.rho M) :
    Spec B
      (fun σ => q.Represented σ)
      loadRhoAndN
      (fun _ τ => q.Represented τ ∧
        LeftValue q.rho τ ∧
        τ.vars "scale.factor" = q.n ∧ τ.vars "vec.i" = 0)
      13 := by
  intro σ hq
  rcases hq with ⟨hn, hm, hD, hC, hv, hρ, hM₀,
    hlam, hw, hxi, hprice, hpositive⟩
  have hfirst : ∃ τ, Run B (.assign "vec.i" (.lit 0)) σ τ 2 ∧
      τ.vars "vec.i" = 0 := by
    run_vcg
    all_goals simp [Env.setVar]
  obtain ⟨τ₁, hr₁, hi₁⟩ := hfirst
  have hρ₁ : Represents "fe.rho" [q.rho] τ₁ :=
    Lax109476Proofs.RamReadBody.represents_frame
      "fe.rho" [q.rho] hρ hr₁ (by
        intro s hs
        simp only [List.mem_cons, List.mem_singleton,
          List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> decide)
  obtain ⟨τ₂, hr₂, hleftOut⟩ :=
    (loadLeft_spec B "fe.rho" [q.rho] 0
      (by simp) h1 (by omega)
      (by simpa using hrho.1.trans_lt hMB)
      (by simpa using hrho.2.trans_lt hMB))
      τ₁ ⟨hρ₁, hi₁⟩
  have hleft₂ : LeftValue q.rho τ₂ :=
    leftValue_of_output q.rho τ₂ (by simpa using hleftOut)
  have hn₂ : τ₂.vars "fe.n" = q.n :=
    (hr₂.frame_var "fe.n" (by decide)).trans
      ((hr₁.frame_var "fe.n" (by decide)).trans hn)
  have hlast : ∃ τ, Run B
      (.assign "scale.factor" (.var "fe.n")) τ₂ τ 2 ∧
      τ.vars "scale.factor" = q.n := by
    run_vcg
    all_goals simp_all [Env.setVar]
  obtain ⟨τ₃, hr₃, hfactor₃⟩ := hlast
  have hleft₃ : LeftValue q.rho τ₃ :=
    SpernerQPWeightSlopeRAM.left_frame hr₃ hleft₂
      (by decide) (by decide) (by decide)
  have hquery₃ : q.Represented τ₃ := by
    apply q.represented_frame
      (σ := σ) (τ := τ₃) (B := B) (K := 13)
      ⟨hn, hm, hD, hC, hv, hρ, hM₀,
        hlam, hw, hxi, hprice, hpositive⟩
      (by simpa only [loadRhoAndN] using
        (hr₁.seq (hr₂.seq hr₃)))
    · intro f hf
      simp only [List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> decide
    · intro a ha s hs
      change a ++ s ∉ ([] : List String)
      simp
  refine ⟨τ₃, ?_, hquery₃, hleft₃, hfactor₃, ?_⟩
  · simpa only [loadRhoAndN] using hr₁.seq (hr₂.seq hr₃)
  · exact (hr₃.frame_var "vec.i" (by decide)).trans
      ((hr₂.frame_var "vec.i" (by decide)).trans hi₁)

end FairDivision.FE.SpernerQPDualLoadRhoRAM
