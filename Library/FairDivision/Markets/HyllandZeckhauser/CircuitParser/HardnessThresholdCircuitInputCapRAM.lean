import Lax109476Proofs.RamInput
import Mathlib.Tactic

/-!
# Physical input-length cap for public circuit dimensions

After the length word has been consumed, this fixed assignment stores
four times one plus the physical Boolean-word count. A later binary
scanner stops updating its place and value registers at this cap.
Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitInputCapRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput

/-- A fixed RAM instruction preparing the dimension scanner's cap. -/
def prepareInputCap : Com :=
  .assign "input.cap"
    (.mul (.lit 4)
      (.add (.var "input.remaining") (.lit 1)))

/-- The cap is an exact function of the physical input length.
All source input and validity registers remain unchanged. -/
theorem prepareInputCap_spec
    (B L : ℕ)
    (hB : 4 * (L + 1) < B) :
    Spec B
      (fun σ =>
        σ.vars "input.remaining" = L ∧
        σ.InpBounded B)
      prepareInputCap
      (fun σ τ =>
        τ.vars "input.cap" = 4 * (L + 1) ∧
        τ.vars "input.remaining" = L ∧
        τ.vars "input.valid" =
          σ.vars "input.valid" ∧
        τ.inp = σ.inp ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      6 := by
  intro σ ⟨hremaining, hbounded⟩
  have hfour : 4 < B := by
    have hpositive : 4 ≤ 4 * (L + 1) := by
      nlinarith
    omega
  have hL : L < B := by omega
  have hplus : L + 1 < B := by omega
  have hevalPlus :
      (Expr.add (.var "input.remaining")
        (.lit 1)).evalB B σ =
          some (L + 1) := by
    simpa only [Bop.apply_add, hremaining] using
      (evalB_bin (op := .add)
        (evalB_var (B := B) (σ := σ)
          (x := "input.remaining")
          (by simpa only [hremaining] using hL))
        (evalB_lit (by omega : 1 < B))
        (by simpa only [Bop.apply_add,hremaining] using hplus))
  have hevalCap :
      (Expr.mul (.lit 4)
        (.add (.var "input.remaining")
          (.lit 1))).evalB B σ =
            some (4 * (L + 1)) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) (evalB_lit hfour)
        hevalPlus
        (by simpa only [Bop.apply_mul] using hB))
  let τ := σ.setVar "input.cap" (4 * (L + 1))
  have hr : Run B prepareInputCap σ τ 6 := by
    simpa [prepareInputCap, τ, Expr.size] using
      Run.assign hevalCap
  refine ⟨τ, hr, ?_, ?_, ?_, ?_,
    hr.inpBounded hbounded, ?_⟩
  · simp [τ, Env.setVar]
  · simpa [τ, Env.setVar] using hremaining
  · simp [τ, Env.setVar]
  · simp [τ, Env.setVar]
  · exact hr.out_eq (by decide)

/-- The cap can be prepared immediately after consuming the physical
length prefix. -/
theorem startAndCapInput_spec
    (B : ℕ) (xs : List ℕ)
    (hB : 4 * (xs.length + 1) < B) :
    Spec B
      (fun σ =>
        σ.inp = xs.length :: xs ∧
        σ.InpBounded B)
      (.seq startInput prepareInputCap)
      (fun σ τ =>
        τ.inp = xs ∧
        τ.vars "input.remaining" = xs.length ∧
        τ.vars "input.valid" = 1 ∧
        τ.vars "input.cap" =
          4 * (xs.length + 1) ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      9 := by
  intro σ ⟨hin, hbounded⟩
  obtain ⟨υ, hrStart, hinυ, hremainingυ,
    hvalidυ, hboundedυ, _⟩ :=
    (startInput_spec B xs (by omega))
      σ ⟨hin, hbounded⟩
  obtain ⟨τ, hrCap, hcapτ, hremainingτ,
    hvalidFrame, hinFrame, hboundedτ,
    houtCap⟩ :=
    (prepareInputCap_spec B xs.length hB)
      υ ⟨hremainingυ, hboundedυ⟩
  refine ⟨τ, hrStart.seq hrCap,
    ?_, hremainingτ, ?_, hcapτ,
    hboundedτ, ?_⟩
  · exact hinFrame.trans hinυ
  · exact hvalidFrame.trans hvalidυ
  · rw [houtCap, hrStart.out_eq (by decide)]

end CircuitInputCapRAM
end FairDivision.FE.Hardness
