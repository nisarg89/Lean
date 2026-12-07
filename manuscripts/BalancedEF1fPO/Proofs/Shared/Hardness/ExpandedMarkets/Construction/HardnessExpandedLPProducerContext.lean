import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.HardnessExactLPFlatEntryBridge
import Lax808846Proofs.Frame
import Mathlib.Tactic

/-!
# Read-only source context of the two copied-market LP producers

The column and correction requests use the same physical source-bank
name, support-bit array, and dimension registers.  Their respective
programs choose different bank contents and row/variable counts.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedLPProducer

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays

/-- Source arrays and dimension/count registers shared by the two LP
flat-array constructors. -/
def Context (bank : List ℚ) (allowedWords : List ℕ)
    (n rows cols count : ℕ) (σ : Env) : Prop :=
  Represents "fe.pareto.bank" bank σ ∧
  σ.arrs "fe.allowed" = allowedWords ∧
  σ.vars "fe.n" = n ∧
  σ.vars "fe.m" = n ∧
  σ.vars "fe.n2" = n * n ∧
  σ.vars "fe.rows" = rows ∧
  σ.vars "fe.split" = cols ∧
  σ.vars "build.count" = count

/-- Any command whose write footprint misses the source context
preserves that context exactly. -/
theorem context_frame
    (bank : List ℚ) (allowedWords : List ℕ)
    (n rows cols count : ℕ)
    {B cost : ℕ} {σ τ : Env} {c : Com}
    (hrun : Run B c σ τ cost)
    (hctx : Context bank allowedWords n rows cols count σ)
    (hs : "fe.pareto.bank.s" ∉ c.warrs)
    (hnum : "fe.pareto.bank.n" ∉ c.warrs)
    (hden : "fe.pareto.bank.d" ∉ c.warrs)
    (hallowed : "fe.allowed" ∉ c.warrs)
    (hn : "fe.n" ∉ c.wvars)
    (hm : "fe.m" ∉ c.wvars)
    (hn2 : "fe.n2" ∉ c.wvars)
    (hrows : "fe.rows" ∉ c.wvars)
    (hcols : "fe.split" ∉ c.wvars)
    (hcount : "build.count" ∉ c.wvars) :
    Context bank allowedWords n rows cols count τ := by
  rcases hctx with ⟨hbank, hallowedσ, hnσ, hmσ,
    hn2σ, hrowsσ, hcolsσ, hcountσ⟩
  rcases hbank with ⟨hbs, hbn, hbd⟩
  exact ⟨⟨(hrun.frame_arr _ hs).trans hbs,
      (hrun.frame_arr _ hnum).trans hbn,
      (hrun.frame_arr _ hden).trans hbd⟩,
    (hrun.frame_arr _ hallowed).trans hallowedσ,
    (hrun.frame_var _ hn).trans hnσ,
    (hrun.frame_var _ hm).trans hmσ,
    (hrun.frame_var _ hn2).trans hn2σ,
    (hrun.frame_var _ hrows).trans hrowsσ,
    (hrun.frame_var _ hcols).trans hcolsσ,
    (hrun.frame_var _ hcount).trans hcountσ⟩

end ExpandedLPProducer
end FairDivision.FE.Hardness
