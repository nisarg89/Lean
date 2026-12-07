import Lax808846Proofs.Spec
import Mathlib.Tactic

/-! A bounded left shift prints an exact natural power of two. -/
set_option autoImplicit false
namespace FairDivision.FE.SpernerQPCallerControlRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- The exact selected denominator cap D is one bounded left shift. -/
def makeD : Com :=
  .assign "fe.D" (.shiftl (.lit 1) (.var "qp.Dbits"))

theorem makeD_spec (B P : ℕ)
    (hB : 1 < B) (hPB : P < B) (hDB : 2 ^ P < B) :
    Spec B (fun σ => σ.vars "qp.Dbits" = P)
      makeD
      (fun σ τ => τ.vars "fe.D" = 2 ^ P ∧
        τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out)
      4 := by
  intro σ hp
  have he : (Expr.var "qp.Dbits").evalB B σ = some P := by
    simpa [hp] using (evalB_var (B := B) (σ := σ)
      (x := "qp.Dbits") (by simpa [hp] using hPB))
  have hshift : (Expr.shiftl (.lit 1) (.var "qp.Dbits")).evalB B σ =
      some (2 ^ P) := by
    simpa [Bop.apply_shiftl] using
      (evalB_bin (op := .shiftl) (evalB_lit (B := B) (σ := σ) hB) he
        (by simpa [Bop.apply_shiftl] using hDB))
  have hr := Run.assign (x := "fe.D") hshift
  exact ⟨σ.setVar "fe.D" (2 ^ P),
    by simpa [makeD, Expr.size] using hr,
    by simp [Env.setVar], rfl, rfl, rfl⟩

end FairDivision.FE.SpernerQPCallerControlRAM
