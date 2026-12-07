import ArithmeticPrograms.CircuitCompiler.FiniteWeightedCompiler

/-! Call-free source traces have exactly their original atom/guard cost in
weighted compilation. This reusable bridge changes no physical code. -/

set_option autoImplicit false

namespace FairDivision.Optimization.FiniteWeightedCompiler

open Lax218471.Subroutine Lax218471.Programs

variable {K A σ I : Type} [DecidableEq K]

def NoCalls : Program K A σ I → Prop
  | .atom _ => True
  | .call _ _ => False
  | .seq p q | .branch _ p q => NoCalls p ∧ NoCalls q
  | .loop _ p => NoCalls p

/-- The library is irrelevant to code that never calls it. -/
theorem WeightedExecutes.of_callFree (library : I → FiniteAux A)
    {R : I → List A → List A → Prop} {size n : ℕ}
    {p : Program K A σ I} {s t : Store (fun _ : K => A) σ}
    (h : Executes R size p s t n) (hNo : NoCalls p) :
    WeightedExecutes library p s t n := by
  revert hNo
  induction h with
  | atom o s =>
      intro _
      exact .atom o s
  | call i port s y hR hX hY =>
      intro hNo
      exact hNo.elim
  | seq hp hq ihp ihq =>
      intro hNo
      exact .seq (ihp hNo.1) (ihq hNo.2)
  | branch_true hb hp ih =>
      intro hNo
      exact .branch_true hb (ih hNo.1)
  | branch_false hb hq ih =>
      intro hNo
      exact .branch_false hb (ih hNo.2)
  | loop_false hb =>
      intro _
      exact .loop_false hb
  | loop_true hb hp hq ihp ihq =>
      intro hNo
      exact .loop_true hb (ihp hNo) (ihq hNo)

end FairDivision.Optimization.FiniteWeightedCompiler
