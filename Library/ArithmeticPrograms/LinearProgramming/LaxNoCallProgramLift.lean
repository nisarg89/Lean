import Lax218471.Programs

/-!
# Reuse a call-free finite-stack routine inside a larger library

Several FE stack-routing routines were proved with an empty call library.
Their source traces can be reused unchanged in a program whose library
contains the exact LP solver and other fixed polynomial-time routines.
Since the source routine has no call instruction, its original stack-size
budget is irrelevant to the lifted trace.


-/

set_option autoImplicit false

namespace FairDivision.Optimization.LaxNoCallProgramLift

open Lax218471.Programs Lax218471.Subroutine

def noCalls {A : Type} (i : Empty) : List A → List A → Prop :=
  nomatch i

def lift {K A σ I : Type} : Program K A σ Empty → Program K A σ I
  | .atom op => .atom op
  | .call i _ => nomatch i
  | .seq p q => .seq (lift p) (lift q)
  | .branch b p q => .branch b (lift p) (lift q)
  | .loop b p => .loop b (lift p)

theorem lift_exec {K A σ I : Type} [DecidableEq K]
    (R : I → List A → List A → Prop)
    {p : Program K A σ Empty}
    {s t : Store (fun _ : K => A) σ} {n size targetSize : ℕ}
    (h : Executes noCalls size p s t n) :
    Executes R targetSize (lift p) s t n := by
  induction h with
  | atom op s => exact .atom op s
  | call i port s y hr hx hy => nomatch i
  | seq _ _ hp hq => exact .seq hp hq
  | branch_true hb _ hp => exact .branch_true hb hp
  | branch_false hb _ hp => exact .branch_false hb hp
  | loop_false hb => exact .loop_false hb
  | loop_true hb _ _ hp hq => exact .loop_true hb hp hq

end FairDivision.Optimization.LaxNoCallProgramLift
