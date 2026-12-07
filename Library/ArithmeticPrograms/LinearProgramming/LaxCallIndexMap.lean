import Lax218471.Programs

/-!
# Relabel finite-stack subroutine call indices

The FE wrapper combines independently developed local programs under
one fixed finite library. Relabeling a program's call indices preserves
its exact source trace whenever the new library implements each old
call contract. No new computational principle is introduced.


-/

set_option autoImplicit false

namespace FairDivision.Optimization.LaxCallIndexMap

open Lax218471.Programs Lax218471.Subroutine

def map {K A σ I J : Type} (f : I → J) :
    Program K A σ I → Program K A σ J
  | .atom op => .atom op
  | .call i port => .call (f i) port
  | .seq p q => .seq (map f p) (map f q)
  | .branch b p q => .branch b (map f p) (map f q)
  | .loop b p => .loop b (map f p)

theorem map_exec {K A σ I J : Type} [DecidableEq K]
    (f : I → J)
    (R : I → List A → List A → Prop)
    (S : J → List A → List A → Prop)
    (hcontract : ∀ i xs ys, R i xs ys → S (f i) xs ys)
    {p : Program K A σ I}
    {s t : Store (fun _ : K => A) σ} {n size : ℕ}
    (h : Executes R size p s t n) :
    Executes S size (map f p) s t n := by
  induction h with
  | atom op s => exact .atom op s
  | call i port s y hr hx hy =>
      exact .call (f i) port s y (hcontract i _ _ hr) hx hy
  | seq _ _ hp hq => exact .seq hp hq
  | branch_true hb _ hp => exact .branch_true hb hp
  | branch_false hb _ hp => exact .branch_false hb hp
  | loop_false hb => exact .loop_false hb
  | loop_true hb _ _ hp hq => exact .loop_true hb hp hq

end FairDivision.Optimization.LaxCallIndexMap
