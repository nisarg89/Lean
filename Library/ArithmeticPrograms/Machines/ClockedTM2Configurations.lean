import ArithmeticPrograms.Machines.ClockedTM2Cleanup

/-!
# Shared configurations for the clock wrapper

The prefix trace and guarded source trace use the same literal stack layout.
These definitions are shared independently of either trace proof.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.ClockedTM2

open Turing Lax218471Proofs

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]
  [Inhabited A] [Inhabited B]
  (computer : TM2ComputableAux A B)

local instance configurationSourceStackFinite : Fintype computer.tm.K := computer.tm.kFin
local instance configurationSourceLabelFinite : Fintype computer.tm.Λ := computer.tm.ΛFin
local instance configurationSourceControlFinite : Fintype computer.tm.σ := computer.tm.σFin

def auxData (input : List (Bool ⊕ A)) (clock : List Unit)
    (reversed : List A) : StackData computer
  | .inl _ => []
  | .inr .input => input
  | .inr .clock => clock
  | .inr .reverseInput => reversed
  | .inr .reverseOutput => []
  | .inr .output => []

def phaseCfg (label : Labels computer) (v : Control computer)
    (input : List (Bool ⊕ A)) (clock : List Unit) (reversed : List A) :
    Cfg computer := ⟨some label, v, auxData computer input clock reversed⟩

def sourceCfg (scratch : Scratch A B) (clock : List Unit)
    (c : computer.tm.Cfg) : Cfg computer :=
  (embedding computer).cfg Label.source (some .reverseOutput) scratch
    (auxData computer [] clock []) c

end

end FairDivision.Optimization.ClockedTM2
