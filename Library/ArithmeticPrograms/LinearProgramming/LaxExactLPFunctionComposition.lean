import Lax218471Proofs.Combinators
import Lax759944Proofs.ForwardRamToTM
import Lax109476Proofs.RamUniformSolver

/-!
# Function-level composition around the exact rational LP solver

The pinned libraries already supply the needed machine-model bridge.
`ForwardRamToTM` converts a costed word-RAM function to binary Turing
polytime, and `Lax218471Proofs.Combinators.comp` composes it with the
published exact LP solver and a polynomial-time parser. Thus no direct
IMP+-state to TM2-state adapter is needed for the final runtime theorem.

The premises still require total costed FE preparation and parsing
functions; local represented-array writer/reader specs alone do not
establish those premises.


-/

set_option autoImplicit false

namespace FairDivision.Optimization

open Lax218471.PolynomialTime
open Lax759944.BinaryWordEncoding

theorem exactLP_compose_polytime
    (prepare parse : List ℕ → List ℕ)
    (hprepare : Polytime encode encode prepare)
    (hparse : Polytime encode encode parse) :
    Polytime encode encode
      (parse ∘ Lax109476Proofs.RamUniformSolver.solve ∘ prepare) := by
  have hsolver : Polytime encode encode
      Lax109476Proofs.RamUniformSolver.solve :=
    Lax759944Proofs.ForwardRamToTM.ramPolytime_to_turingPolytime
      Lax109476Proofs.RamUniformSolver.polynomial_time
  have hfirst : Polytime encode encode
      (Lax109476Proofs.RamUniformSolver.solve ∘ prepare) :=
    Lax218471Proofs.Combinators.comp hprepare hsolver
  exact Lax218471Proofs.Combinators.comp hfirst hparse

theorem exactLP_compose_ram_polytime
    (prepare parse : List ℕ → List ℕ)
    (hprepare : Lax759944.RamPolytime.RamPolytime prepare)
    (hparse : Lax759944.RamPolytime.RamPolytime parse) :
    Polytime encode encode
      (parse ∘ Lax109476Proofs.RamUniformSolver.solve ∘ prepare) := by
  exact exactLP_compose_polytime prepare parse
    (Lax759944Proofs.ForwardRamToTM.ramPolytime_to_turingPolytime
      hprepare)
    (Lax759944Proofs.ForwardRamToTM.ramPolytime_to_turingPolytime
      hparse)

end FairDivision.Optimization
