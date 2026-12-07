import ArithmeticPrograms.RAM.RestrictedRamToTMPolytime
import ArithmeticPrograms.Machines.LaxCanonicalDomainRamTM2
import FairDivision.Computation.Optimization.Convexity.PolytimeDomainTransport
import Lax109476Proofs.RamAutomaticLayout
import Lax808846Proofs.Simulation
import Lax808846Proofs.Spec

/-!
# From a counted IMP+ Spec to typed polynomial-time TM2

This bridge keeps the finite command fixed while array extents and
word bases depend on the typed input. The proof uses the published
IMP+-to-RAM compiler theorem, the proved restricted RAM-to-TM
simulator, and explicit polynomial bounds for word width and cost.
The latter bounds are data about a concrete application; they cannot
be inferred merely from the counted Spec.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Compile
open Lax808846Proofs.Reasoning
open Lax759944.BinaryWordEncoding
open Lax759944Proofs.RamToTM

/-- A family of counted Specs on a typed valid-input domain produces
one fixed finite TM2 when the displayed word and time majorants hold.
No machine behavior on malformed word lists is required. -/
theorem restrictedImpSpec_to_finiteTuringPolytime
    {α β : Type} (ea : α → List Nat) (eb : β → List Nat)
    (f : α → β) (c : Com)
    (ext : α → String → Nat) (B K : α → Nat)
    (wordBound timeBound : Polynomial Nat)
    (hSpec : ∀ a : α,
      Spec (B a)
        (fun σ => σ = initEnv (ext a)
          ((ea a).length :: ea a))
        c
        (fun _ τ => τ.out = eb (f a))
        (K a))
    (hInput : ∀ a : α,
      ∀ u ∈ (ea a).length :: ea a, u < B a)
    (hLayout : ∀ a : α,
      (Lax109476Proofs.RamAutomaticLayout.layout c).FitsWords
        (B a)
        (simulationWordWidth wordBound (ea a)))
    (hWords : ∀ a : α,
      Lax759944.RamPolytime.FitsInWords
        (wordBound.eval (bitSize (ea a)))
        (((ea a).length :: ea a) ++ eb (f a)))
    (hTime : ∀ a : α,
      (Lax109476Proofs.RamAutomaticLayout.layout c).const *
          (K a) + 1 ≤ timeBound.eval (bitSize (ea a))) :
    FairDivision.Optimization.FiniteTM2.FinitePolytime
      (fun a => encode (ea a))
      (fun b => encode (eb b)) f := by
  have h := FairDivision.Optimization.LaxCanonicalDomainRamTM2.finitePolytime_of_bounded_runs
    ea (fun a => eb (f a)) c
    (Lax109476Proofs.RamAutomaticLayout.layout c) B K ext
    wordBound timeBound
    (Lax109476Proofs.RamAutomaticLayout.layout_ok c)
    hLayout hWords hInput
    (fun a => hSpec a (initEnv (ext a) ((ea a).length :: ea a)) rfl)
    hTime
  exact FairDivision.Optimization.PolytimeDomainTransport.finiteChangeOutput h
    (fun _ => rfl)

theorem restrictedImpSpec_to_turingPolytime
    {α β : Type} (ea : α → List Nat) (eb : β → List Nat)
    (f : α → β) (c : Com)
    (ext : α → String → Nat) (B K : α → Nat)
    (wordBound timeBound : Polynomial Nat)
    (hSpec : ∀ a : α,
      Spec (B a)
        (fun σ => σ = initEnv (ext a)
          ((ea a).length :: ea a))
        c
        (fun _ τ => τ.out = eb (f a))
        (K a))
    (hInput : ∀ a : α,
      ∀ u ∈ (ea a).length :: ea a, u < B a)
    (hLayout : ∀ a : α,
      (Lax109476Proofs.RamAutomaticLayout.layout c).FitsWords
        (B a)
        (simulationWordWidth wordBound (ea a)))
    (hWords : ∀ a : α,
      Lax759944.RamPolytime.FitsInWords
        (wordBound.eval (bitSize (ea a)))
        (((ea a).length :: ea a) ++ eb (f a)))
    (hTime : ∀ a : α,
      (Lax109476Proofs.RamAutomaticLayout.layout c).const *
          (K a) + 1 ≤ timeBound.eval (bitSize (ea a))) :
    Lax218471.PolynomialTime.Polytime
      (fun a => encode (ea a))
      (fun b => encode (eb b)) f := by
  exact (restrictedImpSpec_to_finiteTuringPolytime ea eb f c ext B K
    wordBound timeBound hSpec hInput hLayout hWords hTime).toPolytime

end FairDivision.FE
