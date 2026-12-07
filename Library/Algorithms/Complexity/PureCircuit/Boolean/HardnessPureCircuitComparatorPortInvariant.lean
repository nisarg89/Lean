import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitComparatorWireFreshness
import Algorithms.Complexity.PureCircuit.Boolean.HardnessPureCircuitComparatorOutputTags
import Mathlib.Tactic

/-!
# Port invariant across the concrete comparator network

At each comparator step, the current `Fin K → wire` map is injective.
All wires reserved for this and later steps are fresh relative to the
current map. The update replaces two positions by two distinct fresh
wires and preserves both conditions. Consequently all five gates in
every block use distinct ports.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The recursive network keeps each comparator block locally well
formed under an explicit finite-range fresh-wire condition. -/
theorem comparatorNetworkConstruction_allWellFormed
    {K wires : ℕ}
    (steps : List (ComparatorStep K))
    (offset bound : ℕ)
    (before : Fin K → Fin wires)
    (out : ℕ → Fin 5 → Fin wires)
    (hbound : offset + steps.length ≤ bound)
    (hbefore : Function.Injective before)
    (hout : ∀ t, t < bound → Function.Injective (out t))
    (hseparate : ∀ a b, a < b → b < bound →
      ∀ sa sb : Fin 5, out a sa ≠ out b sb)
    (hfuture : ∀ t, offset ≤ t → t < bound →
      ∀ slot i, out t slot ≠ before i) :
    ∀ block ∈
      (comparatorNetworkConstruction steps offset before out).1,
      ∀ slot : Fin 5, (block slot).WellFormed := by
  induction steps generalizing offset before with
  | nil =>
      intro block hblock
      simp [comparatorNetworkConstruction] at hblock
  | cons g gs ih =>
      simp only [List.length_cons] at hbound
      have hoff : offset < bound := by omega
      let next := comparatorWireUpdate g before (out offset)
      have hfresh : ∀ slot i,
          out offset slot ≠ before i :=
        hfuture offset (le_refl _) hoff
      have hhead : ∀ slot : Fin 5,
          (pureComparatorGate
            (before g.low) (before g.high)
            (out offset) slot).WellFormed :=
        pureComparatorGate_wellFormed_of_fresh g before
          (out offset) hbefore (hout offset hoff) hfresh
      have hnextInj : Function.Injective next := by
        apply comparatorWireUpdate_injective g before
          (out offset) hbefore
        · exact (hout offset hoff).ne (by decide : (2 : Fin 5) ≠ 4)
        · intro i
          exact hfresh 2 i
        · intro i
          exact hfresh 4 i
      have hnextFuture : ∀ t, offset + 1 ≤ t → t < bound →
          ∀ slot i, out t slot ≠ next i := by
        intro t ht htb slot i
        have hot : offset < t := by omega
        by_cases hilow : i = g.low
        · simp only [next, comparatorWireUpdate, hilow, ↓reduceIte]
          exact (hseparate offset t hot htb 2 slot).symm
        · by_cases hihigh : i = g.high
          · simp only [next, comparatorWireUpdate,
              hihigh, (show g.high ≠ g.low from hihigh ▸ hilow), ↓reduceIte]
            exact (hseparate offset t hot htb 4 slot).symm
          · simpa [next, comparatorWireUpdate,
              hilow, hihigh] using
              hfuture t (by omega) htb slot i
      intro block hblock slot
      have hmem :
          block = pureComparatorGate
              (before g.low) (before g.high) (out offset) ∨
            block ∈
              (comparatorNetworkConstruction gs
                (offset + 1) next out).1 := by
        simpa [comparatorNetworkConstruction, next] using hblock
      rcases hmem with hfirst | htail
      · subst block
        exact hhead slot
      · exact ih (offset + 1) next (by omega)
          hnextInj hnextFuture
          block htail slot

/-- The finite comparator array inherits local port well-formedness
from the recursive block-list invariant. -/
theorem comparatorNetworkCircuit_locallyWellFormed
    {K wires : ℕ}
    (steps : List (ComparatorStep K))
    (bound : ℕ)
    (before : Fin K → Fin wires)
    (out : ℕ → Fin 5 → Fin wires)
    (hbound : steps.length ≤ bound)
    (hbefore : Function.Injective before)
    (hout : ∀ t, t < bound → Function.Injective (out t))
    (hseparate : ∀ a b, a < b → b < bound →
      ∀ sa sb : Fin 5, out a sa ≠ out b sb)
    (hfuture : ∀ t, t < bound →
      ∀ slot i, out t slot ≠ before i) :
    ∀ g, ((comparatorNetworkCircuit steps before out).gate g).WellFormed := by
  intro g
  let pair : Fin steps.length × Fin 5 :=
    finProdFinEquiv.symm g
  have hgate := comparatorNetworkCircuit_gate
    steps before out pair.1 pair.2
  have hblocks := comparatorNetworkConstruction_allWellFormed
    steps 0 bound before out (by simpa using hbound)
    hbefore hout hseparate
    (by intro t _ ht slot i; exact hfuture t ht slot i)
  have hmem :
      (comparatorNetworkConstruction steps 0 before out).1.get
        ⟨pair.1.val, by
          simpa [comparatorNetworkConstruction_length] using
            pair.1.isLt⟩ ∈
      (comparatorNetworkConstruction steps 0 before out).1 :=
    List.get_mem _ _
  have hblock := hblocks _ hmem pair.2
  have hcode : finProdFinEquiv (pair.1, pair.2) = g :=
    (finProdFinEquiv : Fin steps.length × Fin 5 ≃
      Fin (steps.length * 5)).apply_symm_apply g
  rw [hcode] at hgate
  rw [hgate]
  exact hblock

end FairDivision.FE.Hardness
