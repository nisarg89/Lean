import Algorithms.Complexity.PureCircuit.Fanout.HardnessPureCircuitFanoutStreamingRoutes
import Mathlib.Tactic

/-!
# Numeric simulation of the tagged streaming fanout algorithm

The physical current-address array is indexed by natural numbers,
whereas the semantic current table is indexed by finite old wires.
This simulation follows an injective encoding of old wire indices,
a reindexing of occurrences, and a value encoding of tagged wires.
It proves both the exact emitted predecessor stream and every final
represented current-address cell.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace FanoutStreamingSimulation

variable {α β W Z V Y : Type*} [DecidableEq W] [DecidableEq Z]

/-- Reindexing the visited keys preserves the streaming computation. -/
theorem scan_map_keys
    (source : α → W) (continuation : α → V)
    (key : β → α) (keys : List β) (current : W → V) :
    FanoutStreamingRoutes.scan source continuation current (keys.map key) =
      let numeric := FanoutStreamingRoutes.scan
        (source ∘ key) (continuation ∘ key) current keys
      (numeric.1.map (fun pair => (key pair.1, pair.2)), numeric.2) := by
  induction keys generalizing current with
  | nil => rfl
  | cons i tail ih =>
      simp [FanoutStreamingRoutes.scan, ih, Function.comp_def]

/-- One physical index update simulates one finite semantic update. -/
theorem update_simulates
    (encodeIndex : W → Z) (hIndex : Function.Injective encodeIndex)
    (encodeValue : V → Y)
    (semantic : W → V) (physical : Z → Y)
    (u : W) (v : V)
    (hCurrent : ∀ w, physical (encodeIndex w) = encodeValue (semantic w)) :
    ∀ w, (Function.update physical (encodeIndex u) (encodeValue v)) (encodeIndex w) =
      encodeValue ((Function.update semantic u v) w) := by
  intro w
  by_cases h : w = u
  · subst w
    simp
  · have h' : encodeIndex w ≠ encodeIndex u := fun he => h (hIndex he)
    rw [Function.update_of_ne h',Function.update_of_ne h,hCurrent]

/-- Full finite-wire/tagged-value simulation of the actual streaming
pass. The list hypotheses apply only to keys that are visited. -/
theorem scan_simulates
    (encodeIndex : W → Z) (hIndex : Function.Injective encodeIndex)
    (encodeValue : V → Y) (key : β → α)
    (source : α → W) (continuation : α → V)
    (physicalSource : β → Z) (physicalContinuation : β → Y)
    (keys : List β) (semantic : W → V) (physical : Z → Y)
    (hSource : ∀ i ∈ keys, physicalSource i = encodeIndex (source (key i)))
    (hContinuation : ∀ i ∈ keys,
      physicalContinuation i = encodeValue (continuation (key i)))
    (hCurrent : ∀ w, physical (encodeIndex w) = encodeValue (semantic w)) :
    let sem := FanoutStreamingRoutes.scan source continuation semantic (keys.map key)
    let phy := FanoutStreamingRoutes.scan physicalSource physicalContinuation physical keys
    (phy.1.map (fun pair => (key pair.1, pair.2)) =
      sem.1.map (fun pair => (pair.1, encodeValue pair.2))) ∧
      (∀ w, phy.2 (encodeIndex w) = encodeValue (sem.2 w)) := by
  induction keys generalizing semantic physical with
  | nil =>
      exact ⟨rfl, hCurrent⟩
  | cons i tail ih =>
      have hSourceI := hSource i (by simp)
      have hContinuationI := hContinuation i (by simp)
      let semantic' := Function.update semantic (source (key i)) (continuation (key i))
      let physical' := Function.update physical (physicalSource i) (physicalContinuation i)
      have hCurrent' : ∀ w, physical' (encodeIndex w) = encodeValue (semantic' w) := by
        dsimp [physical', semantic']
        rw [hSourceI, hContinuationI]
        exact update_simulates encodeIndex hIndex encodeValue semantic physical
          (source (key i)) (continuation (key i)) hCurrent
      obtain ⟨hTail, hFinal⟩ := ih semantic' physical'
        (fun j hj => hSource j (by simp [hj]))
        (fun j hj => hContinuation j (by simp [hj])) hCurrent'
      constructor
      · simpa [FanoutStreamingRoutes.scan, semantic', physical',
          hSourceI, hCurrent] using
          congrArg (List.cons (key i, encodeValue (semantic (source (key i))))) hTail
      · exact hFinal

end FanoutStreamingSimulation
end FairDivision.FE.Hardness
