module
public import Complexitylib.Classes.FNP.Defs
public import Complexitylib.Classes.P.Cobham.Vec

/-! Existing exact polynomial search-reduction record. -/
@[expose] public section
namespace GameTheory.Complexity.Backend
open _root_.Complexity _root_.Complexity.Cobham

/-- An efficient instance map and solution decoder preserving every valid target
solution. The decoder receives the source instance as its first argument. -/
structure SearchReduction (R T : List Bool → List Bool → Prop) where
  /-- Compute the target instance from the original source instance. -/
  instanceMap : List Bool → List Bool
  instanceMap_mem_FP : instanceMap ∈ FP
  /-- Decode a target solution using both the source instance and that solution. -/
  decode : (Fin 2 → List Bool) → List Bool
  decode_mem_FPn : FPn decode
  sound : ∀ x y, T (instanceMap x) y → R x (decode ![x, y])

end GameTheory.Complexity.Backend
