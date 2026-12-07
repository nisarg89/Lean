import Complexitylib.Classes.P.Cobham
import Complexitylib.Classes.P.Cobham.Internal.Algebra

/-!
# Generic public source/answer pairing

This is the original two-argument FP transport from `HardnessPublicAnswerPairFP`.
It depends only on the existing Cobham composition and pairing proofs; the
market-specific intermediate-source codec remains in that original facade.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.PublicAnswerPairFP

open Complexity

abbrev Word := List Bool

/-- A unary actual pair-word machine has an actual canonical FPn witness
when applied to the two source/answer arguments. -/
theorem paired_mem_FPn {f : Word → Word} (hf : f ∈ FP) :
    Cobham.FPn (fun v : Fin 2 → Word => f (pair (v 0) (v 1))) := by
  exact Cobham.cobham_iff_FPn.mp
    (Cobham.comp (FP_subset_CobhamFP hf) (fun _ => Cobham.pairing))

end FairDivision.FE.Hardness.PublicAnswerPairFP
