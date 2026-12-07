import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketWriteAndCopyVertexRAM

/-!
# One fixed vertex command for the counted market loop

The graph vertex and its degree appear in the proof state and RAM
registers. The command syntax itself is independent of the vertex:
all local group lengths are read from the registers. This permits one
fixed command to be repeated by the global loop.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

theorem writeAndCopyVertex_uniform (v w : Fin n) :
    s.writeAndCopyVertex =
      s.writeAndCopyVertex := by
  rfl

def uniformMarketVertexBody : Com :=
  if h : 0 < n then
    s.writeAndCopyVertex
  else .skip

theorem uniformMarketVertexBody_eq (v : Fin n) :
    s.uniformMarketVertexBody (n := n) =
      s.writeAndCopyVertex := by
  have hpos : 0 < n := lt_of_le_of_lt (Nat.zero_le v.val) v.isLt
  simpa [uniformMarketVertexBody, hpos] using
    s.writeAndCopyVertex_uniform
      ⟨0, hpos⟩ v

end ThresholdMarketScale
end FairDivision.FE.Hardness
