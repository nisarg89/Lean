module
public import GameTheoryComplexity.Backend.RawEndOfLineSemantics
public import Complexitylib.Classes.P.Cobham.Internal.StringOps

/-! Existing source-flag definitions and semantic proofs, moved unchanged
from RawEndOfLine, EndOfLineVerifier and EndOfLineMachineOps. The original
facades publicly import this owner. No circuit execution/FNP result is
required to state the native source tests or prove their exact meaning. -/
@[expose] public section
namespace GameTheory.Complexity.Backend.EndOfLineMachineOps
open _root_.Complexity _root_.Complexity.Cobham

theorem negFlag_accept {x : List Bool} (hx : x = [true] ∨ x = [false]) :
    notBit x = [true] ↔ ¬x = [true] := by
  rcases hx with rfl | rfl <;> decide

theorem negFlag_flag {x : List Bool} (hx : x = [true] ∨ x = [false]) :
    notBit x = [true] ∨ notBit x = [false] := by
  rcases hx with rfl | rfl <;> decide

end GameTheory.Complexity.Backend.EndOfLineMachineOps

namespace GameTheory.Complexity.Backend
open _root_.Complexity _root_.Complexity.Cobham
open EndOfLineMachineOps

/-- One-bit check of the weak source promise. -/
def rawEndOfLineSourceFlag (input : List Bool) : List Bool :=
  andBit
    (eqFlag (endOfLinePredecessor input (endOfLineOrigin input)) (endOfLineOrigin input))
    (notBit (eqFlag (endOfLineSuccessor input (endOfLineOrigin input))
      (endOfLineOrigin input)))

theorem rawEndOfLineSourceFlag_flag (input : List Bool) :
    rawEndOfLineSourceFlag input = [true] ∨ rawEndOfLineSourceFlag input = [false] :=
  andBit_flag _ _

theorem rawEndOfLineSourceFlag_accept (input : List Bool) :
    rawEndOfLineSourceFlag input = [true] ↔ rawEndOfLineSourceValid input := by
  rw [rawEndOfLineSourceFlag, andBit_eq_true_iff (eqFlag_flag _ _)
    (negFlag_flag (eqFlag_flag _ _)), negFlag_accept (eqFlag_flag _ _)]
  simp only [eqFlag_eq_true_iff, rawEndOfLineSourceValid]

/-- Check the distinguished source and agreement across its first edge. -/
def endOfLineSourceFlag (input : List Bool) : List Bool :=
  andBit
    (eqFlag (endOfLinePredecessor input (endOfLineOrigin input)) (endOfLineOrigin input))
    (andBit
      (notBit (eqFlag (endOfLineSuccessor input (endOfLineOrigin input))
        (endOfLineOrigin input)))
      (eqFlag (endOfLinePredecessor input
        (endOfLineSuccessor input (endOfLineOrigin input))) (endOfLineOrigin input)))

theorem endOfLineSourceFlag_flag (input : List Bool) :
    endOfLineSourceFlag input = [true] ∨ endOfLineSourceFlag input = [false] :=
  andBit_flag _ _

theorem endOfLineSourceFlag_accept (input : List Bool) :
    endOfLineSourceFlag input = [true] ↔ endOfLineSourceValid input := by
  rw [endOfLineSourceFlag, andBit_eq_true_iff (eqFlag_flag _ _) (andBit_flag _ _),
    andBit_eq_true_iff (negFlag_flag (eqFlag_flag _ _)) (eqFlag_flag _ _),
    negFlag_accept (eqFlag_flag _ _)]
  simp only [eqFlag_eq_true_iff, endOfLineSourceValid]

end GameTheory.Complexity.Backend
