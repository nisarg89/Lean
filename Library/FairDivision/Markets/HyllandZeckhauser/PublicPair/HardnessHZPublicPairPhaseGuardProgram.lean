import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZBooleanPairProductTransfer
import Mathlib.Tactic

/-!
# Fixed phase-aware two-marker symbol pass

Only the Boolean source and graph segments are scanned for `.zero`.
Two unrestricted numeric dimension cells are copied by their leading
`.separator` boundaries, followed by the fixed zero guard cell.
Therefore zero binary digits inside the dimensions are never treated
as segment markers. The two actual markers become `encodeNat 2`.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicPairPhaseGuardProgram

open Lax759944.BinaryWordEncoding
open Lax218471.Programs
open HZBooleanPairProductProgram

/-- Pop the next input symbol, push it onto the reversed scratch
stack, and read the next input symbol into finite control. -/
def copyStep : PairProgram :=
  .seq (.atom (.pop .input (fun _ x => x)))
    (.seq (.atom (.push .scratch
      (fun st => st.getD .separator)))
      (.atom (.peek .input (fun _ x => x))))

/-- Copy a Boolean numeric segment until its marker. This command is
used only where the segment contains no `.zero` binary digits. -/
def copyUntilZero : PairProgram :=
  .seq (.atom (.peek .input (fun _ x => x)))
    (.loop (fun st => st != some .zero) copyStep)

/-- Copy one numeric cell and stop at the next cell's leading
separator. The first copy step consumes this cell's separator. -/
def copyNatCell : PairProgram :=
  .seq (.atom (.peek .input (fun _ x => x)))
    (.seq copyStep
      (.loop (fun st => st != some .separator) copyStep))

/-- Copy the fixed `encodeNat 0` guard, a single separator. -/
def copyGuardZero : PairProgram :=
  .seq (.atom (.peek .input (fun _ x => x))) copyStep

/-- Copy the remainder of the HZ answer encoding until EOF. -/
def copyToEnd : PairProgram :=
  .seq (.atom (.peek .input (fun _ x => x)))
    (.loop Option.isSome copyStep)

/-- Replace one spare-alphabet marker with the reverse of
`encodeNat 2` on the scratch stack. -/
def expandMarker : PairProgram :=
  .seq (.atom (.pop .input (fun _ _ => none)))
    (.seq (.atom (.push .scratch (fun _ => .separator)))
      (.seq (.atom (.push .scratch (fun _ => .zero)))
        (.atom (.push .scratch (fun _ => .one)))))

/-- One fixed command for every Boolean source and answer word and
all unrestricted numeric dimensions. -/
def phaseAwareGuardPass : PairProgram :=
  .seq copyUntilZero
    (.seq expandMarker
      (.seq copyNatCell
        (.seq copyNatCell
          (.seq copyGuardZero
            (.seq copyUntilZero
              (.seq expandMarker
                (.seq copyToEnd
                  (reverseTransfer .scratch .output))))))))

end HZPublicPairPhaseGuardProgram
end FairDivision.FE.Hardness
