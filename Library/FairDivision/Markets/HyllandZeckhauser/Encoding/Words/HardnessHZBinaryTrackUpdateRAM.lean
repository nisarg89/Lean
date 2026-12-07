import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZTaggedForwardScan
import Algorithms.Complexity.WordPrograms.HardnessLiteralBitEmitterCoreRAM
import Lax808846Proofs.Tactic

/-!
# One bounded-register update of a binary rational-code track

After a tagged symbol's payload bit has been read, this fixed IMP+ command
updates the chosen track's low-endian value, binary place, trailing-zero
flag, and seen flag. It is the arithmetic body of the arbitrary-word HZ
answer parser.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZBinaryTrackUpdateRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM

/-- Register interpretation of one forward binary-scan state. -/
def RepresentsTrack (name : String)
    (st : BinaryScanState) (σ : Env) : Prop :=
  σ.vars (name ++ ".value") = st.value ∧
  σ.vars (name ++ ".place") = st.place ∧
  σ.vars (name ++ ".lastZero") = bitWord st.lastZero ∧
  σ.vars (name ++ ".seen") = bitWord st.seen

/-- Update one named track from the payload bit in `entry.bit`. -/
def updateTrack (name : String) : Com :=
  .seq (.assign (name ++ ".value")
    (.add (.var (name ++ ".value"))
      (.mul (.var "entry.bit")
        (.var (name ++ ".place")))))
    (.seq (.assign (name ++ ".place")
      (.mul (.lit 2) (.var (name ++ ".place"))))
      (.seq (.assign (name ++ ".lastZero")
        (.sub (.lit 1) (.var "entry.bit")))
        (.assign (name ++ ".seen") (.lit 1))))

/-- One symbol update runs in a constant number of IMP+ instructions.
The `place` and `value` bounds follow from a sufficiently large word bound
for the complete answer bitstream. -/
theorem updateTrack_spec
    (B : ℕ) (name : String)
    (st : BinaryScanState) (b : Bool)
    (hB : 2 < B)
    (hplace : 2 * st.place < B)
    (hvalue : st.value + bitWord b * st.place < B)
    (hdisjoint : name ++ ".value" ≠ "entry.bit" ∧
      name ++ ".place" ≠ "entry.bit" ∧
      name ++ ".lastZero" ≠ "entry.bit" ∧
      name ++ ".seen" ≠ "entry.bit") :
    Spec B
      (fun σ => RepresentsTrack name st σ ∧
        σ.vars "entry.bit" = bitWord b)
      (updateTrack name)
      (fun σ τ =>
        RepresentsTrack name (binaryScanStep st b) τ ∧
        τ.vars "entry.bit" = σ.vars "entry.bit")
      16 := by
  intro σ ⟨hstate, hbit⟩
  rcases hstate with ⟨hval, hpow, hlast, hseen⟩
  have hbitB : bitWord b < B := by
    cases b <;> simp [bitWord] <;> omega
  have hpowB : st.place < B := by omega
  have hvalB : st.value < B := by
    cases b <;> simp [bitWord] at hvalue ⊢ <;> omega
  have hprodB : bitWord b * st.place < B := by
    cases b <;> simp [bitWord] <;> omega
  have hlastB : 1 - bitWord b < B := by omega
  have honeB : 1 < B := by omega
  have hBitValue : "entry.bit" ≠ name ++ ".value" := Ne.symm hdisjoint.1
  have hBitPlace : "entry.bit" ≠ name ++ ".place" := Ne.symm hdisjoint.2.1
  have hBitLast : "entry.bit" ≠ name ++ ".lastZero" := Ne.symm hdisjoint.2.2.1
  have hBitSeen : "entry.bit" ≠ name ++ ".seen" := Ne.symm hdisjoint.2.2.2
  run_vcg
  all_goals cases b <;> simp_all [updateTrack, RepresentsTrack,
    binaryScanStep, bitWord, Env.setVar,
    hdisjoint.1, hdisjoint.2.1,
    hdisjoint.2.2.1, hdisjoint.2.2.2,
    hBitValue, hBitPlace, hBitLast, hBitSeen]

end HZBinaryTrackUpdateRAM
end FairDivision.FE.Hardness
