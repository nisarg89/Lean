import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZMalformedMarkerRAM

/-!
# Short tag/payload pair at the end of a malformed HZ entry

Once a true symbol marker has been read, a malformed entry may provide
no more bits or only the tag. These two cases both consume the available
bits, set `input.valid` to zero, and give the missing payload the safe-read
default zero. The tag is zero when it is missing.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZShortTaggedPairRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput
open HZTaggedSymbolInputRAM LiteralBitEmitterRAM

/-- The two possible short suffixes after a true symbol marker. -/
def ShortTagBits (bits : List Bool) (tag : Bool) : Prop :=
  (bits = [] ∧ tag = false) ∨ bits = [tag]

/-- Two safe reads finish a short pair, recording the available tag and a
zero payload while marking the whole entry invalid. -/
theorem readShortTagAndBit_spec
    (B : ℕ) (tagBits : List Bool) (tag : Bool)
    (hB : 2 < B) (hshort : ShortTagBits tagBits tag) :
    Spec B
      (fun σ =>
        σ.inp = bitWords tagBits ∧
        σ.vars "input.remaining" = tagBits.length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      (.seq (safeRead "entry.tag") (safeRead "entry.bit"))
      (fun σ τ =>
        τ.inp = [] ∧
        τ.vars "input.remaining" = 0 ∧
        τ.vars "input.valid" = 0 ∧
        τ.vars "entry.tag" = bitWord tag ∧
        τ.vars "entry.bit" = 0 ∧
        τ.out = σ.out)
      18 := by
  intro σ ⟨hinp, hremaining, hvalid, hbounded⟩
  rcases hshort with ⟨rfl, rfl⟩ | rfl
  · obtain ⟨υ, htagRun, htagValue, hinpυ,
      hremainingυ, hvalidυ⟩ :=
      safeRead_spec B "entry.tag" [] 1
        (by omega) (by simp; omega) (by omega)
        (by decide) (by decide)
        σ ⟨by simpa [bitWords] using hinp,
          by simpa using hremaining, hvalid,
          hbounded⟩
    obtain ⟨τ, hbitRun, hbitValue, hinpτ,
      hremainingτ, hvalidτ⟩ :=
      safeRead_spec B "entry.bit" [] 0
        (by omega) (by simp; omega) (by omega)
        (by decide) (by decide)
        υ ⟨hinpυ, hremainingυ, hvalidυ,
          htagRun.inpBounded hbounded⟩
    refine ⟨τ, by simpa using htagRun.seq hbitRun,
      hinpτ, hremainingτ, hvalidτ, ?_, hbitValue, ?_⟩
    · rw [hbitRun.frame_var "entry.tag" (by decide)]
      simpa [bitWord] using htagValue
    · rw [hbitRun.out_eq (by decide),
        htagRun.out_eq (by decide)]
  · have htagB : bitWord tag < B := by
      cases tag <;> simp [bitWord] <;> omega
    obtain ⟨υ, htagRun, htagValue, hinpυ,
      hremainingυ, hvalidυ⟩ :=
      safeRead_spec B "entry.tag"
        (bitWords [tag]) 1
        (by omega) (by simp [bitWords]; omega) (by omega)
        (by decide) (by decide)
        σ ⟨hinp, by simpa [bitWords] using hremaining,
          hvalid, hbounded⟩
    have htag : υ.vars "entry.tag" = bitWord tag := by
      simpa [bitWords] using htagValue
    have hinpυ' : υ.inp = [] := by
      simpa [bitWords] using hinpυ
    have hremainingυ' : υ.vars "input.remaining" = 0 := by
      simpa [bitWords] using hremainingυ
    have hvalidυ' : υ.vars "input.valid" = 1 := by
      simpa [bitWords] using hvalidυ
    obtain ⟨τ, hbitRun, hbitValue, hinpτ,
      hremainingτ, hvalidτ⟩ :=
      safeRead_spec B "entry.bit" [] 1
        (by omega) (by simp; omega) (by omega)
        (by decide) (by decide)
        υ ⟨hinpυ', hremainingυ', hvalidυ',
          htagRun.inpBounded hbounded⟩
    refine ⟨τ, by simpa using htagRun.seq hbitRun,
      hinpτ, hremainingτ, hvalidτ, ?_, hbitValue, ?_⟩
    · rw [hbitRun.frame_var "entry.tag" (by decide)]
      exact htag
    · rw [hbitRun.out_eq (by decide),
        htagRun.out_eq (by decide)]

end HZShortTaggedPairRAM
end FairDivision.FE.Hardness
