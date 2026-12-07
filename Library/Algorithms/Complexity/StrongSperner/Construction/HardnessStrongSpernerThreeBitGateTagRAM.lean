import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryTripleRAM
import Lax109476Proofs.RamInput
import Mathlib.Tactic

/-!
# Fixed three-bit Boolean-gate tag reader

The public StrongSperner circuit has seven gate kinds, coded 000--110.
The fixed guarded reader consumes three physical bits and computes their
numeric tag. The all-ones tag is left for the record-validity guard.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerThreeBitGateTagRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput
open LiteralBitEmitterRAM

/-- Numeric value of a three-bit gate code. -/
def threeTagValue (a b c : Bool) : ℕ :=
  4 * bitWord a + 2 * bitWord b + bitWord c

/-- Three guarded reads and one fixed arithmetic assignment. -/
def readThreeBitGateTag : Com :=
  .seq (safeRead "source.tag0")
    (.seq (safeRead "source.tag1")
      (.seq (safeRead "source.tag2")
        (.assign "source.kind"
          (.add
            (.add
              (.mul (.var "source.tag0") (.lit 4))
              (.mul (.var "source.tag1") (.lit 2)))
            (.var "source.tag2")))))

/-- Canonical three-bit tags are read exactly. The generic safe reads
also stop on exhaustion, so no raw IMP+ read is exposed here. -/
theorem readThreeBitGateTag_spec
    (B : ℕ) (a b c : Bool) (tail : List ℕ)
    (hB : 8 < B)
    (hlength :
      (bitWord a :: bitWord b :: bitWord c :: tail).length < B) :
    Spec B
      (fun σ =>
        σ.inp = bitWord a :: bitWord b :: bitWord c :: tail ∧
        σ.vars "input.remaining" =
          (bitWord a :: bitWord b :: bitWord c :: tail).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readThreeBitGateTag
      (fun σ τ =>
        τ.vars "source.kind" = threeTagValue a b c ∧
        τ.inp = tail ∧
        τ.vars "input.remaining" = tail.length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      60 := by
  intro σ ⟨hin, hremaining, hvalid, hbounded⟩
  simp only [List.length_cons] at hlength
  have haB : bitWord a < B := by
    cases a <;> simp [bitWord] <;> omega
  have hbB : bitWord b < B := by
    cases b <;> simp [bitWord] <;> omega
  have hcB : bitWord c < B := by
    cases c <;> simp [bitWord] <;> omega
  obtain ⟨υ, hr0, htag0, hinυ, hremυ, hvalidυ⟩ :=
    (safeRead_spec B "source.tag0"
      (bitWord a :: bitWord b :: bitWord c :: tail)
      1 (by omega) hlength (by decide)
      (by decide) (by decide)) σ
      ⟨hin, hremaining, hvalid, hbounded⟩
  have hboundedυ : υ.InpBounded B :=
    hr0.inpBounded hbounded
  obtain ⟨θ, hr1, htag1, hinθ, hremθ, hvalidθ⟩ :=
    (safeRead_spec B "source.tag1"
      (bitWord b :: bitWord c :: tail)
      1 (by omega) (by simp only [List.length_cons]; omega) (by decide)
      (by decide) (by decide)) υ
      ⟨by simpa using hinυ,
        by simpa using hremυ,
        hvalidυ, hboundedυ⟩
  have hboundedθ : θ.InpBounded B :=
    hr1.inpBounded hboundedυ
  obtain ⟨ρ, hr2, htag2, hinρ, hremρ, hvalidρ⟩ :=
    (safeRead_spec B "source.tag2"
      (bitWord c :: tail)
      1 (by omega) (by simp only [List.length_cons]; omega) (by decide)
      (by decide) (by decide)) θ
      ⟨by simpa using hinθ,
        by simpa using hremθ,
        hvalidθ, hboundedθ⟩
  have hboundedρ : ρ.InpBounded B :=
    hr2.inpBounded hboundedθ
  have htag0ρ : ρ.vars "source.tag0" = bitWord a := by
    rw [hr2.frame_var "source.tag0" (by decide),
      hr1.frame_var "source.tag0" (by decide)]
    exact htag0
  have htag1ρ : ρ.vars "source.tag1" = bitWord b := by
    rw [hr2.frame_var "source.tag1" (by decide)]
    exact htag1
  have htag2ρ : ρ.vars "source.tag2" = bitWord c := htag2
  have e0 : (Expr.var "source.tag0").evalB B ρ =
      some (bitWord a) := by
    simpa [htag0ρ] using
      (evalB_var (B := B) (σ := ρ)
        (x := "source.tag0")
        (by simpa [htag0ρ] using haB))
  have e1 : (Expr.var "source.tag1").evalB B ρ =
      some (bitWord b) := by
    simpa [htag1ρ] using
      (evalB_var (B := B) (σ := ρ)
        (x := "source.tag1")
        (by simpa [htag1ρ] using hbB))
  have e2 : (Expr.var "source.tag2").evalB B ρ =
      some (bitWord c) := by
    simpa [htag2ρ] using
      (evalB_var (B := B) (σ := ρ)
        (x := "source.tag2")
        (by simpa [htag2ρ] using hcB))
  have ha1 : bitWord a ≤ 1 := by
    cases a <;> decide
  have hb1 : bitWord b ≤ 1 := by
    cases b <;> decide
  have hc1 : bitWord c ≤ 1 := by
    cases c <;> decide
  have emul0 :
      (Expr.mul (.var "source.tag0") (.lit 4)).evalB B ρ =
        some (bitWord a * 4) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) e0
        (evalB_lit (by omega : 4 < B))
        (by simpa [Bop.apply_mul] using
          (show bitWord a * 4 < B by omega)))
  have emul1 :
      (Expr.mul (.var "source.tag1") (.lit 2)).evalB B ρ =
        some (bitWord b * 2) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) e1
        (evalB_lit (by omega : 2 < B))
        (by simpa [Bop.apply_mul] using
          (show bitWord b * 2 < B by omega)))
  have eadd :
      (Expr.add
        (.mul (.var "source.tag0") (.lit 4))
        (.mul (.var "source.tag1") (.lit 2))).evalB B ρ =
        some (bitWord a * 4 + bitWord b * 2) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) emul0 emul1
        (by simpa [Bop.apply_add] using
          (show bitWord a * 4 + bitWord b * 2 < B by omega)))
  have etag :
      (Expr.add
        (.add
          (.mul (.var "source.tag0") (.lit 4))
          (.mul (.var "source.tag1") (.lit 2)))
        (.var "source.tag2")).evalB B ρ =
        some (bitWord a * 4 + bitWord b * 2 + bitWord c) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) eadd e2
        (by simpa [Bop.apply_add] using
          (show bitWord a * 4 + bitWord b * 2 +
            bitWord c < B by omega)))
  let τ := ρ.setVar "source.kind"
    (bitWord a * 4 + bitWord b * 2 + bitWord c)
  have hrTag : Run B
      (.assign "source.kind"
        (.add
          (.add
            (.mul (.var "source.tag0") (.lit 4))
            (.mul (.var "source.tag1") (.lit 2)))
          (.var "source.tag2"))) ρ τ 12 := by
    simpa [τ, Expr.size] using
      (Run.assign etag).mono (by decide)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [readThreeBitGateTag] using
      (hr0.seq (hr1.seq (hr2.seq hrTag))).mono (by omega)
  · simp [τ, threeTagValue, Nat.mul_comm]
  · simpa [τ] using hinρ
  · simpa [τ] using hremρ
  · simpa [τ] using hvalidρ
  · exact hrTag.inpBounded hboundedρ
  · have h0 := hr0.out_eq (by decide)
    have h1 := hr1.out_eq (by decide)
    have h2 := hr2.out_eq (by decide)
    simp [τ, h2, h1, h0]

end StrongSpernerThreeBitGateTagRAM
end FairDivision.FE.Hardness
