import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryOptimalReplyRAM
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Optimal payload at the unread tail of a canonical input frame

The market reader has already installed the remaining input length.
This variant therefore shares the existing guarded payload reader and
zero-array initializer, omitting the outer length read. It is the
interface needed by the context-preserving exact-LP wrapper.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.RecoveryOptimalReplyRAM

open FairDivision.Optimization
open Lax109476.RationalCertificates Lax109476.RationalEncoding
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamFrame

/-- Parser dimensions are physical registers established by the caller. -/
def readOptimalReplyTailRAM (source : String) : Com :=
  .seq (.assign "vec.n" (.add (.var "fe.cols") (.var "fe.rows")))
    (.seq (Lax109476Proofs.RamZeroArray.zeroRationalArray source)
      (LaxGuardedOptimalTagReader.guardedOptimalTagAndVector source))

def readOptimalReplyTailCost (r s M : ℕ) : ℕ :=
  4 + (33 * (s + r) + 18) + ((36 * M.size + 82) * (s + r) + 30)

/-- Read the exact primal/dual certificate occupying the frame tail. -/
theorem readOptimalReplyTailRAM_spec {r s : ℕ}
    (source : String) (x : Fin s → ℚ) (dual : Fin r → ℚ)
    (B M : ℕ) (hB : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hN : s + r < B)
    (hLength : (encodeCertificate (.optimal x dual)).length < B)
    (hWords : ∀ w ∈ encodeVector (flatOptimalPayload x dual), w ≤ M) :
    Spec B
      (fun σ =>
        (σ.arrs (source ++ ".s")).length = s + r ∧
        (σ.arrs (source ++ ".n")).length = s + r ∧
        (σ.arrs (source ++ ".d")).length = s + r ∧
        σ.inp = encodeCertificate (.optimal x dual) ∧
        σ.vars "input.remaining" = (encodeCertificate (.optimal x dual)).length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B ∧
        σ.vars "fe.cols" = s ∧ σ.vars "fe.rows" = r)
      (readOptimalReplyTailRAM source)
      (fun _ τ => Represents source (List.ofFn (flatOptimalPayload x dual)) τ ∧
        τ.inp = [] ∧ τ.vars "input.remaining" = 0 ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B ∧
        τ.vars "fe.cols" = s ∧ τ.vars "fe.rows" = r)
      (readOptimalReplyTailCost r s M) := by
  have hZeroWrites := spec_with_write_frame
    ["input.remaining", "input.valid", "fe.cols", "fe.rows"]
    (Lax109476Proofs.RamZeroArray.zeroRationalArray_spec
      B (s + r) source hN (by omega))
    (by
      intro a ha
      simp at ha
      rcases ha with rfl | rfl | rfl | rfl <;>
        change _ ∉ (Lax109476Proofs.RamZeroArray.zeroRationalArray "").wvars <;> decide)
  have hZero := hZeroWrites.frame
  have hNoRead : ¬ (Lax109476Proofs.RamZeroArray.zeroRationalArray source).reads := by
    change ¬ (Lax109476Proofs.RamZeroArray.zeroRationalArray "").reads
    decide
  have hParse := spec_with_write_frame ["fe.cols", "fe.rows"]
    (LaxGuardedOptimalTagReader.guardedOptimalTagAndVector_spec
      B M source (flatOptimalPayload x dual)
      hB hMB hM hN
      (by simpa [encodeOptimalCertificate_flat] using hLength) hWords)
    (by
      intro a ha
      simp at ha
      rcases ha with rfl | rfl <;>
        change _ ∉ (LaxGuardedOptimalTagReader.guardedOptimalTagAndVector "").wvars <;> decide)
  intro σ hσ
  unfold readOptimalReplyTailCost
  run_vcg [hZero, hParse]
  all_goals clear hZeroWrites hZero hParse
  all_goals simp_all [readOptimalReplyTailRAM, readOptimalReplyTailCost,
    encodeOptimalCertificate_flat, FieldsAgree,
    Bop.apply_add, Env.InpBounded, hNoRead]
  all_goals first | omega | aesop


end FairDivision.FE.Hardness.RecoveryOptimalReplyRAM
