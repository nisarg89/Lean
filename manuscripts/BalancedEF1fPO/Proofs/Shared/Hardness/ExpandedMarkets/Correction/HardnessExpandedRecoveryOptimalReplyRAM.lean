import ArithmeticPrograms.LinearProgramming.LaxGuardedOptimalTagReader
import ArithmeticPrograms.LinearProgramming.LaxOptimalCertificateFlatPayload
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalMatrixRows
import ArithmeticPrograms.RAM.RAMArrayLengthPreservation
import Lax109476Proofs.RamRowCopy
import Lax109476Proofs.RamFrame
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Read an actual recovery LP reply and copy its allocation prefix

The canonical solver frame is a length word followed by an optimal
certificate. The imported guarded reader parses its primal and dual
payload into one represented array. The imported slice-copy program
then copies the allocation prefix into the recovery matrix bank.
No rational parsing or array-copy algorithm is implemented again here.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RecoveryOptimalReplyRAM

open FairDivision.Optimization
open Lax109476.RationalCertificates Lax109476.RationalEncoding
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamMatrixRows
open Lax109476Proofs.RamFrame
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE.RAMArrayLengthPreservation

/-- One fixed reader for all optimal recovery LP replies. -/
def readOptimalReplyRAM (source : String) : Com :=
  .seq (.read "input.remaining")
    (.seq (.assign "input.valid" (.lit 1))
      (.seq (.assign "vec.n" (.add (.var "fe.cols") (.var "fe.rows")))
        (.seq (Lax109476Proofs.RamZeroArray.zeroRationalArray source)
          (LaxGuardedOptimalTagReader.guardedOptimalTagAndVector
            source))))

def readOptimalReplyCost (r s M : ℕ) : ℕ :=
  1 + 2 + 4 + (33 * (s + r) + 18) +
    ((36 * M.size + 82) * (s + r) + 30)

/-- The reader physically parses the primal and dual coordinates of
this particular certificate, with the canonical length header consumed. -/
theorem readOptimalReplyRAM_spec {r s : ℕ}
    (source : String)
    (x : Fin s → ℚ) (dual : Fin r → ℚ) (B M : ℕ)
    (hB : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hN : s + r < B)
    (hLength : (encodeCertificate (.optimal x dual)).length < B)
    (hWords : ∀ w ∈ encodeVector (flatOptimalPayload x dual), w ≤ M) :
    Spec B
      (fun σ =>
        (σ.arrs (source ++ ".s")).length = s + r ∧
        (σ.arrs (source ++ ".n")).length = s + r ∧
        (σ.arrs (source ++ ".d")).length = s + r ∧
        σ.inp = (encodeCertificate (.optimal x dual)).length ::
          encodeCertificate (.optimal x dual) ∧
        σ.InpBounded B ∧ σ.vars "fe.cols" = s ∧ σ.vars "fe.rows" = r)
      (readOptimalReplyRAM source)
      (fun _ τ => Represents source
          (List.ofFn (flatOptimalPayload x dual)) τ ∧
        τ.inp = [] ∧ τ.vars "input.remaining" = 0 ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B ∧
        τ.vars "fe.cols" = s ∧ τ.vars "fe.rows" = r)
      (readOptimalReplyCost r s M) := by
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
  unfold readOptimalReplyCost
  run_vcg [hZero, hParse]
  all_goals clear hZeroWrites hZero hParse
  all_goals simp_all [readOptimalReplyRAM, readOptimalReplyCost,
    encodeOptimalCertificate_flat, FieldsAgree,
    Bop.apply_add, Env.InpBounded, hNoRead]
  all_goals first | omega | aesop

/-- A prefix of an optimal payload is a literal slice of the parsed
arrays. The equality premise identifies the requested primal coordinates. -/
theorem allocationPrefix_slice {r s K : ℕ}
    (source : String)
    (x : Fin s → ℚ) (dual : Fin r → ℚ)
    (v : Fin K → ℚ) (hK : K ≤ s)
    (hv : ∀ i : Fin K, x (Fin.castLE hK i) = v i)
    (σ : Env)
    (hRep : Represents source
      (List.ofFn (flatOptimalPayload x dual)) σ) :
    Slice source (List.ofFn v) 0 σ := by
  have hValue (i : ℕ) (hi : i < K) :
      (List.ofFn (flatOptimalPayload x dual))[i]'(by simp; omega) =
        v ⟨i, hi⟩ := by
    have hiS : i < s := lt_of_lt_of_le hi hK
    have hIndex : (⟨i, by omega⟩ : Fin (s + r)) =
        Fin.castAdd r (⟨i, hiS⟩ : Fin s) := by ext; rfl
    simp only [List.getElem_ofFn, hIndex, flatOptimalPayload,
      Fin.addCases_left]
    exact hv ⟨i, hi⟩
  rcases hRep with ⟨hs, hn, hd⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hs, List.length_map, List.length_ofFn, Nat.zero_add]
    omega
  · simp only [hn, List.length_map, List.length_ofFn, Nat.zero_add]
    omega
  · simp only [hd, List.length_map, List.length_ofFn, Nat.zero_add]
    omega
  · intro i hi
    have hiK : i < K := by simpa using hi
    rw [hs, Nat.zero_add, map_getD _ _ _ (by simp; omega), hValue i hiK]
    simp
  · intro i hi
    have hiK : i < K := by simpa using hi
    rw [hn, Nat.zero_add, map_getD _ _ _ (by simp; omega), hValue i hiK]
    simp
  · intro i hi
    have hiK : i < K := by simpa using hi
    rw [hd, Nat.zero_add, map_getD _ _ _ (by simp; omega), hValue i hiK]
    simp

/-- The first `n²` parsed primal coordinates become the recovery matrix. -/
def copyAllocationPrefixRAM (source : String) : Com :=
  .seq (.assign "vec.n" (.var "fe.n2"))
    (.seq (.assign "row.base" (.lit 0))
      (Lax109476Proofs.RamRowCopy.copyRow
        source "fe.recovery.Y"))

def copyAllocationPrefixCost (n : ℕ) : ℕ := 4 + (77 * (n * n) + 24)

/-- Reuse the existing bounded slice copy for the entire row-major matrix. -/
theorem copyAllocationPrefixRAM_spec {n r s M : ℕ}
    (source : String)
    (x : Fin s → ℚ) (dual : Fin r → ℚ)
    (Y : Fin n → Fin n → ℚ)
    (hPrefix : n * n ≤ s)
    (hY : ∀ t : Fin (n * n),
      x (Fin.castLE hPrefix t) =
        Y (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
    (B : ℕ) (hB : 1 < B) (hMB : M < B) (hnB : n * n < B)
    (hHeight : ∀ i g, Height (Y i g) M)
    (hDisjoint : Lax109476Proofs.RamCopy.Disjoint source "fe.recovery.Y") :
    Spec B
      (fun σ => Represents source
          (List.ofFn (flatOptimalPayload x dual)) σ ∧
        (σ.arrs "fe.recovery.Y.s").length = n * n ∧
        (σ.arrs "fe.recovery.Y.n").length = n * n ∧
        (σ.arrs "fe.recovery.Y.d").length = n * n ∧
        σ.vars "fe.n2" = n * n)
      (copyAllocationPrefixRAM source)
      (fun _ τ => Represents "fe.recovery.Y" (RationalMatrixRows.flat Y) τ)
      (copyAllocationPrefixCost n) := by
  let v : Fin (n * n) → ℚ := fun t =>
    Y (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  have hCopy := Lax109476Proofs.RamRowCopy.copyRow_spec
    B (n * n) M 0 source "fe.recovery.Y" v
    hB (by simpa using hnB) hMB
    (fun t => hHeight _ _)
    hDisjoint
  intro σ ⟨hReply, hs, hn, hd, hn2⟩
  have hSlice := allocationPrefix_slice source x dual v hPrefix hY σ hReply
  unfold copyAllocationPrefixCost
  run_vcg [hCopy]
  all_goals clear hCopy
  all_goals simp_all [copyAllocationPrefixRAM, copyAllocationPrefixCost,
    RationalMatrixRows.flat, v, Slice]
  all_goals first | omega | aesop


/-- Shared physical answer reader for the two recovery LP calls. -/
def readAndCopyAllocationRAM (source : String) : Com :=
  .seq (readOptimalReplyRAM source) (copyAllocationPrefixRAM source)

def readAndCopyAllocationCost (n r s M : ℕ) : ℕ :=
  readOptimalReplyCost r s M + copyAllocationPrefixCost n

/-- A canonical actual LP reply is parsed and its allocation bank is
copied, with the public LP dimensions retained through the parser. -/
theorem readAndCopyAllocationRAM_spec {n r s M : ℕ}
    (source : String)
    (x : Fin s → ℚ) (dual : Fin r → ℚ)
    (Y : Fin n → Fin n → ℚ)
    (hPrefix : n * n ≤ s)
    (hY : ∀ t : Fin (n * n),
      x (Fin.castLE hPrefix t) =
        Y (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
    (B : ℕ) (hB : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hN : s + r < B)
    (hLength : (encodeCertificate (.optimal x dual)).length < B)
    (hWords : ∀ w ∈ encodeVector (flatOptimalPayload x dual), w ≤ M)
    (hHeight : ∀ i g, Height (Y i g) M)
    (hDisjoint : Lax109476Proofs.RamCopy.Disjoint source "fe.recovery.Y") :
    Spec B
      (fun σ =>
        (σ.arrs (source ++ ".s")).length = s + r ∧
        (σ.arrs (source ++ ".n")).length = s + r ∧
        (σ.arrs (source ++ ".d")).length = s + r ∧
        (σ.arrs "fe.recovery.Y.s").length = n * n ∧
        (σ.arrs "fe.recovery.Y.n").length = n * n ∧
        (σ.arrs "fe.recovery.Y.d").length = n * n ∧
        σ.inp = (encodeCertificate (.optimal x dual)).length ::
          encodeCertificate (.optimal x dual) ∧
        σ.InpBounded B ∧ σ.vars "fe.cols" = s ∧
        σ.vars "fe.rows" = r ∧ σ.vars "fe.n2" = n * n)
      (readAndCopyAllocationRAM source)
      (fun _ τ => Represents "fe.recovery.Y" (RationalMatrixRows.flat Y) τ ∧
        τ.inp = [])
      (readAndCopyAllocationCost n r s M) := by
  intro σ ⟨hRS, hRN, hRD, hYS, hYN, hYD,
    hInput, hBounded, hCols, hRows, hSquare⟩
  obtain ⟨υ, hRead, hPayload, hEmpty, _, _, _, _, _⟩ :=
    (readOptimalReplyRAM_spec source x dual B M
      hB hMB hM hN hLength hWords)
      σ ⟨hRS, hRN, hRD, hInput, hBounded, hCols, hRows⟩
  have hSquareυ : υ.vars "fe.n2" = n * n :=
    (hRead.frame_var _ (show "fe.n2" ∉ (readOptimalReplyRAM "").wvars by decide)).trans hSquare
  obtain ⟨τ, hCopy, hMatrix⟩ :=
    (copyAllocationPrefixRAM_spec source x dual Y hPrefix hY B
      (by omega) hMB (by omega) hHeight hDisjoint)
      υ ⟨hPayload,
        by rw [RAMArrayLengthPreservation.run_array_length hRead _]; exact hYS,
        by rw [RAMArrayLengthPreservation.run_array_length hRead _]; exact hYN,
        by rw [RAMArrayLengthPreservation.run_array_length hRead _]; exact hYD, hSquareυ⟩
  refine ⟨τ, by simpa [readAndCopyAllocationRAM,
      readAndCopyAllocationCost] using hRead.seq hCopy, hMatrix, ?_⟩
  exact (hCopy.frame_inp (show ¬ (copyAllocationPrefixRAM "").reads by decide)).trans hEmpty

end RecoveryOptimalReplyRAM
end FairDivision.FE.Hardness
