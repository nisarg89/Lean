import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.SparseSelectedMinorPayloadArrayLoader
import Lax109476Proofs.RamRationalArrays
import Lax109476Proofs.RationalArithmeticBounds

/-! The unchanged three-block rational reader and its counted correctness
proof. This core uses only the generic natural-word array loader. -/

set_option autoImplicit false
namespace FairDivision.FE
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds

/-- Read exactly the three rational-reference field blocks. -/
def sparseFEReadReferenceBlocks : Com :=
  .seq (sparseFEReadPayloadArray
      "coordinate.n" "fe.reference.s")
    (.seq (sparseFEReadPayloadArray
        "coordinate.n" "fe.reference.n")
      (sparseFEReadPayloadArray
        "coordinate.n" "fe.reference.d"))

/-- Load exactly three canonical reference fields from the input tape.
The count register comes from the nine-word header. -/
theorem sparseFEReadReferenceBlocks_spec
    (B M : ℕ) (xs : List ℚ) (rest : List ℕ)
    (h1 : 1 < B) (hMB : M < B)
    (hNB : xs.length < B)
    (hheight : ∀ q ∈ xs, Height q M) :
    Spec B
      (fun σ =>
        (σ.arrs "fe.reference.s").length = xs.length ∧
        (σ.arrs "fe.reference.n").length = xs.length ∧
        (σ.arrs "fe.reference.d").length = xs.length ∧
        σ.arrs "fe.reference.s" =
          List.replicate xs.length 0 ∧
        σ.arrs "fe.reference.n" =
          List.replicate xs.length 0 ∧
        σ.arrs "fe.reference.d" =
          List.replicate xs.length 0 ∧
        σ.vars "coordinate.n" = xs.length ∧
        σ.inp = xs.map rationalSign ++
          xs.map (fun q => q.num.natAbs) ++
          xs.map (fun q => q.den) ++ rest)
      sparseFEReadReferenceBlocks
      (fun _ τ =>
        Represents "fe.reference" xs τ ∧
        τ.inp = rest ∧
        τ.vars "coordinate.n" = xs.length)
      (36 * xs.length + 30) := by
  let signs := xs.map rationalSign
  let nums := xs.map (fun q => q.num.natAbs)
  let dens := xs.map (fun q => q.den)
  have hsigns : ∀ v ∈ signs, v < B := by
    intro v hv
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
    exact (rationalSign_le_one q).trans_lt h1
  have hnums : ∀ v ∈ nums, v < B := by
    intro v hv
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
    exact (hheight q hq).1.trans_lt hMB
  have hdens : ∀ v ∈ dens, v < B := by
    intro v hv
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
    exact (hheight q hq).2.trans_lt hMB
  have hS := sparseFEReadPayloadArray_spec
    B "coordinate.n" "fe.reference.s"
    signs (nums ++ dens ++ rest)
    (by simpa [signs] using hNB) hsigns
  have hN := sparseFEReadPayloadArray_spec
    B "coordinate.n" "fe.reference.n"
    nums (dens ++ rest)
    (by simpa [nums] using hNB) hnums
  have hD := sparseFEReadPayloadArray_spec
    B "coordinate.n" "fe.reference.d"
    dens rest
    (by simpa [dens] using hNB) hdens
  intro σ ⟨_, _, _, hzeroS, hzeroN, hzeroD,
    hcount, hinp⟩
  obtain ⟨υ, hrS, harrS, hinpS, hotherS⟩ :=
    hS σ ⟨by simpa [signs] using hzeroS,
      by simpa [signs] using hcount,
      by simpa [signs, nums, dens,
        List.append_assoc] using hinp⟩
  have hcountυ : υ.vars "coordinate.n" = xs.length := by
    rw [hrS.frame_var "coordinate.n" (by decide)]
    exact hcount
  obtain ⟨ρ, hrN, harrN, hinpN, hotherN⟩ :=
    hN υ ⟨by rw [hotherS _ (by decide)];
             simpa [nums] using hzeroN,
      by simpa [nums] using hcountυ,
      by simpa only [List.append_assoc] using hinpS⟩
  have hcountρ : ρ.vars "coordinate.n" = xs.length := by
    rw [hrN.frame_var "coordinate.n" (by decide)]
    exact hcountυ
  obtain ⟨τ, hrD, harrD, hinpD, hotherD⟩ :=
    hD ρ ⟨by rw [hotherN _ (by decide),
            hotherS _ (by decide)];
             simpa [dens] using hzeroD,
      by simpa [dens] using hcountρ,
      hinpN⟩
  have hsignτ : τ.arrs "fe.reference.s" = signs := by
    rw [hotherD _ (by decide),
      hotherN _ (by decide)]
    exact harrS
  have hnumτ : τ.arrs "fe.reference.n" = nums := by
    rw [hotherD _ (by decide)]
    exact harrN
  have hrep : Represents "fe.reference" xs τ := by
    exact ⟨hsignτ, hnumτ, harrD⟩
  have hcountτ : τ.vars "coordinate.n" = xs.length := by
    rw [hrD.frame_var "coordinate.n" (by decide)]
    exact hcountρ
  refine ⟨τ, ?_, hrep, hinpD, hcountτ⟩
  have hr := hrS.seq (hrN.seq hrD)
  convert hr using 1 <;>
    simp [sparseFEReadReferenceBlocks, signs, nums, dens,
      Nat.add_assoc, Nat.mul_add, Nat.add_mul] <;> omega

/-- Three canonical radius words in the order used by `Value`. -/
def sparseFEReadRadiusWords : Com :=
  .seq (.read "fe.radius.s")
    (.seq (.read "fe.radius.n")
      (.read "fe.radius.d"))


end FairDivision.FE
