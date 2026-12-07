import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentProductScaleFEAdapter
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalTableInputBits
import Mathlib.Tactic

/-!
# Uniform size and instruction bound for FE product scaling

The same finite IMP+ command handles every agent count and item count.
Its time is explicit in the number of table entries and the original
entrywise rational input bits. This covers only denominator product and
per-entry integer scaling after the rational fields have been loaded;
input parsing and the radius/value-bound computation remain separate.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds

/-- A uniform numeric bound whose binary width is linear in the input
bit length. -/
def fixedAgentProductScaleM (L : ℕ) : ℕ := 2 ^ (L + 2)

/-- A word bound accommodating the product, all scaled entries, and the
loop index. -/
def fixedAgentProductScaleB (N L : ℕ) : ℕ :=
  2 * (fixedAgentProductScaleM L) ^ 2 + N + 5

/-- Every input rational entry fits the same height bound obtained from
the complete table's entrywise bit length. -/
theorem fixedAgentFlatRational_height_le_inputBits
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (L : ℕ) (hL : rationalTableInputBits v ≤ L)
    (t : Fin (n * m)) :
    Height (fixedAgentFlatRationalValues v t)
      (fixedAgentProductScaleM L) := by
  let p : Fin n × Fin m := finProdFinEquiv.symm t
  have hsingle :
      Nat.size (v p.1 p.2).num.natAbs +
        Nat.size (v p.1 p.2).den ≤
        rationalTableInputBits v := by
    unfold rationalTableInputBits
    have hs := Finset.single_le_sum
      (s := (Finset.univ : Finset (Fin n × Fin m)))
      (f := fun z : Fin n × Fin m =>
        Nat.size (v z.1 z.2).num.natAbs +
          Nat.size (v z.1 z.2).den)
      (fun z _ => Nat.zero_le _)
      (Finset.mem_univ p)
    simpa using hs
  have hnumSize : Nat.size (v p.1 p.2).num.natAbs ≤ L := by
    omega
  have hdenSize : Nat.size (v p.1 p.2).den ≤ L := by
    omega
  have hnumPow : (v p.1 p.2).num.natAbs <
      fixedAgentProductScaleM L := by
    apply (Nat.lt_size_self _).trans_le
    unfold fixedAgentProductScaleM
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hdenPow : (v p.1 p.2).den <
      fixedAgentProductScaleM L := by
    apply (Nat.lt_size_self _).trans_le
    unfold fixedAgentProductScaleM
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  change (v p.1 p.2).num.natAbs ≤ _ ∧
    (v p.1 p.2).den ≤ _
  exact ⟨hnumPow.le, hdenPow.le⟩

/-- The product denominator also fits the same exponentially represented
numeric bound, using its linear *binary* size theorem. -/
theorem fixedAgentProductDenominator_le_inputBound
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (L : ℕ) (hL : rationalTableInputBits v ≤ L) :
    fixedAgentProductDenominator v ≤ fixedAgentProductScaleM L := by
  have hsize := fixedAgentProductDenominator_bits_le v
  have hpow :
      2 ^ Nat.size (fixedAgentProductDenominator v) ≤
        fixedAgentProductScaleM L := by
    unfold fixedAgentProductScaleM
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact ((Nat.lt_size_self _).trans_le hpow).le

/-- The product-scaling phase has an exact polynomial instruction bound
uniformly over `n` and `m`, conditional only on the input fields being
loaded into preallocated RAM arrays. -/
theorem fixedAgentProductScaleFE_polynomial_spec
    {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    let L := rationalTableInputBits v
    let N := n * m
    let M := fixedAgentProductScaleM L
    let B := fixedAgentProductScaleB N L
    Spec B
      (fun σ =>
        Represents "fe.reference" (List.ofFn (fixedAgentFlatRationalValues v)) σ ∧
        (σ.arrs "fe.scaled.s").length = N ∧
        (σ.arrs "fe.scaled.n").length = N ∧
        (σ.arrs "fe.scaled.d").length = N ∧
        σ.vars "coordinate.n" = N ∧
        σ.vars "den.value" = 1)
      fixedAgentProductScaleProgram
      (fun _ τ =>
        Represents "fe.scaled"
          (List.ofFn fun t : Fin N =>
            let p : Fin n × Fin m := finProdFinEquiv.symm t
            (fixedAgentProductIntegerValues v p.1 p.2 : ℚ)) τ)
      ((72 * (L + 3) + 148) * N + 36) := by
  let L := rationalTableInputBits v
  let N := n * m
  let M := fixedAgentProductScaleM L
  let B := fixedAgentProductScaleB N L
  have hM : 1 ≤ M := by
    dsimp only [M, fixedAgentProductScaleM]
    exact Nat.one_le_pow (L + 2) 2 (by decide)
  have hNB : N < B := by
    dsimp [B, fixedAgentProductScaleB]
    omega
  have hB : 2 * M ^ 2 + 3 < B := by
    dsimp [B, fixedAgentProductScaleB, M]
    omega
  have hv : ∀ t, Height (fixedAgentFlatRationalValues v t) M :=
    fixedAgentFlatRational_height_le_inputBits v L le_rfl
  have hD : fixedAgentProductDenominator v ≤ M :=
    fixedAgentProductDenominator_le_inputBound v L le_rfl
  have h := fixedAgentProductScaleFE_spec v B M hM hNB hB hv hD
  have hMsize : Nat.size M = L + 3 := by
    dsimp [M, fixedAgentProductScaleM]
    rw [Nat.size_pow]
  have hClock :
      ((13 * N + 8) + 2 + ((72 * M.size + 135) * N + 26)) =
        (72 * (L + 3) + 148) * N + 36 := by
    rw [hMsize]
    ring
  have hClock' :
      ((13 * (n * m) + 8) + 2 + ((72 * M.size + 135) * (n * m) + 26)) =
        (72 * (L + 3) + 148) * (n * m) + 36 := by
    simpa only [N] using hClock
  rw [hClock'] at h
  exact h

end FairDivision.FE
