import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotQueryAffine
import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotSelectedValueBits

/-!
# Explicit fixed-sign slot-score coefficients

The score's only large valuation coefficients are sums of input values over
fixed item sets. The score below has one constant selected sum, one selected
sum per weight coordinate, and one scalar price coefficient per item. All
three depend on the input and discrete slot template, never on the query
coordinates. The selected sums have the common-denominator height bound in
`SpernerRecordedSlotSelectedValueBits`.


-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Items assigned to one agent by the fixed signed-slot assignment. -/
def spernerRecordedSlotAgentItems {n m : ℕ}
    (S : SpernerSignedSlotAssignment n m) (i : Fin n) :
    Finset (Fin m) :=
  Finset.univ.filter (fun g => S.allocation g = i)

/-- The fixed sign as a rational coefficient of the price coordinate. -/
def spernerRecordedSlotSignFactor {m : ℕ}
    (sign : Fin m → Bool) (g : Fin m) : ℚ :=
  if sign g then 1 else -1

/-- The rank-dependent price coefficient of one selected item-slot arc. -/
def spernerRecordedSlotPriceCoefficient {n m : ℕ}
    (eps : ℚ) (sign : Fin m → Bool)
    (S : SpernerSignedSlotAssignment n m) (g : Fin m) : ℚ :=
  eps * (((m / n + 1 : ℕ) : ℚ) - ((S.slot g).2.2.val : ℚ)) *
    spernerRecordedSlotSignFactor sign g

/-- The direct affine expansion of the closed fixed-sign assignment score. -/
def spernerRecordedSlotScoreExpansion {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho eps : ℚ)
    (sign : Fin m → Bool) (S : SpernerSignedSlotAssignment n m)
    (w : Fin n → ℚ) (price : Fin m → ℚ) : ℚ :=
  rho * spernerSelectedTableSum v S.allocation Finset.univ +
    (∑ i : Fin n,
      ((1 - (n : ℚ) * rho) *
        spernerSelectedTableSum v S.allocation
          (spernerRecordedSlotAgentItems S i)) * w i) +
    ∑ g : Fin m,
      spernerRecordedSlotPriceCoefficient eps sign S g * price g

/-- The exact slot-score expansion into its query-independent coefficients.
This identity is independent of sign compatibility because the sign has
already been recorded in both expressions. -/
theorem spernerRecordedSlotScore_eq_expansion {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho eps : ℚ)
    (sign : Fin m → Bool) (S : SpernerSignedSlotAssignment n m)
    (w : Fin n → ℚ) (price : Fin m → ℚ) :
    spernerRecordedSlotScore v (spernerRationalWeight n rho w)
        price eps sign S =
      spernerRecordedSlotScoreExpansion v rho eps sign S w price := by
  classical
  have hgroup :
      (∑ g : Fin m, w (S.allocation g) * v (S.allocation g) g) =
        ∑ i : Fin n,
          (∑ g ∈ spernerRecordedSlotAgentItems S i,
            v (S.allocation g) g) * w i := by
    calc
      (∑ g : Fin m, w (S.allocation g) * v (S.allocation g) g) =
          ∑ i : Fin n, ∑ g ∈ spernerRecordedSlotAgentItems S i,
            w (S.allocation g) * v (S.allocation g) g := by
        simpa only [spernerRecordedSlotAgentItems] using
          (Finset.sum_fiberwise (Finset.univ : Finset (Fin m))
            S.allocation
            (fun g => w (S.allocation g) * v (S.allocation g) g)).symm
      _ = ∑ i : Fin n,
          (∑ g ∈ spernerRecordedSlotAgentItems S i,
            v (S.allocation g) g) * w i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro g hg
        have hgi : S.allocation g = i :=
          (Finset.mem_filter.mp hg).2
        rw [hgi]
        ring
  have hprice (g : Fin m) :
      eps * (((m / n + 1 : ℕ) : ℚ) - ((S.slot g).2.2.val : ℚ)) *
          spernerRecordedSignedMagnitude sign price g =
        spernerRecordedSlotPriceCoefficient eps sign S g * price g := by
    unfold spernerRecordedSlotPriceCoefficient
      spernerRecordedSlotSignFactor spernerRecordedSignedMagnitude
    cases hsg : sign g <;> simp [hsg] <;> ring
  have hgroupScaled :
      (∑ g : Fin m, (1 - (n : ℚ) * rho) *
        w (S.allocation g) * v (S.allocation g) g) =
        ∑ i : Fin n,
          ((1 - (n : ℚ) * rho) *
            ∑ g ∈ spernerRecordedSlotAgentItems S i,
              v (S.allocation g) g) * w i := by
    calc
      _ = (1 - (n : ℚ) * rho) *
          ∑ g : Fin m, w (S.allocation g) * v (S.allocation g) g := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g _
        ring
      _ = (1 - (n : ℚ) * rho) *
          ∑ i : Fin n,
            (∑ g ∈ spernerRecordedSlotAgentItems S i,
              v (S.allocation g) g) * w i := by rw [hgroup]
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  unfold spernerRecordedSlotScore
    spernerRecordedSlotScoreExpansion spernerSelectedTableSum
    spernerRationalWeight
  simp_rw [hprice]
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [← Finset.mul_sum]
  simp only [SpernerSignedSlotAssignment.allocation] at hgroupScaled ⊢
  rw [hgroupScaled]


/-- The zero-vector score constant is one selected table sum. -/
theorem spernerRecordedSlotScoreExpansion_zero {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho eps : ℚ)
    (sign : Fin m → Bool) (S : SpernerSignedSlotAssignment n m) :
    spernerRecordedSlotScoreExpansion v rho eps sign S
      (fun _ => 0) (fun _ => 0) =
        rho * spernerSelectedTableSum v S.allocation Finset.univ := by
  simp [spernerRecordedSlotScoreExpansion]

/-- A weight unit vector exposes exactly one fixed agent-fiber value sum. -/
theorem spernerRecordedSlotScoreExpansion_weightBasis {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho eps : ℚ)
    (sign : Fin m → Bool) (S : SpernerSignedSlotAssignment n m)
    (i : Fin n) :
    spernerRecordedSlotScoreExpansion v rho eps sign S
      (fun j => if j = i then 1 else 0) (fun _ => 0) =
        rho * spernerSelectedTableSum v S.allocation Finset.univ +
          (1 - (n : ℚ) * rho) *
            spernerSelectedTableSum v S.allocation
              (spernerRecordedSlotAgentItems S i) := by
  simp [spernerRecordedSlotScoreExpansion]

/-- A price unit vector exposes exactly one signed rank coefficient. -/
theorem spernerRecordedSlotScoreExpansion_priceBasis {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho eps : ℚ)
    (sign : Fin m → Bool) (S : SpernerSignedSlotAssignment n m)
    (g : Fin m) :
    spernerRecordedSlotScoreExpansion v rho eps sign S
      (fun _ => 0) (fun h => if h = g then 1 else 0) =
        rho * spernerSelectedTableSum v S.allocation Finset.univ +
          spernerRecordedSlotPriceCoefficient eps sign S g := by
  simp [spernerRecordedSlotScoreExpansion]


/-- The recorded-sign rank price coefficient has polynomial canonical height.
This bound deliberately uses `Nat.size (m/n+1)` and so also covers `n=0`;
a later dimensional wrapper can replace it by `Nat.size (m+1)`. -/
theorem sparseRatBits_spernerRecordedSlotPriceCoefficient_le {n m : ℕ}
    (eps : ℚ) (sign : Fin m → Bool)
    (S : SpernerSignedSlotAssignment n m) (g : Fin m) :
    sparseRatBits (spernerRecordedSlotPriceCoefficient eps sign S g) ≤
      sparseRatBits eps + 8 + 4 * Nat.size (m / n + 1) := by
  let r := m / n + 1
  let k := (S.slot g).2.2.val
  have hk : k ≤ r := Nat.le_of_lt (S.slot g).2.2.isLt
  have hkbits : Nat.size k ≤ Nat.size r :=
    Nat.size_le_size hk
  have hrRat : sparseRatBits (r : ℚ) = Nat.size r + 1 := by
    simp [sparseRatBits]
  have hkRat : sparseRatBits (k : ℚ) = Nat.size k + 1 := by
    simp [sparseRatBits]
  have hneg (q : ℚ) : sparseRatBits (-q) = sparseRatBits q := by
    simp [sparseRatBits]
  have hsub := sparseRatAdd_bits (r : ℚ) (-(k : ℚ))
  rw [hneg, hrRat, hkRat] at hsub
  have hsign :
      sparseRatBits (spernerRecordedSlotSignFactor sign g) = 2 := by
    cases hs : sign g <;>
      norm_num [spernerRecordedSlotSignFactor, hs, sparseRatBits]
  have hmul₁ := sparseRatMul_bits eps ((r : ℚ) - (k : ℚ))
  have hmul₂ := sparseRatMul_bits
    (eps * ((r : ℚ) - (k : ℚ)))
    (spernerRecordedSlotSignFactor sign g)
  unfold spernerRecordedSlotPriceCoefficient
  change sparseRatBits
      (eps * ((r : ℚ) - (k : ℚ)) *
        spernerRecordedSlotSignFactor sign g) ≤
      sparseRatBits eps + 8 + 4 * Nat.size r
  rw [sub_eq_add_neg] at hmul₁ hmul₂ ⊢
  dsimp only [r, k] at *
  omega

end FairDivision.FE
