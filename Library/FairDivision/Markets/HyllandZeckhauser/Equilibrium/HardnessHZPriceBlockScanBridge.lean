import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPriceBlockScanRAM
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdOffsetAnswerTraversal

/-!
# Connect the costed RAM price scan to the FE market decoder

The RAM command scans a contiguous list block. The deterministic market
indexing proves that each vertex's 32 named high goods occupy exactly one
such block. This module identifies the loop's returned rational with the
manuscript's group minimum.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Two price streams agreeing on every inspected index have the same
running minimum. -/
theorem pricePrefixMinimum_congr
    (f g : ℕ → ℚ) (seed : ℚ) :
    ∀ k, (∀ i < k, f i = g i) →
      pricePrefixMinimum f seed k =
        pricePrefixMinimum g seed k := by
  intro k
  induction k with
  | zero =>
      intro _
      rfl
  | succ k ih =>
      intro h
      rw [pricePrefixMinimum_succ, pricePrefixMinimum_succ,
        ih (fun i hi => h i (by omega)), h k (by omega)]

namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

include hG

/-- A complete high-good block lies within the stored price vector. -/
theorem highGoodOffsetBase_block_bound (v : Fin n) :
    s.highGoodOffsetBase G v + s.highGoods ≤ s.marketSize G := by
  let last : Fin s.highGoods :=
    ⟨31, by norm_num [highGoods]⟩
  have hlast := ((s.goodOffsetEquiv G hG)
      (.inl ⟨v, .inr (.inr (.inl last))⟩)).isLt
  rw [s.goodOffsetEquiv_high_val G hG v last] at hlast
  dsimp [last] at hlast
  norm_num [highGoods] at *
  omega

/-- The RAM array's natural-indexed price agrees with the named high-good
price throughout its 32 probes. -/
theorem highBlock_list_getD_eq
    (p : Fin (s.marketSize G) → ℚ) (v : Fin n)
    (i : ℕ) (hi : i < s.highGoods) :
    (List.ofFn p).getD (s.highGoodOffsetBase G v + i) 0 =
      s.highBlockPrice G hG p v
        ⟨i, hi⟩ := by
  have hblock := s.highGoodOffsetBase_block_bound G hG v
  have hidx : s.highGoodOffsetBase G v + i < s.marketSize G := by
    omega
  rw [List.getD_eq_getElem _ _ (by simpa using hidx)]
  rw [s.highBlockPrice_eq_offset G hG p v ⟨i, hi⟩]
  simp

/-- The 32-step RAM fold on the stored price list equals the mathematical
finite high-good minimum used by the reduction. -/
theorem blockPrefixMinimum_market_eq
    (p : Fin (s.marketSize G) → ℚ) (v : Fin n) :
    HZPriceBlockScanRAM.blockPrefixMinimum
      (List.ofFn p) (s.highGoodOffsetBase G v)
      s.highGoods =
    s.highGroupMinimumPriceOffsetRat G hG p v := by
  let base := s.highGoodOffsetBase G v
  have hbase : base < s.marketSize G := by
    have hb := s.highGoodOffsetBase_block_bound G hG v
    have hs : 0 < s.highGoods := by norm_num [highGoods]
    omega
  have hseed :
      (List.ofFn p).getD base 0 =
      s.highBlockPrice G hG p v
        ⟨0, by norm_num [highGoods]⟩ := by
    simpa [base] using
      s.highBlock_list_getD_eq G hG p v 0
        (by norm_num [highGoods])
  have hentry : ∀ i < s.highGoods,
      (List.ofFn p).getD (base + i) 0 =
        s.highBlockPrice G hG p v
          ⟨i % s.highGoods,
            Nat.mod_lt i (by norm_num [highGoods])⟩ := by
    intro i hi
    have hmod : i % s.highGoods = i := Nat.mod_eq_of_lt hi
    simpa [base, hmod] using
      s.highBlock_list_getD_eq G hG p v i hi
  unfold HZPriceBlockScanRAM.blockPrefixMinimum
  rw [hseed]
  rw [pricePrefixMinimum_congr
    (fun j => (List.ofFn p).getD (base + j) 0)
    (fun j => s.highBlockPrice G hG p v
      ⟨j % s.highGoods,
        Nat.mod_lt j (by norm_num [highGoods])⟩)
    (s.highBlockPrice G hG p v
      ⟨0, by norm_num [highGoods]⟩)
    s.highGoods hentry]
  exact (s.highBlockMinimumByScan_eq G hG p v)

/-- Market-specific costed scan. With the answer prices already represented
in RAM arrays, exactly `81*32+17` bounded-register instructions return one
vertex's rational high-price minimum. -/
theorem scanHighGoodBlock_spec
    (B M : ℕ) (p : Fin (s.marketSize G) → ℚ)
    (v : Fin n)
    (hB : 2 * M ^ 2 + 3 < B)
    (hN : s.marketSize G < B)
    (hp : ∀ g, Lax109476Proofs.RationalArithmeticBounds.Height
      (p g) M) :
    Lax808846Proofs.Reasoning.Spec B
      (fun σ =>
        Lax109476Proofs.RamRationalArrays.Represents
          "hz.price" (List.ofFn p) σ ∧
        σ.vars "scan.base" = s.highGoodOffsetBase G v ∧
        σ.vars "scan.limit" = s.highGoods)
      (HZPriceBlockScanRAM.scanBlock "hz.price")
      (fun _ τ =>
        Lax109476Proofs.RamRationalArrays.Represents
          "hz.price" (List.ofFn p) τ ∧
        Lax109476Proofs.RamRationalScalars.Value
          "left" (s.highGroupMinimumPriceOffsetRat G hG p v) τ ∧
        τ.vars "scan.i" = s.highGoods)
      (81 * s.highGoods + 17) := by
  have hlength : (List.ofFn p).length = s.marketSize G := by simp
  have hblock := s.highGoodOffsetBase_block_bound G hG v
  have hbase : s.highGoodOffsetBase G v < s.marketSize G := by
    have hs : 0 < s.highGoods := by norm_num [highGoods]
    omega
  have hlist : ∀ q ∈ List.ofFn p,
      Lax109476Proofs.RationalArithmeticBounds.Height q M := by
    intro q hq
    obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hq
    exact hp g
  have hspec := HZPriceBlockScanRAM.scanBlock_spec
    B M "hz.price" (List.ofFn p)
    (s.highGoodOffsetBase G v) s.highGoods
    hB (by simpa [hlength] using hN)
    (by simpa [hlength] using hbase)
    (by simpa [hlength] using hblock) hlist
  apply hspec.post
  intro σ τ _ hτ
  rcases hτ with ⟨hrep, hval, hindex⟩
  exact ⟨hrep, by simpa [s.blockPrefixMinimum_market_eq G hG p v]
    using hval, hindex⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
