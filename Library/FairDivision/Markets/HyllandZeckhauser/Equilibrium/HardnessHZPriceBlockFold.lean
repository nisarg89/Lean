import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdOffsetHighBlock

/-!
# Sequential exact-rational minimum for a fixed price block

The RAM scanner's loop invariant uses a left fold: after `k` probes its
accumulator is the minimum of the first `k` prices. The lemmas below prove
the recurrence and identify the final fold with the finite minimum in the
threshold decoder. The 32-element instance is then independent of the
market's much larger number of goods.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A concrete sequential minimum with an explicit initial value. -/
def pricePrefixMinimum (f : ℕ → ℚ) (seed : ℚ) (k : ℕ) : ℚ :=
  (List.range k).foldl (fun acc i => min acc (f i)) seed

theorem pricePrefixMinimum_zero (f : ℕ → ℚ) (seed : ℚ) :
    pricePrefixMinimum f seed 0 = seed := by
  rfl

/-- One price inspection appends one exact comparison to the fold. -/
theorem pricePrefixMinimum_succ (f : ℕ → ℚ) (seed : ℚ) (k : ℕ) :
    pricePrefixMinimum f seed (k + 1) =
      min (pricePrefixMinimum f seed k) (f k) := by
  simp [pricePrefixMinimum, List.range_succ,
    List.foldl_append]

theorem pricePrefixMinimum_le_seed (f : ℕ → ℚ)
    (seed : ℚ) (k : ℕ) :
    pricePrefixMinimum f seed k ≤ seed := by
  induction k with
  | zero => simp [pricePrefixMinimum]
  | succ k ih =>
      rw [pricePrefixMinimum_succ]
      exact (min_le_left _ _).trans ih

/-- After `k` probes, the accumulator is no larger than each inspected
price. -/
theorem pricePrefixMinimum_le_entry (f : ℕ → ℚ)
    (seed : ℚ) {k i : ℕ} (hi : i < k) :
    pricePrefixMinimum f seed k ≤ f i := by
  induction k with
  | zero => omega
  | succ k ih =>
      rw [pricePrefixMinimum_succ]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact (min_le_left _ _).trans (ih hlt)
      · subst i
        exact min_le_right _ _

/-- Any common lower bound of the seed and inspected prices remains a
lower bound of the running accumulator. -/
theorem le_pricePrefixMinimum (f : ℕ → ℚ)
    (seed lower : ℚ) (k : ℕ)
    (hseed : lower ≤ seed)
    (hentries : ∀ i < k, lower ≤ f i) :
    lower ≤ pricePrefixMinimum f seed k := by
  induction k with
  | zero => simpa [pricePrefixMinimum] using hseed
  | succ k ih =>
      rw [pricePrefixMinimum_succ]
      apply le_min
      · exact ih (fun i hi => hentries i (Nat.lt_succ_of_lt hi))
      · exact hentries k (by omega)

/-- The left fold of a nonempty finite vector equals its mathematical
finite infimum. This theorem is the semantic loop invariant at termination. -/
theorem pricePrefixMinimum_eq_finsetInf
    {N : ℕ} (hN : 0 < N) (f : Fin N → ℚ) :
    pricePrefixMinimum
      (fun i => f ⟨i % N, Nat.mod_lt i hN⟩) (f ⟨0, hN⟩) N =
      (Finset.univ : Finset (Fin N)).inf'
        ⟨⟨0, hN⟩, Finset.mem_univ _⟩ f := by
  let lower := (Finset.univ : Finset (Fin N)).inf'
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩ f
  have hseed : lower ≤ f ⟨0, hN⟩ :=
    Finset.inf'_le f (Finset.mem_univ _)
  have hentry : ∀ i < N,
      lower ≤ f ⟨i % N, Nat.mod_lt i hN⟩ := by
    intro i hi
    exact Finset.inf'_le f (Finset.mem_univ _)
  apply le_antisymm
  · apply (Finset.le_inf'_iff ⟨⟨0, hN⟩, Finset.mem_univ _⟩ f).2
    intro j _
    have hj := pricePrefixMinimum_le_entry
      (fun i => f ⟨i % N, Nat.mod_lt i hN⟩)
      (f ⟨0, hN⟩) j.isLt
    simpa [Nat.mod_eq_of_lt j.isLt] using hj
  · exact le_pricePrefixMinimum _ _ lower N hseed hentry

namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- The rational price at the `t`-th high good of vertex `v`. -/
def highBlockPrice
    (p : Fin (s.marketSize G) → ℚ) (v : Fin n)
    (t : Fin s.highGoods) : ℚ :=
  p ((s.goodOffsetEquiv G hG)
    (.inl ⟨v, .inr (.inr (.inl t))⟩))

/-- The decoder's finite minimum is the result of exactly 32 successive
minimum comparisons, seeded with the first price. -/
theorem highGroupMinimumPriceOffsetRat_eq_prefixFold
    (p : Fin (s.marketSize G) → ℚ) (v : Fin n) :
    s.highGroupMinimumPriceOffsetRat G hG p v =
      pricePrefixMinimum
        (fun i => s.highBlockPrice G hG p v
          ⟨i % s.highGoods,
            Nat.mod_lt i (by norm_num [highGoods])⟩)
        (s.highBlockPrice G hG p v
          ⟨0, by norm_num [highGoods]⟩)
        s.highGoods := by
  have hN : 0 < s.highGoods := by norm_num [highGoods]
  have hBlock : s.highGroupMinimumPriceOffsetRat G hG p v =
      (Finset.univ : Finset (Fin s.highGoods)).inf'
        ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        (s.highBlockPrice G hG p v) :=
    s.highGroupMinimumPriceOffsetRat_eq_blockMinimum G hG p v
  rw [hBlock]
  exact (pricePrefixMinimum_eq_finsetInf hN
    (s.highBlockPrice G hG p v)).symm

end ThresholdMarketScale
end FairDivision.FE.Hardness
