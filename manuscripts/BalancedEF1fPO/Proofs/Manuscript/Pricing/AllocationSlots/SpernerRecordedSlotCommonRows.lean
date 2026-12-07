import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotCommonLabel

/-!
# One finite weak-row system for a fixed FE computational-KKM label

The recorded-sign QP/slot certificate already has finite weak rows. To use
it in the common-point LP, the manuscript adds two further finite families:
one signed-flow branch halfspace per ordered agent pair and one divergence
comparison per possible competing label. This module combines all three
families into a single row index and proves exact equivalence with the
`SpernerRecordedSlotCommonQ` predicate. The selected row coefficients depend
on the instance parameters and discrete template, not the queried weight.

Integer coefficient packing and a costed rational LP call remain separate.

-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Every continuous weak row of one fixed-template label region. -/
inductive SpernerRecordedSlotCommonRow (n m : ℕ) where
  | query (row : SpernerRecordedSlotQueryRow n m)
  | branch (source target : Fin n)
  | label (competitor : Fin n)
  deriving DecidableEq, Fintype

/-- Signed slack of one weak row. A zero diagonal branch is tautological;
all off-diagonal sign choices are weak, so either choice is valid at zero. -/
def spernerRecordedSlotCommonRowSlack {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ)
    (T : SpernerRecordedSlotCommonTemplate n m)
    (label : Fin n) (w : Fin n → ℚ)
    (z : SpernerRecordedSlotCommonAux n m) :
    SpernerRecordedSlotCommonRow n m → ℚ
  | .query row =>
      spernerRecordedSlotQueryRowSlack T.base v rho eps lam M₀
        w z.point z.kktMultiplier z.slotMultiplier row
  | .branch a b =>
      if a = b then 0
      else
        let x := (shiftedFlowArgumentAffine rho gamma delta
          (T.residual hn hmn v) a b).eval w
        if T.flowBranch a b then x else -x
  | .label k =>
      (T.divergenceAffine hn hmn v rho gamma delta k).eval w -
        (T.divergenceAffine hn hmn v rho gamma delta label).eval w

/-- The manuscript's fixed-template common-label predicate is exactly the
finite weak-row system `0 ≤ slack` for every row. -/
theorem spernerRecordedSlotCommonQ_iff_rows
    {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ)
    (T : SpernerRecordedSlotCommonTemplate n m)
    (label : Fin n) (w : Fin n → ℚ)
    (z : SpernerRecordedSlotCommonAux n m) :
    SpernerRecordedSlotCommonQ hn hmn v
      rho eps lam M₀ gamma delta (fun _ => T) label w z ↔
      ∀ row : SpernerRecordedSlotCommonRow n m,
        0 ≤ spernerRecordedSlotCommonRowSlack hn hmn v
          rho eps lam M₀ gamma delta T label w z row := by
  constructor
  · rintro ⟨hquery, hbranch, hlabel⟩ row
    cases row with
    | query r =>
        exact hquery r
    | branch a b =>
        by_cases hab : a = b
        · simp [spernerRecordedSlotCommonRowSlack, hab]
        · have hsign := hbranch a b hab
          by_cases hs : T.flowBranch a b
          · simpa [spernerRecordedSlotCommonRowSlack, hab, hs] using hsign
          · have hsign' :
                (shiftedFlowArgumentAffine rho gamma delta
                  (T.residual hn hmn v) a b).eval w ≤ 0 := by
              simpa [hs] using hsign
            have hneg := neg_nonneg.mpr hsign'
            simpa [spernerRecordedSlotCommonRowSlack, hab, hs] using hneg
    | label k =>
        exact sub_nonneg.mpr (hlabel k)
  · intro hrows
    refine ⟨?_, ?_, ?_⟩
    · intro r
      exact hrows (.query r)
    · intro a b hab
      have hrow := hrows (.branch a b)
      by_cases hs : T.flowBranch a b
      · simpa [spernerRecordedSlotCommonRowSlack, hab, hs] using hrow
      · have hle :
            (shiftedFlowArgumentAffine rho gamma delta
              (T.residual hn hmn v) a b).eval w ≤ 0 := by
          apply neg_nonneg.mp
          simpa [spernerRecordedSlotCommonRowSlack, hab, hs] using hrow
        simpa [hs] using hle
    · intro k
      exact sub_nonneg.mp (hrows (.label k))

end FairDivision.FE
