import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotScoreExpansion

/-!
# Exact augmented coefficients of the recorded-slot dual-value row

This is the only query row containing a sum over all selected item values.
The fixed-slot expansion reduces its augmented entries to one selected table
sum, one agent-fiber sum, a single signed price coefficient, or the fixed LP
right-hand side. In particular, every coefficient is independent of the
numerical query point.


-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The dual-value row's constant is the baseline-weight selected value sum. -/
theorem spernerRecordedSlotValue_constant {n m : ℕ}
    (T : SpernerRecordedSlotQueryTemplate n m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ : ℚ) :
    spernerRecordedSlotQueryConstant T v rho eps lam M₀
        .slotDualValue =
      rho * spernerSelectedTableSum v T.slots.allocation Finset.univ := by
  unfold spernerRecordedSlotQueryConstant spernerRecordedSlotQueryRowAt
    spernerRecordedSlotQueryRowSlack spernerRecordedSlotQueryState
  simp
  rw [spernerRecordedSlotScore_eq_expansion,
    spernerRecordedSlotScoreExpansion_zero]

/-- The coefficient of an agent's weight is its fixed selected fiber sum. -/
theorem spernerRecordedSlotValue_weightCoefficient {n m : ℕ}
    (T : SpernerRecordedSlotQueryTemplate n m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ : ℚ)
    (i : Fin n) :
    spernerRecordedSlotQueryCoefficient T v rho eps lam M₀
        .slotDualValue (.weight i) =
      (1 - (n : ℚ) * rho) *
        spernerSelectedTableSum v T.slots.allocation
          (spernerRecordedSlotAgentItems T.slots i) := by
  unfold spernerRecordedSlotQueryCoefficient
  rw [spernerRecordedSlotValue_constant]
  unfold spernerRecordedSlotQueryRowAt
    spernerRecordedSlotQueryRowSlack spernerRecordedSlotQueryState
  simp
  rw [spernerRecordedSlotScore_eq_expansion,
    spernerRecordedSlotScoreExpansion_weightBasis]
  ring

/-- The coefficient of one price is its fixed signed rank factor. -/
theorem spernerRecordedSlotValue_priceCoefficient {n m : ℕ}
    (T : SpernerRecordedSlotQueryTemplate n m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ : ℚ)
    (g : Fin m) :
    spernerRecordedSlotQueryCoefficient T v rho eps lam M₀
        .slotDualValue (.qp (.price g)) =
      spernerRecordedSlotPriceCoefficient eps T.sign T.slots g := by
  unfold spernerRecordedSlotQueryCoefficient
  rw [spernerRecordedSlotValue_constant]
  unfold spernerRecordedSlotQueryRowAt
    spernerRecordedSlotQueryRowSlack spernerRecordedSlotQueryState
  simp
  rw [spernerRecordedSlotScore_eq_expansion,
    spernerRecordedSlotScoreExpansion_priceBasis]
  ring

/-- The QP potential and positive-part coordinates do not occur in the
fixed-slot dual-value row. -/
theorem spernerRecordedSlotValue_qpOtherCoefficient {n m : ℕ}
    (T : SpernerRecordedSlotQueryTemplate n m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ : ℚ)
    (i : Fin n) :
    spernerRecordedSlotQueryCoefficient T v rho eps lam M₀
        .slotDualValue (.qp (.xi i)) = 0 ∧
    spernerRecordedSlotQueryCoefficient T v rho eps lam M₀
        .slotDualValue (.qp (.positiveXi i)) = 0 := by
  constructor <;>
    simp [spernerRecordedSlotQueryCoefficient,
      spernerRecordedSlotQueryConstant,
      spernerRecordedSlotQueryRowAt,
      spernerRecordedSlotQueryRowSlack,
      spernerRecordedSlotQueryState,
      spernerRecordedSlotScore, spernerRationalWeight]

/-- KKT multipliers do not occur in the fixed-slot dual-value row. -/
theorem spernerRecordedSlotValue_kktCoefficient {n m : ℕ}
    (T : SpernerRecordedSlotQueryTemplate n m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ : ℚ)
    (row : SpernerQPRow n m) :
    spernerRecordedSlotQueryCoefficient T v rho eps lam M₀
        .slotDualValue (.kktMultiplier row) = 0 := by
  simp [spernerRecordedSlotQueryCoefficient,
    spernerRecordedSlotQueryConstant,
    spernerRecordedSlotQueryRowAt,
    spernerRecordedSlotQueryRowSlack,
    spernerRecordedSlotQueryState]

/-- Each slot-LP multiplier coefficient is its fixed integer RHS. -/
theorem spernerRecordedSlotValue_slotMultiplierCoefficient {n m : ℕ}
    (T : SpernerRecordedSlotQueryTemplate n m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ : ℚ)
    (row : SpernerRecordedSlotLPRow n m) :
    spernerRecordedSlotQueryCoefficient T v rho eps lam M₀
        .slotDualValue (.slotMultiplier row) =
      spernerRecordedSlotLPB row := by
  simp [spernerRecordedSlotQueryCoefficient,
    spernerRecordedSlotQueryConstant,
    spernerRecordedSlotQueryRowAt,
    spernerRecordedSlotQueryRowSlack,
    spernerRecordedSlotQueryState]

end FairDivision.FE
