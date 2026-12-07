import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotCommonLabel
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQPKKTRealSelected

/-!
# The recovered FE label witnesses share exactly one selected price vector

The computational KKM LP gives one QP/slot witness for every label at a
common rational weight, but their active sets and slot assignments can differ.
The manuscript uses strict convexity of the selected-price QP to identify
their `xi` and `price` coordinates. The already proved real KKT sufficiency
and regularized-dual uniqueness establish that identification directly,
including at degenerate active sets and zero price signs.


-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Two closed recorded-sign query regions at the same rational weight have
the same selected row potentials and item prices whenever `lambda > 0`.
Their positive-part auxiliary fields and multipliers need not be unique. -/
theorem SpernerRecordedSlotQueryRegion.selectedDual_eq
    {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ : ℚ)
    (w : Fin n → ℚ) (hM₀ : 0 ≤ M₀) (hlam : 0 < lam)
    (T₁ T₂ : SpernerRecordedSlotQueryTemplate n m)
    (y₁ y₂ : SpernerRationalQPPoint n m)
    (mu₁ mu₂ : SpernerQPRow n m → ℚ)
    (u₁ u₂ : SpernerRecordedSlotLPRow n m → ℚ)
    (h₁ : SpernerRecordedSlotQueryRegion T₁ v rho eps lam M₀
      w y₁ mu₁ u₁)
    (h₂ : SpernerRecordedSlotQueryRegion T₂ v rho eps lam M₀
      w y₂ mu₂ u₂) :
    y₁.xi = y₂.xi ∧ y₁.price = y₂.price := by
  have hopt₂ := SpernerRationalQPKKT.optimal_rational
    v rho M₀ lam w y₂ (le_of_lt hlam) h₂.toKKT
  have hfeasible₂ :
      ((fun i => (y₂.xi i : ℝ)), fun g => (y₂.price g : ℝ)) ∈
        dualFeasibleBox (fun i g => (v i g : ℝ))
          (fun i => (spernerRationalWeight n rho w i : ℝ)) (M₀ : ℝ) :=
    spernerRationalQPFeasible_realDual v
      (spernerRationalWeight n rho w) M₀ y₂ hopt₂.1
  have hoptimal₂ := SpernerRationalQPKKT.optimal_real
    v rho M₀ lam w y₂ hM₀ hlam h₂.toKKT
  have heq :
      ((fun i => (y₁.xi i : ℝ)), fun g => (y₁.price g : ℝ)) =
      ((fun i => (y₂.xi i : ℝ)), fun g => (y₂.price g : ℝ)) :=
    SpernerRationalQPKKT.eq_selected_real
      v rho M₀ lam w y₁ hM₀ hlam h₁.toKKT
      _ hfeasible₂ hoptimal₂
  constructor
  · funext i
    have h := congrFun (congrArg Prod.fst heq) i
    change ((y₁.xi i : ℚ) : ℝ) = (y₂.xi i : ℝ) at h
    exact_mod_cast h
  · funext g
    have h := congrFun (congrArg Prod.snd heq) g
    change ((y₁.price g : ℚ) : ℝ) = (y₂.price g : ℝ) at h
    exact_mod_cast h


/-- A common computational-KKM point makes every label's recorded-sign
region use the same selected rational potential and price arrays. The fixed
slot assignments and positive-part branch choices remain label-specific. -/
theorem recordedSlotCommonValid_sharedDual
    {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ)
    (w : Fin n → ℚ) (hM₀ : 0 ≤ M₀) (hlam : 0 < lam)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m)
    (hall : ∀ i, SpernerRecordedSlotCommonValid hn hmn v
      rho eps lam M₀ gamma delta i (T i) w) :
    ∃ (xi : Fin n → ℚ) (price : Fin m → ℚ),
      ∀ i : Fin n, ∃ z : SpernerRecordedSlotCommonAux n m,
        SpernerRecordedSlotQueryRegion (T i).base v rho eps lam M₀
          w z.point z.kktMultiplier z.slotMultiplier ∧
        z.point.xi = xi ∧ z.point.price = price ∧
        (T i).branchConsistent hn hmn v rho gamma delta w ∧
        (T i).labelRows hn hmn v rho gamma delta w i := by
  classical
  let z : Fin n → SpernerRecordedSlotCommonAux n m :=
    fun i => (hall i).choose
  have hz (i : Fin n) :
      SpernerRecordedSlotQueryRegion (T i).base v rho eps lam M₀
        w (z i).point (z i).kktMultiplier (z i).slotMultiplier ∧
      (T i).branchConsistent hn hmn v rho gamma delta w ∧
      (T i).labelRows hn hmn v rho gamma delta w i :=
    (hall i).choose_spec
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨(z i₀).point.xi, (z i₀).point.price, ?_⟩
  intro i
  have hsame := SpernerRecordedSlotQueryRegion.selectedDual_eq
    v rho eps lam M₀ w hM₀ hlam
    (T i).base (T i₀).base
    (z i).point (z i₀).point
    (z i).kktMultiplier (z i₀).kktMultiplier
    (z i).slotMultiplier (z i₀).slotMultiplier
    (hz i).1 (hz i₀).1
  exact ⟨z i, (hz i).1, hsame.1, hsame.2,
    (hz i).2.1, (hz i).2.2⟩


/-- A returned common-label region certifies exactly the two manuscript
facts used by consolidation: its fixed allocation maximizes the signed
prefix score at the selected prices, and its stated agent minimizes shifted
flow divergence. The witness is retained for later dual-gap bounds. -/
theorem SpernerRecordedSlotCommonValid.scoreMax_and_min
    {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ)
    (heps : 0 ≤ eps)
    (i : Fin n) (T : SpernerRecordedSlotCommonTemplate n m)
    (w : Fin n → ℚ)
    (hvalid : SpernerRecordedSlotCommonValid hn hmn v
      rho eps lam M₀ gamma delta i T w) :
    ∃ z : SpernerRecordedSlotCommonAux n m,
      SpernerRecordedSlotQueryRegion T.base v rho eps lam M₀
        w z.point z.kktMultiplier z.slotMultiplier ∧
      IsScoreMax (fun a g => (v a g : ℝ))
        (fun a => (spernerRationalWeight n rho w a : ℝ))
        (fun g => (z.point.price g : ℝ)) (eps : ℝ)
        T.allocation.1 ∧
      ∀ k : Fin n,
        spernerRationalShiftedDivergence hn hmn v rho gamma delta w
          T.allocation i ≤
        spernerRationalShiftedDivergence hn hmn v rho gamma delta w
          T.allocation k := by
  obtain ⟨z, hregion, hbranch, hlabel⟩ := hvalid
  refine ⟨z, hregion, ?_, ?_⟩
  · simpa only [SpernerRecordedSlotCommonTemplate.allocation] using
      hregion.scoreMax heps
  · exact T.labelRows_sound hn hmn v rho gamma delta w i hbranch hlabel


/-- At the exact common weight, all recovered allocations maximize one and
the same manuscript score at one selected price vector; each allocation has
its own minimizing divergence label. This is the witness family passed to
the finite signed-interlacing and flow-consolidation argument. -/
theorem recordedSlotCommonValid_commonScoreWitnesses
    {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ)
    (heps : 0 ≤ eps) (hM₀ : 0 ≤ M₀) (hlam : 0 < lam)
    (w : Fin n → ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m)
    (hall : ∀ i, SpernerRecordedSlotCommonValid hn hmn v
      rho eps lam M₀ gamma delta i (T i) w) :
    ∃ (xi : Fin n → ℚ) (price : Fin m → ℚ),
      ∀ i : Fin n, ∃ z : SpernerRecordedSlotCommonAux n m,
        z.point.xi = xi ∧ z.point.price = price ∧
        IsScoreMax (fun a g => (v a g : ℝ))
          (fun a => (spernerRationalWeight n rho w a : ℝ))
          (fun g => (price g : ℝ)) (eps : ℝ)
          (T i).allocation.1 ∧
        ∀ k : Fin n,
          spernerRationalShiftedDivergence hn hmn v rho gamma delta w
            (T i).allocation i ≤
          spernerRationalShiftedDivergence hn hmn v rho gamma delta w
            (T i).allocation k := by
  obtain ⟨xi, price, hcommon⟩ := recordedSlotCommonValid_sharedDual
    hn hmn v rho eps lam M₀ gamma delta w hM₀ hlam T hall
  refine ⟨xi, price, ?_⟩
  intro i
  obtain ⟨z, hregion, hxi, hprice, hbranch, hlabel⟩ := hcommon i
  refine ⟨z, hxi, hprice, ?_, ?_⟩
  · have hscore := hregion.scoreMax heps
    rw [hprice] at hscore
    simpa only [SpernerRecordedSlotCommonTemplate.allocation] using hscore
  · exact (T i).labelRows_sound hn hmn v rho gamma delta w
      i hbranch hlabel

end FairDivision.FE
