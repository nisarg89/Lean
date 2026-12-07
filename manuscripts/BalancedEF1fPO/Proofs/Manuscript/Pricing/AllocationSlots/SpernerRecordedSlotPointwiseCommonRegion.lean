import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotCommonLabel

/-!
# The exact query point lies in its fixed-branch common-label polyhedron

The manuscript records the sign of each shifted flow argument at the query.
These computable Boolean choices make its positive-part divergence affine
throughout a closed halfspace. At the original query, the branch rows and
minimum-divergence rows hold by direct rational comparison. Combined with
the already proved QP and recorded-slot rows, this supplies the promised
nonempty region for computational KKM.


-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Fix every positive-part branch by its literal rational sign at the
query. Equality chooses the nonnegative branch, as permitted in the paper. -/
def SpernerRecordedSlotCommonTemplate.atQuery {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho gamma delta : ℚ) (w : Fin n → ℚ)
    (base : SpernerRecordedSlotQueryTemplate n m)
    (hstatic : base.slots.FeasibleForSign base.sign) :
    SpernerRecordedSlotCommonTemplate n m :=
  { base := base
    static := hstatic
    flowBranch := fun i j => decide
      (0 ≤ (shiftedFlowArgumentAffine rho gamma delta
        (fun a b => rationalFairnessResidual hn hmn v
          ⟨base.slots.allocation, hstatic.2.2⟩ a b) i j).eval w) }

/-- The literal sign choice satisfies every weak branch row at the point
where it was recorded, including zero arguments. -/
theorem SpernerRecordedSlotCommonTemplate.atQuery_branchConsistent
    {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho gamma delta : ℚ) (w : Fin n → ℚ)
    (base : SpernerRecordedSlotQueryTemplate n m)
    (hstatic : base.slots.FeasibleForSign base.sign) :
    (atQuery hn hmn v rho gamma delta w base hstatic).branchConsistent
      hn hmn v rho gamma delta w := by
  intro i j _
  let x := (shiftedFlowArgumentAffine rho gamma delta
    ((atQuery hn hmn v rho gamma delta w base hstatic).residual hn hmn v)
    i j).eval w
  change if decide (0 ≤ x) then 0 ≤ x else x ≤ 0
  by_cases hx : 0 ≤ x
  · simp [hx]
  · simp [hx, le_of_lt (lt_of_not_ge hx)]

/-- The deterministic first minimum is also a minimum of the fixed affine
branch divergences at the original query. -/
theorem SpernerRecordedSlotCommonTemplate.atQuery_labelRows
    {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho gamma delta : ℚ) (w : Fin n → ℚ)
    (base : SpernerRecordedSlotQueryTemplate n m)
    (hstatic : base.slots.FeasibleForSign base.sign) :
    (atQuery hn hmn v rho gamma delta w base hstatic).labelRows
      hn hmn v rho gamma delta w
      (spernerRationalShiftedLabel hn hmn v rho gamma delta w
        (atQuery hn hmn v rho gamma delta w base hstatic).allocation) := by
  let T := atQuery hn hmn v rho gamma delta w base hstatic
  change T.labelRows hn hmn v rho gamma delta w
    (spernerRationalShiftedLabel hn hmn v rho gamma delta w T.allocation)
  intro k
  have hbranch := atQuery_branchConsistent hn hmn v
    rho gamma delta w base hstatic
  rw [T.divergenceAffine_sound hn hmn v rho gamma delta w hbranch
      (spernerRationalShiftedLabel hn hmn v rho gamma delta w T.allocation),
    T.divergenceAffine_sound hn hmn v rho gamma delta w hbranch k]
  exact spernerRationalShiftedLabel_min hn hmn v rho gamma delta w T.allocation k

/-- One exact QP/recorded-slot query, with its chosen active rows and signs,
produces a color, witness template, and auxiliary extension that lie in the
fixed-template `Q_i` region at the queried rational weight. -/
theorem exists_spernerRecordedSlotCommonQ_at_query
    {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho eps lam M₀ gamma delta : ℚ)
    (w : Fin n → ℚ)
    (base : SpernerRecordedSlotQueryTemplate n m)
    (y : SpernerRationalQPPoint n m)
    (mu : SpernerQPRow n m → ℚ)
    (u : SpernerRecordedSlotLPRow n m → ℚ)
    (hregion : SpernerRecordedSlotQueryRegion base v rho eps lam M₀
      w y mu u) :
    ∃ (i : Fin n) (T : SpernerRecordedSlotCommonTemplate n m)
      (z : SpernerRecordedSlotCommonAux n m),
      i = spernerRationalShiftedLabel hn hmn v rho gamma delta w T.allocation ∧
      SpernerRecordedSlotCommonQ hn hmn v
        rho eps lam M₀ gamma delta (fun _ => T) i w z := by
  let T := SpernerRecordedSlotCommonTemplate.atQuery hn hmn v
    rho gamma delta w base hregion.slotLP.assignmentFeasible
  let i := spernerRationalShiftedLabel hn hmn v rho gamma delta w T.allocation
  let z : SpernerRecordedSlotCommonAux n m :=
    ⟨y, mu, u⟩
  refine ⟨i, T, z, rfl, ?_⟩
  exact ⟨hregion.rowsHold,
    SpernerRecordedSlotCommonTemplate.atQuery_branchConsistent
      hn hmn v rho gamma delta w base hregion.slotLP.assignmentFeasible,
    SpernerRecordedSlotCommonTemplate.atQuery_labelRows
      hn hmn v rho gamma delta w base hregion.slotLP.assignmentFeasible⟩


/-- The manuscript-radius QP and integral signed-slot optimum automatically
supply a closed fixed-branch label region at a rational query. This is the
pointwise nonemptiness obligation used before the Sperner search. -/
theorem exists_spernerRecordedSlotCommonQ_at_manuscript_radius
    {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ)
    (rho eps lam gamma delta V : ℚ)
    (heps : 0 ≤ eps) (hlam : 0 ≤ lam) (hV : 0 ≤ V)
    (w : Fin n → ℚ)
    (hweighted : ∀ i g,
      |spernerRationalWeight n rho w i * v i g| ≤ V) :
    ∃ (i : Fin n) (T : SpernerRecordedSlotCommonTemplate n m)
      (z : SpernerRecordedSlotCommonAux n m),
      i = spernerRationalShiftedLabel hn hmn v rho gamma delta w T.allocation ∧
      SpernerRecordedSlotCommonQ hn hmn v
        rho eps lam (4 * V + 1) gamma delta (fun _ => T) i w z := by
  obtain ⟨y, cert, base, u, _, _, hregion, _⟩ :=
    exists_spernerRecordedSlotQueryRegion_at_manuscript_radius
      hn v rho eps lam heps w V hV hlam hweighted
  exact exists_spernerRecordedSlotCommonQ_at_query
    hn hmn v rho eps lam (4 * V + 1) gamma delta w
    base y cert.multiplier u hregion

end FairDivision.FE
