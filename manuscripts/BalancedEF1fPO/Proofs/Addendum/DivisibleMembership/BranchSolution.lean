import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.BranchInstance
import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.Parameters
import FairDivision.Markets.Matching.FixedPoint

/-! The optimal branch-LP reply projects to a genuine balanced EF+PO allocation. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.DivisibleMembership

open SquareUpdateWords Lax109476.RationalEncoding Lax109476.RationalCertificates

def clonedAllocation {N : ℕ} (u : Fin (BranchInstance.variableCount N) → ℚ) :
    Fin N → Fin N → ℚ :=
  fun i g => u (BranchInstance.forState (.inl (i, g)))

theorem branch_exact_solution {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (v : Fin n → Fin m → ℚ) (a : PacketData (n * m))
    (hv : a.v = cloneValues v)
    (hδ : a.δ = Parameters.floor (rationalInstanceBits v).length (n * m))
    (hP : a.P = Parameters.priceLimit (rationalInstanceBits v).length (n * m))
    (hbox : coordinatesInBox (a.δ : ℝ) (a.P : ℝ) a.toState)
    (η : ℚ) (hη : 0 ≤ η)
    (hclose : CoordinateClose (coordinateValue
      (update (fun i g => (a.v i g : ℝ)) (a.δ : ℝ) (a.P : ℝ) a.toState))
      (coordinateValue a.toState) η)
    (hprec : η < 1 / (recoveryDenominator (BranchInstance.program a) : ℚ) ^ 2) :
    ∃ (u : Fin (BranchInstance.variableCount (n * m)) → ℚ)
      (dual : Fin (BranchInstance.regionCount (n * m) +
        (stateDimension (n * m) + stateDimension (n * m))) → ℚ),
      Lax109476Proofs.RamUniformSolver.solve (encodeProgram (BranchInstance.program a)) =
        encodeCertificate (.optimal (Fin.lastCases 0 u) dual) ∧
      (∀ j, 0 ≤ u j) ∧ isSolution v (aggregate (clonedAllocation u)) := by
  let L := (rationalInstanceBits v).length
  let N := n * m
  let rv (i g : Fin N) : ℝ := a.v i g
  obtain ⟨hratio, hval, hprice⟩ := Parameters.clone_parameter_correct hn hm v
  have hratio' : RatioSeparator rv (Parameters.ratio L : ℝ) := by simpa [rv, hv, L, N] using hratio
  have hval' : ∀ i g, |rv i g| ≤ (Parameters.valuationBound L : ℝ) := by
    simpa [rv, hv, L] using hval
  have hprice' : 4 * ((N + 1 : ℕ) : ℝ) * (Parameters.valuationBound L : ℝ) < (a.P : ℝ) := by
    simpa [hP, L, N] using hprice
  have hfloor : 0 < (a.δ : ℝ) ∧ (a.δ : ℝ) < (Parameters.ratio L : ℝ) ^ N := by
    rw [hδ]
    exact Parameters.floor_bounds L N
  have hpos : 0 ≤ (a.P : ℝ) :=
    (by positivity : 0 ≤ 4 * ((N + 1 : ℕ) : ℝ) * (Parameters.valuationBound L : ℝ)).trans hprice'.le
  have hδle : (a.δ : ℝ) ≤ 1 := by
    apply hfloor.2.le.trans
    have hr : 0 ≤ (Parameters.ratio L : ℝ) ∧ (Parameters.ratio L : ℝ) ≤ 1 := by
      rw [Parameters.ratio, Rat.cast_pow]
      norm_num
      exact pow_le_one₀ (by norm_num) (by norm_num)
    exact pow_le_one₀ hr.1 hr.2
  obtain ⟨hpack, hregion, hres⟩ := BranchInstance.packed_branch_feasible a
    (Rat.cast_nonneg.mp hfloor.1.le) hbox η hη hclose
  obtain ⟨u, dual, hsolver, hu, hr, hzero⟩ :=
    rounded_affine_region (BranchInstance.region a) (BranchInstance.residual a)
      (BranchInstance.pack a) η hpack hη hregion hres hprec
  have coerce_eval (f : RationalAffine (BranchInstance.variableCount N)) :
      f.evalReal (realVector u) = (f.eval u : ℝ) := by
    simp [RationalAffine.evalReal, RationalAffine.eval, realVector]
  have hs := BranchInstance.branch_zero_projects a (by exact_mod_cast hδle) (by exact_mod_cast hpos) (realVector u)
    (fun i => by rw [coerce_eval]; exact Rat.cast_nonpos.mpr (hr i))
    (fun i => by rw [coerce_eval, hzero i, Rat.cast_zero])
  obtain ⟨hef, hpo⟩ := square_solution_of_fixed_point (Nat.mul_pos hn hm) rv
    (Parameters.ratio L : ℝ) (a.δ : ℝ) (a.P : ℝ) (Parameters.valuationBound L : ℝ)
    (BranchInstance.unpack a.P (realVector u)) hratio' hfloor.1 hfloor.2 hval' hprice' hs
  let z (i g : Fin N) : ℝ := clonedAllocation u i g
  have hsv : rv = cloneValues (fun i g => (v i g : ℝ)) := by
    funext i g
    simp [rv, hv, cloneValues]
  rw [hsv] at hef hpo
  have hbest := aggregate_fair_and_optimal hn hm (fun i g => (v i g : ℝ)) z hef hpo
  have hcast : (fun i g => ((aggregate (clonedAllocation u) i g : ℚ) : ℝ)) = aggregate z := by
    funext i g
    exact ratCast_aggregate (clonedAllocation u) i g
  refine ⟨u, dual, hsolver, hu, ?_⟩
  unfold isSolution
  rwa [hcast]

end FairDivision.FE.MixedManna.DivisibleMembership
