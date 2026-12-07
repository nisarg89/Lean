import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.RectangularConvexDecomposition
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.UtilityVectorBounds

/-! The existing Birkhoff-to-finite-utility-LP witness, separated once so
both denominator statements reuse the same manuscript construction. -/

set_option autoImplicit false

namespace FairDivision.FE

theorem fractional_pareto_improvement_has_finite_utility_witness {n m : ℕ}
    (hn : 0<n) (v : Fin n → Fin m → ℤ)
    (A : Allocation n m) (hA : IsBalanced A)
    (x : Fin n → Fin m → ℝ) (hx : IsBalancedFractional x)
    (hbetter : ∀ i,(integerUtility v A i : ℝ) ≤
      fractionalValue (fun a g => (v a g : ℝ)) x i)
    (hstrict : ∃ i,(integerUtility v A i : ℝ) <
      fractionalValue (fun a g => (v a g : ℝ)) x i) :
    ∃ (c : ℕ) (family : Fin c → {B : Allocation n m // IsBalanced B}) (t : Fin c → ℝ),
      (∀ j,0≤t j) ∧ (∑ j,t j)=1 ∧
      (∀ i,0≤∑ j,t j*((integerUtility v (family j).1 i-integerUtility v A i : ℤ) : ℝ)) ∧
      (∃ i,0<∑ j,t j*((integerUtility v (family j).1 i-integerUtility v A i : ℤ) : ℝ)) := by
  let P := Equiv.Perm (AssignmentSlot n m)
  let c := Fintype.card P
  let e : Fin c ≃ P := (Fintype.equivFin P).symm
  obtain ⟨w, hw, hwsum, hdecomp⟩ :=
    exists_slot_perm_decomposition hn x hx
  let family : Fin c → {B : Allocation n m // IsBalanced B} :=
    fun j =>
      if hpos : 0 < w (e j) then
        ⟨slotPermAllocation hn (e j),
          positive_slotPerm_balanced hn x w hw hdecomp (e j) hpos⟩
      else ⟨A, hA⟩
  let t : Fin c → ℝ := fun j => w (e j)
  let u : Fin c → Fin n → ℤ :=
    fun j i => integerUtility v (family j).1 i
  let base : Fin n → ℤ := integerUtility v A
  have htnonneg (j : Fin c) : 0 ≤ t j := hw (e j)
  have htsum : (∑ j : Fin c, t j) = 1 := by
    simpa [t] using (Equiv.sum_comp e w).trans hwsum
  have hterm (j : Fin c) (i : Fin n) :
      t j * (u j i : ℝ) = w (e j) *
        additiveValue (fun a g => (v a g : ℝ)) i
          (bundle (slotPermAllocation hn (e j)) i) := by
    by_cases hpos : 0 < w (e j)
    · simp [t, u, family, hpos, integerUtility_cast_real]
    · have hzero : w (e j) = 0 :=
        le_antisymm (le_of_not_gt hpos) (hw (e j))
      simp [t, u, family, hzero]
  have hutil (i : Fin n) :
      (∑ j : Fin c, t j * (u j i : ℝ)) =
        fractionalValue (fun a g => (v a g : ℝ)) x i := by
    calc
      (∑ j : Fin c, t j * (u j i : ℝ)) =
        ∑ j : Fin c, w (e j) *
          additiveValue (fun a g => (v a g : ℝ)) i
            (bundle (slotPermAllocation hn (e j)) i) := by
        apply Finset.sum_congr rfl
        intro j _
        exact hterm j i
      _ = ∑ σ : P, w σ *
          additiveValue (fun a g => (v a g : ℝ)) i
            (bundle (slotPermAllocation hn σ) i) :=
        Equiv.sum_comp e (fun σ : P => w σ *
          additiveValue (fun a g => (v a g : ℝ)) i
            (bundle (slotPermAllocation hn σ) i))
      _ = fractionalValue (fun a g => (v a g : ℝ)) x i :=
        (fractionalValue_slotPerm_mixture hn _ x hx w hdecomp i).symm
  have hformula (i : Fin n) :
      (∑ j : Fin c, t j * ((u j i - base i : ℤ) : ℝ)) =
        fractionalValue (fun a g => (v a g : ℝ)) x i -
          (base i : ℝ) := by
    calc
      (∑ j : Fin c, t j * ((u j i - base i : ℤ) : ℝ)) =
        ∑ j : Fin c, (t j * (u j i : ℝ) - t j * (base i : ℝ)) := by
        apply Finset.sum_congr rfl
        intro j _
        push_cast
        ring
      _ = (∑ j : Fin c, t j * (u j i : ℝ)) -
          (∑ j : Fin c, t j) * (base i : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_mul]
      _ = fractionalValue (fun a g => (v a g : ℝ)) x i -
          (base i : ℝ) := by rw [hutil i, htsum, one_mul]
  have hgain (i : Fin n) :
      0 ≤ ∑ j : Fin c, t j * ((u j i - base i : ℤ) : ℝ) := by
    rw [hformula i]
    exact sub_nonneg.mpr (hbetter i)
  have hstrictgain :
      ∃ i : Fin n,
        0 < ∑ j : Fin c, t j * ((u j i - base i : ℤ) : ℝ) := by
    obtain ⟨i, hi⟩ := hstrict
    refine ⟨i, ?_⟩
    rw [hformula i]
    exact sub_pos.mpr hi
  exact ⟨c,family,t,htnonneg,htsum,hgain,hstrictgain⟩

end FairDivision.FE
