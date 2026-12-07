import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ArrangementZeroRestriction
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ArrangementConstantForm

/-!
# All-face bound for finite affine hyperplane arrangements

A family of `H` affine comparisons on a real vector space of dimension at
most `d` has at most `2^d * (H+1)^d` realized ternary sign faces in any
convex search region. This is the manuscript's `n^{O(n)}(H+1)^{2n-2}`
bound at `d = 2n-2`, including lower-dimensional faces.
-/

set_option autoImplicit false

namespace FairDivision.FE

private theorem pow_bound_step (H d : ℕ) :
    2 ^ (d + 1) * (H + 1) ^ (d + 1) +
      2 * (2 ^ d * (H + 1) ^ d) ≤
    2 ^ (d + 1) * (H + 2) ^ (d + 1) := by
  have hbase : (H + 1) ^ d ≤ (H + 2) ^ d := by
    exact pow_le_pow_left' (by omega) d
  have hmul : (H + 1) ^ d * (H + 2) ≤
      (H + 2) ^ d * (H + 2) := Nat.mul_le_mul_right _ hbase
  have hmul' := Nat.mul_le_mul_left (2 ^ (d + 1)) hmul
  simp only [pow_succ] at hmul' ⊢
  nlinarith

/-- The manuscript-sharp exponent for all sign faces of a finite affine
arrangement, intersected with any convex search region. -/
theorem card_affineSignPatterns_le_pow
    (H : ℕ) :
    ∀ (d : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V]
      [FiniteDimensional ℝ V]
      (C : Set V) (hC : Convex ℝ C)
      (forms : Fin H → V →ᵃ[ℝ] ℝ),
      Module.finrank ℝ V ≤ d →
      (affineSignPatterns C forms).card ≤ 2 ^ d * (H + 1) ^ d := by
  classical
  induction H with
  | zero =>
      intro d V _ _ _ C hC forms hdim
      have hsmall : (affineSignPatterns C forms).card ≤ 1 := by
        calc
          (affineSignPatterns C forms).card ≤
              (Finset.univ : Finset (Fin 0 → Ordering)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          _ = 1 := by simp
      have hpow : 1 ≤ 2 ^ d := by
        have hp : 0 < 2 ^ d := pow_pos (by omega : 0 < (2 : ℕ)) _
        omega
      simpa using hsmall.trans hpow
  | succ H ih =>
      intro d V _ _ _ C hC forms hdim
      let old : Fin H → V →ᵃ[ℝ] ℝ := fun i => forms i.castSucc
      let new : V →ᵃ[ℝ] ℝ := forms (Fin.last H)
      by_cases hlin : new.linear = 0
      · have hconst : (affineSignPatterns C forms).card ≤
            (affineSignPatterns C old).card :=
          card_affineSignPatterns_succ_le_of_linear_eq_zero
            C forms hlin
        have hold : (affineSignPatterns C old).card ≤
            2 ^ d * (H + 1) ^ d := ih d C hC old hdim
        have hmono : 2 ^ d * (H + 1) ^ d ≤
            2 ^ d * (H + 2) ^ d := by
          gcongr
          omega
        exact hconst.trans (hold.trans hmono)
      · cases d with
        | zero =>
            have hdim0 : Module.finrank ℝ V = 0 := by omega
            have hker := finrank_affineZeroSliceParam_add_one new hlin
            omega
        | succ d =>
            have hkerdim :
                Module.finrank ℝ (LinearMap.ker new.linear) ≤ d := by
              have hker := finrank_affineZeroSliceParam_add_one new hlin
              omega
            have hsurj : Function.Surjective new.linear :=
              LinearMap.surjective hlin
            obtain ⟨x₀, hx₀lin⟩ := hsurj (-new 0)
            have hx₀ : new x₀ = 0 := by
              have hmap := new.map_vadd (0 : V) x₀
              have hx : new x₀ = new.linear x₀ + new 0 := by
                simpa [vadd_eq_add] using hmap
              rw [hx, hx₀lin]
              abel
            have hold : (affineSignPatterns C old).card ≤
                2 ^ (d + 1) * (H + 1) ^ (d + 1) :=
              ih (d + 1) C hC old hdim
            have hzero : (affineZeroPatterns C old new).card ≤
                2 ^ d * (H + 1) ^ d := by
              rw [affineZeroPatterns_eq_restricted C old new x₀ hx₀]
              exact ih d _ (convex_affineZeroSlice_preimage C hC new x₀)
                (restrictedAffineForms old new x₀) hkerdim
            have hrec := card_affineSignPatterns_succ_le C hC forms
            change (affineSignPatterns C forms).card ≤
              (affineSignPatterns C old).card +
                2 * (affineZeroPatterns C old new).card at hrec
            have hsum :
                (affineSignPatterns C old).card +
                    2 * (affineZeroPatterns C old new).card ≤
                  2 ^ (d + 1) * (H + 1) ^ (d + 1) +
                    2 * (2 ^ d * (H + 1) ^ d) := by
              omega
            exact hrec.trans (hsum.trans (pow_bound_step H d))

end FairDivision.FE
