import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineFiniteAffineGluing

/-!
# Continuous finite affine selectors retain their common Lipschitz bound

Only actually realized test patterns are used. In particular the theorem
requires no assertion about infeasible Boolean cells at redundant or opposing
cuts. The proof inducts on the finite affine tests, restricts to the closed
left cell and the open right cell, and extends the right estimate to its
boundary by explicit rational segment approximation and continuity.

There is no unrestricted local-to-global argument over the rationals.
Rationality of the affine crossing and convexity of the domain supply the
finite decomposition used in the proof. The constant is unchanged.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace RationalAffineContinuousGluing

open RationalHyperplaneGluing

/-- Coordinate continuity with an explicit rational neighborhood radius. -/
def CoordinateContinuousOn {D : ℕ} (F : (Fin D → ℚ) → Fin D → ℚ)
    (domain : (Fin D → ℚ) → Prop) : Prop :=
  ∀ x, domain x → ∀ ε : ℚ, 0 < ε → ∃ η : ℚ, 0 < η ∧
    ∀ y, domain y → (∀ j, |x j - y j| ≤ η) → ∀ i, |F x i - F y i| ≤ ε

/-- Restriction to any subset preserves the same explicit continuity. -/
theorem continuous_mono {D : ℕ} {F : (Fin D → ℚ) → Fin D → ℚ}
    {domain subdomain : (Fin D → ℚ) → Prop}
    (h : CoordinateContinuousOn F domain) (hs : ∀ x, subdomain x → domain x) :
    CoordinateContinuousOn F subdomain := by
  intro x hx ε hε
  obtain ⟨η, hη, hClose⟩ := h x (hs x hx) ε hε
  exact ⟨η, hη, fun y hy => hClose y (hs y hy)⟩

private theorem le_of_all_positive_errors {a b : ℚ}
    (h : ∀ ε : ℚ, 0 < ε → a ≤ b + ε) : a ≤ b := by
  by_contra hn
  have hGap : 0 < a - b := by linarith
  have hε := h ((a - b) / 2) (by positivity)
  linarith

/-- Extend a K estimate from a strict affine cell to a boundary endpoint.
Every approximating point is rational and belongs to the actual domain. -/
theorem boundary_to_positive {D : ℕ} (cut : Cut D)
    (F : (Fin D → ℚ) → Fin D → ℚ) (domain : (Fin D → ℚ) → Prop) (K : ℚ)
    (hConvex : ∀ a b, domain a → domain b → ∀ t, 0 ≤ t → t ≤ 1 → domain (point a b t))
    (hContinuous : CoordinateContinuousOn F domain)
    (hOpen : ∀ a b, domain a → domain b → 0 < cut.eval a → 0 < cut.eval b →
      ∀ δ : ℚ, 0 ≤ δ → (∀ j, |a j - b j| ≤ δ) → ∀ i, |F a i - F b i| ≤ K * δ)
    (a b : Fin D → ℚ) (ha : domain a) (hb : domain b)
    (hPlane : cut.eval a = 0) (hPositive : 0 < cut.eval b)
    (δ : ℚ) (hδ : 0 ≤ δ) (hab : ∀ j, |a j - b j| ≤ δ) (i : Fin D) :
    |F a i - F b i| ≤ K * δ := by
  apply le_of_all_positive_errors
  intro ε hε
  obtain ⟨η, hη, hContinuity⟩ := hContinuous a ha ε hε
  let t : ℚ := min (1 / 2) (η / (δ + 1))
  have hDen : 0 < δ + 1 := by linarith
  have ht : 0 < t := lt_min (by norm_num) (div_pos hη hDen)
  have htOne : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have htδ : t * δ ≤ η := by
    have htq : t ≤ η / (δ + 1) := min_le_right _ _
    have hMul := (le_div_iff₀ hDen).mp htq
    nlinarith
  let z := point a b t
  have hz : domain z := hConvex a b ha hb t ht.le htOne
  have hCut : 0 < cut.eval z := by
    change 0 < cut.eval (point a b t)
    rw [eval_point, hPlane]
    simpa using mul_pos ht hPositive
  have hErrors := point_errors a b t δ ht.le htOne hab
  have hNear : ∀ j, |a j - z j| ≤ η := fun j => (hErrors.1 j).trans htδ
  have hFar : ∀ j, |z j - b j| ≤ δ := by
    intro j
    exact (hErrors.2 j).trans (by nlinarith)
  have hAt := hContinuity z hz hNear i
  have hRest := hOpen z b hz hb hCut hPositive δ hδ hFar i
  have hIdentity : F a i - F b i = (F a i - F z i) + (F z i - F b i) := by ring
  rw [hIdentity]
  exact (abs_add_le _ _).trans ((add_le_add hAt hRest).trans (by ring_nf; rfl))

/-- Closed-cell extension, using the left-cell estimate only if both
endpoints lie exactly on the interface. -/
theorem close_right_cell {D : ℕ} (cut : Cut D)
    (F : (Fin D → ℚ) → Fin D → ℚ) (domain : (Fin D → ℚ) → Prop) (K : ℚ)
    (hConvex : ∀ a b, domain a → domain b → ∀ t, 0 ≤ t → t ≤ 1 → domain (point a b t))
    (hContinuous : CoordinateContinuousOn F domain)
    (hLeft : ∀ a b, domain a → domain b → cut.eval a ≤ 0 → cut.eval b ≤ 0 →
      ∀ δ : ℚ, 0 ≤ δ → (∀ j, |a j - b j| ≤ δ) → ∀ i, |F a i - F b i| ≤ K * δ)
    (hOpen : ∀ a b, domain a → domain b → 0 < cut.eval a → 0 < cut.eval b →
      ∀ δ : ℚ, 0 ≤ δ → (∀ j, |a j - b j| ≤ δ) → ∀ i, |F a i - F b i| ≤ K * δ)
    (a b : Fin D → ℚ) (ha : domain a) (hb : domain b)
    (hca : 0 ≤ cut.eval a) (hcb : 0 ≤ cut.eval b)
    (δ : ℚ) (hδ : 0 ≤ δ) (hab : ∀ j, |a j - b j| ≤ δ) (i : Fin D) :
    |F a i - F b i| ≤ K * δ := by
  by_cases hza : cut.eval a = 0
  · by_cases hzb : cut.eval b = 0
    · exact hLeft a b ha hb hza.le hzb.le δ hδ hab i
    · exact boundary_to_positive cut F domain K hConvex hContinuous hOpen
        a b ha hb hza (lt_of_le_of_ne hcb (Ne.symm hzb)) δ hδ hab i
  · by_cases hzb : cut.eval b = 0
    · rw [abs_sub_comm]
      exact boundary_to_positive cut F domain K hConvex hContinuous hOpen
        b a hb ha hzb (lt_of_le_of_ne hca (Ne.symm hza)) δ hδ
        (fun j => by simpa only [abs_sub_comm] using hab j) i
    · exact hOpen a b ha hb (lt_of_le_of_ne hca (Ne.symm hza))
        (lt_of_le_of_ne hcb (Ne.symm hzb)) δ hδ hab i

/-- An exact same-pattern bound plus continuity suffices. All hypotheses
refer to realized query points, never ghost Boolean cells. -/
theorem close_of_pattern {D : ℕ} (cuts : List (Cut D))
    (F : (Fin D → ℚ) → Fin D → ℚ) (domain : (Fin D → ℚ) → Prop) (K : ℚ)
    (hK : 0 ≤ K)
    (hConvex : ∀ a b, domain a → domain b → ∀ t, 0 ≤ t → t ≤ 1 → domain (point a b t))
    (hContinuous : CoordinateContinuousOn F domain)
    (hPattern : ∀ a b, domain a → domain b →
      FiniteAffineGluing.pattern cuts a = FiniteAffineGluing.pattern cuts b →
      ∀ δ : ℚ, 0 ≤ δ → (∀ j, |a j - b j| ≤ δ) → ∀ i, |F a i - F b i| ≤ K * δ)
    (x y : Fin D → ℚ) (hx : domain x) (hy : domain y)
    (δ : ℚ) (hδ : 0 ≤ δ) (hClose : ∀ j, |x j - y j| ≤ δ) (i : Fin D) :
    |F x i - F y i| ≤ K * δ := by
  induction cuts generalizing domain x y δ i with
  | nil => exact hPattern x y hx hy rfl δ hδ hClose i
  | cons cut cuts ih =>
      have hLeftConvex : ∀ a b, (domain a ∧ cut.eval a ≤ 0) → (domain b ∧ cut.eval b ≤ 0) →
          ∀ t, 0 ≤ t → t ≤ 1 → domain (point a b t) ∧ cut.eval (point a b t) ≤ 0 := by
        intro a b ha hb t ht htOne
        refine ⟨hConvex a b ha.1 hb.1 t ht htOne, ?_⟩
        rw [eval_point]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) ha.2)
          (mul_nonpos_of_nonneg_of_nonpos ht hb.2)
      have hOpenConvex : ∀ a b, (domain a ∧ 0 < cut.eval a) → (domain b ∧ 0 < cut.eval b) →
          ∀ t, 0 ≤ t → t ≤ 1 → domain (point a b t) ∧ 0 < cut.eval (point a b t) := by
        intro a b ha hb t ht htOne
        refine ⟨hConvex a b ha.1 hb.1 t ht htOne, ?_⟩
        rw [eval_point]
        by_cases hEnd : t = 1
        · simpa [hEnd] using hb.2
        · have htStrict : t < 1 := lt_of_le_of_ne htOne hEnd
          exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr htStrict) ha.2)
            (mul_nonneg ht hb.2.le)
      have hLeft : ∀ a b, domain a → domain b → cut.eval a ≤ 0 → cut.eval b ≤ 0 →
          ∀ ε : ℚ, 0 ≤ ε → (∀ j, |a j - b j| ≤ ε) → ∀ j, |F a j - F b j| ≤ K * ε := by
        intro a b ha hb hca hcb ε hε hab j
        apply ih (fun z => domain z ∧ cut.eval z ≤ 0) hLeftConvex
          (continuous_mono hContinuous (fun _ hz => hz.1))
          (fun p q hp hq hpat => hPattern p q hp.1 hq.1 (by
            simpa [FiniteAffineGluing.pattern, hp.2, hq.2] using hpat))
          a b ⟨ha, hca⟩ ⟨hb, hcb⟩ ε hε hab j
      have hOpen : ∀ a b, domain a → domain b → 0 < cut.eval a → 0 < cut.eval b →
          ∀ ε : ℚ, 0 ≤ ε → (∀ j, |a j - b j| ≤ ε) → ∀ j, |F a j - F b j| ≤ K * ε := by
        intro a b ha hb hca hcb ε hε hab j
        apply ih (fun z => domain z ∧ 0 < cut.eval z) hOpenConvex
          (continuous_mono hContinuous (fun _ hz => hz.1))
          (fun p q hp hq hpat => hPattern p q hp.1 hq.1 (by
            simpa [FiniteAffineGluing.pattern, not_le_of_gt hp.2, not_le_of_gt hq.2] using hpat))
          a b ⟨ha, hca⟩ ⟨hb, hcb⟩ ε hε hab j
      have hRight := close_right_cell cut F domain K hConvex hContinuous hLeft hOpen
      have hResult := piecewise_close_on cut F F K domain hConvex hLeft hRight
        (fun _ _ _ => rfl) x y hx hy δ hδ hClose i
      simpa using hResult

/-- Cube-specialized application surface. -/
theorem close_of_pattern_cube {D : ℕ} (cuts : List (Cut D))
    (F : (Fin D → ℚ) → Fin D → ℚ) (K : ℚ) (hK : 0 ≤ K)
    (hContinuous : CoordinateContinuousOn F StrongSpernerDisplacement.InUnitCube)
    (hPattern : ∀ x y, StrongSpernerDisplacement.InUnitCube x → StrongSpernerDisplacement.InUnitCube y →
      FiniteAffineGluing.pattern cuts x = FiniteAffineGluing.pattern cuts y →
      ∀ δ : ℚ, 0 ≤ δ → (∀ j, |x j - y j| ≤ δ) → ∀ i, |F x i - F y i| ≤ K * δ)
    (x y : Fin D → ℚ) (hx : StrongSpernerDisplacement.InUnitCube x) (hy : StrongSpernerDisplacement.InUnitCube y)
    (δ : ℚ) (hδ : 0 ≤ δ) (hClose : ∀ j, |x j - y j| ≤ δ) (i : Fin D) :
    |F x i - F y i| ≤ K * δ :=
  close_of_pattern cuts F StrongSpernerDisplacement.InUnitCube K hK
    (fun a b ha hb t ht htOne => point_in_cube a b ha hb t ht htOne)
    hContinuous hPattern x y hx hy δ hδ hClose i

end RationalAffineContinuousGluing
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
