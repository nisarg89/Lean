import Algorithms.SC.Codes

/-! Local records and their projection. The distinguished coordinate is zero-based. -/
noncomputable section
namespace SantaClaus

abbrev Seed (r s : ℕ) := Fin r → CodeFieldˣ → Fin 4 → Symbols (s+1)
abbrev LocalArray (r s : ℕ) := Fin r → Matrix (Fin (s+1)) (Fin (s+1)) CodeField

def recordY {r s : ℕ} (X : LocalArray r s) (z : Seed r s) : Seed r s :=
  fun t b i => (X t).mulVec (z t b i)

def projectRecord {r s : ℕ} (u v : Fin r → Symbols (s+1)) (c : Symbols r)
    (z y : Seed r s) : Seed r s :=
  fun t b i j =>
    let a := z t b i 0
    if j = 0 then a + (b : CodeField) * (dotProduct (u t) (y t b i) - c t * a)
    else z t b i j - a * v t j

theorem projection (p : CodePair) (hp : p.Good) (s : ℕ) (X : LocalArray p.r s)
    (u v : Fin p.r → Symbols (s+1)) (hv : ∀ t, v t 0 = 1)
    (χ : Symbols p.r) (hχ : χ ∈ p.W) (he : ∀ t, χ t = dotProduct (u t) ((X t).mulVec (v t))) :
    let f := fun c z => projectRecord u v c z (recordY X z)
    Function.Bijective (f χ) ∧ ∀ c ∈ p.W, c ≠ χ →
      (Set.range (f c)).ncard * 16384 ^ (3 * p.r) ≤ Nat.card (Seed p.r s) := by
  classical
  intro f
  constructor
  · apply Finite.injective_iff_bijective.mp
    intro z z' h
    funext t b i
    let x := z t b i
    let y := z' t b i
    have hout := congrFun (congrFun (congrFun h t) b) i
    -- The tail determines the difference up to a multiple of v.
    have hdiff : x - y = (x 0 - y 0) • v t := by
      funext j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j = 0
      · rw [hj, hv, mul_one]
      have ht : x j - x 0 * v t j = y j - y 0 * v t j := by
        simpa only [f, projectRecord, ite_eq_right hj, x, y] using congrFun hout j
      linear_combination ht
    have hlin : dotProduct (u t) ((X t).mulVec x) - dotProduct (u t) ((X t).mulVec y) =
        (x 0 - y 0) * χ t := by
      rw [← dotProduct_sub, ← Matrix.mulVec_sub, hdiff, Matrix.mulVec_smul,
        dotProduct_smul, smul_eq_mul, ← he]
    have hhead : x 0 + (b : CodeField) * (dotProduct (u t) ((X t).mulVec x) - χ t * x 0) =
        y 0 + (b : CodeField) * (dotProduct (u t) ((X t).mulVec y) - χ t * y 0) := by
      simpa only [f, projectRecord, recordY, ite_true, x, y] using congrFun hout 0
    have hzero : x 0 - y 0 = 0 := by
      linear_combination hhead - (b : CodeField) * hlin
    exact sub_eq_zero.mp (hdiff.trans (by rw [hzero, zero_smul]))
  intro c hc hne
  let S := Function.support (c - χ)
  have hsize : 3 * p.r ≤ 4 * S.ncard :=
    hp.2.2.2.2 _ (p.W.sub_mem hc hχ) (sub_ne_zero.mpr hne)
  -- Each discrepancy hides one free field element in all four repetitions.
  let beta : S → CodeFieldˣ := fun t => (Units.mk0 ((c - χ) t) t.property)⁻¹
  have hbeta (t : S) : (beta t : CodeField) * (c t - χ t) = 1 := by
    exact inv_mul_cancel₀ (show c t - χ t ≠ 0 from t.property)
  let shift : (S → Fin 4 → CodeField) → Seed p.r s :=
    fun a t b i => if ht : t ∈ S then
      if b = beta ⟨t, ht⟩ then a ⟨t, ht⟩ i • v t else 0
    else 0
  have hinj : Function.Injective shift := by
    intro a a' h
    funext t i
    have hu := congrFun (congrFun (congrFun (congrFun h t.val) (beta t)) i) 0
    simpa [shift, t.property, hv] using hu
  have fixed (z : Seed p.r s) (a : S → Fin 4 → CodeField) : f c (z + shift a) = f c z := by
    funext t b i j
    simp only [f, projectRecord, recordY, Pi.add_apply, Matrix.mulVec_add, dotProduct_add]
    by_cases ht : t ∈ S
    · by_cases hb : b = beta ⟨t, ht⟩
      · subst b
        simp only [shift, dite_eq_left ht, ite_true, Matrix.mulVec_smul, dotProduct_smul,
          Pi.smul_apply, smul_eq_mul, hv, ← he]
        split
        · linear_combination -(a ⟨t, ht⟩ i) * hbeta ⟨t, ht⟩
        · ring
      · simp [shift, ht, hb]
    · simp [shift, ht]
  -- Lift each output and vary the hidden symbols within its fiber.
  let lift : Set.range (f c) → Seed p.r s := fun y => Classical.choose y.property
  have left (y : Set.range (f c)) : f c (lift y) = y.val := Classical.choose_spec y.property
  let liftAll := fun w : Set.range (f c) × (S → Fin 4 → CodeField) => lift w.1 + shift w.2
  have hAll : Function.Injective liftAll := by
    rintro ⟨y,a⟩ ⟨y',a'⟩ h
    change lift y + shift a = lift y' + shift a' at h
    have heq : y = y' := by
      apply Subtype.ext
      simpa only [fixed, left] using congrArg (f c) h
    subst y'
    exact Prod.ext rfl (hinj (add_left_cancel h))
  have hcard : Nat.card CodeField = 16384 := GaloisField.card 2 14 (by decide)
  have bound := Nat.card_le_card_of_injective liftAll hAll
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, hcard, ← pow_mul,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq] at bound
  exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hsize)) bound

end SantaClaus
