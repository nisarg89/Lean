import SantaClaus.Appendix.BranchIndependence

/-! Polynomial moments of the actual explored population. -/
namespace SantaClaus
noncomputable section
open MeasureTheory
open scoped ENNReal

/-- The mixed terms of the power expansion use only lower moments of independent
child counts. Apply the resulting inequality twice to recover the two-level contraction. -/
-- uses: branchPower
theorem integratedBranchPower {α Ω : Type} [Fintype α] [Nonempty α] [MeasurableSpace Ω]
    (μ : Measure Ω) (X : α → Ω → ℕ) (k : ℕ) (C : ℝ≥0∞)
    (hm : ∀ a, Measurable (fun ω => (X a ω : ℝ≥0∞)))
    (h : ∀ a b, a ≠ b → (∫⁻ ω, (X a ω : ℝ≥0∞)^(k+1) * X b ω ∂μ) ≤ C) :
    (∫⁻ ω, ((∑ a, X a ω : ℕ) : ℝ≥0∞)^(k+2) ∂μ) ≤
      (∑ a, ∫⁻ ω, (X a ω : ℝ≥0∞)^(k+2) ∂μ) +
        (k+2 : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)^(k+3) * C := by
  classical
  let Y := fun a b ω => (X a ω : ℝ≥0∞)^(k+1) * X b ω
  let P := fun a ω => (X a ω : ℝ≥0∞)^(k+2)
  let Q := fun a ω => ∑ b ∈ Finset.univ.erase a, Y a b ω
  let L := (k+2 : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)^(k+1)
  have hY (a b : α) : Measurable (Y a b) := ((hm a).pow_const _).mul (hm b)
  have hP (a : α) (_ : a ∈ Finset.univ) : Measurable (P a) := (hm a).pow_const _
  have hQ (a : α) (_ : a ∈ Finset.univ) : Measurable (Q a) :=
    Finset.measurable_sum _ (fun b _ => hY a b)
  have hi (ω : Ω) : ((∑ a, X a ω : ℕ) : ℝ≥0∞)^(k+2) ≤
      (∑ a, P a ω) + L * ∑ a, Q a ω := by
    have hp := branchPower Finset.univ Finset.univ_nonempty (fun a => (X a ω : ℝ))
      (fun a _ => by positivity) (k+1)
    simp only [Nat.cast_add, Nat.cast_one, Finset.card_univ, add_assoc, one_add_one_eq_two] at hp
    have hn : (∑ a, X a ω)^(k+2) ≤ (∑ a, X a ω ^(k+2)) +
        (k+2) * (Fintype.card α)^(k+1) * ∑ a, ∑ b ∈ Finset.univ.erase a, X a ω^(k+1) * X b ω := by
      exact_mod_cast hp
    unfold L P Q Y
    exact_mod_cast hn
  have hq (a : α) : (∫⁻ ω, Q a ω ∂μ) ≤ (Fintype.card α : ℝ≥0∞) * C := by
    unfold Q
    rw [lintegral_finsetSum _ (fun b _ => hY a b)]
    calc
      _ ≤ ∑ _b ∈ Finset.univ.erase a, C := Finset.sum_le_sum fun b hb =>
        h a b (Finset.mem_erase.mp hb).1.symm
      _ ≤ ∑ _b : α, C := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => zero_le)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (lintegral_mono hi).trans ?_
  rw [lintegral_add_left (Finset.measurable_sum _ hP), lintegral_finsetSum _ hP,
    lintegral_const_mul _ (Finset.measurable_sum _ hQ), lintegral_finsetSum _ hQ]
  apply add_le_add le_rfl
  calc
    _ ≤ L * ∑ _ : α, (Fintype.card α : ℝ≥0∞) * C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hq a) zero_le
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      unfold L
      ring

def momentUpper (n k : ℕ) : ℝ≥0∞ :=
  (n + 1 : ℝ≥0∞)^momentDegree k

def momentError (n k : ℕ) : ℝ≥0∞ :=
  1 + (k + 2 : ℝ≥0∞) * (n + 1 : ℝ≥0∞)^(k+3) * (momentUpper n k * momentUpper n 0)

theorem momentError_contract {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ENNReal.ofReal (1 - 1/(n:ℝ)) * momentUpper n (k+1) + 2 * momentError n k ≤
      momentUpper n (k+1) := by
  let N := (n+1:ℝ)
  let d := momentDegree k + 3*k + 9
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hN : 2 ≤ N := by dsimp [N]; linarith
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hk : (k + 2 : ℝ) ≤ N ^ (k+2) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hN (k+2))
    exact_mod_cast (Nat.lt_two_pow_self (n := k+2)).le
  have he : (k+2:ℝ) * N^(k+3) * (N^momentDegree k * N^2) ≤ N^d := by
    calc
      _ ≤ N^(k+2) * N^(k+3) * (N^momentDegree k * N^2) := by gcongr
      _ = N ^ (k+2+(k+3)+(momentDegree k+2)) := by simp only [pow_add]
      _ ≤ N ^ d := pow_le_pow_right₀ hN1 (by dsimp [d]; omega)
  let E := 1 + (k+2:ℝ) * N^(k+3) * (N^momentDegree k * N^2)
  have hE : E ≤ N^(d+1) := by
    rw [pow_succ]
    calc
      E ≤ N^d + N^d := add_le_add (one_le_pow₀ hN1) he
      _ ≤ N^d * N := by rw [← mul_two]; gcongr
  have hdeg : momentDegree (k+1) = d+1+2 := by rw [momentDegree]
  have hrem : 2*E ≤ (1/(n:ℝ))*N^momentDegree (k+1) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : (0:ℝ) < n), hdeg, pow_add]
    calc
      _ ≤ 2 * N^(d+1) * n := by gcongr
      _ = N^(d+1) * (2*n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by unfold N; nlinarith) (by positivity)
  have hq : 0 ≤ 1-1/(n:ℝ) := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).2 (by linarith))
  have h : (1-1/(n:ℝ))*N^momentDegree (k+1) + 2*E ≤ N^momentDegree (k+1) := by linarith
  have hr := ENNReal.ofReal_le_ofReal h
  unfold E N at hr
  simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_pow,
    ENNReal.ofReal_natCast, ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at hr
  exact hr

-- uses: twoGenerationContraction momentError_contract
theorem advanceMoment {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i ≤ 1) (A : Finset (Fin n)) (k : ℕ)
    (x : ℝ≥0∞) (z : Fin n → ℝ≥0∞)
    (hs : x ≤ (∑ j ∈ A, ENNReal.ofReal (p j) * z j) + momentError n k)
    (hz : ∀ j ∈ A, z j ≤ momentUpper n (k+1) ∧ z j ≤
      (∑ i ∈ Finset.univ.erase j, ENNReal.ofReal (p i)) * momentUpper n (k+1) + momentError n k) :
    x ≤ momentUpper n (k+1) ∧ x ≤
      (∑ j ∈ A, ENNReal.ofReal (p j)) * momentUpper n (k+1) + momentError n k := by
  let P := fun i => ENNReal.ofReal (p i)
  let R := fun j => ∑ i ∈ Finset.univ.erase j, P i
  let U := momentUpper n (k+1)
  let E := momentError n k
  have hp' : ∑ j ∈ A, P j ≤ 1 := by
    unfold P
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i)]
    exact (ENNReal.ofReal_le_ofReal
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
        (fun i _ _ => hp i)).trans ht)).trans_eq ENNReal.ofReal_one
  have hc : ∑ j ∈ A, P j * R j ≤ ENNReal.ofReal (1 - 1/(n:ℝ)) := by
    have hnn (j : Fin n) : 0 ≤ ∑ i ∈ Finset.univ.erase j, p i :=
      Finset.sum_nonneg (fun a _ => hp a)
    have h := ENNReal.ofReal_le_ofReal (twoGenerationContraction hn p hp ht A)
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hp j) (hnn j))] at h
    refine le_trans ?_ h
    apply Finset.sum_le_sum
    intro j _
    rw [ENNReal.ofReal_mul (hp j), ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i)]
  constructor
  · calc
      x ≤ (∑ j ∈ A, P j * (R j * U + E)) + E := hs.trans (add_le_add
        (Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hz j hj).2 zero_le) le_rfl)
      _ = (∑ j ∈ A, P j * R j) * U + (∑ j ∈ A, P j) * E + E := by
        simp_rw [mul_add, ← mul_assoc, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ ENNReal.ofReal (1 - 1/(n:ℝ)) * U + 1 * E + E := by gcongr
      _ = ENNReal.ofReal (1 - 1/(n:ℝ)) * U + 2 * E := by rw [one_mul, two_mul, add_assoc]
      _ ≤ _ := momentError_contract hn k
  · refine hs.trans (add_le_add ?_ le_rfl)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hz j hj).1 zero_le

-- uses: integral_visits branchExpected_bound requestProb_nonneg
theorem walkMoment_first {I : Inst} (D : RequestLaw I) (hD : D.fits) (g : Fin I.m)
    (d : ℕ) {v : ColorVertex I.n} {A : Finset (Fin I.n)} (hv : Outward v A ∅) :
    walkMoment D g v A d 1 ≤ momentUpper I.n 0 := by
  have hμ : IsProbabilityMeasure (edgeMeasure D) := by unfold edgeMeasure; infer_instance
  have hp (i : Fin I.n) : 0 ≤ (D.prob i (g ∈ ·) : ℝ) := by
    exact_mod_cast requestProb_nonneg D i (g ∈ ·)
  have he : prefixKept (I := I) g ∅ = Set.univ := by ext; simp [prefixKept]
  unfold walkMoment
  simp_rw [pow_one]
  rw [integral_visits D g d hv, he, measure_univ, mul_one, momentUpper, momentDegree]
  have h : (2:ℝ) * I.n ≤ (I.n + 1 : ℝ)^2 := by nlinarith
  refine (ENNReal.ofReal_le_ofReal
    ((branchExpected_bound I.hn _ hp (by exact_mod_cast hD g) d A).trans h)).trans ?_
  simp (disch := positivity) [ENNReal.ofReal_pow, ENNReal.ofReal_add]

-- uses: childCount_power requestProb_nonneg outwardStep
theorem childMoment_le {I : Inst} (D : RequestLaw I) (hD : D.fits) (g : Fin I.m)
    (r d : ℕ) {v : ColorVertex I.n} {A : Finset (Fin I.n)} (hv : Outward v A ∅)
    (h : ∀ (w : ColorVertex I.n) B, Outward w B ∅ →
      walkMoment D g w B d (r+1) ≤ momentUpper I.n r) (j : Option (Fin I.n)) :
    (∫⁻ ω, (childCount g v A d j ω : ℝ≥0∞)^(r+1) ∂edgeMeasure D) ≤ momentUpper I.n r := by
  have hμ : IsProbabilityMeasure (edgeMeasure D) := by unfold edgeMeasure; infer_instance
  have hu : 1 ≤ momentUpper I.n r := one_le_pow₀ (by simp)
  cases j with
  | none => simpa [childCount] using hu
  | some j =>
    by_cases hj : j ∈ A
    · rw [childCount_power D g hv d r hj]
      have hjp : D.prob j (g ∈ ·) ≤ 1 :=
        (Finset.single_le_sum (fun a _ => requestProb_nonneg D a (g ∈ ·))
          (Finset.mem_univ j)).trans (hD g)
      have hle : ENNReal.ofReal (D.prob j (g ∈ ·) : ℝ) ≤ 1 :=
        (ENNReal.ofReal_le_ofReal (by exact_mod_cast hjp :
          (D.prob j (g ∈ ·) : ℝ) ≤ 1)).trans_eq ENNReal.ofReal_one
      refine (mul_le_mul_of_nonneg_right hle zero_le).trans ?_
      rw [one_mul]
      exact h _ _ ⟨(outwardStep hv hj).2.1, by simp⟩
    · simp [childCount, hj]

-- uses: integratedBranchPower childMoment_le walkMoment_first childCount_sum childCount_measurable childCount_power childCount_mixed
theorem walkMoment_step {I : Inst} (D : RequestLaw I) (hD : D.fits) (g : Fin I.m)
    (k d : ℕ) {v : ColorVertex I.n} {A : Finset (Fin I.n)} (hv : Outward v A ∅)
    (h : ∀ (w : ColorVertex I.n) B, Outward w B ∅ →
      walkMoment D g w B d (k+1) ≤ momentUpper I.n k) :
    walkMoment D g v A (d+1) (k+2) ≤
      (∑ j ∈ A, ENNReal.ofReal (D.prob j (g ∈ ·) : ℝ) *
        walkMoment D g (colorStep j * v) (Finset.univ.erase j) d (k+2)) +
          momentError I.n k := by
  let X := childCount (I := I) g v A d
  let C := momentUpper I.n k * momentUpper I.n 0
  have hμ : IsProbabilityMeasure (edgeMeasure D) := by unfold edgeMeasure; infer_instance
  have hm (j) : Measurable (fun ω => (X j ω : ℝ≥0∞)) := childCount_measurable _ _ _ _ _
  have hmix (j b) (hne : j ≠ b) :
      (∫⁻ ω, (X j ω : ℝ≥0∞)^(k+1) * X b ω ∂edgeMeasure D) ≤ C := by
    unfold X
    rw [childCount_mixed D g hv d (k+1) j b hne]
    have hl := childMoment_le D hD g 0 d hv
      (fun _ _ hw => walkMoment_first D hD g d hw) b
    simp only [Nat.zero_add, pow_one] at hl
    exact mul_le_mul (childMoment_le D hD g k d hv h j) hl zero_le zero_le
  have hb := integratedBranchPower (edgeMeasure D) X k C hm hmix
  unfold X at hb
  simp_rw [childCount_sum, Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hb
  refine hb.trans_eq ?_
  rw [Fintype.sum_option]
  have hroot : (∫⁻ ω, (childCount g v A d none ω : ℝ≥0∞)^(k+2) ∂edgeMeasure D) = 1 := by
    simp [childCount]
  rw [hroot, add_comm 1, add_assoc, momentError]
  apply congrArg (· + (1 + (k+2 : ℝ≥0∞) * (I.n + 1 : ℝ≥0∞)^(k+3) * C))
  calc
    _ = ∑ j ∈ A, ∫⁻ ω, (childCount g v A d (some j) ω : ℝ≥0∞)^(k+2) ∂edgeMeasure D := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      simp [childCount, hj]
    _ = _ := Finset.sum_congr rfl fun _ hj => childCount_power D g hv d (k+1) hj

-- uses: walkMoment_first walkMoment_step advanceMoment requestProb_nonneg outwardStep
theorem walkMoment_bound {I : Inst} (D : RequestLaw I) (hD : D.fits) (g : Fin I.m)
    (k d : ℕ) {v : ColorVertex I.n} {A : Finset (Fin I.n)} (hv : Outward v A ∅) :
    walkMoment D g v A d (k+1) ≤ (I.n + 1 : ℝ≥0∞)^momentDegree k := by
  have hμ : IsProbabilityMeasure (edgeMeasure D) := by unfold edgeMeasure; infer_instance
  induction k generalizing d v A with
  | zero => exact walkMoment_first D hD g d hv
  | succ k ih =>
    let p := fun j => (D.prob j (g ∈ ·) : ℝ)
    have hp (j : Fin I.n) : 0 ≤ p j := by dsimp [p]; exact_mod_cast requestProb_nonneg D j (g ∈ ·)
    have ht : ∑ j, p j ≤ 1 := by dsimp [p]; exact_mod_cast hD g
    have both (t : ℕ) (w : ColorVertex I.n) (B : Finset (Fin I.n)) (hw : Outward w B ∅) :
        walkMoment D g w B t (k+2) ≤ momentUpper I.n (k+1) ∧
        walkMoment D g w B t (k+2) ≤ (∑ j ∈ B, ENNReal.ofReal (p j)) * momentUpper I.n (k+1) + momentError I.n k := by
      induction t generalizing w B with
      | zero =>
        have hz : walkMoment D g w B 0 (k+2) = 1 := by simp [walkMoment, visits, prefixKept]
        rw [hz]
        refine ⟨one_le_pow₀ (by simp), ?_⟩
        exact (show (1:ℝ≥0∞) ≤ momentError I.n k by unfold momentError; simp).trans
          (le_add_of_nonneg_left zero_le)
      | succ t ht' =>
        apply advanceMoment I.hn p hp ht B k _ (fun j => walkMoment D g (colorStep j*w) (Finset.univ.erase j) t (k+2))
        · exact walkMoment_step D hD g k t hw (fun _ _ hu => ih t hu)
        · intro j hj
          exact ht' _ _ ⟨(outwardStep hw hj).2.1, by simp⟩
    exact (both d v A hv).1

-- uses: walkMoment_bound measurable_visits visits_mono outwardRoot
theorem totalVisits_moment {I : Inst} (D : RequestLaw I) (hD : D.fits) (g : Fin I.m)
    (k : ℕ) : (∫⁻ ω, totalVisits g ω ^ (k+1) ∂edgeMeasure D) ≤
      (I.n + 1 : ℝ≥0∞)^momentDegree k := by
  let V := fun (d : ℕ) (ω : Labeling I) => (visits g d 1 Finset.univ ∅ ω : ℝ≥0∞) ^ (k+1)
  have hm (d) : Measurable (V d) := (measurable_visits g d 1 Finset.univ ∅).pow_const _
  have hmono : Monotone V := fun _ _ h ω =>
    pow_le_pow_left₀ zero_le (Nat.cast_le.mpr (visits_mono g 1 Finset.univ ∅ h ω)) _
  unfold totalVisits
  simp_rw [ENNReal.iSup_pow]
  rw [lintegral_iSup hm hmono]
  exact iSup_le fun d => walkMoment_bound D hD g k d (outwardRoot _)

theorem summedVisitPower {I : Inst} (k : ℕ) (ω : Labeling I) :
    (∑ g : Fin I.m, (I.n : ℝ≥0∞) * totalVisits g ω)^(k+1) ≤
      ((I.m + 1 : ℝ≥0∞) * (I.n + 1 : ℝ≥0∞))^(k+1) *
        ∑ g : Fin I.m, totalVisits g ω ^ (k+1) := by
  let M := ⨆ g : Fin I.m, totalVisits g ω
  have hsum : ∑ g : Fin I.m, (I.n : ℝ≥0∞) * totalVisits g ω ≤
      ((I.m + 1 : ℝ≥0∞) * (I.n + 1 : ℝ≥0∞)) * M := by
    calc
      _ ≤ ∑ _ : Fin I.m, (I.n : ℝ≥0∞) * M := Finset.sum_le_sum fun g _ =>
        mul_le_mul_of_nonneg_left (le_iSup (fun x => totalVisits x ω) g) zero_le
      _ = (I.m : ℝ≥0∞) * (I.n * M) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := by rw [mul_assoc]; gcongr <;> simp
  refine (pow_le_pow_left₀ zero_le hsum (k+1)).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  unfold M
  rw [ENNReal.iSup_pow_of_ne_zero (by omega : k+1 ≠ 0)]
  exact iSup_le fun g => Finset.single_le_sum (f := fun i => totalVisits i ω ^ (k+1)) (fun _ _ => zero_le) (Finset.mem_univ g)

-- uses: totalVisits_moment measurable_visits summedVisitPower
theorem explorationQueries_moment {I : Inst} (D : RequestLaw I) (hD : D.fits) (k : ℕ) :
    (∫⁻ ω, (∑ g : Fin I.m, (I.n : ℝ≥0∞) * totalVisits g ω)^(k+1) ∂edgeMeasure D) ≤
      (I.m + 1 : ℝ≥0∞)^(k+2) * (I.n + 1 : ℝ≥0∞)^(momentDegree k + k + 1) := by
  let V := fun (g : Fin I.m) (ω : Labeling I) => totalVisits g ω ^ (k+1)
  have hm (g : Fin I.m) : Measurable (V g) :=
    (show Measurable (totalVisits (I:=I) g) from
      Measurable.iSup fun d => measurable_visits g d 1 Finset.univ ∅).pow_const _
  let L := ((I.m+1:ℝ≥0∞)*(I.n+1:ℝ≥0∞))^(k+1)
  refine (lintegral_mono (μ:=edgeMeasure D) (summedVisitPower (I:=I) k)).trans ?_
  rw [lintegral_const_mul _ (Finset.measurable_sum Finset.univ (fun i _ => hm i)),
    lintegral_finsetSum _ (f := V) (fun i _ => hm i)]
  calc
    _ ≤ L * ∑ _ : Fin I.m, (I.n+1:ℝ≥0∞)^momentDegree k :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => totalVisits_moment D hD g k) zero_le
    _ ≤ L * ((I.m+1:ℝ≥0∞) * (I.n+1:ℝ≥0∞)^momentDegree k) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      gcongr
      simp
    _ = _ := by unfold L; rw [mul_pow]; ring

end
end SantaClaus
