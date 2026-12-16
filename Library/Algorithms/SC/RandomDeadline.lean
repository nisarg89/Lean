import Algorithms.SC.AdaptiveLaw

/-! Truncation of a random machine at a deterministic deadline. -/
namespace SantaClaus
noncomputable section
open scoped ENNReal

variable {M : RandomMachine} {x : Word}

def survival (M : RandomMachine) (x : Word) (n : ℕ) :=
  coinMass M x n (fun c => c.state ≠ none)

theorem mass_nonneg (M : RandomMachine) (x : Word) (P : Word → Prop) :
    0 ≤ Mass M x P := by
  exact ENNReal.toReal_nonneg

-- uses: outputBy_le_one
theorem mass_le_one (M : RandomMachine) (x : Word) (P : Word → Prop) :
    Mass M x P ≤ 1 := by
  have h : (⨆ n, outputBy M x P n) ≤ 1 := iSup_le (outputBy_le_one M x P)
  change (⨆ n, outputBy M x P n).toReal ≤ 1
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top h

-- uses: outputBy_le_one
theorem outputBy_le_mass (M : RandomMachine) (x : Word) (P : Word → Prop) (n : ℕ) :
    (outputBy M x P n).toReal ≤ Mass M x P := by
  have h : (⨆ n, outputBy M x P n) ≤ 1 := iSup_le (outputBy_le_one M x P)
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top h) (le_iSup _ n)

-- uses: coinAverage_const coinMass_le_one
theorem survival_partition (M : RandomMachine) (x : Word) (n : ℕ) (P : Word → Prop) :
    (outputBy M x P n).toReal + (outputBy M x (fun y => ¬P y) n).toReal +
      (survival M x n).toReal = 1 := by
  classical
  have h : outputBy M x P n + outputBy M x (fun y => ¬P y) n + survival M x n = 1 := by
    unfold outputBy survival coinMass
    rw [← ENNReal.add_div,← ENNReal.add_div,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Eq.trans ?_ (coinAverage_const n 1)
    apply congrArg (· / (2:ℝ≥0∞)^n)
    apply Finset.sum_congr rfl
    intro b _
    by_cases he : (execute M x (List.ofFn b)).state = none
    · by_cases hy : P (execute M x (List.ofFn b)).revOut.reverse <;> simp [he,hy]
    · simp [he]
  have ha (Q : Word → Prop) : outputBy M x Q n ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (coinMass_le_one _ _ _ _)
  have hb : survival M x n ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (coinMass_le_one _ _ _ _)
  rw [← ENNReal.toReal_add (ha _) (ha _),← ENNReal.toReal_add (ENNReal.add_ne_top.mpr
    ⟨ha _,ha _⟩) hb,h,ENNReal.toReal_one]

-- uses: outputBy_mono survival_partition outputBy_le_one
theorem survival_antitone (M : RandomMachine) (x : Word) :
    Antitone fun n => (survival M x n).toReal := by
  intro i j hij
  have hd (P : Word → Prop) : (outputBy M x P i).toReal ≤ (outputBy M x P j).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (outputBy_le_one ..))
      (outputBy_mono M x P hij)
  let P := fun _ : Word => True
  linarith only [survival_partition M x i P,survival_partition M x j P,hd P,hd (fun w => ¬P w)]

-- uses: survival_antitone coinMass_le_one
theorem meanTime_markov {T : ℝ} (hT : 0 ≤ T) (h : MeanTime M x ≤ ENNReal.ofReal T) (n : ℕ) :
    (n : ℝ) * (survival M x n).toReal ≤ T := by
  have hf (m : ℕ) : survival M x m ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (coinMass_le_one _ _ _ _)
  have hs : ∑ i ∈ Finset.range n, survival M x i ≤ ENNReal.ofReal T := by
    rw [MeanTime,ENNReal.tsum_eq_iSup_nat] at h
    exact (le_iSup _ n).trans h
  have hr := ENNReal.toReal_le_of_le_ofReal hT hs
  rw [ENNReal.toReal_sum (fun i _ => hf i)] at hr
  calc
    _ = ∑ _i ∈ Finset.range n, (survival M x n).toReal := by simp
    _ ≤ _ := (Finset.sum_le_sum (fun i hi =>
      survival_antitone M x (Finset.mem_range.mp hi).le)).trans hr

-- uses: finiteMean_complement survival_partition outputBy_le_mass
theorem deadline_mass (h : MeanTime M x ≠ ⊤) (n : ℕ) (P : Word → Prop) :
    Mass M x P ≤ (outputBy M x P n).toReal + (survival M x n).toReal := by
  have hc := finiteMean_complement h P
  have hs := survival_partition M x n P
  have hd := outputBy_le_mass M x (fun y => ¬P y) n
  linarith

-- uses: deadline_mass meanTime_markov
theorem truncated_success {T p : ℝ} {n : ℕ} {P : Word → Prop}
    (hT : 0 ≤ T) (hn : 0 < n) (h : MeanTime M x ≤ ENNReal.ofReal T)
    (hc : T ≤ (n : ℝ) * p) (hp : 2*p ≤ Mass M x P) :
    p ≤ (outputBy M x P n).toReal := by
  have hnt : MeanTime M x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have he := deadline_mass hnt n P
  have hs : (survival M x n).toReal ≤ p :=
    le_of_mul_le_mul_left ((meanTime_markov hT h n).trans hc) (by positivity : (0:ℝ) < n)
  linarith

-- uses: outputBy_le_mass outputBy_le_one
theorem mass_of_tape {P : Word → Prop} (b : Word)
    (hh : (execute M x b).state = none) (hp : P (execute M x b).revOut.reverse) :
    0 < Mass M x P := by
  apply lt_of_lt_of_le _ (outputBy_le_mass M x P b.length)
  apply ENNReal.toReal_pos _ (ne_top_of_le_ne_top ENNReal.one_ne_top (outputBy_le_one ..))
  apply ne_of_gt
  unfold outputBy coinMass
  apply ENNReal.div_pos _ (by finiteness)
  apply ne_of_gt
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ b.get))
  simp [List.ofFn_get,hh,hp]

-- uses: mass_of_tape mass_union mass_le_one
theorem halted_of_mass_one {P : Word → Prop} (h : Mass M x P = 1)
    (b : Word) (hh : (execute M x b).state = none) : P (execute M x b).revOut.reverse := by
  by_contra hn
  have hs := mass_of_tape (P:=fun y => ¬P y) b hh hn
  have hle := mass_le_one M x (fun y => P y ∨ ¬P y)
  rw [mass_union _ _ _ _ (fun _ hp hn => hn hp),h] at hle
  linarith

theorem HaltsBy.mono {S T : ℝ} (h : HaltsBy M x S) (hle : S ≤ T) :
    HaltsBy M x T := by
  obtain ⟨n,hn,hc⟩ := h
  exact ⟨n,hn.trans hle,hc⟩

end
end SantaClaus
