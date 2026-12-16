import SantaClaus.Applications.MinGroups

/-! Explicit parameter margins for the grouped minimization machines. -/
noncomputable section
namespace SantaClaus.MinGroup

def scheduleBudget (B : ℕ) (s : Source) (t H : ℕ) := B * width s t ^ 3 ≤ H

def graphBudget (F : ℕ → ℕ) (s : Source) (t H : ℕ) := s.a = 6 ∧ F t ≤ H

def logBudget (B : ℕ) (s : Source) (t H : ℕ) :=
  s.a = 3 ∧ 2 ≤ s.k ∧ s.k ≤ H*t ∧ H ≤ 48*s.k ∧ (B:ℝ)*t^3*lg s.k ≤ s.k

def ScheduleSlack (c ε : ℝ) (good : Source → ℕ → ℕ → Prop) : Prop :=
  ∀ (s : Source) (t H : ℕ), Allowed s 3 t H → good s t H →
    ∀ x : GapSource, GapValid x → x.H = H → x.K ≤ width s t →
    ∀ A : ℕ, (2:ℝ)^(c*x.H/(x.K:ℝ)^3) ≤ A → 2/ε ≤ A

def NetworkSlack (c C : ℝ) (α : ℕ → ℝ) (good : Source → ℕ → ℕ → Prop) : Prop :=
  ∀ (s : Source) (t H : ℕ), Allowed s 2 t H → good s t H →
    ∀ x : GapSource, GapValid x → x.H = H → x.K ≤ width s t →
    ∀ g J r Λ, SteinerGapOutput x g J r Λ c C → ∀ u : DSTSize,
      2*α (dstSize u g) < rootFactor r / ((J:ℝ)+2)

variable {c C ε : ℝ} {α : ℕ → ℝ}

-- uses: scheduleMargin
theorem schedules_ready (hc : 0 < c) (he : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧ ScheduleSlack c ε (scheduleBudget B) := by
  obtain ⟨B,hB,ready⟩ := scheduleMargin hc he
  refine ⟨B,hB,?_⟩
  intro s t H _ budget x hv hx hk A hA
  apply ready x.K x.H A hv.1 hA
  rw [hx]
  exact (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hk 3)).trans budget

-- uses: effectiveSteinerMargin
theorem effective_ready (hc : 0 < c) (hC : 0 < C) (h : Effective α) :
    ∃ F : ℕ → ℕ, Computable F ∧ NetworkSlack c C α (graphBudget F) := by
  obtain ⟨B,τ,_,hτ,ready⟩ := effectiveSteinerMargin h hc hC
  obtain ⟨D,hD⟩ := exists_nat_ge (1/c)
  let F (t : ℕ) := 2*B*t^5 + D*τ (B*t^4)
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have computable : Computable F :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const (2*B))
        (pow.to_comp.comp Computable.id (Computable.const 5)))
      (Primrec.nat_mul.to_comp.comp (Computable.const D)
        (hτ.comp (Primrec.nat_mul.to_comp.comp (Computable.const B)
          (pow.to_comp.comp Computable.id (Computable.const 4)))))
  refine ⟨F,computable,?_⟩
  rintro s t H valid ⟨ha,hF⟩ x hv hx hk
  have ht := valid.2.1
  have lo : (D:ℝ)*τ (B*t^4) ≤ x.H := by
    rw [hx]
    exact_mod_cast (Nat.le_add_left (D*τ (B*t^4)) (2*B*t^5)).trans hF
  have hi : 2*(B:ℝ)*t^5 ≤ x.H := by
    rw [hx]
    exact_mod_cast (Nat.le_add_right (2*B*t^5) (D*τ (B*t^4))).trans hF
  apply ready t x ht hv.1 (by simpa [width,ha] using hk) hv.2.1
  · apply le_trans _ (mul_le_mul_of_nonneg_left lo hc.le)
    rw [← mul_assoc, mul_comm c]
    exact le_mul_of_one_le_left (by positivity) ((div_le_iff₀ hc).mp hD)
  · have lt : lg (2*t) ≤ 2*t := by
      have ht' : (0:ℝ) < t := by exact_mod_cast ht
      apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity)).mpr
      rw [show (2:ℝ)*t = ((2*t:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast (show 2*t < 2^(2*t) from Nat.lt_two_pow_self).le
    apply (mul_le_mul_of_nonneg_left lt (by positivity : 0 ≤ (B:ℝ)*t^4)).trans
    convert hi using 1
    ring

-- uses: polylogSteinerMargin
theorem log_ready (hc : 0 < c) (hC : 0 < C) (h : Polylog α) :
    ∃ B : ℕ, 0 < B ∧ NetworkSlack c C α (logBudget B) := by
  obtain ⟨B,hB,ready⟩ := polylogSteinerMargin h hc hC (by norm_num : (0:ℝ)<48)
  refine ⟨B,hB,?_⟩
  rintro s t H valid ⟨ha,hk,lo,hi,cap⟩ x hv hx ht
  apply ready s.k t x hk hv.1 (by simpa [width,ha] using ht) valid.2.2.1
  · rw [hx]
    exact lo
  · rw [hx]
    exact_mod_cast hi
  · exact cap

end SantaClaus.MinGroup
