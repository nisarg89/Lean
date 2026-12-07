import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessInterpolationStage

/-!
# A prefix of an interpolation stage

An intermediate agent need only traverse a prefix of one of the two
interpolation stages. The stage estimate remains valid with the same
full-stage coefficient because envy and the changed-good mass are
nonnegative in the relevant places.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A bounded prefix satisfies the full-stage spending coefficient.
The adjacent slack allowance is for the actual prefix, so it can later
be charged directly to the global dual slack. -/
theorem interpolation_spending_prefix_le
    (b q s : ℕ → ℝ) (m T : ℕ) (e h K αmax S : ℝ)
    (hm : m ≤ T) (he : 0 ≤ e) (hh : 0 ≤ h)
    (hα : 0 ≤ αmax) (hK : 0 ≤ K)
    (hq0 : 0 ≤ q 0) (hqm : q m ≤ 1)
    (hdown : ∀ t < T, -K ≤ q (t + 1) - q t)
    (hstep : ∀ t < T,
      |b (t + 1) - b t| ≤
        αmax * (e + h * max (q (t + 1) - q t) 0) +
          s t + s (t + 1))
    (hslacks :
      (∑ t ∈ Finset.range m, (s t + s (t + 1))) ≤ 2 * S) :
    |b m - b 0| ≤
      αmax * ((T : ℝ) * e + h * (1 + (T : ℝ) * K)) + 2 * S := by
  have hstage := interpolation_spending_stage_le b q s m e h K αmax S
    hh hα hK hq0 hqm
    (fun t ht => hdown t (lt_of_lt_of_le ht hm))
    (fun t ht => hstep t (lt_of_lt_of_le ht hm)) hslacks
  have hmreal : (m : ℝ) ≤ (T : ℝ) := by exact_mod_cast hm
  have hfactor :
      (m : ℝ) * e + h * (1 + (m : ℝ) * K) ≤
        (T : ℝ) * e + h * (1 + (T : ℝ) * K) := by
    have hKmul : (m : ℝ) * K ≤ (T : ℝ) * K :=
      mul_le_mul_of_nonneg_right hmreal hK
    have hinner : 1 + (m : ℝ) * K ≤ 1 + (T : ℝ) * K := by
      linarith
    calc
      (m : ℝ) * e + h * (1 + (m : ℝ) * K) ≤
          (T : ℝ) * e + h * (1 + (m : ℝ) * K) :=
        add_le_add (mul_le_mul_of_nonneg_right hmreal he) (le_refl _)
      _ ≤ (T : ℝ) * e + h * (1 + (T : ℝ) * K) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hinner hh)
  exact hstage.trans (add_le_add
    (mul_le_mul_of_nonneg_left hfactor hα) (le_refl _))

end FairDivision.FE.Hardness
