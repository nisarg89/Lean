import SantaClaus.Applications.MinRandomBuilder
import SantaClaus.Applications.MinProbability
import SantaClaus.Applications.MinRandomContracts
import SantaClaus.Applications.MinMargins

/-! The schedule and terminal tests under both randomized guarantees.
The checker interfaces are instantiated with the deterministic cost readers. -/
noncomputable section
namespace SantaClaus.MinGroup
open Complexity

variable {u : DSTSize} {α : ℕ → ℝ} {c C ε : ℝ}
    {good : Source → ℕ → ℕ → Prop} {test : Word → Prop}

-- uses: chance trials accept sound cost_nonneg sched_injective schedTest_iff
theorem scheduleTrials (he : 0 < ε) (he' : ε < 1)
    (alg : RandomMin Schedule schedBits schedOut twoTimes eligible
      (fun x s => (makespan x s : ℝ)) (fun _ => 2 - ε))
    (builder : Builder 3 (Schedules c)) (slack : ScheduleSlack c ε good)
    (hc : FPPred test)
    (exactTest : ∀ (s : ScheduleInput) (a : Schedule s) (A : ℕ), twoTimes s → 0 < A →
      (test (frame (pack [schedBits s,natBits A]) ++ schedOut s a) ↔
        schedTest (makespan s a) A = true)) :
    Trials 3 good := by
  obtain ⟨M,δ,U,k,run⟩ := alg
  have hp : 0 < ε/4 := by positivity
  obtain ⟨a,ha⟩ := chance δ hp
  apply trials (M := M) (C := U) (k := k) builder hc ha.1
  intro j ne
  rcases j.result with ⟨empty,_⟩ | ⟨x,hv,hH,_,hw,yes,_,s,A,D,out,gap,hA⟩
  · exact (ne empty).elim
  have threshold := slack j.s j.t j.H j.valid j.margin x hv hH hw A hA
  have pos : 0 < (A:ℝ) := lt_of_lt_of_le (by positivity) hA
  have pos' : 0 < A := by exact_mod_cast pos
  obtain ⟨tw,_,_,_,win,loss⟩ := gap
  obtain ⟨time,honest,ratio⟩ := run s tw
  have cut : 1/(A:ℝ) ≤ ε/2 := by
    rw [div_le_div_iff₀ pos (by norm_num)]
    linarith only [(div_le_iff₀ he).mp threshold]
  have good (v : Schedule s) : test (frame (pack [schedBits s,natBits A]) ++ schedOut s v) ↔
      makespan s v ≤ 2 - 1/(A:ℚ) := (exactTest s v A tw pos').trans (schedTest_iff _ pos')
  unfold Passes
  rw [out,fieldAt_pack _ 0 (by simp)]
  refine ⟨time,?_,?_⟩
  · intro hyes
    obtain ⟨v,hv',hc'⟩ := (win (yes.mpr hyes)).1
    have hl : (0:ℝ) < 2 - 1/(A:ℝ) := by linarith
    apply accept (sched_injective s) (cost_nonneg s) _ honest (ratio v hv') hp ha hl
    · change (2-ε)*(makespan s v:ℝ) ≤ _
      rw [hc',Rat.cast_one,mul_one]
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (sub_le_sub_left cut (2:ℝ)) (show 0 ≤ 1-ε/4 by linarith))
      nlinarith
    · intro b _ hb
      have hlt := lt_of_not_ge (mt (good b).mpr hb)
      have hr : ((2-1/(A:ℚ):ℚ):ℝ) ≤ (makespan s b:ℝ) := Rat.cast_le.mpr hlt.le
      push_cast at hr
      exact hr
  · intro hno
    apply sound honest
    exact fun b hb => mt (good b).mp (loss (mt yes.mp hno) b hb).not_ge

-- uses: chance trials accept sound arc_injective dstTest_iff
theorem networkTrials (ha : Factor α) (alg : RandomDST u α)
    (builder : Builder 2 (Networks c C)) (slack : NetworkSlack c C α good)
    (hc : FPPred test)
    (exactTest : ∀ (g : DSTInput) (a : ArcSet g) (J r Λ : ℕ), 0 < Λ →
      (test (frame (pack [dstBits g,natBits J,natBits r,natBits Λ]) ++ arcBits g a) ↔
        dstTest a.card Λ r = true)) :
    Trials 2 good := by
  obtain ⟨M,δ,U,k,run⟩ := alg
  have hp : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨a,ha'⟩ := chance δ hp
  apply trials (M := M) (C := U) (k := k) builder hc ha'.1
  intro j ne
  rcases j.result with ⟨empty,_⟩ | ⟨x,hv,hH,_,hw,yes,_,g,J,r,Λ,out,gap⟩
  · exact (ne empty).elim
  have threshold := slack j.s j.t j.H j.valid j.margin x hv hH hw g J r Λ gap u
  have hpos : 0 < dstSize u g := by
    cases u with
    | terminals => exact Finset.card_pos.mpr g.positive
    | vertices => exact Nat.zero_lt_of_lt g.root.isLt
  have hf : 0 ≤ α (dstSize u g) := le_trans zero_le_one (ha _ hpos)
  obtain ⟨hΛ,_,_,_,_,_,win,loss⟩ := gap
  obtain ⟨time,honest,ratio⟩ := run g trivial
  have hΛ' : (0:ℝ) < Λ := by exact_mod_cast hΛ
  unfold Passes
  rw [out,fieldAt_pack _ 0 (by simp)]
  refine ⟨time,?_,?_⟩
  · intro hyes
    obtain ⟨v,hv',hc'⟩ := win (yes.mpr hyes)
    have hl : (0:ℝ) < Λ * rootFactor r := by unfold rootFactor; positivity
    apply accept (arc_injective g) (fun _ => Nat.cast_nonneg _) _ honest
      (ratio v hv') hp ha' hl
    · change α (dstSize u g) * (v.card:ℝ) ≤ _
      calc
        _ ≤ α (dstSize u g) * (Λ * ((J:ℝ)+2)) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hc') hf
        _ = (1-1/2) * (Λ * (2*α (dstSize u g)*((J:ℝ)+2))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((lt_div_iff₀ (by positivity)).mp threshold).le hΛ'.le) (by norm_num)
    · intro b _ hb
      exact le_of_not_gt (mt ((exactTest g b J r Λ hΛ).trans (dstTest_iff _ _ _)).mpr hb)
  · intro hno
    apply sound honest
    intro b hb ht
    have lt : b.card ^ 32 < Λ ^ 32 * 16384 ^ r :=
      of_decide_eq_true ((exactTest g b J r Λ hΛ).mp ht)
    exact lt.not_ge (loss (mt yes.mp hno) b hb)

end SantaClaus.MinGroup
