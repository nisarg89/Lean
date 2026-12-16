import SantaClaus.Applications.RandomContracts
import SantaClaus.Applications.MinProbability
import SantaClaus.Appendix.SymmetryLaw
import Algorithms.SC.TrialStages

/-! Convert either score guarantee into a one-sided test with an explicit reciprocal. -/
noncomputable section
namespace SantaClaus
open scoped ENNReal

def ScoreCheck (check : Word → Bool) : Prop :=
  ∀ (I : Inst) (A : ℕ), 1 ≤ A → A ≤ I.n → Restricted I → I.n ≤ I.m →
    ∀ a : Alloc I, check (frame (request I A) ++ out I a) = decide (1/(A:ℚ) ≤ score I a)

def scorePacket (x : Word) (I : Inst) (A a : ℕ) : Word :=
  pack [x,request I A,List.replicate (a*A) true]

variable {I : Inst} {A a : ℕ} {δ f T : ℝ} {M : RandomMachine} {x : Word}
  {P : Prop} {check : Word → Bool}

-- uses: requestEncoding_injective
theorem outUnique (I : Inst) : Function.Injective (out I) := by
  intro a b h
  exact (requestEncoding_injective (I:=I) (R:=fun _ => ∅) (S:=fun _ => ∅) (a:=a)
    (b:=b) (by rw [h])).2

theorem scoreChance (h : MinGroup.Chance a 1 δ) (hA : 1 ≤ A) :
    MinGroup.Chance (a*A) (1 / (A:ℝ)) δ := by
  have ha := h.1
  have hc : (1:ℝ) / (↑(a*A):ℝ) ≤ 1 / (A:ℝ) := by
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.le_mul_of_pos_left A ha)
  have he : (1:ℝ) / (↑(a*A):ℝ) ≤ 1 / (a:ℝ) := by
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.le_mul_of_pos_right a hA)
  exact ⟨by positivity,hc,fun hδ => he.trans (h.2.2 hδ)⟩

theorem scoreMargin (hf : 1 ≤ f) (hg : 2*f ≤ A) {y : ℝ} (hy : 1 ≤ f*y) :
    2 / (A:ℝ) ≤ y := by
  have hA : (0:ℝ) < A := by linarith
  have hp : 0 < y := by
    by_contra! hu
    have hh := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ f) hu
    linarith
  rw [div_le_iff₀ hA]
  linarith [mul_le_mul_of_nonneg_right hg hp.le]

-- uses: outUnique mass_partition
theorem expectedLoss (honest : Mass M x (fun w => ∃ z, w = out I z) = 1) :
    (∑ z : Alloc I, Mass M x (· = out I z) * (1 - (score I z : ℝ))) =
      1 - ∑ z : Alloc I, Mass M x (· = out I z) * (score I z : ℝ) := by
  have he := mass_partition M x Finset.univ (fun z w => w = out I z)
    (fun _ _ _ _ _ h k => outUnique I (h.symm.trans k))
  simp only [Finset.mem_univ,true_and,honest] at he
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,← he]

-- uses: expectedLoss outUnique scoreMargin scoreChance MinGroup.accept MinGroup.wider MinGroup.sound
theorem scoreTrialClaim (hc : ScoreCheck check) (h : RandomScore M x I f δ)
    (ha : MinGroup.Chance a 1 δ) (ht : MeanTime M x ≤ ENNReal.ofReal T)
    (hi : Restricted I) (hnm : I.n ≤ I.m) (hA : 1 ≤ A) (hAn : A ≤ I.n)
    (hf : 1 ≤ f) (hg : 2*f ≤ A)
    (hy : P → opt I = 1) (hn : ¬P → opt I < 1/(A:ℚ)) :
    TrialClaim M check P (scorePacket x I A a) T := by
  have hchance := scoreChance ha hA
  have hv := hc I A hA hAn hi hnm
  have hh : Mass M x (fun w => ∃ z : Alloc I, True ∧ w = out I z) = 1 := by simpa using h.1
  have hub (z : Alloc I) : score I z ≤ opt I := Finset.le_sup' _ (Finset.mem_univ z)
  refine .inr (.inr ⟨x,request I A,a*A,rfl,hchance.1,ht,?_,?_⟩)
  · intro hP
    have ho := hy hP
    have hA' : (2:ℝ) ≤ A := by linarith
    have hp : (0:ℝ) < A := by positivity
    refine MinGroup.accept (valid:=fun _ => True) (cost:=fun z => 1-(score I z:ℝ))
      (limit:=1-1/(A:ℝ)) (target:=1-2/(A:ℝ)) (outUnique I) ?_ ?_ hh ?_
      (by positivity) hchance ?_ ?_
    · intro z
      have hl := hub z
      rw [ho] at hl
      exact sub_nonneg.mpr (by exact_mod_cast hl)
    · intro z _ hr
      rw [hv] at hr
      have hl : score I z < 1/(A:ℚ) := lt_of_not_ge (by simpa using hr)
      have he := (Rat.cast_le (K:=ℝ)).mpr hl.le
      push_cast at he
      exact sub_le_sub_left he _
    · rcases h.2 with ⟨hd,he⟩|⟨hd,hδ⟩
      · left
        rw [ho,Rat.cast_one] at he
        exact ⟨hd,by rw [expectedLoss h.1]; exact sub_le_sub_left (scoreMargin hf hg he) 1⟩
      · refine .inr ⟨hd,hδ.trans (MinGroup.wider _ _ ?_)⟩
        rintro _ ⟨z,rfl,hu⟩
        rw [ho,Rat.cast_one] at hu
        exact ⟨z,trivial,rfl,sub_le_sub_left (scoreMargin hf hg hu) _⟩
    · rw [sub_pos,div_lt_iff₀ hp]
      linarith
    · rw [show (2:ℝ)/A = 2*(1/(A:ℝ)) by ring]
      linarith [sq_nonneg (1 / (A:ℝ))]
  · intro hP
    apply MinGroup.sound hh
    intro z _
    rw [hv,decide_eq_false_iff_not]
    exact not_le.mpr ((hub z).trans_lt (hn hP))

end SantaClaus
