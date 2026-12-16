import SantaClaus.Gap.FieldSource

/-! Capacity of the common padding for both field readers. -/
noncomputable section
namespace SantaClaus

def fieldTarget (short : Bool) (d K H : ℕ) :=
  if short then shortCodeLength K H else regularCodeLength d K H

-- uses: paddedBounds
theorem fieldTargetBounds {short : Bool} {x : GapSource} (hv : GapValid x)
    (hd : FieldDomain short x) :
    0 < fieldTarget short x.d x.K x.H ∧
    16256 * fieldTarget short x.d x.K x.H ≤ 2^(2^60*x.H) ∧
    x.K^2 ≤ x.H ∧ 2^(8*x.H) ≤ 2^(2^60*x.H) := by
  have hk : 0 < x.K := hv.1
  have hh : 0 < x.H := hv.2.1
  have h₂ : x.K^2 ≤ x.H := by
    cases short
    · have he : 2 ≤ x.d := by
        rcases hv.2.2.2 with ⟨e,_⟩ | ⟨e,_⟩ <;> omega
      exact (Nat.pow_le_pow_right hk he).trans hd
    · exact hd.2
  have hkh : x.K ≤ x.H := (Nat.le_mul_self _).trans (by simpa [pow_two] using h₂)
  obtain ⟨h₁,h₄,_⟩ := paddedBounds hk
  have hp := lt_of_lt_of_le hk h₁
  have rounded (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
      0 < roundQuotient a b ∧ roundQuotient a b ≤ a := by
    unfold roundQuotient
    refine ⟨Nat.div_pos (by omega) hb, Nat.le_of_lt_succ ?_⟩
    rw [Nat.div_lt_iff_lt_mul hb, Nat.succ_mul]
    have := Nat.le_mul_of_pos_right a hb
    omega
  have hs : 0 < shortCodeLength x.K x.H ∧ shortCodeLength x.K x.H ≤ 65536*x.H :=
    rounded (65536*x.H) (paddedLists x.K^2) (by positivity) (by positivity)
  have hr := rounded (1024*x.H) (x.K^3) (by positivity) (by positivity)
  have h : 0 < fieldTarget short x.d x.K x.H ∧ fieldTarget short x.d x.K x.H ≤ 65536*x.H := by
    unfold fieldTarget regularCodeLength
    split_ifs <;> omega
  refine ⟨h.1, ?_, h₂, Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (by decide : 8 ≤ 2^60))⟩
  apply le_trans _ (show 2^60*x.H < 2^(2^60*x.H) from Nat.lt_two_pow_self).le
  apply (Nat.mul_le_mul_left 16256 h.2).trans
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

attribute [local instance] QueryNetwork.vertexFinite

-- uses: tokenBudget regularBudgetBounds gateCount largeD
theorem fieldTokenBound {short : Bool} {x : GapSource} {p : CodePair} {J s L : ℕ}
    (G : QueryNetwork p J s L) (hv : GapValid x) (hd : FieldDomain short x)
    (hb : FieldBudget short x G) :
    G.D^(4*J) ≤ 2^(2^60*x.H) ∧ 1 < G.D := by
  cases short
  · have b : RegularBudget G x.d x.K x.H := hb
    have hj : 0 < J := by
      have hk := hv.1
      have hp := (paddedBounds hk).1
      rcases b.shape with ⟨_,e,_⟩ | ⟨_,e,_⟩ <;> omega
    let : NeZero J := ⟨hj.ne'⟩
    have hg : G.D^(4*J) ≤ Nat.card G.Vertex := by
      have inj : Function.Injective (fun g : G.Gate => (Sum.inr (Sum.inl g) : G.Vertex)) :=
        fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
      apply le_trans _ (Nat.card_le_card_of_injective _ inj)
      rw [G.gateCount]
      omega
    obtain ⟨hr,_,_,size⟩ := regularBudgetBounds G b
    refine ⟨?_, G.largeD hr⟩
    have up := (size _ le_rfl hg).2
    rw [show (2:ℝ)^60 * x.H = ((2^60*x.H : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at up
    exact_mod_cast up
  · have b : ShortBudget G x.K x.H := hb
    obtain ⟨_,_,_,_,lo,hi⟩ := tokenBudget G b
    constructor
    · rw [Nat.mul_comm 4 J, pow_mul]
      apply (Nat.pow_le_pow_left hi 4).trans
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      norm_num
      omega
    · have hh : 1 ≤ x.H := (Nat.one_le_pow 2 x.K hv.1).trans hd.2
      have hl : 2^1 ≤ 2^(8*x.H) := Nat.pow_le_pow_right (by decide) (by omega)
      by_contra! h
      have hu : G.D ^ J ≤ 1 := by simpa using Nat.pow_le_pow_left h J
      omega

end SantaClaus
