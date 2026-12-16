import SantaClaus.Gap.SteinerCosts

/-! Exact rounding and size estimates for the shorter directed Steiner code.
The same constructor bounds both the vertex and terminal parameters. -/
noncomputable section
namespace SantaClaus

/-- Positive-input ceiling square root and the padded list count. -/
def padWidth (K : ℕ) := (K - 1).sqrt + 1
def paddedLists (K : ℕ) := padWidth K ^ 2
def roundQuotient (a b : ℕ) := (a+b-1)/b
def shortCodeLength (K H : ℕ) := roundQuotient (65536*H) (paddedLists K ^ 2)

theorem paddedBounds {K : ℕ} (hK : 0 < K) :
    K ≤ paddedLists K ∧ paddedLists K ≤ 4*K ∧
      padWidth K ^ 3 ≤ (2*paddedLists K) * (paddedLists K+1) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : K-1 < paddedLists K := Nat.lt_succ_sqrt' (K-1)
    omega
  · unfold paddedLists padWidth
    nlinarith [Nat.sqrt_le' (K-1), Nat.sqrt_le_self (K-1), Nat.sub_add_cancel hK]
  · unfold paddedLists
    rw [show padWidth K ^ 3 = 1 * padWidth K ^ 2 * padWidth K by ring]
    apply Nat.mul_le_mul
    · exact Nat.mul_le_mul_right _ (by decide)
    · simpa [pow_two] using (Nat.le_mul_self (padWidth K)).trans (Nat.le_succ _)

private theorem ceilingBounds (a d : ℕ) (hd : 0 < d) :
    a ≤ roundQuotient a d * d ∧ roundQuotient a d * d < a + d := by
  unfold roundQuotient
  have e := Nat.div_add_mod (a+d-1) d
  rw [Nat.mul_comm] at e
  have hm := Nat.mod_lt (a+d-1) hd
  omega

-- uses: paddedBounds
theorem shortCodeBounds {K H r : ℕ} (hK : 0 < K) (hH : K^2 ≤ H)
    (hl : shortCodeLength K H ≤ r) (hu : r ≤ 16256 * shortCodeLength K H) :
    0 < shortCodeLength K H ∧ 65536*H ≤ r * paddedLists K ^ 2 ∧
      r * paddedLists K ^ 2 ≤ 2^31 * H ∧ H ≤ r * K^2 := by
  obtain ⟨hk, hupp, _⟩ := paddedBounds hK
  have hq := hK.trans_le hk
  have hh := (Nat.one_le_pow 2 K hK).trans hH
  have hsq : paddedLists K ^ 2 ≤ 16 * K^2 := by
    nlinarith [Nat.pow_le_pow_left hupp 2]
  have h16 := hsq.trans (Nat.mul_le_mul_left _ hH)
  have bound := ceilingBounds (65536*H) (paddedLists K ^ 2) (by positivity)
  change 65536 * H ≤ shortCodeLength K H * paddedLists K ^ 2 ∧
    shortCodeLength K H * paddedLists K ^ 2 < 65536 * H + paddedLists K ^ 2 at bound
  have hlo := bound.1.trans (Nat.mul_le_mul_right _ hl)
  have hhi := Nat.mul_le_mul_right (paddedLists K ^ 2) hu
  rw [Nat.mul_assoc] at hhi
  have hmul := Nat.mul_le_mul_left r hsq
  rw [← mul_assoc, mul_comm r 16, mul_assoc] at hmul
  refine ⟨?_, hlo, ?_, ?_⟩
  · by_contra! hz
    have he : shortCodeLength K H = 0 := by omega
    rw [he, zero_mul] at bound
    omega
  · norm_num
    omega
  · omega

-- uses: paddedBounds
theorem shortPacking {K H r : ℕ} (hK : 0 < K) (hH : K^2 ≤ H)
    (hl : shortCodeLength K H ≤ r) :
    roundQuotient (4*H) (paddedLists K) ≤ paddedLists K * (r/16) ∧
    paddedLists K * roundQuotient (4*H) (paddedLists K) ≤ 8*H := by
  obtain ⟨hk, hupp, _⟩ := paddedBounds hK
  have hq := hK.trans_le hk
  have hsq : paddedLists K ^ 2 ≤ 16 * H := by
    nlinarith [Nat.pow_le_pow_left hupp 2]
  have hlo := (ceilingBounds (65536*H) (paddedLists K ^ 2) (by positivity)).1.trans
    (Nat.mul_le_mul_right _ hl)
  have hslot := ceilingBounds (4*H) (paddedLists K) hq
  constructor
  · have hf := Nat.mul_le_mul_right (paddedLists K ^ 2) (show r ≤ 16*(r/16)+15 by omega)
    have cap : 4*H ≤ (paddedLists K * (r/16)) * paddedLists K := by
      nlinarith only [hf, hlo, hsq]
    by_contra! bad
    have he := Nat.mul_le_mul_right (paddedLists K) (Nat.succ_le_of_lt bad)
    rw [Nat.succ_mul] at he
    omega
  · have hkH : K ≤ H := by nlinarith [Nat.le_mul_self K]
    rw [mul_comm]
    omega

variable {p : CodePair} {J s P : ℕ} (G : QueryNetwork p J s P)

structure ShortBudget (K H : ℕ) : Prop where
  positive : 0 < K
  enough : K^2 ≤ H
  stages : J = 2*paddedLists K
  rows : s = paddedLists K + 1
  lower : shortCodeLength K H ≤ p.r
  upper : p.r ≤ 16256 * shortCodeLength K H
  choices : ∀ i, G.count i ≤ 2^(8*H)

-- uses: paddedBounds shortCodeBounds tokenCount
theorem tokenBudget {K H : ℕ} (b : ShortBudget G K H) :
    K ≤ J ∧ J ≤ 8*K ∧ H ≤ p.r * K^2 ∧ J ≤ 2^(8*H) ∧
    2^(8*H) ≤ G.D ^ J ∧ G.D ^ J ≤ 2^(2^54 * H) := by
  have hK := b.positive
  have hH := b.enough
  have hJ := b.stages
  have hs := b.rows
  obtain ⟨hlo, hhi, _⟩ := paddedBounds hK
  obtain ⟨_, hl, hu, hr⟩ := shortCodeBounds hK hH b.lower b.upper
  have hkh : K ≤ H := by nlinarith [Nat.le_mul_self K]
  have hj : J ≤ 2^(8*H) := by
    apply le_trans _ (show 8*H < 2^(8*H) from Nat.lt_two_pow_self).le
    omega
  let q := paddedLists K
  let f := fun x : ℕ => 14 * (p.r * (16383 * (4 * x))) * J
  have hf : Monotone f := by intro a b h; unfold f; gcongr
  have hd : G.D ^ J = 2 ^ f (s+1) := by
    rw [G.tokenCount, show 16384 = (2:ℕ)^14 by decide, ← pow_mul, ← pow_mul, ← mul_assoc (14:ℕ)]
  have f₁ := hf (show q ≤ s+1 by unfold q; omega)
  have f₂ := hf (show s+1 ≤ 3*q by unfold q; omega)
  rw [show f q = 1834896 * (p.r * paddedLists K ^ 2) by unfold f q; rw [hJ]; ring] at f₁
  rw [show f (3*q) = 5504688 * (p.r * paddedLists K ^ 2) by unfold f q; rw [hJ]; ring] at f₂
  refine ⟨by omega, by omega, hr, hj, ?_, ?_⟩
  · rw [hd]
    apply Nat.pow_le_pow_right (by decide)
    omega
  · rw [hd]
    apply Nat.pow_le_pow_right (by decide)
    norm_num at hu ⊢
    omega

attribute [local instance] QueryNetwork.vertexFinite

variable [NeZero J]

-- uses: stationCount gateCount leafCount tokenCount
theorem vertexBudget (h₂ : 2 ≤ G.D ^ J) (hj : J ≤ G.D ^ J)
    (hc : ∀ i, G.count i ≤ G.D ^ J) : Nat.card G.Vertex ≤ (G.D ^ J)^9 := by
  let B := G.D ^ J
  have hpos : 0 < B := lt_of_lt_of_le (by decide : 0 < 2) h₂
  have hd : G.D ≤ B := by
    have hD : 0 < G.D := by rw [G.tokenCount]; positivity
    simpa only [pow_one] using (Nat.pow_le_pow_right hD (NeZero.pos J))
  have pw (a : ℕ) : G.D ^ (a*J) = B ^ a := by rw [mul_comm, pow_mul]
  have hsum : (∑ i, B^3 * (G.D * G.count i)) ≤ B^6 := by
    calc
      _ ≤ ∑ _ : Fin J, B ^ 5 := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ ≤ B ^ 3 * (B * B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hd (hc i))
          _ = B ^ 5 := by ring
      _ = J * B ^ 5 := by simp
      _ ≤ B * B ^ 5 := Nat.mul_le_mul_right _ hj
      _ = B^6 := by ring
  have hstage : J * B ^ 3 ≤ B ^ 4 := by
    rw [pow_succ, mul_comm J]
    exact Nat.mul_le_mul_left _ hj
  have hdigit : J * B ^ 4 ≤ B ^ 5 := by
    rw [pow_succ, mul_comm J]
    exact Nat.mul_le_mul_left _ hj
  have hgate : J * (B ^ 3 * G.D) ≤ B ^ 5 := by
    apply le_trans _ hdigit
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
  have hn : 6 ≤ B ^ 3 := le_trans (by decide : 6 ≤ 2^3) (Nat.pow_le_pow_left h₂ 3)
  let _ : Finite G.Token := inferInstance
  let _ : Finite G.History := inferInstance
  let _ : Finite G.Digits := inferInstance
  let _ : Finite G.Station := by unfold QueryNetwork.Station; infer_instance
  let _ : Finite G.Gate := by unfold QueryNetwork.Gate; infer_instance
  let _ : Finite G.Leaf := by unfold QueryNetwork.Leaf; infer_instance
  unfold QueryNetwork.Vertex
  rw [Nat.card_sum, G.stationCount, Nat.card_sum, G.gateCount, G.leafCount,
    pow_succ G.D (3*J), pw 3, pw 4]
  calc
    _ ≤ 6 * B ^ 6 := by
      linarith only [hstage, hdigit, hsum, hgate,
        Nat.pow_le_pow_right hpos (by decide : 3 ≤ 4),
        Nat.pow_le_pow_right hpos (by decide : 4 ≤ 5),
        Nat.pow_le_pow_right hpos (by decide : 5 ≤ 6)]
    _ ≤ B ^ 3 * B ^ 6 := Nat.mul_le_mul_right _ hn
    _ = B ^ 9 := by ring

-- uses: tokenBudget vertexBudget unitSteinerSize
theorem unitSizeBudget {K H : ℕ} (b : ShortBudget G K H) (hp : p.Good) (h : G.accessible)
    {M : ℕ} (label : (G.priced h).Vertex ≃ Fin M) :
    2^H ≤ ((G.priced h).unitInput label).terminals.card ∧ M ≤ 2^(2^60 * H) := by
  let B := G.D ^ J
  obtain ⟨_, _, _, hJ, hlo, hhi⟩ := tokenBudget G b
  obtain ⟨hT, hM⟩ := G.unitSteinerSize hp h label
  have hH : 1 ≤ H := (Nat.one_le_pow 2 K b.positive).trans b.enough
  have h₂ : 2 ≤ B := le_trans (by decide : 2 ≤ 2^1)
    ((Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ 8*H)).trans hlo)
  have hV := vertexBudget G h₂ (hJ.trans hlo) (fun i => (b.choices i).trans hlo)
  constructor
  · rw [hT, mul_comm 3, pow_mul]
    apply le_trans ((Nat.pow_le_pow_right (by decide) (by omega : H ≤ 8*H)).trans hlo)
    simpa only [pow_one] using Nat.pow_le_pow_right
      (show 0 < B from lt_of_lt_of_le (by decide) h₂) (show 1 ≤ 3 by decide)
  · calc
      M ≤ 3 * Nat.card G.Vertex ^ 5 := hM
      _ ≤ B ^ 2 * (B ^ 9) ^ 5 :=
        Nat.mul_le_mul (le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_left h₂ 2))
          (Nat.pow_le_pow_left hV 5)
      _ = B ^ 47 := by ring
      _ ≤ ((2:ℕ) ^ (2^54 * H)) ^ 47 := Nat.pow_le_pow_left hhi 47
      _ ≤ 2 ^ (2^60 * H) := by
        rw [← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        norm_num
        omega

/-- After subdivision the threshold is Λ times the 32nd root of 16384^r.
Raising nonnegative costs to the 32nd power gives an exact integer comparison. -/
def SteinerGapOutput (x : GapSource) (g : DSTInput) (J r Λ : ℕ) (c C : ℝ) : Prop :=
  0 < Λ ∧ x.K ≤ J ∧ (J : ℝ) ≤ C * x.K ∧
  c * x.H / (x.K : ℝ) ^ 2 ≤ r ∧
  (2 : ℝ) ^ (c * x.H) ≤ g.terminals.card ∧ (g.M : ℝ) ≤ (2 : ℝ) ^ (C * x.H) ∧
  (gapYes x → ∃ a, spans g a ∧ a.card ≤ Λ * (J + 2)) ∧
  (¬gapYes x → ∀ a, spans g a → Λ ^ 32 * 16384 ^ r ≤ a.card ^ 32)

-- uses: tokenBudget unitSteinerGap unitSizeBudget
theorem steinerBudgetOutput {x : GapSource} (b : ShortBudget G x.K x.H)
    (hp : p.Good) (h : G.accessible) (equiv : gapYes x ↔ G.hasZero)
    {M : ℕ} (label : (G.priced h).Vertex ≃ Fin M) {C : ℝ} (hC : 2^60 ≤ C) :
    SteinerGapOutput x ((G.priced h).unitInput label) J p.r
      ((G.edgeCount+1) * G.D ^ (2*J)) 1 C := by
  obtain ⟨hJ, hJ', hr, _⟩ := tokenBudget G b
  obtain ⟨hl, hu⟩ := unitSizeBudget G b hp h label
  have gap := G.unitSteinerGap hp h label
  have hK : 0 < (x.K : ℝ) := by exact_mod_cast b.positive
  refine ⟨gap.positive, hJ, ?_, ?_, ?_, ?_,
    fun hy => gap.complete (equiv.mp hy),
    fun hn => gap.sound (fun h => hn (equiv.mpr h))⟩
  · calc
      (J : ℝ) ≤ 8 * x.K := by exact_mod_cast hJ'
      _ ≤ C * x.K := mul_le_mul_of_nonneg_right
        (le_trans (by norm_num : (8 : ℝ) ≤ 2^60) hC) hK.le
  · rw [one_mul, div_le_iff₀ (by positivity)]
    exact_mod_cast hr
  · rw [one_mul, Real.rpow_natCast]
    exact_mod_cast hl
  · change (M : ℝ) ≤ _
    calc
      _ ≤ (2 : ℝ) ^ ((2:ℕ)^60 * x.H) := by exact_mod_cast hu
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        norm_num at hC
        exact mul_le_mul_of_nonneg_right hC (by positivity)

omit [NeZero J] in
-- uses: dstSizeWindow
theorem steinerSizeRange {x : GapSource} {g : DSTInput} {J r Λ : ℕ} {c C : ℝ}
    (h : SteinerGapOutput x g J r Λ c C) (u : DSTSize) :
    (2 : ℝ) ^ (c * x.H) ≤ dstSize u g ∧ (dstSize u g : ℝ) ≤ (2 : ℝ) ^ (C * x.H) := by
  obtain ⟨_, _, _, _, hL, hU, _, _⟩ := h
  exact dstSizeWindow g u hL hU

omit [NeZero J] in
-- uses: dstTest_decides
theorem steinerIntegerTest {x : GapSource} {g : DSTInput} {J r Λ : ℕ} {c C : ℝ}
    (h : SteinerGapOutput x g J r Λ c C) (a : ArcSet g) (ha : spans g a)
    (α : ℝ) (hα : 0 ≤ α) (hsmall : α < rootFactor r / ((J : ℝ)+2))
    (alg : ∀ b, spans g b → (a.card : ℝ) ≤ α * b.card) :
    dstTest a.card Λ r = true ↔ gapYes x := by
  obtain ⟨hpos, _, _, _, _, _, hy, hn⟩ := h
  exact dstTest_decides (show UnitGap g (gapYes x) Λ J r from ⟨hpos, hy, hn⟩)
    a ha α hα hsmall alg

end SantaClaus
