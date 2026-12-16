import SantaClaus.Gap.Realization
import SantaClaus.Gap.Traces
import SantaClaus.Gap.Completeness

/-! The allocation gap for a numbered query network. -/
noncomputable section
namespace SantaClaus.QueryNetwork
variable {p : CodePair} {J s P : ℕ} (G : QueryNetwork p J s P) [NeZero J]

def factor (_ : QueryNetwork p J s P) : ℕ := 16384 ^ (p.r / (128*J))

-- uses: tokenCount
theorem largeD (hr : 1024 * J ≤ p.r) : 1 < G.D := by
  rw [G.tokenCount]
  have hj : 0 < J := NeZero.pos J
  have hp : 0 < p.r := by omega
  exact one_lt_pow₀ (by decide) (by positivity)

private theorem amplification (hr : 1024 * J ≤ p.r) :
    (16384 : ℝ) ^ (-(p.r : ℝ) / 32) + (16384 : ℝ) ^ (-(2 : ℝ) * p.r) * J <
      ((G.factor : ℝ)⁻¹) ^ (3*J) := by
  let n := p.r / (128*J)
  have hj : 0 < J := NeZero.pos J
  have hn : 1 ≤ n := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  have hnj : 128 * (J*n) ≤ p.r := by
    rw [← mul_assoc, mul_comm]
    exact Nat.div_mul_le_self _ _
  have hnj' : 128 * ((J : ℝ)*n) ≤ p.r := by exact_mod_cast hnj
  let q : ℝ := 16384
  have hq : 1 ≤ q := by norm_num [q]
  have hw : 1 + (J : ℝ) < q ^ (J*n) := by
    have hh := one_add_mul_le_pow (show (-2:ℝ) ≤ 16383 by norm_num) J
    have hj' : (0:ℝ) < J := by exact_mod_cast hj
    refine lt_of_lt_of_le ?_ (pow_le_pow_right₀ hq (Nat.le_mul_of_pos_right J hn))
    rw [show q = 1 + 16383 by norm_num [q]]
    linarith
  let e := -(↑(4*(J*n) : ℕ) : ℝ)
  have he : q ^ (-(p.r : ℝ)/32) ≤ q ^ e := by
    apply Real.rpow_le_rpow_of_exponent_le hq
    dsimp [e]
    push_cast
    linarith
  have he' : q ^ (-(2 : ℝ)*p.r) ≤ q ^ e := by
    apply Real.rpow_le_rpow_of_exponent_le hq
    dsimp [e]
    push_cast
    linarith
  apply lt_of_le_of_lt (add_le_add he (mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg J)))
  have hq' : 0 < q := by norm_num [q]
  have ha : (G.factor : ℝ) = q ^ n := by simp [factor, n, q]
  rw [ha, inv_pow, ← pow_mul]
  calc
    q ^ e + q ^ e * (J : ℝ) = q ^ e * (1 + J) := by ring
    _ < q ^ e * q ^ (J*n) := mul_lt_mul_of_pos_left hw (by positivity)
    _ = (q ^ (n*(3*J)))⁻¹ := by
      dsimp [e]
      rw [Real.rpow_neg hq'.le, Real.rpow_natCast, show 4*(J*n) = n*(3*J)+J*n by ring, pow_add]
      field_simp

omit [NeZero J] in
private theorem factor_dvd : G.factor ∣ G.D := by
  rw [G.tokenCount, factor]
  exact pow_dvd_pow _ ((Nat.div_le_self _ _).trans (Nat.le_mul_of_pos_right _ (by positivity)))

private theorem routeImpossible (hp : p.Good) (hr : 1024 * J ≤ p.r) (hn : NoSelection G)
    (B : ℕ) (hb : 0 < B) (hu : B ≤ G.D) (eq : G.D = G.factor * B)
    (R : G.Vertex → G.Vertex → Prop) (ht : G.Route R B) : False := by
  obtain ⟨hchoice,hfinal,hterm⟩ := G.routeCounts _ _ ht
  have h := G.graphBound hp hn R ht.1
  rw [hterm,hfinal,Nat.cast_pow,Nat.cast_pow] at h
  have hd : 0 < G.D := lt_trans Nat.zero_lt_one (G.largeD hr)
  have ha : (B : ℝ) / G.D = (G.factor : ℝ)⁻¹ := by
    rw [eq,Nat.cast_mul]
    have : 0 < G.factor := by unfold factor; positivity
    field_simp
  have cs : (∑ i : Fin J, ((G.reached R (3*i.val+2)).ncard : ℝ) /
      (G.D : ℝ) ^ (2*i.val+1)) ≤ (J : ℝ) := by
    apply le_trans (b := ∑ _i : Fin J, (1:ℝ))
    · refine Finset.sum_le_sum fun i _ => ?_
      rw [hchoice i, Nat.cast_pow]
      exact div_le_one_of_le₀ (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr hu) _) (by positivity)
    · simp
  apply (G.amplification hr).not_ge
  rw [← ha, div_pow]
  apply h.trans
  apply add_le_add _ (mul_le_mul_of_nonneg_left cs (by positivity))
  rw [mul_div_assoc]
  exact mul_le_of_le_one_right (by positivity)
    (div_le_one_of_le₀ (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hu) _) (by positivity))

-- uses: graphBound QueryNetwork.routeCounts tableRegular tableSeparated networkFeasible_iff networkUpper networkRestricted truthfulRoute
theorem allocationGap (e : G.Numbering) (hp : p.Good) (hr : 1024 * J ≤ p.r) :
    let N := G.table e (G.largeD hr)
    let I := N.instanceSC
    Restricted I ∧ G.D ^ (4*J) ≤ I.n ∧ I.n ≤ I.m ∧ I.m ≤ 2 * I.n ∧
      1 ≤ G.factor ∧ G.factor ≤ I.n ∧
      (¬NoSelection G → opt I = 1) ∧
      (NoSelection G → opt I < 1 / (G.factor : ℚ)) := by
  classical
  intro N I
  let _ : Finite G.Station := Finite.of_equiv _ e.ord.symm
  let _ : Finite G.Gate := Finite.of_equiv _ e.gate.symm
  let _ : Finite G.Leaf := by
    let _ : Finite G.Digits := inferInstance
    infer_instance
  have hs := (Nat.card_congr e.ord).trans (Nat.card_fin _)
  have hg := (Nat.card_congr e.gate).trans (Nat.card_fin _)
  have hm := (Nat.card_congr e.good).trans (Nat.card_fin _)
  unfold Vertex at hm
  rw [Nat.card_sum, hs, Nat.card_sum, hg, G.leafCount] at hm
  have hl : G.D ^ (4*J) ≤ I.n := by
    rw [G.gateCount] at hg
    change G.D ^ (4*J) ≤ e.N + e.O
    omega
  have hd : 1 < G.D := G.largeD hr
  have hj : 0 < J := NeZero.pos J
  have hd' : 0 < G.D := by omega
  have hle : G.D ≤ I.n :=
    (le_self_pow₀ hd.le (by positivity : 4*J ≠ 0)).trans hl
  have hn : I.m = I.n + G.D ^ (3*J) := by
    change e.M+1 = e.N + e.O + G.D ^ (3*J)
    omega
  have hm' : I.m ≤ 2 * I.n := by
    have hc := (pow_le_pow_right₀ hd.le (show 3*J ≤ 4*J by omega)).trans hl
    omega
  have hres := G.tableSeparated e hd
  have ha : 0 < G.factor := by unfold factor; positivity
  refine ⟨networkRestricted N hres hm' hle ?_,hl,by omega,hm',ha,
    (Nat.le_of_dvd hd' G.factor_dvd).trans hle,?_,?_⟩
  · change ∃ k : ℕ, G.D = 2 ^ k
    rw [G.tokenCount]
    refine ⟨14 * (p.r * (16383 * (4 * (s+1)))), ?_⟩
    rw [pow_mul (2 : ℕ)]
    rfl
  · intro hy
    obtain ⟨x,hx⟩ := not_forall.mp hy
    obtain ⟨R,ht,-⟩ := G.truthfulRoute hp x (not_not.mp hx)
    apply le_antisymm (networkUpper N)
    apply (networkFeasible_iff N hres zero_lt_one le_rfl).mp
    have h := (G.tableRegular e hd _ hd' le_rfl).mpr ⟨R, ht⟩
    rwa [div_self (by positivity : (G.D : ℚ) ≠ 0)] at h
  · intro hn'
    obtain ⟨B,hB⟩ := G.factor_dvd
    have hb : 0 < B := Nat.pos_of_ne_zero (fun hz => by rw [hz,mul_zero] at hB; omega)
    have hu : B ≤ G.D := by rw [hB]; exact Nat.le_mul_of_pos_left _ ha
    have heq : 1 / (G.factor : ℚ) = B / (G.D : ℚ) := by
      rw [hB,Nat.cast_mul]
      field_simp
    rw [heq]
    apply lt_of_not_ge
    intro h
    obtain ⟨R,ht⟩ := (G.tableRegular e hd B hb hu).mp
      ((networkFeasible_iff N hres (by positivity)
        (div_le_one_of_le₀ (Nat.cast_le.mpr hu) (by positivity))).mpr h)
    exact G.routeImpossible hp hr hn' B hb hu hB R ht

end SantaClaus.QueryNetwork
