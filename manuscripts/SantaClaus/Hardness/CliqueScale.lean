import SantaClaus.Hardness.CliqueRead

/-! From an additive logarithmic grouping budget to a computable FPT time bound. -/
noncomputable section
namespace SantaClaus.Trial

def FPTClock (T : Scale CliqueInput) : Prop :=
  ∀ y, T.Call cliqueBits y → ∃ (M : Machine) (f : ℕ → ℕ) (d : ℕ),
    Computable f ∧ ∀ G, Runs M (cliqueBits G) (y G)
      (f G.k * ((cliqueBits G).length+1:ℝ)^d)

theorem graphLog (G : CliqueInput) :
    2 ^ roundsLog (graph G).V ≤ 8*((cliqueBits G).length+1) := by
  have hv : 1 ≤ (graph G).V := le_max_left _ _
  have hv' : (graph G).V ≤ 2*((cliqueBits G).length+1) := by
    change max 1 (normal G).V ≤ _
    have := (graph_range G).2.2.2
    have := (graph_length G).1
    omega
  have hp : 1 < 2*(graph G).V := by omega
  have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hp
  have hc := Nat.clog_pos (by decide : 1 < 2) hp
  rw [roundsLog_eq]
  calc
    _ = 2 ^ (Nat.clog 2 (2*(graph G).V)).pred * 2 := by
      rw [←pow_succ,Nat.add_one, Nat.succ_pred_eq_of_pos hc]
    _ ≤ _ := by omega

theorem power_computable {f : ℕ → ℕ} (hf : Computable f) :
    Computable (fun k => 2^f k : ℕ → ℕ) := by
  have hp : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact hp.to_comp.comp (Computable.const 2) hf

theorem graph_scale (D : ℕ) {F : ℕ → ℕ} (hF : Computable F) :
    ∃ T : Scale CliqueInput, FPTClock T ∧
      T.Small (fun G => (cliqueBits G).length) ∧
      T.Small (fun G => (F (graph G).k : ℝ) * (2:ℝ)^(D*roundsLog (graph G).V)) := by
  let W (k : ℕ) := (prefixMax F (k+2) + 1) * 8^D
  have hw : Computable W :=
    Primrec.nat_mul.to_comp.comp
      (Primrec.nat_add.to_comp.comp ((computable_prefixMax hF).comp
        (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))) (Computable.const 1))
      (Computable.const _)
  have hw₁ (k : ℕ) : (1:ℝ) ≤ W k := by
    exact_mod_cast (show 1 ≤ W k from Nat.succ_le_of_lt (by unfold W; positivity))
  let T : Scale CliqueInput :=
    ⟨fun G => W G.k * ((cliqueBits G).length + 1 : ℝ)^(D+1),
      fun G => one_le_mul_of_one_le_of_one_le (hw₁ _) (one_le_pow₀ (by simp))⟩
  refine ⟨T,?_,T.self.mono ?_,T.self.mono ?_⟩
  · intro y hy
    obtain ⟨M,C,d,run⟩ := hy.time
    refine ⟨M,fun k => C * (W k)^d,(D+1)*d,Primrec.nat_mul.to_comp.comp
      (Computable.const C) (computable_natPow hw d),fun G => ?_⟩
    simpa only [T,mul_pow,pow_mul,Nat.cast_mul,Nat.cast_pow,mul_assoc] using run G
  · intro G
    have h := pow_le_pow_right₀ (by simp : 1 ≤ ((cliqueBits G).length + 1:ℝ))
      (by omega : 1 ≤ D+1)
    rw [pow_one] at h
    exact (le_add_of_nonneg_right zero_le_one).trans (h.trans
      (le_mul_of_one_le_left (by positivity) (hw₁ _)))
  · intro G
    change _ ≤ (W G.k : ℝ)*((cliqueBits G).length+1:ℝ)^(D+1)
    have hk : (graph G).k ≤ G.k+2 := (graph_range G).2.2.1
    have h' : F (graph G).k * 2^(D*roundsLog (graph G).V) ≤ W G.k *
        ((cliqueBits G).length+1)^(D+1) := by
      rw [Nat.mul_comm D,pow_mul]
      apply (Nat.mul_le_mul ((le_prefixMax F hk).trans (Nat.le_succ _))
        (Nat.pow_le_pow_left (graphLog G) D)).trans
      rw [mul_pow,←mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
    exact_mod_cast h'

theorem graph_exp (D : ℕ) {H : CliqueInput → ℕ} {F δ g : ℕ → ℕ}
    (hF : Computable F) (hd : Computable δ) (hg : Computable g)
    (hH : ∀ G, H G ≤ D*roundsLog (graph G).V + F (graph G).k) :
    ∃ T : Scale CliqueInput, FPTClock T ∧
      T.Small (fun G => (cliqueBits G).length) ∧ T.Small (fun G => δ (graph G).k) ∧
      T.Small (fun G => (g (graph G).k : ℝ) * (2:ℝ)^(H G)) := by
  have h := Primrec.nat_add.to_comp.comp hd
    (Primrec.nat_mul.to_comp.comp hg (power_computable hF))
  obtain ⟨T,hT,hl,hb⟩ := graph_scale D h
  refine ⟨T,hT,hl,hb.mono ?_,hb.mono ?_⟩
  · intro G
    exact le_trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  · intro G
    let k := (graph G).k
    let j := D*roundsLog (graph G).V
    have h' : g k * 2^H G ≤ (δ k + g k * 2^F k) * 2^j := by
      apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) (hH G))).trans
      change g k * 2^(j + F k) ≤ _
      rw [add_comm j,pow_add,←mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    exact_mod_cast h'

end SantaClaus.Trial
