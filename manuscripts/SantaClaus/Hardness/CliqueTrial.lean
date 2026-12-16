import SantaClaus.Hardness.CliqueScale

/-! The full-grouping trial with a computable prefactor and a fixed exponent. -/
noncomputable section
namespace SantaClaus.Trial
open scoped Classical

variable (B : Builder) {u v : SizeMode} {e g : ℕ → ℕ} {p : ℕ → ℝ}

def param (n : ℕ) := parameter (a := 6) B n

def timeHeight (e : ℕ → ℕ) (G : CliqueInput) :=
  height (a := 6) B e (graph G) (graph G).k

theorem param_comp : Computable (param B) := by
  exact Primrec.nat_mul.to_comp.comp (Computable.const _) (computable_natPow Computable.id 6)

theorem fixed_scale {δ : ℕ → ℕ} (he : Computable e) (hd : Computable δ)
    (hg : Computable g) (L : ℕ) :
    ∃ T : Scale CliqueInput, FPTClock T ∧
      T.Small (fun G => (cliqueBits G).length) ∧
      T.Small (fun G => δ (param B (graph G).k)) ∧
      T.Small (fun G => ((g (param B (graph G).k) : ℝ)+1) *
        (2:ℝ)^(B.C * timeHeight B e G * L)) := by
  let f k := B.C * (B.C₀ * k^6 + reserve B.C 6 k (e (param B k))) * L
  have hf : Computable f := by
    have hc := he.comp (param_comp B)
    unfold f reserve
    repeat' first
      | exact hc
      | exact Computable.const _
      | exact Computable.id
      | apply Primrec.nat_add.to_comp.comp
      | apply Primrec.nat_mul.to_comp.comp
      | apply computable_natPow
  let h (G : CliqueInput) := B.C * timeHeight B e G * L
  let D := 2*B.C*B.C₀*L
  have hh (G : CliqueInput) : h G ≤ D * roundsLog (graph G).V + f (graph G).k := by
    have ht : 0 < (graph G).k := (graph_range G).1
    unfold h D f timeHeight height budget param
    rw [Nat.div_self ht]
    exact le_of_eq (by ring)
  have h' := graph_exp D hf (hd.comp (param_comp B))
    (Primrec.nat_add.to_comp.comp (hg.comp (param_comp B)) (Computable.const 1)) hh
  simpa only [Nat.cast_add,Nat.cast_one] using h'

include B
theorem bounded (F : Family u v e g p) (he : Computable e) (hg : Computable g)
    (hp : ∃ D, ∀ b : ℕ, 0 < b → p b ≤ D) (chk : Check) : CliqueFPT := by
  obtain ⟨R⟩ := graph_read
  obtain ⟨δ,hδ,run⟩ := decide_source B R F he chk
  obtain ⟨D,hD⟩ := hp
  obtain ⟨L,hL⟩ := exists_nat_ge (1+D)
  obtain ⟨T,hT,hl,hd,hb⟩ := fixed_scale B he hδ hg L
  have hc (G : CliqueInput) :
      cost B.C (timeHeight B e G) (p (param B (graph G).k)) (g (param B (graph G).k)) ≤
      ((g (param B (graph G).k):ℝ)+1) * (2:ℝ)^(B.C * timeHeight B e G * L) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.rpow_natCast,Nat.cast_mul,Nat.cast_mul]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hL) (by positivity)
    exact add_le_add_right (hD _ (accuracy_pos B.pos (R.start G))) _
  obtain ⟨M,f,d,hf,hr⟩ := hT _ (run T hl hd (hb.mono hc))
  refine ⟨M,f,d,hf,fun G => ⟨_,hr G,?_⟩⟩
  rw [decide_eq_true_eq,graph_yes]

theorem from_effective {α : ℕ → ℝ} (he : Effective α) (ha : Approx u α)
    (chk : Check) : CliqueFPT := by
  obtain ⟨e,g,he,hg,⟨F⟩⟩ := effective he ha
  exact bounded B F he hg ⟨0,fun _ _ => le_rfl⟩ chk

theorem from_uniform {c : ℕ → ℕ} (hc : Computable c) (hg : Computable g)
    (h : AccuracyScheme u v c g p) (hp : ∃ D, ∀ b : ℕ, 0 < b → p b ≤ D)
    (chk : Check) : Collapse := by
  obtain ⟨F⟩ := scheme (e := c) h (fun _ _ => Nat.lt_two_pow_self.le)
  exact cliqueCollapse (bounded B F hc hg hp chk)

end SantaClaus.Trial
