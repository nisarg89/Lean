import SantaClaus.Algorithm.ExchangePadding

/-! A uniform polynomial in n^h times the instance length has the required
deadline, including the bit costs of both transformations. -/
noncomputable section
namespace SantaClaus

def exchangeWeight (s : ExchangeInput) : ℕ := s.I.n^s.h * (bits s.I + 1) - 1

theorem exchangeWeight_exact (s : ExchangeInput) :
    (exchangeWeight s + 1 : ℝ) = (s.I.n : ℝ)^s.h * (bits s.I + 1 : ℝ) := by
  have hn := s.hn
  have he : 1 ≤ s.I.n^s.h * (bits s.I+1) := Nat.succ_le_of_lt (by positivity)
  exact_mod_cast (Nat.sub_add_cancel he : exchangeWeight s + 1 = _)

theorem exchangeStage_bound (s : ExchangeInput) (C d : ℕ) :
    6*((C : ℝ) * ((exchangeBits s).length + 1 : ℝ)^d) +
      3*(exchangeBits s).length + 32*(2 : ℝ)^(exchangeExponent s.I.n s.h) + 20 ≤
      ((6*C*129^d + 439 : ℕ) : ℝ) * (exchangeWeight s + 1 : ℝ)^(2*d+4) := by
  let w : ℝ := exchangeWeight s + 1
  have hw : 1 ≤ w := by simp [w]
  have hn : (1 : ℝ) ≤ s.I.n := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) s.hn)
  have hb : (bits s.I + 1 : ℝ) ≤ w := by
    rw [show w = _ from exchangeWeight_exact s]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hn)
  have hx : ((exchangeBits s).length : ℝ) ≤ 128 * w^2 := by
    exact le_trans (b := 128 * (bits s.I + 1 : ℝ)^2)
      (by exact_mod_cast exchange_length_bound s)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) (by norm_num))
  have hx' : ((exchangeBits s).length : ℝ) + 1 ≤ 129*w^2 := by
    linarith [show 1 ≤ w^2 from one_le_pow₀ hw]
  have hy : (2 : ℝ)^exchangeExponent s.I.n s.h ≤ w^4 := by
    calc
      _ ≤ (s.I.n : ℝ)^(4*s.h) := by exact_mod_cast (exchange_pad_range s).2
      _ = ((s.I.n : ℝ)^s.h)^4 := by rw [mul_comm,pow_mul]
      _ ≤ _ := by
        rw [show w = _ from exchangeWeight_exact s]
        exact pow_le_pow_left₀ (by positivity)
          (le_mul_of_one_le_right (by positivity) (by simp)) _
  have hpow : (((exchangeBits s).length : ℝ)+1)^d ≤ 129^d * w^(2*d+4) := by
    apply le_trans (pow_le_pow_left₀ (by positivity) hx' d)
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by omega)) (by positivity)
  have hfix : 6*((C : ℝ) * (((exchangeBits s).length : ℝ)+1)^d) ≤
      6 * (C : ℝ)*129^d*w^(2*d+4) := by
    rw [← mul_assoc,mul_assoc (6*(C : ℝ))]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have h₂ := pow_le_pow_right₀ hw (show 2 ≤ 2*d+4 by omega)
  have h₄ := pow_le_pow_right₀ hw (show 4 ≤ 2*d+4 by omega)
  change _ ≤ _ * w^(2*d+4)
  push_cast
  linarith [show 1 ≤ w^(2*d+4) from one_le_pow₀ hw]

theorem exchange_expansion :
    ∃ (M : Machine) (C d : ℕ), ∀ s : ExchangeInput,
      Runs M (exchangeBits s) (exchangeExpanded s)
        ((C : ℝ) * (exchangeWeight s + 1 : ℝ)^d) := by
  obtain ⟨M,C,d,hM⟩ := exchangeStage_runs
  obtain ⟨N,D,e,hN⟩ := runs_of_fp exchangeTrim_fp
  let c := 6*C*129^d + 439
  let j := 2*d+4
  refine ⟨compose M N,2*c+1+D*(c+1)^e,j+j*e, fun s => ?_⟩
  have h := (hM s).mono (exchangeStage_bound s C d)
  rw [← exchangeTrim_exact]
  exact (h.comp (hN _)).mono (composedTimeBound c D _ _ j e h.length_le)

theorem exchange_deadline (s : ExchangeInput) (C d : ℕ) :
    (C : ℝ) * (exchangeWeight s + 1 : ℝ)^d ≤
      ((max C d : ℕ) : ℝ) * (s.I.n : ℝ)^(max C d * s.h) * (bits s.I + 1 : ℝ)^d := by
  have hn : (1 : ℝ) ≤ s.I.n := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) s.hn)
  rw [exchangeWeight_exact,mul_pow,← pow_mul,mul_comm s.h d,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    (by positivity)
  · exact_mod_cast le_max_left C d
  · exact pow_le_pow_right₀ hn (Nat.mul_le_mul_right _ (le_max_right _ _))

theorem exchange_continuation (P : ExchangeInput → Prop) (post : ExchangeInput → Word → Prop)
    (step : Poly (fun s : {s // P s} => exchangeExpanded s) (fun s => post s)) :
    ∃ (M : Machine) (C d : ℕ), ∀ s : ExchangeInput, P s →
      ∃ w, Runs M (exchangeBits s) w
        ((C : ℝ) * (s.I.n : ℝ)^(C * s.h) * (bits s.I + 1 : ℝ)^d) ∧ post s w := by
  obtain ⟨M,C,d,hM⟩ := exchange_expansion
  obtain ⟨N,D,e,hN⟩ := step
  let c := 2*C+1+D*(C+1)^e
  let j := d+d*e
  refine ⟨compose M N,max c j,j, fun s hs => ?_⟩
  obtain ⟨w,hw,hp⟩ := hN ⟨s,hs⟩
  exact ⟨w, ((hM s).comp hw).mono ((composedTimeBound C D _ _ d e (hM s).length_le).trans
    (exchange_deadline s c j)), hp⟩

end SantaClaus
