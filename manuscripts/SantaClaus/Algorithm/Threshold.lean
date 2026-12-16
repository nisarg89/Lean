import SantaClaus.Appendix.GridSearch

/-! Dyadic normalization for Algorithm 1, including zero optimum and failed trials. -/
noncomputable section
namespace SantaClaus

/-- The schedule runs from the reciprocal of a polynomial-bit power of two to that power. -/
def trialPrice (I : Inst) (j : ℕ) : ℚ :=
  (2 : ℚ)^j / 2^Capped.rounds (bits I)

theorem trialPrice_pos (I : Inst) (j : ℕ) : 0 < trialPrice I j := by
  unfold trialPrice
  positivity

theorem trialPrice_cover (I : Inst) (h : 0 < opt I) :
    ∃ j < 2 * Capped.rounds (bits I), trialPrice I j ≤ opt I ∧
      opt I < 2 * trialPrice I j := by
  obtain ⟨k, hk, he⟩ := Capped.target_integer I
  let r := Capped.rounds (bits I)
  have hd : (1 : ℚ) ≤ Capped.denominator I := by
    exact_mod_cast Capped.denominator_pos I
  have hd' : (Capped.denominator I : ℚ) ≤ 2^r := by
    exact_mod_cast Capped.denominator_rounds I
  have hk₀ : 0 < k := by
    by_contra! h'
    rw [he, Nat.eq_zero_of_le_zero h', Nat.cast_zero, zero_div] at h
    exact lt_irrefl _ h
  have hk₁ : (1 : ℚ) ≤ k := by exact_mod_cast hk₀
  have hk' : (k : ℚ) < 2^r := by exact_mod_cast hk
  have hlo : trialPrice I 0 ≤ opt I := by
    rw [trialPrice, pow_zero, he]
    exact div_le_div₀ (by positivity) hk₁ (by linarith) hd'
  have hup : opt I < trialPrice I (2 * r) := by
    rw [trialPrice, two_mul, pow_add, he]
    change _ < (2 : ℚ)^r * 2^r / 2^r
    rw [mul_div_cancel_right₀ _ (by positivity)]
    exact lt_of_le_of_lt (div_le_self (by positivity) hd) hk'
  have hex : ∃ j, opt I < trialPrice I j := ⟨_, hup⟩
  have hb : Nat.find hex ≤ 2 * r := Nat.find_min' hex hup
  have hs := Nat.find_spec hex
  have hn : Nat.find hex ≠ 0 := fun e => hlo.not_gt (e ▸ hs)
  let j := Nat.find hex - 1
  have hj : j + 1 = Nat.find hex := by unfold j; omega
  refine ⟨j, show j < 2 * r by omega, le_of_not_gt (Nat.find_min hex (show j < Nat.find hex by omega)), ?_⟩
  rw [← hj] at hs
  simpa only [trialPrice, pow_succ', mul_div_assoc] using hs

def normalizedInstance (I : Inst) (T : ℚ) (h : 0 < T) : Inst where
  n := I.n
  m := I.m
  hn := I.hn
  v i g := I.v i g / T
  nonneg i g := div_nonneg (I.nonneg i g) h.le

theorem normalized_util (I : Inst) {T : ℚ} (h : 0 < T) (a : Alloc I) (i : Fin I.n) :
    util (normalizedInstance I T h) a i = util I a i / T := by
  unfold util
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun g _ => ?_
  change (if a g = some i then I.v i g / T else 0) = _
  split <;> simp

theorem score_nonnegative (I : Inst) (a : Alloc I) : 0 ≤ score I a := by
  refine (Finset.le_inf'_iff _ _).2 fun i _ => Finset.sum_nonneg fun g _ => ?_
  split
  · exact I.nonneg i g
  · exact le_rfl

theorem normalized_score (I : Inst) {T : ℚ} (h : 0 < T) (a : Alloc I) :
    score (normalizedInstance I T h) a = score I a / T := by
  let J := normalizedInstance I T h
  obtain ⟨i, -, he⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
    ⟨⟨0, I.hn⟩, Finset.mem_univ _⟩ (util I a)
  change score I a = util I a i at he
  apply le_antisymm
  · rw [he, ← normalized_util I h]
    exact Finset.inf'_le (util J a) (Finset.mem_univ i)
  · refine (Finset.le_inf'_iff _ _).2 fun j _ => ?_
    refine le_trans ?_ (normalized_util I h a j).symm.le
    exact div_le_div_of_nonneg_right (Finset.inf'_le (util I a) (Finset.mem_univ j)) h.le

theorem normalized_opt (I : Inst) {T : ℚ} (h : 0 < T) :
    opt (normalizedInstance I T h) = opt I / T := by
  let J := normalizedInstance I T h
  obtain ⟨a, -, he⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    ⟨fun _ => none, Finset.mem_univ _⟩ (score I)
  change opt I = score I a at he
  apply le_antisymm
  · refine (Finset.sup'_le_iff _ _).2 fun b _ => ?_
    refine le_trans (normalized_score I h b).le ?_
    exact div_le_div_of_nonneg_right (Finset.le_sup' (score I) (Finset.mem_univ b)) h.le
  · rw [he, ← normalized_score I h]
    exact Finset.le_sup' (score J) (Finset.mem_univ a)

theorem trial_selection (I : Inst) (G : ℚ) (hG : 0 < G)
    (a : ℕ → Alloc I) (best : Alloc I)
    (hbest : ∀ j < 2 * Capped.rounds (bits I), score I (a j) ≤ score I best)
    (h : ∀ j < 2 * Capped.rounds (bits I),
      let J := normalizedInstance I (trialPrice I j) (trialPrice_pos I j)
      1 ≤ opt J → 1 / G ≤ score J (a j)) :
    opt I ≤ 2 * G * score I best := by
  rcases le_or_gt (opt I) 0 with hzero | hpos
  · exact hzero.trans (mul_nonneg (by positivity) (score_nonnegative I best))
  obtain ⟨j, hj, hlo, hhi⟩ := trialPrice_cover I hpos
  have hp := trialPrice_pos I j
  have hnormal : 1 ≤ opt (normalizedInstance I (trialPrice I j) hp) := by
    rw [normalized_opt]
    exact (one_le_div hp).2 hlo
  have hgood := (h j hj hnormal).trans (normalized_score I hp (a j)).le
  have hraw := (div_le_div_iff₀ hG hp).1 hgood
  have hbest' := mul_le_mul_of_nonneg_right (hbest j hj) hG.le
  linarith

end SantaClaus
