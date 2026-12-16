import SantaClaus.Applications.CompressionSeeds
import Algorithms.SC.PaddedTest

/-! A single short-seed trial with shared decision coins, followed by
an exact check over the original uncompressed rows. -/
noncomputable section
namespace SantaClaus.Compression
open PrimeCompression
open scoped Classical

def Ready (r : Raw) (F : Stage) (b : ℕ) : Prop :=
  ∀ s, Padded r.k r.q r.degree s →
    StageAccurate F s.bits s.yes ∧ ∀ c, F s.bits b c ≠ none

def poll (r : Raw) (F : Stage) (b : ℕ) (seed c w : Word) : Bool :=
  decide (∃ j < r.k+1, F (r.query seed w j).bits b c = some true)

def certify (r : Raw) (w : Word) : Prop :=
  r.accepts (recover r.k r.q w)

def direct (r : Raw) : Prop :=
  ∃ i < min (2^r.budget) r.d, certify r (Nat.toBitsLE r.budget i)

def search (r : Raw) (F : Stage) (b : ℕ) (seed c : Word) : Prop :=
  certify r (walk (poll r F b seed c) r.budget)

def attempt (F : Stage) : PaddedTest := fun x b c =>
  let r := read x
  decide (r.enabled ∧ if 2^r.budget ≤ r.d then direct r
    else search r F b (c.take r.coins) (c.drop r.coins))

def tape (r : Raw) (b : ℕ) := r.coins + stageWidth b

variable {r : Raw} {F : Stage} {b : ℕ} {seed : Word}

-- uses: Raw.query_exact Raw.query_padded bitAverage_mono
theorem poll_probability (hk : 1 ≤ r.k) (hf : Ready r F b) (hl : seed.length = r.coins)
    (hs : r.lucky seed) (w : Word) :
    eventProb (stageWidth b) (fun c =>
      poll r F b seed c w ≠ exactTest (fun a : Pick r.k r.q => r.accepts a) w) ≤
      stageError b := by
  by_cases hy : possible (fun a : Pick r.k r.q => r.accepts a) w
  · obtain ⟨j,hj,hyes⟩ := (r.query_exact hs w).mpr hy
    obtain ⟨ha,ht⟩ := hf _ (r.query_padded hk hl w j hj)
    apply le_trans _ ((ha b).1 hyes)
    unfold eventProb
    apply bitAverage_mono
    intro c _
    by_cases h : F (r.query seed w j).bits b c = some false
    · rw [ite_eq_left h]
      split <;> norm_num
    have e : F (r.query seed w j).bits b c = some true := by
      rcases he : F (r.query seed w j).bits b c with _|(_|_)
      · exact (ht c he).elim
      · exact (h he).elim
      · rfl
    have hv : poll r F b seed c w = true := decide_eq_true ⟨j,hj,e⟩
    simp only [hv,exactTest,hy,decide_true,ne_eq,not_true_eq_false,ite_false,h,le_refl]
  have he (c : Word) : poll r F b seed c w = false := by
    apply decide_eq_false
    rintro ⟨j,hj,hh⟩
    have hn : ¬(r.query seed w j).yes :=
      fun hp => hy ((r.query_exact hs w).mp ⟨j,hj,hp⟩)
    exact ((hf _ (r.query_padded hk hl w j hj)).1 b).2 hn c hh
  simp only [exactTest,hy,decide_false,he,ne_eq,not_true_eq_false,eventProb,ite_false,
    bitAverage_const]
  unfold stageError
  positivity

-- uses: recovery_error eventProb_not poll_probability
theorem search_probability (hk : 1 ≤ r.k) (hf : Ready r F b) (hl : seed.length = r.coins)
    (hs : r.lucky seed) (hb : r.budget ≤ b) (hp : r.valid) :
    1/2 ≤ eventProb (stageWidth b) (search r F b seed) := by
  have hh : eventProb (stageWidth b) (fun c => ¬search r F b seed c) ≤
      (r.budget:ℝ)*stageError b :=
    recovery_error hp.2 (poll r F b seed) (poll_probability hk hf hl hs)
  rw [eventProb_not] at hh
  have hm : (r.budget:ℝ) ≤ b := by exact_mod_cast hb
  have ht : (r.budget:ℝ)*stageError b ≤ 1/2 := by
    rw [stageError,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (b:ℝ)]
  linarith

-- uses:
theorem attempt_sound {x : Word} (h : ¬(read x).valid) (c : Word) :
    attempt F x b c ≠ true := by
  intro hh
  have ht := of_decide_eq_true hh
  apply h
  refine ⟨ht.1,?_⟩
  by_cases hd : 2^(read x).budget ≤ (read x).d
  · obtain ⟨_,_,hi⟩ := (ite_eq_left hd).mp ht.2
    exact ⟨_,hi⟩
  · exact ⟨_,(ite_eq_right hd).mp ht.2⟩

-- uses: search_probability bitAverage_append bitAverage_mul bitAverage_mono eventProb_nonneg
theorem fresh_probability (hk : 1 ≤ r.k) (hf : Ready r F b)
    (hb : r.budget ≤ b) (hp : r.valid) :
    1/2 * eventProb r.coins r.lucky ≤ eventProb (tape r b)
      (fun c => search r F b (c.take r.coins) (c.drop r.coins)) := by
  unfold tape eventProb
  rw [← bitAverage_mul,bitAverage_append]
  apply bitAverage_mono
  intro seed hl
  have he (c : Word) : (seed ++ c).take r.coins = seed := by rw [← hl]; simp
  have hd (c : Word) : (seed ++ c).drop r.coins = c := by rw [← hl]; simp
  simp only [he,hd]
  by_cases hs : r.lucky seed
  · rw [ite_eq_left hs,mul_one]
    exact search_probability hk hf hl hs hb hp
  · rw [ite_eq_right hs,mul_zero]
    exact eventProb_nonneg _ (search r F b seed)

-- uses: exhaustive bitAverage_const fresh_probability Raw.lucky_probability
theorem attempt_probability {x : Word} (he : r = read x) (hf : 1 ≤ r.k → Ready r F b)
    (hb : 4 * seedBits r.budget ≤ b) (hp : r.valid) :
    1 / ((b:ℝ)+1) ≤ eventProb (tape r b) (fun c => attempt F x b c = true) := by
  simp only [attempt,← he,hp.1,true_and,decide_eq_true_eq]
  by_cases hd : 2^r.budget ≤ r.d
  · have hh : direct r := by
      rw [direct,min_eq_left hd]
      exact (exhaustive _).mpr hp.2
    simp only [hd,↓reduceIte,hh,eventProb,bitAverage_const]
    exact div_le_self (by norm_num) (by simp)
  have hk : 1 ≤ r.k := by
    by_contra! h
    have he : r.budget = 0 := by simp [Raw.budget,show r.k = 0 by omega]
    rw [he,pow_zero] at hd
    unfold Raw.d at hd
    omega
  have hm : r.budget ≤ b := by unfold seedBits at hb; omega
  simp only [hd,↓reduceIte]
  apply le_trans _ (fresh_probability hk (hf hk) hm hp)
  apply le_trans _ (mul_le_mul_of_nonneg_left (r.lucky_probability (lt_of_not_ge hd).le)
    (by norm_num : (0:ℝ) ≤ 1/2))
  rw [div_mul_div_comm,one_mul]
  have h₀ : (0:ℝ) < seedBits r.budget := by unfold seedBits; positivity
  apply one_div_le_one_div_of_le (by positivity)
  have hh : 4*(seedBits r.budget:ℝ) ≤ b := by exact_mod_cast hb
  linarith

end SantaClaus.Compression
