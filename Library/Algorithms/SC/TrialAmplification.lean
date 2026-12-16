import Algorithms.SC.TapeSampling
import Algorithms.SC.TapeSimulation
import Algorithms.SC.RandomDeadline

/-! Repeat bounded trials, distinguishing successful, failed, and timed-out batches. -/
namespace SantaClaus
noncomputable section
open scoped ENNReal

def vote (M : RandomMachine) (x : Word) (check : Word → Bool) (coins : Word) : Option Bool :=
  let c := execute M x coins
  if c.state = none then some (check c.revOut.reverse) else none

def combineVote (a b : Option Bool) :=
  if a = some true ∨ b = some true then some true
  else if a = some false ∧ b = some false then some false else none

def repeatTape (k : ℕ) (f : Word → Option Bool) : ℕ → Word → Option Bool
  | 0,_ => some false
  | r+1,w => combineVote (f (w.take k)) (repeatTape k f r (w.drop k))

def eventProb (k : ℕ) (P : Word → Prop) : ℝ := by
  classical
  exact bitAverage k (fun w => if P w then 1 else 0)

variable {M : RandomMachine} {x : Word} {check : Word → Bool} {p : ℝ}

theorem bitAverage_const (n : ℕ) (u : ℝ) : bitAverage n (fun _ => u) = u := by
  rw [bitAverage,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem bitAverage_add (n : ℕ) (f g : Word → ℝ) :
    bitAverage n (fun w => f w + g w) = bitAverage n f + bitAverage n g := by
  rw [bitAverage,bitAverage,bitAverage,Finset.sum_add_distrib,add_div]

theorem bitAverage_mul (n : ℕ) (u : ℝ) (f : Word → ℝ) :
    bitAverage n (fun w => u * f w) = u * bitAverage n f := by
  rw [bitAverage,bitAverage,← Finset.mul_sum,mul_div_assoc]

theorem bitAverage_mono (n : ℕ) {f g : Word → ℝ} (h : ∀ w, w.length = n → f w ≤ g w) :
    bitAverage n f ≤ bitAverage n g := by
  unfold bitAverage
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun b _ => h _ (List.length_ofFn (f:=b))

theorem eventProb_nonneg (k : ℕ) (P : Word → Prop) : 0 ≤ eventProb k P := by
  unfold eventProb bitAverage
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun b _ => by by_cases h : P (List.ofFn b) <;> simp [h]

theorem eventProb_coin (k : ℕ) (M : RandomMachine) (x : Word) (P : Config M → Prop) :
    eventProb k (fun w => P (execute M x w)) = (coinMass M x k P).toReal := by
  unfold eventProb bitAverage coinMass
  rw [ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_ofNat,
    ENNReal.toReal_sum (fun i _ => by split <;> simp)]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  split <;> simp_all

-- uses: bitAverage_const bitAverage_add
theorem eventProb_not (n : ℕ) (P : Word → Prop) :
    eventProb n (fun w => ¬ P w) = 1 - eventProb n P := by
  classical
  rw [eq_sub_iff_add_eq]
  unfold eventProb
  rw [← bitAverage_add]
  conv_rhs => rw [← bitAverage_const n 1]
  apply congrArg (bitAverage n)
  funext w
  by_cases h : P w <;> simp [h]

-- uses: bitAverage_mono bitAverage_add
theorem unionProb_le (n : ℕ) {P Q R : Word → Prop} (h : ∀ w, R w → P w ∨ Q w) :
    eventProb n R ≤ eventProb n P + eventProb n Q := by
  classical
  unfold eventProb
  rw [← bitAverage_add]
  apply bitAverage_mono
  intro w _
  by_cases hr : R w
  · rcases h w hr with hp | hq
    · by_cases hq : Q w <;> simp [hr,hp,hq]
    · by_cases hp : P w <;> simp [hr,hp,hq]
  · by_cases hp : P w <;> by_cases hq : Q w <;> simp [hr,hp,hq]

-- uses: bitAverage_append bitAverage_mul
theorem splitProb (k r : ℕ) (P Q : Word → Prop) :
    eventProb (k+r) (fun w => P (w.take k) ∧ Q (w.drop k)) = eventProb k P * eventProb r Q := by
  classical
  unfold eventProb
  rw [bitAverage_append,mul_comm,← bitAverage_mul]
  unfold bitAverage
  apply congrArg (· / (2:ℝ)^k)
  apply Finset.sum_congr rfl
  intro b _
  have ht (c : Fin r → Bool) : (List.ofFn b ++ List.ofFn c).take k = List.ofFn b := by
    simp
  have hd (c : Fin r → Bool) : (List.ofFn b ++ List.ofFn c).drop k = List.ofFn c := by
    simp
  by_cases h : P (List.ofFn b) <;> simp [ht,hd,h]

-- uses: splitProb
theorem allVotes (k r : ℕ) (f : Word → Option Bool) :
    eventProb (r*k) (fun w => repeatTape k f r w = some false) =
      eventProb k (fun w => f w = some false)^r ∧
    eventProb (r*k) (fun w => repeatTape k f r w ≠ some true) =
      eventProb k (fun w => f w ≠ some true)^r := by
  have hf (a b : Option Bool) :
      combineVote a b = some false ↔ a = some false ∧ b = some false := by
    rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> decide
  have ht (a b : Option Bool) :
      combineVote a b ≠ some true ↔ a ≠ some true ∧ b ≠ some true := by
    rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> decide
  induction r with
  | zero => simp [eventProb,repeatTape,bitAverage_const]
  | succ r ih =>
    rw [Nat.succ_mul,Nat.add_comm]
    simp only [repeatTape,hf,ht]
    constructor
    · rw [splitProb k (r*k) (fun w => f w = some false)
        (fun w => repeatTape k f r w = some false),ih.1,pow_succ']
    · rw [splitProb k (r*k) (fun w => f w ≠ some true)
        (fun w => repeatTape k f r w ≠ some true),ih.2,pow_succ']

-- uses: halted_of_mass_one
theorem noFalsePositive (h : Mass M x (fun w => check w = false) = 1) (k r : ℕ) (w : Word) :
    repeatTape k (vote M x check) r w ≠ some true := by
  induction r generalizing w with
  | zero => simp [repeatTape]
  | succ r ih =>
    have he (b : Word) : vote M x check b ≠ some true := by
      rw [vote]
      split
      · rename_i hh
        simp [halted_of_mass_one h b hh]
      · simp
    simp [repeatTape,combineVote,he,ih]

-- uses: allVotes eventProb_nonneg eventProb_coin outputBy_le_mass finiteMean_complement
theorem earlyFailure (ht : MeanTime M x ≠ ⊤)
    (h : p ≤ Mass M x (fun w => check w = true)) (k r : ℕ) :
    eventProb (r*k) (fun w => repeatTape k (vote M x check) r w = some false) ≤ (1-p)^r := by
  let P := fun w => check w = true
  have he : eventProb k (fun w => vote M x check w = some false) =
      (outputBy M x (fun w => ¬P w) k).toReal := by
    rw [outputBy,← eventProb_coin]
    congr 1
    funext w
    by_cases hh : (execute M x w).state = none <;> simp [P,vote,hh]
  rw [(allVotes k r _).1]
  apply pow_le_pow_left₀ (eventProb_nonneg ..) _ r
  rw [he]
  have hm : p ≤ Mass M x P := h
  linarith only [hm,finiteMean_complement ht P,outputBy_le_mass M x (fun y => ¬P y) k]

-- uses: allVotes eventProb_nonneg eventProb_not eventProb_coin truncated_success
theorem fixedFailure {T : ℝ} (hT : 0 ≤ T) (h : MeanTime M x ≤ ENNReal.ofReal T)
    (hp : 2*p ≤ Mass M x (fun w => check w = true)) {k : ℕ} (hk : 0 < k)
    (hc : T ≤ (k : ℝ)*p) (r : ℕ) :
    eventProb (r*k) (fun w => repeatTape k (vote M x check) r w ≠ some true) ≤ (1-p)^r := by
  let P := fun w => check w = true
  have he : eventProb k (fun w => vote M x check w = some true) = (outputBy M x P k).toReal := by
    rw [outputBy,← eventProb_coin]
    congr 1
    funext w
    by_cases hh : (execute M x w).state = none <;> simp [P,vote,hh]
  rw [(allVotes k r _).2]
  apply pow_le_pow_left₀ (eventProb_nonneg ..) _ r
  rw [eventProb_not k (fun w => vote M x check w = some true),he]
  exact sub_le_sub_left (truncated_success (P:=P) hT hk h hc hp) 1

-- uses: splitProb unionProb_le eventProb_coin meanTime_markov
theorem timeoutBound {T : ℝ} (hT : 0 ≤ T) (h : MeanTime M x ≤ ENNReal.ofReal T)
    (check : Word → Bool) (k r : ℕ) :
    (k : ℝ) * eventProb (r*k) (fun w => repeatTape k (vote M x check) r w = none) ≤ r*T := by
  let F := vote M x check
  have he : eventProb k (fun w => F w = none) = (survival M x k).toReal := by
    rw [survival,← eventProb_coin]
    congr 1
    funext w
    simp [F,vote]
  have hstep := meanTime_markov hT h k
  rw [← he] at hstep
  induction r with
  | zero => simp [repeatTape,eventProb,bitAverage_const]
  | succ r ih =>
    let P := fun w => repeatTape k F r w = none
    have hu := unionProb_le (k+r*k) (P:=fun w => F (w.take k) = none)
      (Q:=fun w => P (w.drop k)) (R:=fun w => repeatTape k F (r+1) w = none) (by
        intro w hh
        rw [repeatTape] at hh
        unfold P
        rcases hf : F (w.take k) with _|(_|_) <;>
          rcases hg : repeatTape k F r (w.drop k) with _|(_|_) <;> simp [hf,hg,combineVote] at *)
    have hu1 := splitProb k (r*k) (fun w => F w = none) (fun _ => True)
    have hu2 := splitProb k (r*k) (fun _ => True) P
    have htrue (n : ℕ) : eventProb n (fun _ => True) = 1 := by simp [eventProb,bitAverage_const]
    simp only [and_true,true_and,htrue,mul_one,one_mul] at hu1 hu2
    rw [hu1,hu2] at hu
    rw [Nat.succ_mul,Nat.add_comm]
    refine le_trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)) ?_
    rw [mul_add,Nat.cast_succ,add_mul,one_mul,add_comm (↑r*T)]
    exact add_le_add hstep ih

theorem amplify_inverse {a : ℕ} (ha : 0 < a) (m : ℕ) :
    (1 - 1 / (a : ℝ))^(a*m) ≤ 1 / ((m : ℝ) + 1) := by
  have ha' : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have hp : 0 ≤ 1 - 1 / (a : ℝ) := sub_nonneg.mpr (by
    simpa using one_div_le_one_div_of_le (show (0:ℝ) < 1 by norm_num) ha')
  have hq : 0 < (a : ℝ) := by positivity
  have hm : (m : ℝ) + 1 ≤ (1 + 1 / (a : ℝ))^(a*m) := by
    have hh := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (a : ℝ) by
      linarith [show (0:ℝ) < 1 / (a : ℝ) by positivity]) (a*m)
    refine le_trans (le_of_eq ?_) hh
    push_cast
    field_simp
    ring
  rw [le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left hm (pow_nonneg hp _))
  rw [← mul_pow]
  apply pow_le_one₀ (mul_nonneg hp (by positivity))
  nlinarith [sq_nonneg (1 / (a : ℝ))]

end
end SantaClaus
