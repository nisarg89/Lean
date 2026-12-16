import Algorithms.SC.AdaptiveDraw

/-! Finite-deadline bounds for loops with adaptive uniform draws.

A nonnegative charge per transition and a nonnegative terminal fee allow the same
induction to bound running time and output probabilities. The argument does not
require a deterministic bound on the number of draws. -/
namespace SantaClaus
noncomputable section
open scoped ENNReal

variable {M : RandomMachine}

def afterCoins (c : Config M) (t : ℕ) (f : Config M → ℝ≥0∞) : ℝ≥0∞ :=
  coinAverage t (fun b => f ((List.ofFn b).foldl advance c))

def pendingFee (c : Config M) : ℝ≥0∞ := if c.state = none then 0 else 1

def terminalFee (f : Word → ℝ≥0∞) (c : Config M) : ℝ≥0∞ :=
  if c.state = none then f c.revOut.reverse else 0

def chargeBy (price : ℝ≥0∞) (f : Word → ℝ≥0∞) (c : Config M) (t : ℕ) : ℝ≥0∞ :=
  price * (∑ i ∈ Finset.range t, afterCoins c i pendingFee) + afterCoins c t (terminalFee f)

-- uses: coinAverage_append
theorem afterCoins_add (c : Config M) (k t : ℕ) (f : Config M → ℝ≥0∞) :
    afterCoins c (k+t) f = afterCoins c k (fun c' => afterCoins c' t f) := by
  unfold afterCoins
  rw [coinAverage_append k t (fun bs => f (bs.foldl advance c))]
  simp_rw [List.foldl_append]

-- uses: coinAverage_const
theorem afterCoins_zero (c : Config M) (f : Config M → ℝ≥0∞) :
    afterCoins c 0 f = f c := by
  unfold afterCoins
  simp only [List.ofFn_zero, List.foldl_nil, coinAverage_const]

-- uses: coinAverage_const
theorem afterCoins_step {c c' : Config M} (h : ∀ b, advance c b = c') (f : Config M → ℝ≥0∞) :
    afterCoins c 1 f = f c' := by
  unfold afterCoins
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil, h, coinAverage_const]

-- uses: coinAverage_const advance_of_halted
theorem afterCoins_halted {c : Config M} (h : c.state = none) (t : ℕ) (f : Config M → ℝ≥0∞) :
    afterCoins c t f = f c := by
  have ha (bs : Word) : bs.foldl advance c = c := by
    induction bs with
    | nil => rfl
    | cons b bs ih => rw [List.foldl_cons, advance_of_halted h, ih]
  unfold afterCoins
  simp_rw [ha,coinAverage_const]

theorem afterCoins_mono (c : Config M) (t : ℕ) {f g : Config M → ℝ≥0∞}
    (h : ∀ u, f u ≤ g u) : afterCoins c t f ≤ afterCoins c t g := by
  exact ENNReal.div_le_div_right (Finset.sum_le_sum (fun _ _ => h _)) _

-- uses: coinAverage_const afterCoins_mono
theorem afterCoins_pending (c : Config M) (t : ℕ) : afterCoins c t pendingFee ≤ 1 := by
  refine (afterCoins_mono c t (g := fun _ => 1) (fun u => ?_)).trans_eq (coinAverage_const t 1)
  unfold pendingFee
  split <;> simp

-- uses: afterCoins_zero
theorem chargeBy_zero (price : ℝ≥0∞) (f : Word → ℝ≥0∞) (c : Config M) :
    chargeBy price f c 0 = terminalFee f c := by
  simp [chargeBy, afterCoins_zero]

-- uses: afterCoins_halted
theorem chargeBy_halted (price : ℝ≥0∞) (f : Word → ℝ≥0∞) {c : Config M} (h : c.state = none)
    (t : ℕ) : chargeBy price f c t = f c.revOut.reverse := by
  simp [chargeBy, afterCoins_halted h, pendingFee, terminalFee, h]

-- uses: afterCoins_add afterCoins_mono afterCoins_halted
theorem chargeBy_mono (price : ℝ≥0∞) (f : Word → ℝ≥0∞) (c : Config M) :
    Monotone (chargeBy price f c) := by
  intro i j hij
  unfold chargeBy
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ zero_le
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) (by intros; exact zero_le)
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [afterCoins_add]
    apply afterCoins_mono
    intro u
    by_cases h : u.state = none
    · rw [afterCoins_halted h]
    · simp [terminalFee, h]

theorem afterCoins_linear (c : Config M) (k t : ℕ) (a : ℝ≥0∞)
    (f : ℕ → Config M → ℝ≥0∞) (g : Config M → ℝ≥0∞) :
    afterCoins c k (fun u => a * (∑ i ∈ Finset.range t, f i u) + g u) =
      a * (∑ i ∈ Finset.range t, afterCoins c k (f i)) + afterCoins c k g := by
  unfold afterCoins coinAverage
  simp only [ENNReal.div_eq_inv_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.range t), mul_left_comm]

-- uses: afterCoins_add afterCoins_pending afterCoins_linear
theorem chargeBy_add (price : ℝ≥0∞) (f : Word → ℝ≥0∞) (c : Config M) (k t : ℕ) :
    chargeBy price f c (k+t) ≤ price * k + afterCoins c k (fun u => chargeBy price f u t) := by
  let F := fun i (u : Config M) => afterCoins u i pendingFee
  let G := fun u : Config M => afterCoins u t (terminalFee f)
  change _ ≤ price * k + afterCoins c k (fun u => price * (∑ i ∈ Finset.range t, F i u) + G u)
  rw [afterCoins_linear]
  unfold F G chargeBy
  rw [Finset.sum_range_add, mul_add, afterCoins_add, add_assoc]
  apply add_le_add
  · refine mul_le_mul_of_nonneg_left ?_ zero_le
    refine (Finset.sum_le_card_nsmul _ _ 1 (fun i _ => afterCoins_pending _ _)).trans ?_
    simp
  · simp_rw [afterCoins_add]
    exact le_rfl

-- uses: drawRejectContribution blockSize_bounds
theorem drawAverage_fee {d : ℕ} (hd : 0 < d) (x : ℝ≥0∞) (w : ℕ → ℝ≥0∞) :
    coinAverage (Nat.clog 2 d) (fun b =>
      if d ≤ (blockIndex d b).val then x else w (blockIndex d b).val) =
    rejectProb d * x + (∑ j ∈ Finset.range d, w j) / blockSize d := by
  have hd' : d ≤ blockSize d := (blockSize_bounds hd).1
  let F := fun i : ℕ => if d ≤ i then 0 else w i
  have ha : (∑ i : Fin (blockSize d), F i.val) = ∑ i ∈ Finset.range d, w i := by
    rw [Fin.sum_univ_eq_sum_range F]
    calc
      _ = ∑ i ∈ Finset.range (d+(blockSize d-d)), F i := by rw [Nat.add_sub_of_le hd']
      _ = _ := by
        rw [Finset.sum_range_add]
        have he (i) (hi : i ∈ Finset.range d) : F i = w i := by
          simp [F, Finset.mem_range.mp hi |>.not_ge]
        rw [Finset.sum_congr rfl he]
        simp [F]
  have hf : coinAverage (Nat.clog 2 d) (fun b => F (blockIndex d b).val) =
      (∑ j ∈ Finset.range d, w j) / blockSize d := by
    unfold coinAverage
    rw [Equiv.sum_comp (blockIndex d) (fun i => F i.val), ha]
    simp [blockSize]
  rw [← drawRejectContribution, ← hf]
  unfold coinAverage
  rw [← ENNReal.add_div, ← Finset.sum_add_distrib]
  apply congrArg (· / (2:ℝ≥0∞)^Nat.clog 2 d)
  apply Finset.sum_congr rfl
  intro b _
  unfold F
  split <;> simp_all

-- uses: blockSize_bounds
theorem drawCharge_le {d : ℕ} (hd : 0 < d) (p x v : ℝ≥0∞) (w : ℕ → ℝ≥0∞)
    (hx : x ≤ v)
    (hw : p*2 + (∑ j ∈ Finset.range d, w j) / d ≤ v) :
    p + (rejectProb d * x + (∑ j ∈ Finset.range d, w j) / blockSize d) ≤ v := by
  let q := (blockSize d : ℝ≥0∞)
  let a := (d : ℝ≥0∞) / q
  let W := ∑ j ∈ Finset.range d, w j
  obtain ⟨h₁,h₂⟩ := blockSize_bounds hd
  have hq : q ≠ 0 := by
    have := hd.trans_le h₁
    unfold q
    positivity
  have hn : q ≠ ⊤ := ENNReal.natCast_ne_top _
  have ha : a ≤ 1 := (ENNReal.div_le_iff hq hn).2 (by rw [one_mul]; unfold q; exact_mod_cast h₁)
  have hl : 1 ≤ a * 2 := by
    have hn' : q ≤ (d:ℝ≥0∞) * 2 := by unfold q; exact_mod_cast (show blockSize d ≤ d*2 by omega)
    unfold a
    rw [ENNReal.div_eq_inv_mul, mul_assoc]
    exact (ENNReal.inv_mul_cancel hq hn).symm.le.trans (mul_le_mul_of_nonneg_left hn' zero_le)
  have hz : a * (W/d) = W/q := by
    unfold a
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_assoc,
      ← mul_assoc (d:ℝ≥0∞), ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]
  calc
    _ ≤ a * 2 * p + (rejectProb d * v + W/q) :=
      add_le_add (by simpa using mul_le_mul_of_nonneg_right hl (zero_le : (0:ℝ≥0∞) ≤ p))
        (add_le_add (mul_le_mul_of_nonneg_left hx zero_le) le_rfl)
    _ = rejectProb d * v + a * (p*2 + W/d) := by rw [← hz]; ring
    _ ≤ rejectProb d * v + a * v := by gcongr
    _ = v := by rw [← add_mul, show rejectProb d = 1 - a from rfl,
      tsub_add_cancel_of_le ha, one_mul]

-- uses: coinAverage_const outputBy_le_one
theorem finiteMean_mass {w : Word} (h : MeanTime M w ≠ ⊤) :
    Mass M w (fun _ => True) = 1 := by
  let A := fun t => outputBy M w (fun _ => True) t
  let B := fun t => coinMass M w t (fun c => c.state ≠ none)
  have hE (t : ℕ) : A t + B t = 1 := by
    unfold A B outputBy coinMass
    rw [← ENNReal.add_div, ← Finset.sum_add_distrib]
    refine Eq.trans ?_ (coinAverage_const t 1)
    unfold coinAverage
    apply congrArg (· / (2:ℝ≥0∞)^t)
    apply Finset.sum_congr rfl
    intro b _
    by_cases he : (execute M w (List.ofFn b)).state = none <;> simp [he]
  have hs : (⨆ t, A t) = 1 := by
    apply le_antisymm (iSup_le fun t => outputBy_le_one _ _ _ _)
    by_contra hlt
    have hpos : (1:ℝ≥0∞) - (⨆ t, A t) ≠ 0 := mt tsub_eq_zero_iff_le.mp hlt
    have hb (t : ℕ) : 1 - (⨆ t, A t) ≤ B t := by
      rw [tsub_le_iff_right, add_comm]
      exact (hE t).symm.le.trans (add_le_add (le_iSup A t) le_rfl)
    have hi := ENNReal.tsum_le_tsum hb
    rw [ENNReal.tsum_const_eq_top_of_ne_zero hpos] at hi
    exact h (top_unique hi)
  change (⨆ t, A t).toReal = _
  rw [hs, ENNReal.toReal_one]

-- uses: finiteMean_mass mass_union
theorem finiteMean_complement {w : Word} (h : MeanTime M w ≠ ⊤) (E : Word → Prop) :
    Mass M w E + Mass M w (fun y => ¬E y) = 1 := by
  rw [← mass_union M w E (fun y => ¬ E y) (fun _ he hn => hn he)]
  have he : (fun y => E y ∨ ¬ E y) = (fun _ => True) := by
    funext y
    exact propext (iff_true_intro (Classical.em _))
  rw [he]
  exact finiteMean_mass h

variable {Q K : Type} [Fintype Q] [Fintype K] (P : DrawController Q K)

-- uses: DrawController.trial coinAverage_append coinAverage_const drawAverage drawAverage_fee
theorem DrawController.after_call (q : Q) (x : K → Word) (r : Word) {d : ℕ} (hd : 0 < d)
    (f : Config P.machine → ℝ≥0∞) :
    afterCoins (P.call q x r d) (drawClock d) f =
      rejectProb d * f (P.call q x r d) +
        (∑ j ∈ Finset.range d, f (P.returned q x r d j)) / blockSize d := by
  let Y := fun j => if d ≤ j then f (P.call q x r d) else f (P.returned q x r d j)
  let Z := fun bs : Word => f (bs.foldl advance (P.call q x r d))
  rw [← drawAverage_fee hd (f (P.call q x r d)) (fun j => f (P.returned q x r d j))]
  change coinAverage (drawClock d) (fun b => Z (List.ofFn b)) =
    coinAverage (Nat.clog 2 d) (fun b => Y (blockIndex d b).val)
  rw [drawClock, coinAverage_append _ _ Z, ← drawAverage d Y]
  apply congrArg (coinAverage (Nat.clog 2 d))
  funext b
  rw [← coinAverage_const (Nat.clog 2 d + 2) (Y (drawValue b))]
  apply congrArg (coinAverage (Nat.clog 2 d + 2))
  funext pad
  unfold Z Y
  rw [P.trial q x r hd b _ (by simp)]
  split <;> rfl

/-- A certificate for one continuation. The relation R may contain infinitely many
reachable configurations. Rejected trials automatically restart at the same call. -/
inductive ChargeStep (price : ℝ≥0∞) (fee : Word → ℝ≥0∞)
    (R : Config P.machine → ℝ≥0∞ → Prop) : Config P.machine → ℝ≥0∞ → Prop where
  | done {c v} (h : c.state = none) (hv : fee c.revOut.reverse ≤ v) : ChargeStep price fee R c v
  | step {c c' v v'} (h : c.state ≠ none) (ha : ∀ b, advance c b = c') (hr : R c' v')
      (hv : price + v' ≤ v) : ChargeStep price fee R c v
  | draw {q x r d v} (hd : 0 < d) (w : ℕ → ℝ≥0∞)
      (hr : ∀ j < d, R (P.returned q x r d j) (w j))
      (hv : price * drawClock d * 2 + (∑ j ∈ Finset.range d, w j) / d ≤ v) :
      ChargeStep price fee R (P.call q x r d) v

def BoundedCharge (price : ℝ≥0∞) (fee : Word → ℝ≥0∞) (c : Config P.machine) (v : ℝ≥0∞) : Prop :=
  ∃ R, R c v ∧ ∀ u a, R u a → ChargeStep P price fee R u a

-- uses: chargeBy_mono chargeBy_halted chargeBy_zero chargeBy_add afterCoins_step DrawController.after_call drawCharge_le
theorem BoundedCharge.bound {price : ℝ≥0∞} {fee : Word → ℝ≥0∞}
    {c : Config P.machine} {v : ℝ≥0∞} (h : BoundedCharge P price fee c v) (t : ℕ) :
    chargeBy price fee c t ≤ v := by
  obtain ⟨R,hc,hR⟩ := h
  induction t generalizing c v with
  | zero =>
    rw [chargeBy_zero,terminalFee]
    cases hR c v hc with
    | done h hv => rw [ite_eq_left h]; exact hv
    | step h _ _ _ => rw [ite_eq_right h]; exact zero_le
    | @draw q x r d _ _ _ _ _ =>
      have hn : (P.call q x r d).state ≠ none := Option.some_ne_none _
      rw [ite_eq_right hn]
      exact zero_le
  | succ t ih =>
    cases hR c v hc with
    | done h hv => rw [chargeBy_halted price fee h]; exact hv
    | step _ ha hr hv =>
      rw [Nat.add_comm t 1]
      refine (chargeBy_add price fee _ 1 t).trans ?_
      rw [afterCoins_step ha, Nat.cast_one, mul_one]
      exact (add_le_add le_rfl (ih hr)).trans hv
    | @draw q x r d _ hd w hr hv =>
      have ht : t + 1 ≤ drawClock d + t := by unfold drawClock; omega
      refine (chargeBy_mono price fee _ ht).trans ((chargeBy_add _ _ _ _ _).trans ?_)
      rw [P.after_call q x r hd]
      refine le_trans ?_ (drawCharge_le hd _ _ _ w (ih hc) hv)
      exact add_le_add le_rfl (add_le_add le_rfl (ENNReal.div_le_div_right
        (Finset.sum_le_sum fun j hj => ih (hr j (Finset.mem_range.mp hj))) _))

-- uses: BoundedCharge.bound
theorem BoundedCharge.time {w : Word} {v : ℝ≥0∞}
    (h : BoundedCharge P 1 (fun _ => 0) (execute P.machine w []) v) :
    MeanTime P.machine w ≤ v := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  have ha := BoundedCharge.bound P h n
  rw [chargeBy, one_mul] at ha
  refine (Finset.sum_le_sum ?_).trans ((le_add_of_nonneg_right zero_le).trans ha)
  intro i _
  unfold coinMass afterCoins coinAverage
  apply ENNReal.div_le_div_right
  apply Finset.sum_le_sum
  intro b _
  have he : (List.ofFn b).foldl advance (execute P.machine w []) =
      execute P.machine w (List.ofFn b) := rfl
  by_cases hc : (execute P.machine w (List.ofFn b)).state = none <;> simp [pendingFee, he, hc]

open Classical in
-- uses: BoundedCharge.bound
theorem BoundedCharge.output {w : Word} {E : Word → Prop} {v : ℝ≥0∞} (hv : v ≠ ⊤)
    (h : BoundedCharge P 0 (fun y => if E y then 1 else 0) (execute P.machine w []) v) :
    Mass P.machine w E ≤ v.toReal := by
  apply ENNReal.toReal_mono hv
  apply iSup_le
  intro n
  have ha := BoundedCharge.bound P h n
  rw [chargeBy, zero_mul, zero_add] at ha
  refine le_trans ?_ ha
  unfold coinMass afterCoins coinAverage
  apply ENNReal.div_le_div_right
  apply Finset.sum_le_sum
  intro b _
  have he : (List.ofFn b).foldl advance (execute P.machine w []) =
      execute P.machine w (List.ofFn b) := rfl
  by_cases hc : (execute P.machine w (List.ofFn b)).state = none <;> simp [terminalFee, he, hc]

end
end SantaClaus
