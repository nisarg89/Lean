import Algorithms.SC.Rejection

/-! Uniform sampling in a finite-state, three-stack machine.

The input is the binary expansion of d - 1, most significant bit first. A trial
consumes one fresh coin per threshold bit. The control retains the comparison of
the two prefixes. A reverse pass restores the input and emits the canonical
little-endian output exactly on acceptance. On rejection the initial state and
all stacks are restored, so a new trial has the same law. -/
noncomputable section
namespace SantaClaus
open scoped ENNReal

def drawInput (d : ℕ) : Word := (natBits (d-1)).reverse
def drawClock (d : ℕ) := Nat.clog 2 d + (Nat.clog 2 d + 2)
abbrev DrawState := Ordering ⊕ Bool
def drawCode := Fintype.equivFin DrawState

def drawOrder (o : Ordering) (b u : Bool) : Ordering :=
  if o = .eq then compare b.toNat u.toNat else o

def pushDigit (b : Bool) (top : Option Bool) : StackAction :=
  if b || top.isSome then .push b else .keep

def drawStep (s : DrawState) (top : Fin 3 → Option Bool) (b : Bool) :
    Option DrawState × (Fin 3 → StackAction) × Option Bool :=
  match s with
  | .inl o =>
    match top 0 with
    | none => (some (.inr (decide (o ≠ .gt))), fun _ => .keep, none)
    | some u => (some (.inl (drawOrder o b u)), ![.pop, pushDigit b (top 1), .push u], none)
  | .inr accept =>
    match top 2 with
    | none => (if accept then none else some (.inl .eq), fun _ => .keep, none)
    | some u => (some (.inr accept), ![.push u, .pop, .pop], if accept then top 1 else none)

def uniformDraw : RandomMachine where
  states := Fintype.card DrawState
  extra := 2
  start := drawCode (.inl .eq)
  step q top b :=
    let a := drawStep (drawCode.symm q) top b
    (a.1.map drawCode, a.2)

def drawConfig (s : Option DrawState) (xs cand seen out : Word) : Config uniformDraw :=
  ⟨s.map drawCode, ![xs, cand, seen], out⟩

def drawRead (n : ℕ) (w : Word) := w.foldl (fun x b => Nat.bit b x) n
def drawValue {w : ℕ} (b : Fin w → Bool) := drawRead 0 (List.ofFn b)

theorem drawWidth {d : ℕ} (hd : 0 < d) : (drawInput d).length = Nat.clog 2 d := by
  rw [drawInput, List.length_reverse, natBits, Nat.size_eq_bits_len]
  have h₁ := Nat.le_pow_clog Nat.one_lt_two d
  have h₂ := Nat.lt_size_self (d-1)
  exact le_antisymm (Nat.size_le.mpr (by omega)) (Nat.clog_le_of_le_pow (by omega))

theorem drawRead_bits (n : ℕ) : drawRead 0 (natBits n).reverse = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [drawRead, natBits, Nat.zero_bits]
  | bit b n hn ih =>
    unfold drawRead natBits at *
    rw [Nat.bits_append_bit n b hn, List.reverse_cons, List.foldl_append, ih]
    rfl

theorem drawValue_lt {w : ℕ} (b : Fin w → Bool) : drawValue b < 2^w := by
  induction w with
  | zero => simp [drawValue, drawRead]
  | succ w ih =>
    simp only [drawValue, drawRead, List.ofFn_succ', List.concat_eq_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, Nat.bit_val, pow_succ]
    have h := ih (fun i => b i.castSucc)
    simp only [drawValue, drawRead, Nat.bit_val] at h
    cases b (Fin.last w) <;> simp <;> omega

theorem drawValue_injective (w : ℕ) : Function.Injective (drawValue (w := w)) := by
  induction w with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ w ih =>
    intro x y he
    have hbit (b u : Bool) (s t : ℕ) (heq : Nat.bit b s = Nat.bit u t) :
        b = u ∧ s = t := by
      cases b <;> cases u <;> simp [Nat.bit_val] at * <;> omega
    simp only [drawValue, drawRead, List.ofFn_succ', List.concat_eq_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil] at he
    obtain ⟨hl, hi⟩ := hbit _ _ _ _ he
    have hp := @ih (fun i => x i.castSucc) (fun i => y i.castSucc) hi
    funext i
    exact Fin.lastCases hl (fun j => congrFun hp j) i

theorem drawOrder_bit (x y : ℕ) (b u : Bool) :
    drawOrder (compare x y) b u = compare (Nat.bit b x) (Nat.bit u y) := by
  rcases lt_trichotomy x y with h | rfl | h
  · rw [compare_lt_iff_lt.mpr h, compare_lt_iff_lt.mpr (Nat.bit_lt_bit b u h)]
    rfl
  · rw [compare_eq_iff_eq.mpr rfl]
    cases b <;> cases u
    · exact (compare_eq_iff_eq.mpr rfl).symm
    · exact (compare_lt_iff_lt.mpr (by simp [Nat.bit_val])).symm
    · exact (compare_gt_iff_gt.mpr (by simp [Nat.bit_val])).symm
    · exact (compare_eq_iff_eq.mpr rfl).symm
  · rw [compare_gt_iff_gt.mpr h, compare_gt_iff_gt.mpr (Nat.bit_lt_bit u b h)]
    rfl

-- uses: natBits_injective
theorem pushDigit_apply (x : ℕ) (b : Bool) :
    (pushDigit b (natBits x).head?).apply (natBits x) = natBits (Nat.bit b x) := by
  by_cases hx : x = 0
  · subst x
    cases b <;> rfl
  have hn : natBits x ≠ [] := fun h => hx (natBits_injective (h.trans Nat.zero_bits.symm))
  have hs : (natBits x).head?.isSome = true := by
    cases h : natBits x <;> simp_all
  simp [pushDigit, hs, StackAction.apply]
  exact (Nat.bits_append_bit x b (fun he => (hx he).elim)).symm

theorem drawStart (w : Word) :
    execute uniformDraw w [] = drawConfig (some (.inl .eq)) w [] [] [] := by
  unfold execute drawConfig
  simp only [List.foldl_nil]
  congr 1
  funext i
  change Fin 3 at i
  fin_cases i <;> rfl

theorem drawCollect_step (o : Ordering) (u b : Bool) (xs cand seen : Word) :
    advance (drawConfig (some (.inl o)) (u :: xs) cand seen []) b =
      drawConfig (some (.inl (drawOrder o b u))) xs
        ((pushDigit b cand.head?).apply cand) (u :: seen) [] := by
  simp [advance, drawConfig, uniformDraw, drawStep]
  funext i
  fin_cases i <;> rfl

theorem drawSwitch_step (o : Ordering) (b : Bool) (cand seen : Word) :
    advance (drawConfig (some (.inl o)) [] cand seen []) b =
      drawConfig (some (.inr (decide (o ≠ .gt)))) [] cand seen [] := by
  simp [advance, drawConfig, uniformDraw, drawStep]
  funext i
  fin_cases i <;> rfl

theorem drawDrain_step (a u b : Bool) (xs cand seen out : Word) :
    advance (drawConfig (some (.inr a)) xs cand (u :: seen) out) b =
      drawConfig (some (.inr a)) (u :: xs) cand.tail seen
        ((if a then cand.head? else none).toList ++ out) := by
  simp [advance, drawConfig, uniformDraw, drawStep]
  funext i
  fin_cases i <;> rfl

theorem drawEnd_step (a b : Bool) (xs out : Word) :
    advance (drawConfig (some (.inr a)) xs [] [] out) b =
      drawConfig (if a then none else some (.inl .eq)) xs [] [] out := by
  cases a <;> simp [advance, drawConfig, uniformDraw, drawStep] <;>
    funext i <;> fin_cases i <;> rfl

-- uses: drawCollect_step drawOrder_bit pushDigit_apply
theorem drawCollect (x y : ℕ) (bs xs seen : Word) (h : bs.length = xs.length) :
    bs.foldl advance (drawConfig (some (.inl (compare x y))) xs (natBits x) seen []) =
      drawConfig (some (.inl (compare (drawRead x bs) (drawRead y xs)))) []
        (natBits (drawRead x bs)) (xs.reverse ++ seen) [] := by
  induction bs generalizing x y xs seen with
  | nil =>
    cases xs with
    | nil => rfl
    | cons _ _ => simp at h
  | cons b bs ih =>
    cases xs with
    | nil => simp at h
    | cons u xs =>
      rw [List.foldl_cons, drawCollect_step, drawOrder_bit, pushDigit_apply, ih _ _ _ _ (by simpa using h)]
      simp [drawRead]

-- uses: drawDrain_step drawEnd_step
theorem drawDrain (a : Bool) (bs xs cand seen out : Word)
    (hb : bs.length = seen.length + 1) (hc : cand.length ≤ seen.length) :
    bs.foldl advance (drawConfig (some (.inr a)) xs cand seen out) =
      drawConfig (if a then none else some (.inl .eq)) (seen.reverse ++ xs) [] []
        ((if a then cand.reverse else []) ++ out) := by
  induction seen generalizing bs xs cand out with
  | nil =>
    have he : cand = [] := List.length_eq_zero_iff.mp (by simp_all)
    subst cand
    cases bs with
    | nil => simp at hb
    | cons b bs =>
      have he : bs = [] := List.length_eq_zero_iff.mp (by simpa using hb)
      subst bs
      simp [drawEnd_step]
  | cons u seen ih =>
    cases bs with
    | nil => simp at hb
    | cons b bs =>
      rw [List.foldl_cons, drawDrain_step, ih _ _ _ _ (by simpa using hb) (by simp at hc ⊢; omega)]
      cases a <;> cases cand <;> simp

def drawStop (d j : ℕ) : Config uniformDraw :=
  drawConfig none (drawInput d) [] [] (natBits j).reverse

-- uses: drawStart drawWidth drawRead_bits drawValue_lt drawCollect drawSwitch_step drawDrain execute_append
theorem drawTrial {d : ℕ} (hd : 0 < d) (b : Fin (Nat.clog 2 d) → Bool)
    (pad : Word) (hp : pad.length = Nat.clog 2 d + 2) :
    execute uniformDraw (drawInput d) (List.ofFn b ++ pad) =
      if d ≤ drawValue b then execute uniformDraw (drawInput d) [] else drawStop d (drawValue b) := by
  cases pad with
  | nil => simp at hp
  | cons u pad =>
    have hc := drawCollect 0 0 (List.ofFn b) (drawInput d) [] (by simp [drawWidth hd])
    have h0 : natBits 0 = [] := Nat.zero_bits
    have hi : drawRead 0 (drawInput d) = d - 1 := drawRead_bits _
    rw [h0, compare_eq_iff_eq.mpr rfl, hi, List.append_nil] at hc
    change List.foldl _ _ _ =
      drawConfig (some (.inl (compare (drawValue b) (d-1)))) [] (natBits (drawValue b)) (drawInput d).reverse [] at hc
    have he : execute uniformDraw (drawInput d) (List.ofFn b) =
        drawConfig (some (.inl (compare (drawValue b) (d-1)))) [] (natBits (drawValue b)) (drawInput d).reverse [] := by
      rw [← List.nil_append (List.ofFn b), execute_append, drawStart, hc]
    have hb : pad.length = (drawInput d).reverse.length + 1 := by
      simpa [drawWidth hd] using hp
    have hv : (natBits (drawValue b)).length ≤ (drawInput d).reverse.length := by
      rw [List.length_reverse, drawWidth hd, natBits, Nat.size_eq_bits_len]
      exact Nat.size_le.mpr (drawValue_lt b)
    rw [execute_append, he, List.foldl_cons, drawSwitch_step, drawDrain _ _ _ _ _ _ hb hv, drawStart]
    have ht : compare (drawValue b) (d-1) = .gt ↔ d ≤ drawValue b := by
      rw [compare_gt_iff_gt]
      omega
    by_cases h : d ≤ drawValue b
    · simp [ht.mpr h, h]
    · simp [mt ht.mp h, h, drawStop]

def coinAverage (w : ℕ) (f : (Fin w → Bool) → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ b, f b) / (2:ℝ≥0∞)^w

theorem coinAverage_const (w : ℕ) (x : ℝ≥0∞) : coinAverage w (fun _ => x) = x := by
  unfold coinAverage
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.div_eq_inv_mul]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul]

theorem coinAverage_append (w t : ℕ) (f : Word → ℝ≥0∞) :
    coinAverage (w+t) (fun b => f (List.ofFn b)) =
    coinAverage w (fun b => coinAverage t (fun c => f (List.ofFn b ++ List.ofFn c))) := by
  have ha (b : Fin w → Bool) (c : Fin t → Bool) :
      List.ofFn (Fin.appendEquiv w t (b,c)) = List.ofFn b ++ List.ofFn c := by
    rw [List.ofFn_add]
    change List.ofFn (fun i => Fin.append b c (Fin.castAdd t i)) ++
      List.ofFn (fun i => Fin.append b c (Fin.natAdd w i)) = _
    simp
  unfold coinAverage
  rw [← Equiv.sum_comp (Fin.appendEquiv w t) (fun b => f (List.ofFn b)), Fintype.sum_prod_type,
    pow_add, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (.inl (by positivity)) (.inl (by finiteness)), mul_assoc]
  simp_rw [ha, ENNReal.div_eq_inv_mul, Finset.mul_sum]

theorem coinMass_le_one (M : RandomMachine) (w : Word) (k : ℕ) (P : Config M → Prop) :
    coinMass M w k P ≤ 1 := by
  unfold coinMass
  apply (ENNReal.div_le_iff (by positivity) (by finiteness)).2
  rw [one_mul]
  refine (Finset.sum_le_card_nsmul _ _ 1 (by intro x _; split <;> simp)).trans ?_
  simp

-- uses: drawValue_lt drawValue_injective
theorem drawAverage (d : ℕ) (f : ℕ → ℝ≥0∞) :
    coinAverage (Nat.clog 2 d) (fun b => f (drawValue b)) =
    coinAverage (Nat.clog 2 d) (fun b => f (blockIndex d b).val) := by
  let val := fun b : Fin (Nat.clog 2 d) → Bool =>
    (⟨drawValue b, drawValue_lt b⟩ : Fin (blockSize d))
  have hi : Function.Injective val :=
    fun _ _ h => drawValue_injective _ (congrArg Fin.val h)
  have hb : Function.Bijective val :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, Fintype.card_congr (blockIndex d)⟩
  let e := Equiv.ofBijective val hb
  unfold coinAverage
  exact congrArg (· / (2:ℝ≥0∞) ^ Nat.clog 2 d)
    ((e.sum_comp (fun i => f i.val)).trans ((blockIndex d).sum_comp (fun i => f i.val)).symm)

open Classical in
-- uses: drawTrial coinAverage_append coinAverage_const drawAverage execute_append execute_append_of_halted
theorem drawDeadline {d : ℕ} (hd : 0 < d) (k : ℕ) (P : Config uniformDraw → Prop) :
    coinMass uniformDraw (drawInput d) (drawClock d + k) P =
      coinAverage (Nat.clog 2 d) (fun b =>
        if d ≤ (blockIndex d b).val then coinMass uniformDraw (drawInput d) k P
        else if P (drawStop d (blockIndex d b).val) then 1 else 0) := by
  let X := fun xs => if P (execute uniformDraw (drawInput d) xs) then (1:ℝ≥0∞) else 0
  let Y := fun xs => coinAverage k (fun c => X (xs ++ List.ofFn c))
  let Z := fun j => if d ≤ j then coinMass uniformDraw (drawInput d) k P
        else if P (drawStop d j) then (1:ℝ≥0∞) else 0
  let w := Nat.clog 2 d
  change coinAverage (w+(w+2)+k) (fun b => X (List.ofFn b)) =
      coinAverage w (fun b => Z (blockIndex d b).val)
  rw [coinAverage_append _ _ X, coinAverage_append _ _ Y, ← drawAverage d Z]
  apply congrArg (coinAverage w)
  funext b
  rw [← coinAverage_const (w+2) (Z (drawValue b))]
  apply congrArg (coinAverage (w+2))
  funext pad
  have h := drawTrial hd b (List.ofFn pad) (by simp [w])
  unfold Z
  split
  next hrej =>
    rw [ite_eq_left hrej] at h
    change coinAverage k (fun c => X ((List.ofFn b ++ List.ofFn pad) ++ List.ofFn c)) =
      coinAverage k (fun c => X (List.ofFn c))
    apply congrArg (coinAverage k)
    funext c
    unfold X
    rw [execute_append, h]
    rfl
  next hacc =>
    rw [ite_eq_right hacc] at h
    have he : (execute uniformDraw (drawInput d) (List.ofFn b ++ List.ofFn pad)).state = none :=
      by rw [h]; rfl
    unfold Y X
    simp_rw [execute_append_of_halted he, h]
    exact coinAverage_const k _

-- uses: fairBlockRejection
theorem drawRejectContribution (d : ℕ) (x : ℝ≥0∞) :
    coinAverage (Nat.clog 2 d) (fun b => if d ≤ (blockIndex d b).val then x else 0) =
      rejectProb d * x := by
  rw [← fairBlockRejection, ENNReal.div_eq_inv_mul, mul_assoc, Finset.sum_mul, coinAverage, ENNReal.div_eq_inv_mul]
  simp [ite_mul]

-- uses: drawDeadline drawRejectContribution fairBlockIndex natBits_injective blockSize_bounds
theorem drawOutput_step {d : ℕ} (hd : 0 < d) (j : ℕ) (hj : j < d) (k : ℕ) :
    outputBy uniformDraw (drawInput d) (· = natBits j) (drawClock d + k) =
      rejectProb d * outputBy uniformDraw (drawInput d) (· = natBits j) k +
      (blockSize d : ℝ≥0∞)⁻¹ := by
  let i : Fin (blockSize d) := ⟨j, hj.trans_le (blockSize_bounds hd).1⟩
  rw [← drawRejectContribution, ← fairBlockIndex d i, outputBy, drawDeadline hd]
  unfold coinAverage
  rw [← ENNReal.add_div, ← Finset.sum_add_distrib]
  apply congrArg (· / (2:ℝ≥0∞)^Nat.clog 2 d)
  apply Finset.sum_congr rfl
  intro b _
  have he : blockIndex d b = i ↔ (blockIndex d b).val = j := Fin.ext_iff
  by_cases h : d ≤ (blockIndex d b).val
  · have hn : (blockIndex d b).val ≠ j := by omega
    simp [h, he, hn, outputBy]
  · have hn (u : ℕ) : (drawStop d u).state = none := rfl
    have ho (u : ℕ) : (drawStop d u).revOut.reverse = natBits u := List.reverse_reverse _
    simp [h, he, hn, ho, natBits_injective.eq_iff]

-- uses: drawDeadline drawRejectContribution coinMass_le_one
theorem drawSurvives {d : ℕ} (hd : 0 < d) (k : ℕ) (r : Fin (drawClock d)) :
    coinMass uniformDraw (drawInput d) (drawClock d*k + r.val) (fun c => c.state ≠ none) ≤
      rejectProb d ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact coinMass_le_one _ _ _ _
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (drawClock d*k), Nat.add_assoc, drawDeadline hd, pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih zero_le)
    rw [← drawRejectContribution]
    have hn (u : ℕ) : (drawStop d u).state = none := rfl
    simp [hn]

-- uses: drawOutput_step
theorem drawOutput {d : ℕ} (hd : 0 < d) (j : ℕ) (hj : j < d) (k : ℕ) :
    outputBy uniformDraw (drawInput d) (· = natBits j) (drawClock d*k) =
      ∑ l ∈ Finset.range k, trialHit d l := by
  induction k with
  | zero => simp [outputBy, coinMass, execute]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (drawClock d*k), drawOutput_step hd j hj, ih,
      Finset.sum_range_succ', Finset.mul_sum]
    simp [trialHit, pow_succ', mul_assoc]

-- uses: drawSurvives drawOutput meanTime_rejection mass_rejection
theorem uniformDraw_spec {d : ℕ} (hd : 0 < d) :
    MeanTime uniformDraw (drawInput d) < 2 * (drawClock d : ℝ≥0∞) ∧
    ∀ j < d, Mass uniformDraw (drawInput d) (· = natBits j) = (d : ℝ)⁻¹ := by
  have ht : 0 < drawClock d := by unfold drawClock; omega
  exact ⟨meanTime_rejection hd ht _ _ (drawSurvives hd),
    fun j hj => mass_rejection hd ht _ _ _ (drawOutput hd j hj)⟩

end SantaClaus
