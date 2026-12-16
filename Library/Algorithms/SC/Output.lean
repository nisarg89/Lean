import Algorithms.SC.Run

/-! Binary framing and the finite additivity of the output law on a fair bit stream. -/
noncomputable section
namespace SantaClaus
open scoped ENNReal

theorem natBits_injective : Function.Injective natBits := by
  intro x y h
  change x.bits = y.bits at h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_eq_inth, Nat.testBit_eq_inth, h]

theorem pack_injective : Function.Injective pack := by
  have frameLen (x y : Word) : ((frame x ++ y).takeWhile id).length = x.length := by
    unfold frame
    rw [List.append_assoc, List.takeWhile_append_of_pos (by simp)]
    simp
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys => simp [pack, frame] at h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [pack, frame] at h
    | cons y ys =>
      change frame x ++ pack xs = frame y ++ pack ys at h
      have hl : x.length = y.length := by
        rw [← frameLen x (pack xs), h, frameLen]
      obtain ⟨hf, ht⟩ := List.append_inj h (by simp [frame, hl])
      have hxy : x = y := by
        unfold frame at hf
        rw [hl] at hf
        simpa using hf
      rw [hxy, ih ht]

-- uses: pack_injective
theorem tab_injective {n : ℕ} : Function.Injective (tab (n := n)) := by
  intro f g h
  exact List.ofFn_injective (pack_injective h)

def outputBy (M : RandomMachine) (w : Word) (P : Word → Prop) (t : ℕ) : ℝ≥0∞ :=
  coinMass M w t (fun c => c.state = none ∧ P c.revOut.reverse)

-- uses: execute_append_of_halted
theorem outputBy_mono (M : RandomMachine) (w : Word) (P : Word → Prop) :
    Monotone (outputBy M w P) := by
  classical
  apply monotone_nat_of_le_succ
  intro t
  let A := fun {k : ℕ} (b : Fin k → Bool) =>
    @ite ℝ≥0∞ ((execute M w (List.ofFn b)).state = none ∧
      P (execute M w (List.ofFn b)).revOut.reverse) (Classical.propDecidable _) 1 0
  let e := Fin.snocEquiv (fun _ : Fin (t+1) => Bool)
  have hstep (b : Fin t → Bool) (x : Bool) : A b ≤ A (e (x, b)) := by
    have he : List.ofFn (e (x, b)) = List.ofFn b ++ [x] := by
      change List.ofFn (Fin.snoc (α := fun _ : Fin (t+1) => Bool) b x) = _
      rw [List.ofFn_succ']
      simp [List.concat_eq_append]
    unfold A
    split
    next h => rw [he, execute_append_of_halted h.1]; simp [h]
    next => exact zero_le
  have hsum : (∑ b : Fin t → Bool, A b) * 2 ≤ ∑ y : Fin (t + 1) → Bool, A y := by
    rw [← Equiv.sum_comp e (fun y => A y), Fintype.sum_prod_type, Fintype.sum_bool, mul_two]
    exact add_le_add (Finset.sum_le_sum fun b _ => hstep b true)
      (Finset.sum_le_sum fun b _ => hstep b false)
  change (∑ b : Fin t → Bool, A b)/(2:ℝ≥0∞)^t ≤ (∑ b : Fin (t+1) → Bool, A b)/2^(t+1)
  rw [pow_succ]
  exact (ENNReal.mul_div_mul_right _ _ (c := 2) (by norm_num) (by norm_num)).symm.le.trans
    (ENNReal.div_le_div_right hsum _)

theorem outputBy_le_one (M : RandomMachine) (w : Word) (P : Word → Prop) (t : ℕ) :
    outputBy M w P t ≤ 1 := by
  unfold outputBy coinMass
  apply (ENNReal.div_le_iff (by positivity) (by finiteness)).2
  rw [one_mul]
  refine (Finset.sum_le_card_nsmul _ _ 1 (by intro x _; split <;> simp)).trans ?_
  simp

-- uses: outputBy_mono outputBy_le_one
theorem mass_union (M : RandomMachine) (w : Word) (P Q : Word → Prop)
    (hd : ∀ v, P v → Q v → False) :
    Mass M w (fun v => P v ∨ Q v) = Mass M w P + Mass M w Q := by
  classical
  have h t : outputBy M w (fun v => P v ∨ Q v) t = outputBy M w P t + outputBy M w Q t := by
    unfold outputBy coinMass
    rw [← ENNReal.add_div, ← Finset.sum_add_distrib]
    apply congrArg (· / (2:ℝ≥0∞)^t)
    apply Finset.sum_congr rfl
    intro b _
    generalize execute M w (List.ofFn b) = c
    by_cases hp : P c.revOut.reverse
    · have hq : ¬ Q c.revOut.reverse := hd _ hp
      simp [hp, hq]
    · simp [hp]
  have fin (R : Word → Prop) : (⨆ t, outputBy M w R t) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun t => outputBy_le_one M w R t)
  have hei := ENNReal.iSup_add_iSup (f := outputBy M w P) (g := outputBy M w Q)
    (fun i j => ⟨max i j, add_le_add (outputBy_mono M w P (le_max_left _ _))
      (outputBy_mono M w Q (le_max_right _ _))⟩)
  change (⨆ t, outputBy M w (fun v => P v ∨ Q v) t).toReal = _
  simp_rw [h]
  rw [← hei, ENNReal.toReal_add (fin _) (fin _)]
  rfl

-- uses: mass_union
theorem mass_partition {α : Type} (M : RandomMachine) (w : Word) (s : Finset α)
    (P : α → Word → Prop) (hd : ∀ i ∈ s, ∀ j ∈ s, ∀ v, P i v → P j v → i = j) :
    Mass M w (fun v => ∃ i ∈ s, P i v) = ∑ i ∈ s, Mass M w (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Mass, coinMass]
  | @insert i s hi ih =>
    have hd' : ∀ i ∈ s, ∀ j ∈ s, ∀ v, P i v → P j v → i = j := by
      intro a ha b hb
      exact hd a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    have he : (fun v => ∃ j ∈ insert i s, P j v) = (fun v => P i v ∨ ∃ j ∈ s, P j v) := by
      funext v
      simp
    rw [he, Finset.sum_insert hi, ← ih hd']
    apply mass_union
    rintro v hp ⟨j, hj, hjp⟩
    have hij := hd i (Finset.mem_insert_self i _) j (Finset.mem_insert_of_mem hj) v hp hjp
    exact hi (hij ▸ hj)

end SantaClaus
