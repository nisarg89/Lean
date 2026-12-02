import FairDivision.Finite.FirstThresholdCrossing
import RandomizedProportionalCake.Upper.TrialTest

/-!
# Pure local plans for ordered settlement groups

A roster is already reindexed into its measured-value order. `spare` means a
cake cell can be assigned to any ambient agent; it requires zero local
settlements. `give` never calls a splitter. `split` supplies a full-roster
fraction vector, with its positive support bounded away from zero.
-/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.Upper.LocalPlan

open FairDivision.Cake

open Rounding TrialTest
open Parameters (RoundParameters)
open scoped BigOperators

inductive Plan (m : ℕ) where
  | spare
  | give (recipient : Fin m)
  | split (fractions : Amounts m)

def positive {m : ℕ} (f : Amounts m) : Finset (Fin m) := Finset.univ.filter (fun i => 0 < f i)

@[simp] theorem mem_positive {m : ℕ} {f : Amounts m} {i : Fin m} :
    i ∈ positive f ↔ 0 < f i := by simp [positive]

def minFraction (R : ℕ) : ℝ := 1/(32*(1+(R : ℝ)))

def SplitOK {m : ℕ} (R : ℕ) (f : Amounts m) : Prop :=
  (∀ i, 0 ≤ f i) ∧ 2 ≤ (positive f).card ∧ ∀ i, 0 < f i → minFraction R ≤ f i

def GoodsOK {m : ℕ} (γ : ℝ) (R : ℕ) (e y : Amounts m) : Plan m → Prop
  | .spare => ∀ i, y i = 0
  | .give i => y i ≤ γ*e i ∧ ∀ j, j ≠ i → y j = 0
  | .split f => SplitOK R f ∧ (∑ i, f i) ≤ 1 ∧ ∀ i, y i ≤ γ*e i*f i

def BurntOK {m : ℕ} (γ : ℝ) (R : ℕ) (c y : Amounts m) : Plan m → Prop
  | .spare => False
  | .give i => γ*c i ≤ y i
  | .split f => SplitOK R f ∧ (∑ i, f i) = 1 ∧ ∀ i, γ*c i*f i ≤ y i

def rawFractions {m : ℕ} (γ : ℝ) (e y : Amounts m) : Amounts m := fun i => y i/(γ*e i)

/-- The global normalization provides the scale used for each local roster. -/
theorem weight_scale {k : ℕ} (w : Amounts k) (a : ℝ) (hw : WeightsValid w a) :
    1 ≤ 2*a*(k : ℝ) := by
  calc
    _ = ∑ i, w i := hw.2.1.symm
    _ ≤ ∑ _i : Fin k, 2*a := Finset.sum_le_sum fun i _ => (hw.2.2 i).2
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- Rounding in descending recorded value cannot increase total charge. -/
theorem rounded_goods_charge {m : ℕ} {a : ℝ} {w x y : Amounts m}
    (hy : Rounded a w x y) (e : Amounts m) (he : ∀ i, 0 < e i) (ho : Antitone e) :
    (∑ i, y i/e i) ≤ ∑ i, x i/e i := by
  have hmono : Monotone (fun i => 1/e i) := fun i j hij =>
    div_le_div_of_nonneg_left (by norm_num) (he j) (ho hij)
  simpa [div_eq_mul_inv, mul_comm] using (round_group_dot hy (fun i => 1/e i)).1 hmono

/-- Rounding in ascending positive cost cannot decrease total coverage. -/
theorem rounded_burnt_coverage {m : ℕ} {a : ℝ} {w x y : Amounts m}
    (hy : Rounded a w x y) (c : Amounts m) (hc : ∀ i, 0 < c i) (ho : Monotone c) :
    (∑ i, x i/c i) ≤ ∑ i, y i/c i := by
  have hanti : Antitone (fun i => 1/c i) := fun i j hij =>
    div_le_div_of_nonneg_left (by norm_num) (hc i) (ho hij)
  simpa [div_eq_mul_inv, mul_comm] using (round_group_dot hy (fun i => 1/c i)).2 hanti

private theorem scale_fractions {m : ℕ} (γ : ℝ) (e y : Amounts m) (hγ : 0 < γ)
    (he : ∀ i, 0 < e i) (i : Fin m) : γ*e i*rawFractions γ e y i = y i := by
  unfold rawFractions
  rw [mul_comm, div_mul_cancel₀ _ (mul_pos hγ (he i)).ne']

private theorem sum_charge_eq {m : ℕ} (γ : ℝ) (e y : Amounts m) (hγ : 0 < γ)
    (he : ∀ i, 0 < e i) : (∑ i, y i/e i) = γ * ∑ i, rawFractions γ e y i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold rawFractions
  field_simp [hγ.ne', (he i).ne']

private theorem fraction_nonneg {m : ℕ} {γ : ℝ} {e y : Amounts m} (hγ : 0 < γ)
    (he : ∀ i, 0 < e i) (hy : ∀ i, 0 ≤ y i) (i : Fin m) : 0 ≤ rawFractions γ e y i :=
  div_nonneg (hy i) (mul_pos hγ (he i)).le

private theorem fraction_pos_iff {m : ℕ} {γ : ℝ} {e y : Amounts m} (hγ : 0 < γ)
    (he : ∀ i, 0 < e i) (i : Fin m) : 0 < rawFractions γ e y i ↔ 0 < y i := by
  exact div_pos_iff_of_pos_right (mul_pos hγ (he i))

private theorem positive_of_multi {m : ℕ} {a : ℝ} {w x y : Amounts m} (hy : Rounded a w x y)
    (hm : 2 ≤ (positive y).card) {i : Fin m} (hi : 0 < y i) : a/8 ≤ y i := by
  rcases hy with ⟨_,_,_,_,_,hlarge,hsmall⟩
  apply hlarge _ i hi
  by_contra! h
  have hh := hsmall h
  change (positive y).card ≤ 1 at hh
  omega

/-- Raw fractions in a multi-agent group have twice the final minimum. -/
theorem raw_fraction_lower (k R : ℕ) {a γ e y : ℝ} (hk : 0 < k)
    (hscale : 1 ≤ 2*a*(k : ℝ)) (hγ : 0 < γ) (hhalf : γ ≤ 1/2)
    (he : 0 < e) (hcap : e ≤ (R : ℝ)/k) (hy : a/8 ≤ y) :
    1/(16*(1+(R : ℝ))) ≤ y/(γ*e) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hR : 0 < 1 + (R : ℝ) := by positivity
  have hmin : 1/(16*(k : ℝ)) ≤ a/8 := by
    apply (div_le_iff₀ (by positivity : 0 < 16*(k : ℝ))).2
    convert hscale using 1
    ring
  have hden : γ*e ≤ (1+(R : ℝ))/k := by
    calc
      _ ≤ 1*e := mul_le_mul_of_nonneg_right (by linarith) he.le
      _ = e := one_mul e
      _ ≤ _ := hcap.trans (div_le_div_of_nonneg_right (by linarith) hkR.le)
  apply (le_div_iff₀ (mul_pos hγ he)).2
  calc
    _ ≤ (1/(16*(1+(R : ℝ)))) * ((1+(R : ℝ))/k) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    _ = 1/(16*(k : ℝ)) := by field_simp [hkR.ne', hR.ne']
    _ ≤ _ := hmin.trans hy

private theorem minimum_le_raw (R : ℕ) : minFraction R ≤ 1/(16*(1+(R : ℝ))) := by
  unfold minFraction
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

private theorem zero_if_not_positive {m : ℕ} {y : Amounts m} (hn : ∀ i, 0 ≤ y i)
    {i : Fin m} (hi : i ∉ positive y) : y i = 0 :=
  le_antisymm (le_of_not_gt (fun h => hi (mem_positive.mpr h))) (hn i)

/-- Pure goods plan after ordered rounding. `spare` handles an empty support,
including an empty roster. -/
abbrev PlanCode (m : ℕ) := Unit ⊕ (Fin m ⊕ Amounts m)
abbrev PlanInput (m : ℕ) := ℝ × Amounts m × Amounts m

def decode {m : ℕ} : PlanCode m → Plan m := Sum.elim (fun _ => .spare) (Sum.elim .give .split)

private def chooseGoods {m : ℕ} (support : Finset (Fin m)) (z : PlanInput m) : PlanCode m :=
  if h : support.Nonempty then
    if support.card = 1 then .inr (.inl (support.min' h))
    else .inr (.inr (rawFractions z.1 z.2.1 z.2.2))
  else .inl ()

def selectGoods {m : ℕ} (z : PlanInput m) : PlanCode m := chooseGoods (positive z.2.2) z

section MeasuredSelectors

open MeasureTheory

private theorem measurable_mask {X : Type*} [MeasurableSpace X] {m : ℕ}
    (P : X → Fin m → Prop) (h : ∀ i, MeasurableSet {z | P z i}) :
    Measurable (fun z => @Finset.filter _ (P z) (Classical.decPred _) Finset.univ) := by
  classical
  apply measurable_finset_iff.2
  intro i
  apply measurableSet_setOfPred.1
  simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using h i

private theorem measurable_rawFractions {m : ℕ} :
    Measurable (fun z : PlanInput m => rawFractions z.1 z.2.1 z.2.2) := by
  apply Measurable.of_eval
  intro i
  exact ((measurable_pi_apply i).comp measurable_snd.snd).div
    (measurable_fst.mul ((measurable_pi_apply i).comp measurable_snd.fst))

theorem measurable_selectGoods {m : ℕ} : Measurable (@selectGoods m) := by
  have hs : Measurable (fun z : PlanInput m => positive z.2.2) := by
    apply measurable_mask (fun (z : PlanInput m) i => 0 < z.2.2 i)
    intro i
    exact measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_snd.snd)
  have hg : Measurable (fun z : Finset (Fin m) × PlanInput m => chooseGoods z.1 z.2) := by
    apply measurable_from_prod_countable_right
    intro s
    by_cases hn : s.Nonempty
    · by_cases hc : s.card = 1
      · simpa only [chooseGoods,dite_eq_left hn,ite_eq_left hc] using
          (measurable_const : Measurable (fun _ : PlanInput m => (Sum.inr (.inl (s.min' hn)) : PlanCode m)))
      · simp only [chooseGoods,dite_eq_left hn,ite_eq_right hc]
        exact measurable_inr.comp (measurable_inr.comp measurable_rawFractions)
    · simp [chooseGoods,hn]
  exact hg.comp (hs.prodMk measurable_id)

end MeasuredSelectors

/-- The measurable goods selector gives exactly the legal plan from the recorded rounded amounts. -/
theorem selectGoods_correct {m k R : ℕ} {a γ : ℝ} {w x y : Amounts m}
    (hy : Rounded a w x y) (e : Amounts m) (he : ∀ i, 0 < e i)
    (hcap : ∀ i, e i ≤ (R : ℝ)/k) (hγ : 0 < γ) (hhalf : γ ≤ 1/2)
    (hk : 0 < k) (hscale : 1 ≤ 2*a*(k : ℝ)) (hc : (∑ i, y i/e i) ≤ γ) :
    GoodsOK γ R e y (decode (selectGoods (γ,e,y))) := by
  let f := rawFractions γ e y
  have hyn (i : Fin m) : 0 ≤ y i := (hy.1 i).1
  have hfn := fraction_nonneg hγ he hyn
  have hfsum : (∑ i, f i) ≤ 1 := by
    rw [sum_charge_eq γ e y hγ he] at hc
    exact (mul_le_mul_iff_of_pos_left hγ).mp (by simpa using hc)
  let S := positive y
  by_cases hzero : S.card = 0
  · have hS := Finset.card_eq_zero.mp hzero
    have hn : ¬S.Nonempty := by simp [hS]
    change GoodsOK γ R e y (decode (chooseGoods S (γ,e,y)))
    rw [chooseGoods,dite_eq_right hn]
    refine fun i => zero_if_not_positive hyn ?_
    change i ∉ S
    simp [hS]
  · by_cases hone : S.card = 1
    · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hone
      have hn : S.Nonempty := Finset.card_pos.1 (by omega)
      have hm : S.min' hn = i := by
        have hm := Finset.min'_mem S hn
        exact Finset.mem_singleton.1 (hi ▸ hm)
      change GoodsOK γ R e y (decode (chooseGoods S (γ,e,y)))
      rw [chooseGoods,dite_eq_left hn,ite_eq_left hone,hm]
      have hfi : f i ≤ 1 := (Finset.single_le_sum (fun j _ => hfn j) (Finset.mem_univ i)).trans hfsum
      refine ⟨?_, fun j hj => zero_if_not_positive hyn ?_⟩
      · rw [← scale_fractions γ e y hγ he i]
        exact mul_le_of_le_one_right (mul_nonneg hγ.le (he i).le) hfi
      · change j ∉ S
        simpa [hi] using hj
    · have hm : 2 ≤ S.card := by omega
      have hsupport : positive f = S := by
        ext i
        simpa only [S, mem_positive] using fraction_pos_iff hγ he i
      have hn : S.Nonempty := Finset.card_pos.1 (by omega)
      change GoodsOK γ R e y (decode (chooseGoods S (γ,e,y)))
      rw [chooseGoods,dite_eq_left hn,ite_eq_right hone]
      refine ⟨⟨hfn,by rw [hsupport]; exact hm, ?_⟩, hfsum, ?_⟩
      · intro i hi
        have hyp := (fraction_pos_iff hγ he i).mp hi
        exact (minimum_le_raw R).trans (raw_fraction_lower k R hk hscale hγ hhalf
          (he i) (hcap i) (positive_of_multi hy hm hyp))
      · intro i
        exact (scale_fractions γ e y hγ he i).symm.le

theorem goods_plan_of_rounded {m k R : ℕ} {a γ : ℝ} {w x y : Amounts m}
    (hy : Rounded a w x y) (e : Amounts m) (he : ∀ i, 0 < e i)
    (hcap : ∀ i, e i ≤ (R : ℝ)/k) (hγ : 0 < γ) (hhalf : γ ≤ 1/2)
    (hk : 0 < k) (hscale : 1 ≤ 2*a*(k : ℝ)) (hc : (∑ i, y i/e i) ≤ γ) :
    ∃ P : Plan m, GoodsOK γ R e y P :=
  ⟨_,selectGoods_correct hy e he hcap hγ hhalf hk hscale hc⟩

/-- Group order is descending in the recorded value; it is supplied by the
measured candidate reindexing. The output retains all round-group bounds. -/
theorem goods_group_plan {m k R : ℕ} (a γ : ℝ) (w x e : Amounts m)
    (ha : 0 < a) (hw : ∀ i, a ≤ w i ∧ w i ≤ 2*a) (hx : Capacitated w x)
    (he : ∀ i, 0 < e i) (ho : Antitone e) (hcap : ∀ i, e i ≤ (R : ℝ)/k)
    (hγ : 0 < γ) (hhalf : γ ≤ 1/2) (hk : 0 < k) (hscale : 1 ≤ 2*a*(k : ℝ))
    (hc : (∑ i, x i/e i) ≤ γ) :
    let y := roundAssignment a w x
    Rounded a w x y ∧ ((∑ i, y i/e i) ≤ γ) ∧ ∃ P, GoodsOK γ R e y P := by
  have hy := roundAssignment_spec a w x ha hw hx
  have hc' := (rounded_goods_charge hy e he ho).trans hc
  exact ⟨hy,hc',goods_plan_of_rounded hy e he hcap hγ hhalf hk hscale hc'⟩

/-- Sum the per-cell budgets with abstract splitter cost and interval coefficients. -/
theorem realization_budget {k b : ℕ} (p : RoundParameters) (R : Caps b)
    (hR : CubicBudget p.C₀ k R) (A D : ℕ) :
    (∑ j, A*(32*(1+R j))^3) ≤ A*32^3*p.C₀*k ∧
    b + (∑ j, D*(32*(1+R j))^2) ≤ b+D*32^2*p.C₀*k := by
  have hs : (∑ j, (1+R j)^2) ≤ ∑ j, (1+R j)^3 := by
    apply Finset.sum_le_sum
    intro j _
    calc
      _ = (1+R j)^2 * 1 := by simp
      _ ≤ (1+R j)^2 * (1+R j) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  constructor
  · calc
      _ = A*32^3 * (∑ j, (1+R j)^3) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ A*32^3 * (p.C₀*k) := Nat.mul_le_mul_left _ hR.2
      _ = _ := by ring
  · calc
      _ = b + D*32^2 * (∑ j, (1+R j)^2) := by
        rw [Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ b + D*32^2 * (p.C₀*k) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (hs.trans hR.2)) _
      _ = _ := by ring

private theorem multi_of_sum_ge_one {m : ℕ} (f : Amounts m)
    (hn : ∀ i, 0 ≤ f i) (hsmall : ∀ i, f i < 1) (hfull : 1 ≤ ∑ i, f i) :
    2 ≤ (positive f).card := by
  by_contra! h
  have hc : (positive f).card = 0 ∨ (positive f).card = 1 := by omega
  rcases hc with hc | hc
  · have hh := Finset.card_eq_zero.mp hc
    have hz : ∀ i, f i = 0 := fun i => zero_if_not_positive hn (by simp [hh])
    norm_num [hz] at hfull
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hc
    have hsum : (∑ j, f j) = f i := by
      apply Finset.sum_eq_single i
      · intro j _ hj
        exact zero_if_not_positive hn (by simpa [hi] using hj)
      · simp
    rw [hsum] at hfull
    exact (not_lt_of_ge hfull) (hsmall i)

def prefixVector {m : ℕ} (f : Amounts m) (j : Fin m) : Amounts m :=
  fun i => if i.val < j.val+1 then f i else 0

/-- A shortest covering prefix has mass at least one and less than two. -/
theorem covering_prefix {m : ℕ} (f : Amounts m) (hn : ∀ i, 0 ≤ f i)
    (hsmall : ∀ i, f i < 1) (hfull : 1 ≤ ∑ i, f i) :
    ∃ j : Fin m, let s := ∑ i, prefixVector f j i
      1 ≤ s ∧ s < 2 ∧ ∀ t ≤ j.val, prefixSum f t < 1 := by
  let values : Fin (m+1) → ℝ := fun i => prefixSum f i.val
  have hzero : values 0 < 1 := by simp [values]
  have hlast : 1 ≤ values (Fin.last m) := by simpa [values] using hfull
  obtain ⟨j,hbefore,hcross⟩ :=
    FairDivision.Finite.exists_first_threshold_crossing values 1 hzero hlast
  change prefixSum f j.val < 1 at hbefore
  change 1 ≤ prefixSum f (j.val+1) at hcross
  have hsum : (∑ i, prefixVector f j i) = prefixSum f (j.val+1) :=
    (prefixSum_eq_sum_ite f _ j.isLt).symm
  refine ⟨j, hsum.ge.trans' hcross, ?_, fun t ht => (prefixSum_mono f hn ht).trans_lt hbefore⟩
  rw [hsum, prefixSum_succ f j.isLt]
  linarith [hsmall j]

private theorem minimum_after_normalization (R : ℕ) {s f : ℝ} (hs : 0 < s) (h₂ : s ≤ 2)
    (hf : 1/(16*(1+(R : ℝ))) ≤ f) : minFraction R ≤ f/s := by
  apply (le_div_iff₀ hs).2
  have hR : 0 < 1+(R : ℝ) := by positivity
  calc
    _ ≤ minFraction R * 2 := mul_le_mul_of_nonneg_left h₂ (by unfold minFraction; positivity)
    _ = 1/(16*(1+(R : ℝ))) := by unfold minFraction; field_simp [hR.ne']; norm_num
    _ ≤ _ := hf

/-- The positive-cost branch either gives a cell to one affordable agent or
uses normalized fractions from the first covering prefix. -/
private def affordableSet {m : ℕ} (f : Amounts m) : Finset (Fin m) :=
  Finset.univ.filter fun i => 1 ≤ f i

private def coveringSet {m : ℕ} (f : Amounts m) : Finset (Fin m) :=
  Finset.univ.filter fun j => 1 ≤ ∑ i, prefixVector f j i

private def zeroCostSet {m : ℕ} (c : Amounts m) : Finset (Fin m) :=
  Finset.univ.filter fun i => c i = 0

private def cutPrefix {m : ℕ} (f : Amounts m) (j : Fin m) : Amounts m :=
  let z := prefixVector f j
  fun i => z i / (∑ l, z l)

private def chooseBurntPositive {m : ℕ} (affordable covering : Finset (Fin m))
    (z : PlanInput m) : PlanCode m :=
  if hg : affordable.Nonempty then .inr (.inl (affordable.min' hg))
  else if hc : covering.Nonempty then .inr (.inr (cutPrefix (rawFractions z.1 z.2.1 z.2.2) (covering.min' hc)))
  else .inl ()

private def selectBurntPositive {m : ℕ} (z : PlanInput m) : PlanCode m :=
  let f := rawFractions z.1 z.2.1 z.2.2
  chooseBurntPositive (affordableSet f) (coveringSet f) z

def selectBurnt {m : ℕ} (z : PlanInput m) : PlanCode m :=
  let Z := zeroCostSet z.2.1
  if hz : Z.Nonempty then .inr (.inl (Z.min' hz)) else selectBurntPositive z

section MeasuredSelectors

open MeasureTheory

private theorem measurable_prefixVector {m : ℕ} (j : Fin m) :
    Measurable (fun f : Amounts m => prefixVector f j) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i.val < j.val+1
  · simpa only [prefixVector,ite_eq_left h] using
      (measurable_pi_apply (X := fun _ : Fin m => ℝ) i)
  · simp [prefixVector,h]

private theorem measurable_sumPrefix {m : ℕ} (j : Fin m) :
    Measurable (fun f : Amounts m => ∑ i, prefixVector f j i) := by
  apply Finset.measurable_sum
  intro i _
  exact (measurable_pi_apply i).comp (measurable_prefixVector j)

private theorem measurable_cutPrefix {m : ℕ} (j : Fin m) :
    Measurable (fun f : Amounts m => cutPrefix f j) := by
  apply Measurable.of_eval
  intro i
  exact ((measurable_pi_apply i).comp (measurable_prefixVector j)).div (measurable_sumPrefix j)

private theorem measurable_selectBurntPositive {m : ℕ} : Measurable (@selectBurntPositive m) := by
  let raw (z : PlanInput m) := rawFractions z.1 z.2.1 z.2.2
  have ha : Measurable (fun z : PlanInput m => affordableSet (raw z)) := by
    apply measurable_mask (fun z i => 1 ≤ raw z i)
    intro i
    exact measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_rawFractions)
  have hcover : Measurable (fun z : PlanInput m => coveringSet (raw z)) := by
    apply measurable_mask (fun z j => 1 ≤ ∑ i, prefixVector (raw z) j i)
    intro j
    exact measurableSet_le measurable_const ((measurable_sumPrefix j).comp measurable_rawFractions)
  have hm : Measurable (fun z : (Finset (Fin m) × Finset (Fin m)) × PlanInput m =>
      chooseBurntPositive z.1.1 z.1.2 z.2) := by
    apply measurable_from_prod_countable_right
    intro s
    by_cases ho : s.1.Nonempty
    · simpa only [chooseBurntPositive,dite_eq_left ho] using
        (measurable_const : Measurable (fun _ : PlanInput m => (Sum.inr (.inl (s.1.min' ho)) : PlanCode m)))
    · by_cases hc : s.2.Nonempty
      · simp only [chooseBurntPositive,dite_eq_right ho,dite_eq_left hc]
        exact measurable_inr.comp (measurable_inr.comp
          ((measurable_cutPrefix (s.2.min' hc)).comp measurable_rawFractions))
      · simp [chooseBurntPositive,ho,hc]
  exact hm.comp ((ha.prodMk hcover).prodMk measurable_id)

theorem measurable_selectBurnt {m : ℕ} : Measurable (@selectBurnt m) := by
  have hz : Measurable (fun z : PlanInput m => zeroCostSet z.2.1) := by
    apply measurable_mask (fun (z : PlanInput m) i => z.2.1 i = 0)
    intro i
    exact measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd.fst) measurable_const
  have hm : Measurable (fun z : Finset (Fin m) × PlanInput m =>
      if h : z.1.Nonempty then (Sum.inr (.inl (z.1.min' h)) : PlanCode m)
      else selectBurntPositive z.2) := by
    apply measurable_from_prod_countable_right
    intro z
    by_cases h : z.Nonempty
    · simpa only [dite_eq_left h] using
        (measurable_const : Measurable (fun _ : PlanInput m => (Sum.inr (.inl (z.min' h)) : PlanCode m)))
    · simpa only [dite_eq_right h] using (measurable_selectBurntPositive (m := m))
  exact hm.comp (hz.prodMk measurable_id)

end MeasuredSelectors

/-- The finite burnt selector takes one affordable cell or a shortest covering prefix. -/
private theorem selectBurntPositive_correct {m k R : ℕ} {a γ : ℝ} {w x y : Amounts m}
    (hy : Rounded a w x y) (c : Amounts m) (hc : ∀ i, 0 < c i)
    (hcap : ∀ i, c i ≤ (R : ℝ)/k) (hγ : 0 < γ) (hhalf : γ ≤ 1/2)
    (hk : 0 < k) (hscale : 1 ≤ 2*a*(k : ℝ)) (hcovered : γ ≤ ∑ i, y i/c i) :
    BurntOK γ R c y (decode (selectBurntPositive (γ,c,y))) := by
  let f := rawFractions γ c y
  have hyn (i : Fin m) : 0 ≤ y i := (hy.1 i).1
  have hfn (i : Fin m) : 0 ≤ f i := fraction_nonneg hγ hc hyn i
  have hfsum : 1 ≤ ∑ i, f i := by
    rw [sum_charge_eq γ c y hγ hc] at hcovered
    exact (mul_le_mul_iff_of_pos_left hγ).mp (by simpa using hcovered)
  let affordable := affordableSet f
  let covering := coveringSet f
  change BurntOK γ R c y (decode (chooseBurntPositive affordable covering (γ,c,y)))
  by_cases hgive : affordable.Nonempty
  · let i := affordable.min' hgive
    have hi : 1 ≤ f i := (Finset.mem_filter.1 (Finset.min'_mem affordable hgive)).2
    rw [chooseBurntPositive,dite_eq_left hgive]
    change γ*c i ≤ y i
    calc
      _ = γ*c i*1 := by simp
      _ ≤ γ*c i*f i := mul_le_mul_of_nonneg_left hi (mul_nonneg hγ.le (hc i).le)
      _ = _ := scale_fractions γ c y hγ hc i
  · have hsmall (i : Fin m) : f i < 1 := lt_of_not_ge fun hi =>
      hgive ⟨i,Finset.mem_filter.2 ⟨Finset.mem_univ _,hi⟩⟩
    obtain ⟨j₀,hlo,hhi,_⟩ := covering_prefix f hfn hsmall hfsum
    have hJ : j₀ ∈ covering := Finset.mem_filter.2 ⟨Finset.mem_univ _,hlo⟩
    have hC : covering.Nonempty := ⟨j₀,hJ⟩
    let j := covering.min' hC
    have hle : j ≤ j₀ := Finset.min'_le _ _ hJ
    have hs₁ : 1 ≤ ∑ i, prefixVector f j i := (Finset.mem_filter.1 (Finset.min'_mem covering hC)).2
    have hsum : (∑ i, prefixVector f j i) ≤ ∑ i, prefixVector f j₀ i := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i.val < j.val+1
      · have hi' : i.val < j₀.val+1 := hi.trans_le (Nat.succ_le_succ hle)
        simp [prefixVector,hi,hi']
      · rw [prefixVector,ite_eq_right hi]
        unfold prefixVector
        split <;> first | exact hfn i | exact le_rfl
    have hs₂ := hsum.trans_lt hhi
    rw [chooseBurntPositive,dite_eq_right hgive,dite_eq_left hC]
    let z := prefixVector f j
    let s := ∑ i, z i
    let g : Amounts m := fun i => z i/s
    have hs : 0 < s := lt_of_lt_of_le zero_lt_one hs₁
    have hzn (i : Fin m) : 0 ≤ z i := by
      change 0 ≤ if i.val < j.val+1 then f i else 0
      split
      · exact hfn i
      · exact le_rfl
    have hzle (i : Fin m) : z i ≤ f i := by
      change (if i.val < j.val+1 then f i else 0) ≤ f i
      split
      · exact le_rfl
      · exact hfn i
    have hgn (i : Fin m) : 0 ≤ g i := div_nonneg (hzn i) hs.le
    have hpos (i : Fin m) : 0 < g i ↔ 0 < z i := div_pos_iff_of_pos_right hs
    have hsame : positive g = positive z := by
      ext i
      simpa only [mem_positive] using hpos i
    have hzmulti : 2 ≤ (positive z).card :=
      multi_of_sum_ge_one z hzn (fun i => (hzle i).trans_lt (hsmall i)) hs₁
    have hsub : positive z ⊆ positive y := by
      intro i hi
      exact mem_positive.mpr ((fraction_pos_iff hγ hc i).mp ((mem_positive.mp hi).trans_le (hzle i)))
    have hymulti := hzmulti.trans (Finset.card_le_card hsub)
    have hgsum : (∑ i, g i) = 1 := by
      simp only [g, div_eq_mul_inv, ← Finset.sum_mul]
      change s * s⁻¹ = 1
      exact mul_inv_cancel₀ hs.ne'
    change BurntOK γ R c y (.split g)
    refine ⟨⟨hgn,by rw [hsame]; exact hzmulti, ?_⟩, hgsum, ?_⟩
    · intro i hi
      have hzpos := (hpos i).mp hi
      have hypos := mem_positive.mp (hsub (mem_positive.mpr hzpos))
      have hz_eq : z i = f i := by
        change (if i.val < j.val+1 then f i else 0) = f i
        split
        · rfl
        · rename_i hn
          simp [z, prefixVector, hn] at hzpos
      change minFraction R ≤ z i/s
      rw [hz_eq]
      exact minimum_after_normalization R hs hs₂.le
        (raw_fraction_lower k R hk hscale hγ hhalf (hc i) (hcap i)
          (positive_of_multi hy hymulti hypos))
    · intro i
      have hle : g i ≤ f i := (div_le_self (hzn i) hs₁).trans (hzle i)
      exact (mul_le_mul_of_nonneg_left hle (mul_nonneg hγ.le (hc i).le)).trans_eq
        (scale_fractions γ c y hγ hc i)

theorem burnt_positive_plan_of_rounded {m k R : ℕ} {a γ : ℝ} {w x y : Amounts m}
    (hy : Rounded a w x y) (c : Amounts m) (hc : ∀ i, 0 < c i)
    (hcap : ∀ i, c i ≤ (R : ℝ)/k) (hγ : 0 < γ) (hhalf : γ ≤ 1/2)
    (hk : 0 < k) (hscale : 1 ≤ 2*a*(k : ℝ)) (hcovered : γ ≤ ∑ i, y i/c i) :
    ∃ P : Plan m, BurntOK γ R c y P :=
  ⟨_,selectBurntPositive_correct hy c hc hcap hγ hhalf hk hscale hcovered⟩

/-- A zero cost is handled before forming any positive-cost fractions. -/
theorem selectBurnt_correct {m k R : ℕ} {a γ : ℝ} {w x y : Amounts m}
    (hy : Rounded a w x y) (c : Amounts m)
    (hcap : ∀ i, c i ≤ (R : ℝ)/k) (hγ : 0 < γ) (hhalf : γ ≤ 1/2)
    (hk : 0 < k) (hscale : 1 ≤ 2*a*(k : ℝ))
    (hinput : (∃ i, c i = 0) ∨ ((∀ i, 0 < c i) ∧ γ ≤ ∑ i, y i/c i)) :
    BurntOK γ R c y (decode (selectBurnt (γ,c,y))) := by
  let Z := zeroCostSet c
  change BurntOK γ R c y (decode (if h : Z.Nonempty then .inr (.inl (Z.min' h))
    else selectBurntPositive (γ,c,y)))
  by_cases hZ : Z.Nonempty
  · let i := Z.min' hZ
    have hci : c i = 0 := (Finset.mem_filter.1 (Finset.min'_mem Z hZ)).2
    rw [dite_eq_left hZ]
    change γ*c i ≤ y i
    rw [hci,mul_zero]
    exact (hy.1 i).1
  · obtain ⟨hpos,hcov⟩ := hinput.resolve_left fun ⟨i,hi⟩ =>
      hZ ⟨i,Finset.mem_filter.2 ⟨Finset.mem_univ _,hi⟩⟩
    rw [dite_eq_right hZ]
    exact selectBurntPositive_correct hy c hpos hcap hγ hhalf hk hscale hcov

/-- Both local settlement plans can be selected from the recorded mass vectors. -/
theorem measured_plans (m : ℕ) :
    ∃ goods burnt : PlanInput m → PlanCode m, Measurable goods ∧
      Measurable burnt ∧
      (∀ (k R : ℕ) (a γ : ℝ) (w x y e : Amounts m),
        Rounded a w x y → (∀ i, 0 < e i) → (∀ i, e i ≤ (R : ℝ)/k) →
        0 < γ → γ ≤ 1/2 → 0 < k → 1 ≤ 2*a*(k : ℝ) → (∑ i, y i/e i) ≤ γ →
        GoodsOK γ R e y (decode (goods (γ,e,y)))) ∧
      ∀ (k R : ℕ) (a γ : ℝ) (w x y c : Amounts m),
        Rounded a w x y → (∀ i, c i ≤ (R : ℝ)/k) →
        0 < γ → γ ≤ 1/2 → 0 < k → 1 ≤ 2*a*(k : ℝ) →
        ((∃ i, c i = 0) ∨ ((∀ i, 0 < c i) ∧ γ ≤ ∑ i, y i/c i)) →
        BurntOK γ R c y (decode (burnt (γ,c,y))) :=
  ⟨selectGoods,selectBurnt,measurable_selectGoods,measurable_selectBurnt,
    fun _ _ _ _ _ _ _ e hy => selectGoods_correct hy e,
    fun _ _ _ _ _ _ _ c hy => selectBurnt_correct hy c⟩

/-- Rounding preserves the burnt alternative. A zero-cost member is given the
whole cell before any positive-cost fractions are formed. -/
theorem burnt_group_plan {m k R : ℕ} (a γ : ℝ) (w x c : Amounts m)
    (ha : 0 < a) (hw : ∀ i, a ≤ w i ∧ w i ≤ 2*a) (hx : Capacitated w x)
    (ho : Monotone c) (hcap : ∀ i, c i ≤ (R : ℝ)/k)
    (hγ : 0 < γ) (hhalf : γ ≤ 1/2) (hk : 0 < k) (hscale : 1 ≤ 2*a*(k : ℝ))
    (hinput : (∃ i, c i = 0) ∨ ((∀ i, 0 < c i) ∧ γ ≤ ∑ i, x i/c i)) :
    let y := roundAssignment a w x
    Rounded a w x y ∧ ((∃ i, c i = 0) ∨ ((∀ i, 0 < c i) ∧ γ ≤ ∑ i, y i/c i)) ∧
      ∃ P, BurntOK γ R c y P := by
  let y := roundAssignment a w x
  have hy : Rounded a w x y := roundAssignment_spec a w x ha hw hx
  rcases hinput with ⟨i,hz⟩ | ⟨hpos,hcov⟩
  · exact ⟨hy,Or.inl ⟨i,hz⟩,.give i, by simpa [BurntOK, hz] using (hy.1 i).1⟩
  · have hcov' := hcov.trans (rounded_burnt_coverage hy c hpos ho)
    exact ⟨hy,Or.inr ⟨hpos,hcov'⟩,
      burnt_positive_plan_of_rounded hy c hpos hcap hγ hhalf hk hscale hcov'⟩

/-- Reindex an ambient amount function along an ordered enumeration of a group. -/
def pullback {m k : ℕ} {S : Finset (Fin k)} (σ : Fin m ≃ ↥S) (x : Amounts k) : Amounts m :=
  fun i => x (σ i).1

theorem pullback_sum {m k : ℕ} {S : Finset (Fin k)} (σ : Fin m ≃ ↥S) (f : Amounts k) :
    (∑ i, pullback σ f i) = ∑ i ∈ S, f i := by
  calc
    _ = ∑ i : ↥S, f i.val := Equiv.sum_comp σ _
    _ = _ := Finset.sum_coe_sort S f

private theorem goods_member_coeff_le {k b : ℕ} (o : Observed k b) (R : Caps b)
    (j : Fin b) (i : Fin k) (hi : i ∈ members (goodsCandidates o R) j) :
    coeff (goodsCandidates o R) i ≤ (R j : ℝ)/k := by
  obtain ⟨⟨l,e⟩,he,hl⟩ := Option.map_eq_some_iff.mp (mem_members.mp hi)
  change l = j at hl
  subst l
  obtain ⟨_,_,_,hm⟩ := (goods_candidate_iff o R i j e).mp he
  simp only [coeff, he, Option.map_some, Option.getD_some, hm]
  exact min_le_right _ _

private theorem burnt_member_coeff_le {k b : ℕ} (o : Observed k b) (R : Caps b)
    (j : Fin b) (i : Fin k) (hi : i ∈ members (burntCandidates o R) j) :
    coeff (burntCandidates o R) i ≤ (R j : ℝ)/k := by
  obtain ⟨⟨l,e⟩,he,hl⟩ := Option.map_eq_some_iff.mp (mem_members.mp hi)
  change l = j at hl
  subst l
  simpa only [coeff, he, Option.map_some, Option.getD_some] using
    ((burnt_candidate_iff o R i j e).mp he).2

/-- A successful goods test supplies the data for a local plan once its
candidate group is given in descending coefficient order. -/
theorem goods_accepted_cell {k b m : ℕ} (p : RoundParameters) (w : Amounts k) (a : ℝ)
    (hp : p.Valid) (hk : 0 < k) (hw : WeightsValid w a) (o : Observed k b)
    (A : Accepted k b) (hA : GoodsValid p w o A) (j : Fin b)
    (σ : Fin m ≃ ↥(members (goodsCandidates o A.caps) j))
    (ho : Antitone (pullback σ (coeff (goodsCandidates o A.caps)))) :
    let v := pullback σ w
    let x := pullback σ A.amounts
    let e := pullback σ (coeff (goodsCandidates o A.caps))
    let y := roundAssignment a v x
    Rounded a v x y ∧ (∑ i, y i/e i) ≤ p.γ ∧ ∃ P, GoodsOK p.γ (A.caps j) e y P := by
  let r := goodsCandidates o A.caps
  have he (i : Fin m) : 0 < pullback σ (coeff r) i := by
    have h := goods_coeff_pos o A.caps hA.1 hk j (σ i).1
    simpa only [cellCoeff, ite_eq_left (σ i).2, pullback] using h
  have hcap (i : Fin m) : pullback σ (coeff r) i ≤ (A.caps j : ℝ)/k :=
    goods_member_coeff_le o A.caps j (σ i).1 (σ i).2
  have hcharge : (∑ i, pullback σ A.amounts i / pullback σ (coeff r) i) ≤ p.γ := by
    exact (pullback_sum σ (fun i => A.amounts i / coeff r i)).le.trans (hA.2.2.2.2.2 j)
  exact goods_group_plan a p.γ (pullback σ w) (pullback σ A.amounts) (pullback σ (coeff r))
    hw.1 (fun i => hw.2.2 (σ i).1) (fun i => hA.2.2.1 (σ i).1) he ho hcap
    hp.gamma_pos hp.gamma_le_half hk (weight_scale w a hw) hcharge

/-- A successful burnt test supplies a local plan from its ascending ordered
candidate group, including measured zero-cost entries. -/
theorem burnt_accepted_cell {k b m : ℕ} (p : RoundParameters) (w : Amounts k) (a : ℝ)
    (hp : p.Valid) (hk : 0 < k) (hw : WeightsValid w a) (o : Observed k b)
    (A : Accepted k b) (hA : BurntValid p w o A) (j : Fin b)
    (σ : Fin m ≃ ↥(members (burntCandidates o A.caps) j))
    (ho : Monotone (pullback σ (coeff (burntCandidates o A.caps)))) :
    let v := pullback σ w
    let x := pullback σ A.amounts
    let c := pullback σ (coeff (burntCandidates o A.caps))
    let y := roundAssignment a v x
    Rounded a v x y ∧ ((∃ i, c i = 0) ∨ ((∀ i, 0 < c i) ∧ p.γ ≤ ∑ i, y i/c i)) ∧
      ∃ P, BurntOK p.γ (A.caps j) c y P := by
  let r := burntCandidates o A.caps
  let x := pullback σ A.amounts
  let c := pullback σ (coeff r)
  have hcap (i : Fin m) : c i ≤ (A.caps j : ℝ)/k :=
    burnt_member_coeff_le o A.caps j (σ i).1 (σ i).2
  have hinput : (∃ i, c i = 0) ∨ ((∀ i, 0 < c i) ∧ p.γ ≤ ∑ i, x i/c i) := by
    rcases hA.2.2.2 j with ⟨i,hi,he⟩ | ⟨he,hcharge⟩
    · left
      exact ⟨σ.symm ⟨i,hi⟩, by simpa [c,pullback] using he⟩
    · right
      refine ⟨fun i => he (σ i).1 (σ i).2, ?_⟩
      exact hcharge.trans_eq (pullback_sum σ (fun i => A.amounts i / coeff r i)).symm
  exact burnt_group_plan a p.γ (pullback σ w) x c hw.1
    (fun i => hw.2.2 (σ i).1) (fun i => hA.2.1 (σ i).1) ho hcap
    hp.gamma_pos hp.gamma_le_half hk (weight_scale w a hw) hinput

section Assembly

variable {k : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable (owner : Fin k → G) (size : G → ℕ)
variable (σ : ∀ g, Fin (size g) ≃ {i : Fin k // owner i = g})

/-- Glue independently rounded rosters, allowing any finite group type.
Using `Option (Fin b)` includes the extra group as well as the cells. -/
def assemble (y : ∀ g, Amounts (size g)) (i : Fin k) : ℝ :=
  y (owner i) ((σ (owner i)).symm ⟨i,rfl⟩)

omit [Fintype G] [DecidableEq G] in
@[simp] theorem assemble_at (y : ∀ g, Amounts (size g)) (g : G) (i : Fin (size g)) :
    assemble owner size σ y (σ g i).1 = y g i := by
  generalize h : σ g i = u
  obtain ⟨j,hj⟩ := u
  subst g
  change y (owner j) ((σ (owner j)).symm ⟨j,rfl⟩) = y (owner j) i
  have he : (σ (owner j)).symm ⟨j,rfl⟩ = i := by rw [← h, Equiv.symm_apply_apply]
  rw [he]

/-- Independently rounded rosters preserve every group sum and give a global
partial-count bound, without specifying how the ordered rosters were found. -/
theorem assemble_rounded (a : ℝ) (w x : Amounts k) (y : ∀ g, Amounts (size g))
    (hr : ∀ g, Rounded a (fun i => w (σ g i).1) (fun i => x (σ g i).1) (y g)) :
    let z := assemble owner size σ y
    (∀ g, (∑ i : {i : Fin k // owner i = g}, z i.1) = ∑ i : {i : Fin k // owner i = g}, x i.1) ∧
    (∀ i, 0 ≤ z i ∧ z i ≤ w i) ∧ (partials w z).card ≤ 6 * Fintype.card G ∧
    (∀ i ∈ partials w z, z i ≤ 5*w i/8) := by
  let z := assemble owner size σ y
  have hlocal (g : G) (i : Fin (size g)) : z (σ g i).1 = y g i :=
    assemble_at owner size σ y g i
  have hglobal (i : Fin k) : ∃ (g : G) (j : Fin (size g)), (σ g j).1 = i ∧ y g j = z i := by
    let g := owner i
    let j := (σ g).symm ⟨i,rfl⟩
    have he : (σ g j).1 = i := by simp [j]
    exact ⟨g,j,he,by simpa only [he] using (hlocal g j).symm⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro g
    rw [← Equiv.sum_comp (σ g) (fun i => z i.1), ← Equiv.sum_comp (σ g) (fun i => x i.1)]
    simpa only [hlocal] using (hr g).2.1
  · intro i
    obtain ⟨g,j,he,hz⟩ := hglobal i
    simpa only [he,hz] using (hr g).1 j
  · let indicator (i : Fin k) : ℕ := if 0 < z i ∧ z i < w i then 1 else 0
    calc
      _ = ∑ i, indicator i := by rw [partials, Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ g, ∑ i : {i : Fin k // owner i = g}, indicator i.1 :=
        (Fintype.sum_fiberwise owner indicator).symm
      _ = ∑ g, (partials (fun i => w (σ g i).1) (y g)).card := by
        apply Finset.sum_congr rfl
        intro g _
        rw [← Equiv.sum_comp (σ g) (fun i => indicator i.1), partials, Finset.card_eq_sum_ones,
          Finset.sum_filter]
        simp only [indicator,hlocal]
      _ ≤ ∑ _g : G, 6 := Finset.sum_le_sum fun g _ => (hr g).2.2.2.1
      _ = _ := by simp [Nat.mul_comm]
  · intro i hi
    obtain ⟨g,j,he,hz⟩ := hglobal i
    have hj : j ∈ partials (fun i => w (σ g i).1) (y g) := by
      simpa only [partials, Finset.mem_filter, Finset.mem_univ, true_and, he, hz] using hi
    simpa only [hz,he] using (hr g).2.2.2.2.1 j hj

end Assembly

end RandomizedProportionalCake.Upper.LocalPlan
