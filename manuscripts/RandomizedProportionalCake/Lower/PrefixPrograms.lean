import RandomizedProportionalCake.Lower.HardMeasures
import RandomizedProportionalCake.Lower.Information

/-!
# Restricted-query programs for hard-family prefixes

Program construction uses only public geometry, the request, and previously returned
slots. The table is consulted by the interpreter, never by a program decision.
-/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.PrefixPrograms

open FairDivision.Cake

open Geometry HardMeasures MeasureTheory Set
open scoped BigOperators

variable {n : ℕ}

inductive QueryProgram (n : ℕ) (α : Type) where
  | done (answer : α)
  | ask (cell : Information.Cell n) (next : Fin n → QueryProgram n α)

def QueryProgram.bind {α β : Type} (q : QueryProgram n α) (f : α → QueryProgram n β) :
    QueryProgram n β :=
  match q with
  | .done a => f a
  | .ask c next => .ask c (fun k => (next k).bind f)

def QueryProgram.run {α : Type} (T : Table n) : QueryProgram n α → α × Information.History n
  | .done a => (a, [])
  | .ask c f =>
    let k := T c.1 c.2
    let r := (f k).run T
    (r.1, (c, k) :: r.2)

theorem QueryProgram.run_bind {α β : Type} (T : Table n) (q : QueryProgram n α)
    (f : α → QueryProgram n β) :
    (q.bind f).run T = (((f (q.run T).1).run T).1,
      (q.run T).2 ++ ((f (q.run T).1).run T).2) := by
  induction q with
  | done a => rfl
  | ask c next ih => simp only [QueryProgram.bind, QueryProgram.run, ih, List.cons_append]

def blockMass (kind : Kind) (j : Block n) : ℝ :=
  match kind with
  | .cake => goodsMass n
  | .burntCake => if 0 < j.val ∧ j.val < n then burntMass n else 0

def massBefore (kind : Kind) (i : Fin n) : ℝ :=
  blockMass kind (0 : Block n) + ∑ j : Fin n, if j < i then blockMass kind j.succ else 0

private def goodsLocal (i k : Fin n) (x : Point) : ℝ :=
  let a := (bumpLeft i k).val
  let c := (slotPoint i k).val
  let b := (bumpRight i k).val
  leftMass i * ramp ((x.val - a) / (c - a)) + rightMass i * ramp ((x.val - c) / (b - c))

private def scaling (n : ℕ) : ℝ := ((n : ℝ) + 1) / ((n : ℝ) - 1)

def localPrefix (kind : Kind) (i k : Fin n) (x : Point) : ℝ :=
  match kind with
  | .cake => goodsLocal i k x
  | .burntCake => scaling n * (goodsMass n - goodsLocal i k (reflect i.succ x))

private def publicPrefix (n : ℕ) (kind : Kind) (x : Point) : ℝ :=
  blockMass kind (0 : Block n) * ramp (x.val / (epsilon n / 2))

private def interior (kind : Kind) (x : Point) (i : Fin n) : Prop :=
  guardLeft i.succ < x ∧ x < guardRight i.succ ∧ 0 < blockMass kind i.succ

/-- Public gaps and guard endpoints need no restricted lookup. -/
def prefixProgram (kind : Kind) (p : Agent n) (x : Point) : QueryProgram n ℝ := by
  classical
  exact match (List.finRange n).find? (fun i => decide (interior kind x i)) with
  | some i => .ask (i, p) fun k => .done (massBefore kind i + localPrefix kind i k x)
  | none => .done (publicPrefix n kind x +
      ∑ i : Fin n, if guardRight i.succ ≤ x then blockMass kind i.succ else 0)

private theorem proj_val {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (Set.projIcc 0 1 zero_le_one x).val = x := by rw [Set.projIcc_of_mem zero_le_one hx]

private theorem guardLeft_val (hn : 2 ≤ n) (j : Block n) :
    (guardLeft j).val = rawGuardLeft j := by
  by_cases h : j.val = 0
  · simp [guardLeft, rawGuardLeft, h]
  · rw [guardLeft, ite_eq_right h]
    exact proj_val ⟨rawGuardLeft_nonneg hn j,
      ((rawGuardLeft_lt_rawGuardRight hn j).trans (rawGuardRight_lt_one hn j)).le⟩

private theorem guardRight_val (hn : 2 ≤ n) (j : Block n) :
    (guardRight j).val = rawGuardRight j :=
  proj_val ⟨(rawGuardLeft_nonneg hn j).trans (rawGuardLeft_lt_rawGuardRight hn j).le,
    (rawGuardRight_lt_one hn j).le⟩

private theorem guard_ordered (hn : 2 ≤ n) (j : Block n) : guardLeft j < guardRight j := by
  change (guardLeft j).val < (guardRight j).val
  rw [guardLeft_val hn, guardRight_val hn]
  exact rawGuardLeft_lt_rawGuardRight hn j

private theorem guard_separate (hn : 2 ≤ n) {j k : Block n} (hjk : j < k) :
    guardRight j < guardLeft k := by
  have hj : j.val < n := Nat.lt_of_lt_of_le hjk (Nat.le_of_lt_succ k.isLt)
  let i : Fin n := ⟨j.val, hj⟩
  have hi : i.succ.val ≤ k.val := Nat.succ_le_of_lt hjk
  have hcast : i.castSucc = j := Fin.ext rfl
  have hk : k.val ≠ 0 := by have h : j.val < k.val := hjk; omega
  have hm : rawGuardLeft i.succ ≤ rawGuardLeft k := by
    simp only [rawGuardLeft, Fin.val_succ, Nat.add_one_ne_zero, ite_false, ite_eq_right hk,
      add_le_add_iff_right]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hi) (by positivity)
  change (guardRight j).val < (guardLeft k).val
  rw [guardRight_val hn, guardLeft_val hn, ← hcast]
  exact (rawGuard_adjacent hn i).trans_le hm

private theorem guards_pairwise (hn : 2 ≤ n) : Pairwise (fun j k : Block n =>
    Disjoint (guard j) (guard k)) := by
  intro j k h
  rcases lt_or_gt_of_ne h with h | h
  · exact Set.disjoint_left.mpr fun _ hj hk => (guard_separate hn h).not_ge (hk.1.trans hj.2)
  · exact Set.disjoint_left.mpr fun _ hj hk => (guard_separate hn h).not_ge (hj.1.trans hk.2)

private theorem localPrefix_eq_eval (hn : 2 ≤ n) (kind : Kind) (T : Table n) (p : Agent n)
    (i : Fin n) (x : Point) (hx : x ∈ guard i.succ) (hm : 0 < blockMass kind i.succ) :
    localPrefix kind i (T i p) x = (profile hn kind T p).eval (guardLeft i.succ) x := by
  cases kind with
  | cake => exact (goods_block_prefix hn T p i x hx).symm
  | burntCake =>
    have hi : i.val + 1 < n := by
      by_contra h
      simp [blockMass, h] at hm
    have hr := reflected_block_prefix hn T p i hi x hx
    have hg := goods_block_suffix hn T p i (reflect i.succ x) (reflect_mem_involutive _ hx).1
    have hp := goods_block_prefix hn T p i (reflect i.succ x) (reflect_mem_involutive _ hx).1
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    change scaling n * (goodsMass n - goodsLocal i (T i p) (reflect i.succ x)) = _
    change _ = goodsLocal i (T i p) (reflect i.succ x) at hp
    rw [← hp, ← hg, scaling, div_mul_eq_mul_div]
    exact (div_eq_iff hd.ne').2 (by linarith [hr])

private def blockHit (μ : CakeMeasure) (x : Point) (j : Block n) : ℝ :=
  μ.measure.real (Icc 0 x ∩ guard j)

private theorem prefix_sum (hn : 2 ≤ n) (kind : Kind) (T : Table n) (p : Agent n) (x : Point) :
    prefixValue (profile hn kind T p) x = ∑ j : Block n, blockHit (profile hn kind T p) x j := by
  let μ := (profile hn kind T p).measure
  let g := ⋃ j : Block n, guard j
  have hg : μ gᶜ = 0 := (measureFor_blockMass_support hn kind T p).2
  have hnull : μ (Icc 0 x ∩ gᶜ) = 0 := measure_mono_null inter_subset_right hg
  have he : μ.real (Icc 0 x) = μ.real (Icc 0 x ∩ g) := by
    simp only [Measure.real]
    rw [← measure_sdiff_null' hnull, sdiff_compl]
  change μ.real (Icc 0 x) = _
  rw [he]
  unfold g
  rw [inter_iUnion]
  exact measureReal_iUnion_fintype (fun j k hjk =>
    (guards_pairwise hn hjk).mono inter_subset_right inter_subset_right)
    (fun _ => measurableSet_Icc.inter measurableSet_Icc)

private theorem hit_before (μ : CakeMeasure) (x : Point) (j : Block n)
    (h : x ≤ guardLeft j) : blockHit μ x j = 0 := by
  have hs : Icc 0 x ∩ guard j ⊆ {guardLeft j} := fun y hy =>
    le_antisymm (hy.1.2.trans h) hy.2.1
  simp [blockHit, Measure.real, measure_mono_null hs (measure_singleton _)]

private theorem hit_after (μ : CakeMeasure) (x : Point) (j : Block n)
    (h : guardRight j ≤ x) : blockHit μ x j = μ.measure.real (guard j) := by
  have hs : guard j ⊆ Icc 0 x := fun y hy => ⟨y.property.1, hy.2.trans h⟩
  rw [blockHit, inter_eq_right.mpr hs]

private theorem hit_inside (μ : CakeMeasure) (x : Point) (j : Block n)
    (h : x ≤ guardRight j) : blockHit μ x j = μ.eval (guardLeft j) x := by
  have he : Icc 0 x ∩ guard j = Icc (guardLeft j) x := by
    ext y
    exact ⟨fun hy => ⟨hy.2.1, hy.1.2⟩,
      fun hy => ⟨⟨y.property.1, hy.2⟩, ⟨hy.1, hy.2.trans h⟩⟩⟩
  rw [blockHit, he, CakeMeasure.eval]

private theorem hit_zero_mass (μ : CakeMeasure) (x : Point) (j : Block n)
    (h : μ.measure.real (guard j) = 0) : blockHit μ x j = 0 := by
  have he : μ.measure (guard j) = 0 := by
    rw [← ofReal_measureReal (μ := μ.measure) (s := guard j), h, ENNReal.ofReal_zero]
  simp [blockHit, Measure.real, measure_mono_null inter_subset_right he]

private theorem mass_spec (hn : 2 ≤ n) (kind : Kind) (T : Table n) (p : Agent n)
    (j : Block n) : (profile hn kind T p).measure.real (guard j) = blockMass kind j :=
  (measureFor_blockMass_support hn kind T p).1 j

private theorem mass_nonneg (kind : Kind) (j : Block n) : 0 ≤ blockMass kind j := by
  cases kind
  · unfold blockMass goodsMass; positivity
  · change 0 ≤ if 0 < j.val ∧ j.val < n then burntMass n else 0
    split
    · rename_i h
      have hn : 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt h.1) h.2
      have hn' : (1 : ℝ) < n := by exact_mod_cast hn
      unfold burntMass
      positivity
    · exact le_rfl

private theorem hit_zero (hn : 2 ≤ n) (kind : Kind) (T : Table n) (p : Agent n)
    (x : Point) : blockHit (profile hn kind T p) x (0 : Block n) = publicPrefix n kind x := by
  cases kind with
  | burntCake =>
    have hm : blockMass .burntCake (0 : Block n) = 0 := by simp [blockMass]
    rw [hit_zero_mass _ _ _ ((mass_spec hn .burntCake T p _).trans hm), publicPrefix, hm, zero_mul]
  | cake =>
    have hleft : guardLeft (0 : Block n) = (0 : Point) := by simp [guardLeft]
    by_cases h : x ≤ guardRight (0 : Block n)
    · rw [hit_inside _ _ _ h, hleft]
      exact goods_zero_block_prefix hn T p x ⟨hleft.ge.trans x.property.1, h⟩
    · have hr : (guardRight (0 : Block n)).val = epsilon n := by
        rw [guardRight_val hn]; simp [rawGuardRight]
      have hx : epsilon n ≤ x.val := hr.ge.trans (le_of_not_ge h : guardRight (0 : Block n) ≤ x)
      have hw : 0 < epsilon n / 2 := by linarith [epsilon_pos hn]
      have hdiv : (1 : ℝ) ≤ x.val / (epsilon n / 2) := (le_div_iff₀ hw).2 (by linarith)
      rw [hit_after _ _ _ (le_of_not_ge h), mass_spec hn, publicPrefix,
        ramp, min_eq_left hdiv, max_eq_right zero_le_one, mul_one]

theorem prefix_on_guard (hn : 2 ≤ n) (kind : Kind) (T : Table n) (p : Agent n)
    (x : Point) (i : Fin n) (hx : x ∈ guard i.succ) (hm : 0 < blockMass kind i.succ) :
    prefixValue (profile hn kind T p) x = massBefore kind i + localPrefix kind i (T i p) x := by
  classical
  obtain ⟨hl, hr⟩ := hx
  have hloc : blockHit (profile hn kind T p) x i.succ = localPrefix kind i (T i p) x := by
    rw [hit_inside _ _ _ hr, localPrefix_eq_eval hn kind T p i x ⟨hl, hr⟩ hm]
  rw [prefix_sum hn, Fin.sum_univ_succ, massBefore, hit_zero hn]
  have h0 : publicPrefix n kind x = blockMass kind (0 : Block n) := by
    rw [← hit_zero hn kind T p x, hit_after _ _ _ ((guard_separate hn (by simp :
      (0 : Block n) < i.succ)).le.trans hl), mass_spec hn]
  rw [h0]
  have hs : (∑ j : Fin n, if j = i then localPrefix kind i (T i p) x else 0) =
      localPrefix kind i (T i p) x := by simp
  rw [add_assoc, ← hs, ← Finset.sum_add_distrib]
  apply congrArg (blockMass kind (0 : Block n) + ·)
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy j i with hj | rfl | hj
  · rw [hit_after _ _ _ ((guard_separate hn (Fin.succ_lt_succ_iff.mpr hj)).le.trans hl),
      mass_spec hn, ite_eq_left hj, ite_eq_right hj.ne, add_zero]
  · simp [hloc]
  · rw [hit_before _ _ _ (hr.trans (guard_separate hn (Fin.succ_lt_succ_iff.mpr hj)).le),
      ite_eq_right (not_lt_of_ge hj.le), ite_eq_right hj.ne.symm, add_zero]

private theorem prefix_inactive (hn : 2 ≤ n) (kind : Kind) (T : Table n) (p : Agent n)
    (x : Point) (h : ∀ i : Fin n, ¬ interior kind x i) :
    prefixValue (profile hn kind T p) x = publicPrefix n kind x +
      ∑ i : Fin n, if guardRight i.succ ≤ x then blockMass kind i.succ else 0 := by
  rw [prefix_sum hn, Fin.sum_univ_succ, hit_zero hn]
  apply congrArg (publicPrefix n kind x + ·)
  apply Finset.sum_congr rfl
  intro i _
  by_cases hr : guardRight i.succ ≤ x
  · rw [hit_after _ _ _ hr, mass_spec hn, ite_eq_left hr]
  rw [ite_eq_right hr]
  by_cases hl : x ≤ guardLeft i.succ
  · exact hit_before _ _ _ hl
  have hz : blockMass kind i.succ = 0 := le_antisymm
    (not_lt.mp (fun hm => h i ⟨lt_of_not_ge hl, lt_of_not_ge hr, hm⟩)) (mass_nonneg kind _)
  exact hit_zero_mass _ _ _ ((mass_spec hn kind T p _).trans hz)

theorem prefixProgram_correct (hn : 2 ≤ n) (kind : Kind) (T : Table n) (p : Agent n)
    (x : Point) :
    let r := (prefixProgram kind p x).run T
    r.1 = prefixValue (profile hn kind T p) x ∧ r.2.length ≤ 1 := by
  classical
  unfold prefixProgram
  split
  · rename_i i hi
    have hp := List.find?_some (p := fun j : Fin n => decide (interior kind x j)) hi
    have h : interior kind x i := of_decide_eq_true hp
    exact ⟨(prefix_on_guard hn kind T p x i ⟨h.1.le, h.2.1.le⟩ h.2.2).symm,
      by simp [QueryProgram.run]⟩
  · rename_i hi
    have h : ∀ i : Fin n, ¬ interior kind x i := by
      intro i hi'
      have hh := List.find?_eq_none.mp hi i (List.mem_finRange i)
      simp [hi'] at hh
    exact ⟨(prefix_inactive hn kind T p x h).symm, by simp [QueryProgram.run]⟩

def simulateEval (kind : Kind) (q : EvalQuery n) : QueryProgram n ℝ :=
  (prefixProgram kind q.1 q.2.1).bind fun a =>
    (prefixProgram kind q.1 q.2.2).bind fun b => .done (b - a)

theorem simulateEval_correct (hn : 2 ≤ n) (kind : Kind) (T : Table n)
    (q : EvalQuery n) (hq : q.2.1 ≤ q.2.2) :
    let r := (simulateEval kind q).run T
    r.1 = (profile hn kind T q.1).eval q.2.1 q.2.2 ∧ r.2.length ≤ 2 := by
  obtain ⟨ha, hla⟩ := prefixProgram_correct hn kind T q.1 q.2.1
  obtain ⟨hb, hlb⟩ := prefixProgram_correct hn kind T q.1 q.2.2
  simp only [simulateEval, QueryProgram.run_bind, QueryProgram.run, List.append_nil,
    List.length_append]
  exact ⟨by rw [ha, hb, prefix_sub _ hq], by omega⟩

private def clip (x : ℝ) : Point := Set.projIcc 0 1 zero_le_one x

private def affineInverse (a b m u : ℝ) : ℝ := a + u / m * (b - a)

private def goodsInverse (i k : Fin n) (u : ℝ) : Point :=
  if u ≤ leftMass i then
    clip (affineInverse (bumpLeft i k).val (slotPoint i k).val (leftMass i) u)
  else clip (affineInverse (slotPoint i k).val (bumpRight i k).val (rightMass i) (u - leftMass i))

private def localInverse (kind : Kind) (i k : Fin n) (u : ℝ) : Point :=
  match kind with
  | .cake => goodsInverse i k u
  | .burntCake => reflect i.succ (goodsInverse i k (goodsMass n - u / scaling n))

private def crosses (kind : Kind) (target : ℝ) (i : Fin n) : Prop :=
  massBefore kind i < target ∧ target ≤ massBefore kind i + blockMass kind i.succ

/-- At mass knots use public endpoints. In particular, at total mass 1 use the
cake endpoint, whether or not the final positive support reaches it. -/
def inversePrefixProgram (kind : Kind) (p : Agent n) (target : ℝ) : QueryProgram n Point := by
  classical
  exact if target ≤ 0 ∨ 1 < target then .done 0
  else if target = 1 then .done 1
  else if target ≤ blockMass kind (0 : Block n) then
    .done (clip (affineInverse 0 (epsilon n / 2) (blockMass kind (0 : Block n)) target))
  else match (List.finRange n).find? (fun i => decide (crosses kind target i)) with
  | none => .done 1
  | some i =>
    if target = massBefore kind i + blockMass kind i.succ then .done (guardRight i.succ)
    else .ask (i, p) fun k => .done (localInverse kind i k (target - massBefore kind i))

private theorem ramp_of_nonpos {u : ℝ} (hu : u ≤ 0) : ramp u = 0 := by
  rw [ramp, min_eq_right (hu.trans zero_le_one), max_eq_left hu]

private theorem ramp_of_one_le {u : ℝ} (hu : 1 ≤ u) : ramp u = 1 := by
  rw [ramp, min_eq_left hu, max_eq_right zero_le_one]

private theorem affineInverse_spec {a b m u : ℝ} (hab : a < b) (hm : 0 < m)
    (hu : 0 ≤ u) (hum : u ≤ m) :
    let y := affineInverse a b m u
    a ≤ y ∧ y ≤ b ∧ m * ramp ((y - a) / (b - a)) = u := by
  have hq₀ := div_nonneg hu hm.le
  have hq₁ := (div_le_one hm).2 hum
  have hd : 0 < b - a := sub_pos.mpr hab
  have he : (affineInverse a b m u - a) / (b - a) = u / m := by
    apply (div_eq_iff hd.ne').2
    unfold affineInverse
    ring
  refine ⟨?_, ?_, ?_⟩
  · unfold affineInverse
    linarith [mul_nonneg hq₀ hd.le]
  · unfold affineInverse
    nlinarith [mul_nonneg (sub_nonneg.mpr hq₁) hd.le]
  · rw [he, ramp, min_eq_right hq₁, max_eq_right hq₀, mul_comm, div_mul_cancel₀ _ hm.ne']

private theorem bump_chain (hn : 2 ≤ n) (i k : Fin n) :
    guardLeft i.succ < bumpLeft i k ∧ bumpLeft i k < slotPoint i k ∧
      slotPoint i k < bumpRight i k ∧ bumpRight i k < guardRight i.succ := by
  obtain ⟨hl, hls, hsr, hr⟩ := rawBump_inside hn i k
  have hmem {x : ℝ} (h₁ : rawGuardLeft i.succ ≤ x) (h₂ : x ≤ rawGuardRight i.succ) :
      x ∈ Icc (0 : ℝ) 1 :=
    ⟨(rawGuardLeft_nonneg hn _).trans h₁, h₂.trans (rawGuardRight_lt_one hn _).le⟩
  have hl' : (bumpLeft i k).val = rawBumpLeft i k :=
    proj_val (hmem hl.le (hls.trans (hsr.trans hr)).le)
  have hc' : (slotPoint i k).val = slotCenter i k :=
    proj_val (hmem (hl.trans hls).le (hsr.trans hr).le)
  have hr' : (bumpRight i k).val = rawBumpRight i k :=
    proj_val (hmem (hl.trans (hls.trans hsr)).le hr.le)
  change (guardLeft i.succ).val < (bumpLeft i k).val ∧
    (bumpLeft i k).val < (slotPoint i k).val ∧ (slotPoint i k).val < (bumpRight i k).val ∧
    (bumpRight i k).val < (guardRight i.succ).val
  rw [guardLeft_val hn, guardRight_val hn, hl', hc', hr']
  exact ⟨hl, hls, hsr, hr⟩

private theorem goodsInverse_spec (hn : 2 ≤ n) (i k : Fin n) {u : ℝ}
    (hu : 0 ≤ u) (hum : u ≤ goodsMass n) :
    goodsInverse i k u ∈ guard i.succ ∧ goodsLocal i k (goodsInverse i k u) = u := by
  obtain ⟨hl, hls, hsr, hr⟩ := bump_chain hn i k
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm : 0 < leftMass i := by unfold leftMass; positivity
  unfold goodsInverse
  split
  · rename_i h
    let y := affineInverse (bumpLeft i k).val (slotPoint i k).val (leftMass i) u
    have hlt : (bumpLeft i k).val < (slotPoint i k).val := hls
    obtain ⟨ha, hc, he⟩ := affineInverse_spec hlt hm hu h
    have hy : (clip y).val = y := proj_val
      ⟨(bumpLeft i k).property.1.trans ha, hc.trans (slotPoint i k).property.2⟩
    have hden : 0 < (bumpRight i k).val - (slotPoint i k).val := sub_pos.mpr hsr
    change clip y ∈ guard i.succ ∧ goodsLocal i k (clip y) = u
    constructor
    · change (guardLeft i.succ).val ≤ (clip y).val ∧ (clip y).val ≤ (guardRight i.succ).val
      rw [hy]
      exact ⟨(show (guardLeft i.succ).val ≤ (bumpLeft i k).val from hl.le).trans ha,
        hc.trans (show (slotPoint i k).val ≤ (guardRight i.succ).val from (hsr.trans hr).le)⟩
    · have hc' : y ≤ (slotPoint i k).val := hc
      simp only [goodsLocal, hy,
        ramp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc') hden.le),
        mul_zero, add_zero]
      exact he
  · rename_i h
    have hrm : 0 < rightMass i := by unfold rightMass; linarith [lt_of_not_ge h]
    have h₀ : 0 ≤ u - leftMass i := sub_nonneg.mpr (le_of_not_ge h)
    have h₁ : u - leftMass i ≤ rightMass i := by unfold rightMass; linarith
    let y := affineInverse (slotPoint i k).val (bumpRight i k).val (rightMass i) (u - leftMass i)
    have hlt : (slotPoint i k).val < (bumpRight i k).val := hsr
    obtain ⟨hc, hb, he⟩ := affineInverse_spec hlt hrm h₀ h₁
    have hy : (clip y).val = y := proj_val
      ⟨(slotPoint i k).property.1.trans hc, hb.trans (bumpRight i k).property.2⟩
    have hden : 0 < (slotPoint i k).val - (bumpLeft i k).val := sub_pos.mpr hls
    have hone : 1 ≤ (y - (bumpLeft i k).val) / ((slotPoint i k).val - (bumpLeft i k).val) :=
      (le_div_iff₀ hden).2 (by linarith)
    change clip y ∈ guard i.succ ∧ goodsLocal i k (clip y) = u
    constructor
    · change (guardLeft i.succ).val ≤ (clip y).val ∧ (clip y).val ≤ (guardRight i.succ).val
      rw [hy]
      exact ⟨(show (guardLeft i.succ).val ≤ (slotPoint i k).val from (hl.trans hls).le).trans hc,
        hb.trans (show (bumpRight i k).val ≤ (guardRight i.succ).val from hr.le)⟩
    · have he' : rightMass i * ramp ((y - (slotPoint i k).val) /
          ((bumpRight i k).val - (slotPoint i k).val)) = u - leftMass i := he
      simp only [goodsLocal, hy, ramp_of_one_le hone, mul_one, he']
      ring

private theorem localInverse_spec (hn : 2 ≤ n) (kind : Kind) (i k : Fin n) {u : ℝ}
    (hu : 0 < u) (hum : u ≤ blockMass kind i.succ) :
    localInverse kind i k u ∈ guard i.succ ∧
      localPrefix kind i k (localInverse kind i k u) = u := by
  cases kind with
  | cake => exact goodsInverse_spec hn i k hu.le hum
  | burntCake =>
    have hi : i.val + 1 < n := by
      by_contra h
      simp [blockMass, h] at hum
      linarith
    have hm : blockMass .burntCake i.succ = burntMass n := by simp [blockMass, hi]
    rw [hm] at hum
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h₁ : 0 < (n : ℝ) - 1 := by linarith
    have h₂ : 0 < (n : ℝ) + 1 := by positivity
    have hs : 0 < scaling n := div_pos h₂ h₁
    have hprod : goodsMass n * scaling n = burntMass n := by
      unfold goodsMass scaling burntMass
      field_simp [h₁.ne', h₂.ne']
    have hlow : 0 ≤ goodsMass n - u / scaling n :=
      sub_nonneg.mpr ((div_le_iff₀ hs).2 (hprod ▸ hum))
    have hhigh : goodsMass n - u / scaling n ≤ goodsMass n :=
      sub_le_self _ (div_nonneg hu.le hs.le)
    obtain ⟨hg, he⟩ := goodsInverse_spec hn i k hlow hhigh
    obtain ⟨hr, hi'⟩ := reflect_mem_involutive i.succ hg
    refine ⟨hr, ?_⟩
    simp only [localInverse, localPrefix, hi', he, sub_sub_cancel]
    rw [mul_comm, div_mul_cancel₀ _ hs.ne']

private theorem prefix_zero (μ : CakeMeasure) : prefixValue μ 0 = 0 := by
  simp [prefixValue, CakeMeasure.eval, Measure.real]

private theorem prefix_one (hn : 2 ≤ n) (kind : Kind) (T : Table n) (p : Agent n) :
    prefixValue (profile hn kind T p) 1 = 1 := by
  have h : Icc (0 : Point) 1 = univ := eq_univ_of_forall fun x => x.property
  unfold prefixValue CakeMeasure.eval
  rw [h]
  exact totals hn kind T p

private theorem sum_mass (hn : 2 ≤ n) (kind : Kind) (T : Table n) (p : Agent n) :
    blockMass kind (0 : Block n) + ∑ i : Fin n, blockMass kind i.succ = 1 := by
  rw [← prefix_one hn kind T p, prefix_sum hn]
  calc
    _ = ∑ j : Block n, blockMass kind j := (Fin.sum_univ_succ _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hit_after _ _ _ (guardRight j).property.2, mass_spec hn]

private theorem exists_crossing (f : Fin n → ℝ) (base t : ℝ)
    (hlo : base < t) (hhi : t ≤ base + ∑ j, f j) :
    ∃ i : Fin n, (base + ∑ j, if j < i then f j else 0) < t ∧
      t ≤ (base + ∑ j, if j < i then f j else 0) + f i := by
  induction n generalizing base with
  | zero => simp at hhi; linarith
  | succ n ih =>
    rw [Fin.sum_univ_succ] at hhi
    by_cases hz : t ≤ base + f 0
    · exact ⟨0, by simpa using hlo, by simpa using hz⟩
    obtain ⟨i, h₁, h₂⟩ := ih (fun j => f j.succ) (base + f 0) (lt_of_not_ge hz)
      (by simpa only [add_assoc] using hhi)
    have hz' : (0 : Fin (n + 1)) < i.succ := by simp
    refine ⟨i.succ, ?_, ?_⟩ <;>
      rw [Fin.sum_univ_succ] <;>
      simp only [ite_eq_left hz', Fin.succ_lt_succ_iff] <;>
      linarith

private theorem public_inverse (hn : 2 ≤ n) (kind : Kind) (T : Table n) (p : Agent n)
    {t : ℝ} (ht : 0 < t) (hm : t ≤ blockMass kind (0 : Block n)) :
    prefixValue (profile hn kind T p)
      (clip (affineInverse 0 (epsilon n / 2) (blockMass kind (0 : Block n)) t)) = t := by
  cases kind with
  | burntCake => simp [blockMass] at hm; linarith
  | cake =>
    have hw : 0 < epsilon n / 2 := by linarith [epsilon_pos hn]
    have hmass : 0 < goodsMass n := by unfold goodsMass; positivity
    let y := affineInverse 0 (epsilon n / 2) (goodsMass n) t
    obtain ⟨hy₀, hyw, he⟩ := affineInverse_spec hw hmass ht.le hm
    have hr : (guardRight (0 : Block n)).val = epsilon n := by
      rw [guardRight_val hn]; simp [rawGuardRight]
    have heps : epsilon n < 1 := by
      simpa [rawGuardRight] using (rawGuardRight_lt_one hn (0 : Block n))
    have hy : (clip y).val = y :=
      proj_val ⟨hy₀, by linarith [show y ≤ epsilon n / 2 from hyw]⟩
    have hmem : clip y ∈ guard (0 : Block n) := by
      have hl : (guardLeft (0 : Block n)).val = 0 := by simp [guardLeft]
      change (guardLeft (0 : Block n)).val ≤ (clip y).val ∧
        (clip y).val ≤ (guardRight (0 : Block n)).val
      rw [hl, hy, hr]
      exact ⟨hy₀, by linarith [show y ≤ epsilon n / 2 from hyw]⟩
    change prefixValue (profile hn .cake T p) (clip y) = t
    rw [goods_zero_block_prefix hn T p _ hmem, hy]
    simpa only [sub_zero] using he

theorem inversePrefixProgram_correct (hn : 2 ≤ n) (kind : Kind) (T : Table n)
    (p : Agent n) {target : ℝ} (ht : target ∈ Icc (0 : ℝ) 1) :
    let r := (inversePrefixProgram kind p target).run T
    prefixValue (profile hn kind T p) r.1 = target ∧ r.2.length ≤ 1 := by
  classical
  unfold inversePrefixProgram
  split
  · rename_i h
    have h₀ : target = 0 := by
      rcases h with h | h
      · exact le_antisymm h ht.1
      · exact (h.not_ge ht.2).elim
    exact ⟨(prefix_zero _).trans h₀.symm, by simp [QueryProgram.run]⟩
  · rename_i h
    have hp : 0 < target := lt_of_not_ge (fun h₀ => h (.inl h₀))
    split
    · rename_i ht₁
      exact ⟨(prefix_one hn kind T p).trans ht₁.symm, by simp [QueryProgram.run]⟩
    · split
      · rename_i hm
        exact ⟨public_inverse hn kind T p hp hm, by simp [QueryProgram.run]⟩
      · rename_i hm
        split
        · rename_i hnone
          obtain ⟨i, hi⟩ := exists_crossing (fun j : Fin n => blockMass kind j.succ)
            (blockMass kind (0 : Block n)) target (lt_of_not_ge hm)
            ((sum_mass hn kind T p).symm ▸ ht.2)
          have he := List.find?_eq_none.mp hnone i (List.mem_finRange i)
          exact (he (decide_eq_true (show crosses kind target i from hi))).elim
        · rename_i i hsome
          have he := List.find?_some (p := fun j : Fin n => decide (crosses kind target j)) hsome
          obtain ⟨hlo, hhi⟩ := (of_decide_eq_true he : crosses kind target i)
          have hm' : 0 < blockMass kind i.succ := by linarith
          split
          · rename_i hk
            have hg : guardRight i.succ ∈ guard i.succ :=
              ⟨(guard_ordered hn _).le, le_rfl⟩
            refine ⟨?_, by simp [QueryProgram.run]⟩
            change prefixValue (profile hn kind T p) (guardRight i.succ) = target
            rw [prefix_on_guard hn kind T p _ i hg hm', localPrefix_eq_eval hn kind T p _ _ hg hm']
            change massBefore kind i + (profile hn kind T p).measure.real (guard i.succ) = target
            rw [mass_spec hn]
            exact hk.symm
          · obtain ⟨hg, he⟩ := localInverse_spec hn kind i (T i p)
              (sub_pos.mpr hlo) (sub_le_iff_le_add'.2 hhi)
            refine ⟨?_, by simp [QueryProgram.run]⟩
            change prefixValue (profile hn kind T p)
              (localInverse kind i (T i p) (target - massBefore kind i)) = target
            rw [prefix_on_guard hn kind T p _ i hg hm', he]
            ring

private theorem prefix_mono (μ : CakeMeasure) : Monotone (prefixValue μ) := by
  intro x y h
  exact measureReal_mono (Icc_subset_Icc le_rfl h)

def simulateCut (kind : Kind) (q : CutQuery n) : QueryProgram n Point := by
  classical
  exact if q.2.2 ≤ 0 then .done q.2.1 else
    (prefixProgram kind q.1 q.2.1).bind fun a =>
      if a + q.2.2 ≤ 1 then inversePrefixProgram kind q.1 (a + q.2.2)
      else .done q.2.1

theorem simulateCut_correct (hn : 2 ≤ n) (kind : Kind) (T : Table n)
    (q : CutQuery n) (hq : q.Feasible (profile hn kind T)) :
    let r := (simulateCut kind q).run T
    q.Answers (profile hn kind T) r.1 ∧ r.2.length ≤ 2 := by
  classical
  let μ := profile hn kind T q.1
  obtain ⟨h₀, h₁⟩ := hq
  by_cases h : q.2.2 ≤ 0
  · simp only [simulateCut, ite_eq_left h, QueryProgram.run, CutQuery.Answers]
    refine ⟨⟨le_rfl, ?_⟩, by simp⟩
    rw [le_antisymm h h₀]
    simp [CakeMeasure.eval, Measure.real]
  · have hstart : q.2.1 ≤ (1 : Point) := q.2.1.property.2
    have hpos := lt_of_not_ge h
    have hupper := prefix_sub μ hstart
    rw [show prefixValue μ 1 = 1 from prefix_one hn kind T q.1] at hupper
    have hnonneg : 0 ≤ prefixValue μ q.2.1 := measureReal_nonneg
    have ht : prefixValue μ q.2.1 + q.2.2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith, by change q.2.2 ≤ μ.eval q.2.1 1 at h₁; linarith⟩
    obtain ⟨ha, hla⟩ := prefixProgram_correct hn kind T q.1 q.2.1
    have ha' : ((prefixProgram kind q.1 q.2.1).run T).1 = prefixValue μ q.2.1 := ha
    simp only [simulateCut, ite_eq_right h, QueryProgram.run_bind, ha', ite_eq_left ht.2,
      List.length_append]
    obtain ⟨hb, hlb⟩ := inversePrefixProgram_correct hn kind T q.1 ht
    let y := ((inversePrefixProgram kind q.1 (prefixValue μ q.2.1 + q.2.2)).run T).1
    have hy : q.2.1 ≤ y := by
      by_contra hy
      have hm := prefix_mono μ (le_of_not_ge hy : y ≤ q.2.1)
      change prefixValue μ y = prefixValue μ q.2.1 + q.2.2 at hb
      linarith
    refine ⟨⟨hy, ?_⟩, by omega⟩
    change μ.eval q.2.1 y = q.2.2
    rw [prefix_sub μ hy, show prefixValue μ y = _ from hb]
    ring

end RandomizedProportionalCake.PrefixPrograms
