import FairDivision.SC.Slots

/-! Capped LP feasibility, exact threshold search and utility of a sorted-slot lottery. -/
noncomputable section
namespace SantaClaus

def reachesSC (I : Inst) (a : Alloc I) (ε : ℝ) (i : Fin I.n) : Prop :=
  ε * (opt I : ℝ) ≤ (util I a i : ℝ)

open scoped Classical in
def agentGuarantee (I : Inst) (p : Mix I) : Prop :=
  ∀ i, opt I ≤ (p.map fun t => t.1 * util I t.2 i).sum ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      1 - ε < (p.map fun t => if reachesSC I t.2 ε i then (t.1 : ℝ) else 0).sum

open scoped Classical in
def manyAgents (I : Inst) (a : Alloc I) (ε : ℝ) : Prop :=
  (1 - ε) * I.n < ((Finset.univ.filter (reachesSC I a ε)).card : ℝ)

namespace Capped

def feasible (I : Inst) (T : ℚ) : Prop :=
  ∃ x : SharesSC I, fractionalSC I x ∧ ∀ i, T ≤ ∑ g, x i g * min T (I.v i g)

def values (I : Inst) : Matrix (Fin I.n) (Fin I.m) ℚ := Matrix.of I.v

def unitValue (I : Inst) (i : Fin I.n) (g : Fin I.m) : ℕ := ((values I).num i g).toNat

def grid (I : Inst) (k : ℕ) : ℚ := (k : ℚ) / (values I).den

def limit (I : Inst) : ℕ := ∑ i, ∑ g, unitValue I i g

/-- Search the inclusive interval [lo, hi]. A query at the upper midpoint
leaves at most half as many candidate indices, rounded up. -/
def search (query : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | t + 1, lo, hi =>
    let mid := (lo + hi + 1) / 2
    if query mid then search query t mid hi else search query t lo (mid - 1)


theorem optimum (I : Inst) : 0 ≤ opt I ∧
    ∃ (a : Alloc I) (i : Fin I.n), opt I = util I a i ∧ ∀ j, opt I ≤ util I a j := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.univ) ⟨fun _ => none, Finset.mem_univ _⟩ (score I)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.univ) ⟨⟨0, I.hn⟩, Finset.mem_univ _⟩ (util I a)
  have he : opt I = util I a i := ha.trans hi
  refine ⟨?_, a, i, he, ?_⟩
  · rw [he]
    exact Finset.sum_nonneg fun g _ => by split <;> [exact I.nonneg _ _; exact le_rfl]
  · intro j
    exact ha.le.trans (Finset.inf'_le (util I a) (Finset.mem_univ j))

theorem feasible_zero (I : Inst) : feasible I 0 := by
  refine ⟨fun _ _ => 0, ?_, ?_⟩ <;> simp [fractionalSC]

theorem feasible_iff_normalized (I : Inst) {T : ℚ} (hT : 0 < T) :
    feasible I T ↔ ∃ x : SharesSC I, fractionalSC I x ∧
      ∀ i, 1 ≤ ∑ g, x i g * min 1 (I.v i g / T) := by
  unfold feasible
  refine exists_congr fun x => and_congr_right fun _ => forall_congr' fun i => ?_
  rw [← div_le_div_iff_of_pos_right hT, div_self hT.ne', Finset.sum_div]
  simp_rw [mul_div_assoc, ← min_div_div_right hT.le, div_self hT.ne']

theorem grid_properties (I : Inst) :
    (∀ k, 0 ≤ grid I k) ∧ Monotone (grid I) ∧
      ∀ i g, grid I (unitValue I i g) = I.v i g := by
  have hd : 0 < ((values I).den : ℚ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Matrix.den_ne_zero _))
  refine ⟨fun k => div_nonneg (Nat.cast_nonneg _) hd.le, ?_, ?_⟩
  · intro k l h
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) hd.le
  · intro i g
    have hq : ((values I).num i g : ℚ) / (values I).den = I.v i g :=
      Matrix.num_div_den (values I) i g
    have hnum : 0 ≤ ((values I).num i g : ℚ) := by
      have := (div_eq_iff hd.ne').mp hq
      rw [this]
      exact mul_nonneg (I.nonneg i g) hd.le
    have hz : 0 ≤ (values I).num i g := by exact_mod_cast hnum
    unfold grid unitValue
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hz, hq]

/-- Each stage halves the remaining index difference. -/
theorem search_spec (query : ℕ → Bool)
    (hm : ∀ i j, i ≤ j → query j = true → query i = true)
    (n : ℕ) (hz : query 0 = true) :
    let k := search query n.size 0 n
    query k = true ∧ k ≤ n ∧ ∀ i ≤ n, query i = true → i ≤ k := by
  suffices h : ∀ t lo hi : ℕ, lo ≤ hi → hi < lo + 2 ^ t → query lo = true →
      let k := search query t lo hi
      query k = true ∧ k ≤ hi ∧ ∀ i ≤ hi, query i = true → i ≤ k by
    exact h _ 0 n (Nat.zero_le n) (by simpa using (Nat.size_le.mp le_rfl : n < 2^n.size)) hz
  intro t
  induction t with
  | zero =>
    intro lo hi hl hb hq
    simp only [search, pow_zero] at *
    exact ⟨hq, hl, fun _ h _ => by omega⟩
  | succ t ih =>
    intro lo hi hl hb hq
    rw [pow_succ] at hb
    let mid := (lo + hi + 1) / 2
    simp only [search]
    by_cases hm' : query mid = true
    · rw [ite_eq_left hm']
      exact ih mid hi (by omega) (by omega) hm'
    · rw [ite_eq_right hm']
      obtain ⟨hp, hle, hmax⟩ := ih lo (mid - 1) (by
        have : mid ≠ lo := by intro he; exact hm' (he ▸ hq)
        omega) (by omega) hq
      refine ⟨hp, hle.trans (by omega), fun i hi' qi => hmax i ?_ qi⟩
      by_contra! h
      exact hm' (hm mid i (by omega) qi)

theorem opt_feasible (I : Inst) : feasible I (opt I) := by
  obtain ⟨hn, a, _, _, hu⟩ := optimum I
  let x : SharesSC I := fun i g => if a g = some i then 1 else 0
  refine ⟨x, ⟨?_, ?_⟩, ?_⟩
  · intro i g
    unfold x
    split <;> norm_num
  · intro g
    cases h : a g <;> simp [x, h]
  · intro i
    by_cases hi : ∃ g, a g = some i ∧ opt I ≤ I.v i g
    · obtain ⟨g, hg, hv⟩ := hi
      have hnn : ∀ g ∈ Finset.univ, 0 ≤ x i g * min (opt I) (I.v i g) := by
        intro j _
        apply mul_nonneg _ (le_min hn (I.nonneg i j))
        unfold x
        split <;> norm_num
      simpa [x, hg, min_eq_left hv] using Finset.single_le_sum hnn (Finset.mem_univ g)
    · refine (hu i).trans (Finset.sum_le_sum fun g _ => ?_)
      by_cases hg : a g = some i
      · have hv : I.v i g < opt I := lt_of_not_ge (fun h => hi ⟨g, hg, h⟩)
        simp [x, hg, min_eq_right hv.le]
      · simp [x, hg]

theorem feasible_mono (I : Inst) {S T : ℚ} (hs : 0 ≤ S) (hle : S ≤ T)
    (ht : feasible I T) : feasible I S := by
  rcases hs.eq_or_lt with rfl | hp
  · exact feasible_zero I
  obtain ⟨x, hx, hu⟩ := (feasible_iff_normalized I (hp.trans_le hle)).mp ht
  refine (feasible_iff_normalized I hp).mpr ⟨x, hx, fun i => ?_⟩
  refine (hu i).trans (Finset.sum_le_sum fun g _ => ?_)
  exact mul_le_mul_of_nonneg_left (min_le_min le_rfl
    (div_le_div_of_nonneg_left (I.nonneg _ _) hp hle)) (hx.1 i g)

theorem opt_on_grid (I : Inst) : ∃ k ≤ limit I, opt I = grid I k := by
  obtain ⟨_, a, i, he, _⟩ := optimum I
  let f (g : Fin I.m) := if a g = some i then unitValue I i g else 0
  refine ⟨∑ g, f g, ?_, ?_⟩
  · calc
      _ ≤ ∑ g, unitValue I i g := by
        refine Finset.sum_le_sum fun g _ => ?_
        unfold f
        split <;> simp
      _ ≤ limit I := Finset.single_le_sum (f := fun j => ∑ g, unitValue I j g)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  · rw [he]
    unfold util grid
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h : a g = some i
    · simpa [f, h, grid] using ((grid_properties I).2.2 i g).symm
    · simp [f, h]

theorem utility_dominates (I : Inst) (T : ℚ) (a : Alloc I) (i : Fin I.n) :
    cappedUtility I T a i ≤ util I a i := by
  apply Finset.sum_le_sum
  intro g _
  split
  · exact min_le_right _ _
  · exact le_rfl

theorem mean_capped (I : Inst) (T : ℚ) (p : Mix I) (x : SharesSC I)
    (hm : ∀ i g, (p.map fun t => if t.2 g = some i then t.1 else 0).sum = x i g)
    (i : Fin I.n) :
    (p.map fun t => t.1 * cappedUtility I T t.2 i).sum =
      ∑ g, x i g * min T (I.v i g) := by
  simp only [cappedUtility, Finset.mul_sum]
  rw [SlotInput.sum_over_list]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← hm, ← List.sum_map_mul_right]
  simp [ite_mul, mul_ite]

open scoped Classical in
/-- The width argument uses a single failing outcome as a strict upper
bound on every other realization after adding the cap. -/
theorem width_tail {α : Type} (l : List α) (w z : α → ℝ) (P : α → Prop) (T ε : ℝ)
    (hpos : ∀ a ∈ l, 0 < w a) (hsum : (l.map w).sum = 1)
    (hme : T ≤ (l.map fun a => w a * z a).sum)
    (hT : 0 ≤ T) (he : 0 < ε)
    (hwidth : ∀ a ∈ l, ∀ b ∈ l, z a ≤ z b + T)
    (hfail : ∀ a ∈ l, ¬ P a → z a < ε * T) :
    1 - ε < (l.map fun a => if P a then w a else 0).sum := by
  by_cases all : ∀ a ∈ l, P a
  · have eq : (l.map fun a => if P a then w a else 0) = l.map w :=
      List.map_congr_left (fun a ha => ite_eq_left (all a ha))
    rw [eq, hsum]
    linarith
  push Not at all
  obtain ⟨b, hb, hbad⟩ := all
  let good (a : α) := if P a then w a else 0
  have hlt (a : α) (ha : a ∈ l) :
      w a * z a < w a * (ε * T) + good a * T := by
    have hp := hpos a ha
    unfold good
    split
    · rw [← mul_add]
      exact mul_lt_mul_of_pos_left ((hwidth a ha b hb).trans_lt
        (add_lt_add_left (hfail b hb hbad) _)) hp
    · next hn =>
      rw [zero_mul, add_zero]
      exact mul_lt_mul_of_pos_left (hfail a ha hn) hp
  have hs := hme.trans_lt (List.sum_lt_sum _ _
    (fun a ha => (hlt a ha).le) ⟨b, hb, hlt _ hb⟩)
  rw [List.sum_map_add, List.sum_map_mul_right, List.sum_map_mul_right, hsum, one_mul] at hs
  change 1 - ε < (l.map good).sum
  by_contra! hn
  linarith [mul_le_mul_of_nonneg_right hn hT]

theorem target_spec (I : Inst) (query : ℕ → Bool)
    (hq : ∀ k, query k = true ↔ feasible I (grid I k)) :
    let T := grid I (search query (limit I).size 0 (limit I))
    opt I ≤ T ∧ 0 ≤ T ∧ feasible I T := by
  obtain ⟨hn, hm, _⟩ := grid_properties I
  have hmon (i j) (hij : i ≤ j) (hj : query j = true) : query i = true :=
    (hq i).mpr (feasible_mono I (hn i) (hm hij) ((hq j).mp hj))
  have hz : query 0 = true := (hq 0).mpr (by simpa [grid] using feasible_zero I)
  obtain ⟨hp, _, he⟩ := search_spec query hmon (limit I) hz
  obtain ⟨k, hk, ek⟩ := opt_on_grid I
  refine ⟨?_, hn _, (hq _).mp hp⟩
  rw [ek]
  apply hm
  exact he k hk ((hq k).mpr (ek ▸ opt_feasible I))

/-- Given any feasible threshold, slot rounding supplies the mean and range
inputs to the tail inequality. -/
theorem rounded_target (I : Inst) (T : ℚ) (hT : 0 ≤ T) (hf : feasible I T)
    (hm : 0 < I.m) :
    ∃ p : Mix I, distributionSC I p ∧ p.length ≤ (I.m + I.n)^2 ∧
      (∀ i, T ≤ (p.map fun t => t.1 * cappedUtility I T t.2 i).sum) ∧
      ∀ t ∈ p, ∀ u ∈ p, ∀ i, cappedUtility I T t.2 i ≤ cappedUtility I T u.2 i + T := by
  obtain ⟨x, hx, hu⟩ := hf
  obtain ⟨p, hd, hl, hmarg, hw⟩ := SlotInput.exists_lottery ⟨I, x, hx, T, hT, hm⟩
  refine ⟨p, hd, hl, fun i => ?_, hw⟩
  rw [mean_capped I T p x hmarg]
  exact hu i

open scoped Classical in
theorem success_bound (I : Inst) (T : ℚ) (p : Mix I)
    (hd : distributionSC I p) (hT : 0 ≤ T)
    (hme : ∀ i, T ≤ (p.map fun t => t.1 * cappedUtility I T t.2 i).sum)
    (hw : ∀ t ∈ p, ∀ u ∈ p, ∀ i, cappedUtility I T t.2 i ≤ cappedUtility I T u.2 i + T)
    (i : Fin I.n) (ε : ℝ) (he : 0 < ε) :
    1 - ε < (p.map fun t => if ε * (T : ℝ) ≤ (util I t.2 i : ℝ)
      then (t.1 : ℝ) else 0).sum := by
  have hmass : (p.map fun t => (t.1 : ℝ)).sum = 1 := by
    simpa [List.map_map, Function.comp_def] using
      congrArg (fun x : ℚ => (x : ℝ)) hd.2
  have hm : (T : ℝ) ≤ (p.map fun t => (t.1 : ℝ) * (cappedUtility I T t.2 i : ℝ)).sum := by
    simpa [List.map_map, Function.comp_def] using
      (show (T : ℝ) ≤ ((p.map fun t => t.1 * cappedUtility I T t.2 i).sum : ℚ) by
        exact_mod_cast hme i)
  apply width_tail p (fun t => (t.1 : ℝ)) (fun t => (cappedUtility I T t.2 i : ℝ))
    (fun t => ε * (T : ℝ) ≤ (util I t.2 i : ℝ)) T ε
    (fun t ht => by exact_mod_cast hd.1 t ht) hmass hm (by exact_mod_cast hT) he
  · intro a ha b hb
    exact_mod_cast hw a ha b hb i
  · intro a _ hf
    exact lt_of_le_of_lt (by exact_mod_cast utility_dominates I T a.2 i)
      (lt_of_not_ge hf)

open scoped Classical in
theorem average_count (I : Inst) (p : Mix I) (P : Alloc I → Fin I.n → Prop)
    (ε : ℝ) (hd : distributionSC I p)
    (h : ∀ i, 1 - ε < (p.map fun t => if P t.2 i then (t.1 : ℝ) else 0).sum) :
    ∃ t ∈ p, (1 - ε) * I.n < ((Finset.univ.filter (P t.2)).card : ℝ) := by
  let w (t : ℚ × Alloc I) := (t.1 : ℝ)
  let count (a : Alloc I) := ((Finset.univ.filter (P a)).card : ℝ)
  have hsum : (p.map w).sum = 1 := by
    simpa [w, List.map_map, Function.comp_def] using
      congrArg (fun x : ℚ => (x : ℝ)) hd.2
  have exchange (l : Mix I) :
      (∑ i, (l.map fun t => if P t.2 i then (t.1 : ℝ) else 0).sum) =
      (l.map fun t => w t * count t.2).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
      congr 1
      simp only [w, count, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  have hl : (1 - ε) * I.n < (p.map fun t => w t * count t.2).sum := by
    rw [← exchange, mul_comm]
    simpa [mul_sub] using Finset.sum_lt_sum_of_nonempty
      (show (Finset.univ : Finset (Fin I.n)).Nonempty from ⟨⟨0, I.hn⟩, Finset.mem_univ _⟩)
      (fun i _ => h i)
  by_contra! hn
  have hle : (p.map fun t => w t * count t.2).sum ≤
      (p.map fun t => w t * ((1 - ε) * I.n)).sum :=
    List.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hn t ht)
      (by exact_mod_cast (hd.1 t ht).le : 0 ≤ (t.1 : ℝ))
  rw [List.sum_map_mul_right, hsum, one_mul] at hle
  exact hl.not_ge hle

theorem empty_goods (I : Inst) (hm : I.m = 0) :
    opt I = 0 ∧ distributionSC I [(1, fun _ => none)] ∧
    1 ≤ (I.m + I.n)^2 ∧ agentGuarantee I [(1, fun _ => none)] := by
  obtain ⟨_, a, i, he, _⟩ := optimum I
  have hzero (b : Alloc I) (j : Fin I.n) : util I b j = 0 :=
    Finset.sum_eq_zero fun g _ => by have := g.isLt; omega
  have ho := he.trans (hzero _ _)
  refine ⟨ho, by simp [distributionSC], ?_, ?_⟩
  · have := I.hn
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · intro j
    refine ⟨by simp [ho, hzero], ?_⟩
    intro ε he _
    simp [reachesSC, ho, hzero, he]

/-- An integral count strictly exceeding n−k also strictly exceeds
(1−ε)n whenever k = ceil(εn). -/
theorem transfer_count (n k c : ℕ) (ε : ℝ) (he : 0 < ε) (hk : ⌈ε * n⌉₊ = k)
    (hc : (n : ℝ) - k < c) : (1 - ε) * n < c := by
  have hnat : n < c + k := by exact_mod_cast (sub_lt_iff_lt_add.mp hc)
  have hceil : (k : ℝ) < ε * n + 1 := by
    rw [← hk]
    exact Nat.ceil_lt_add_one (by positivity)
  have hsucc : (n : ℝ) + 1 ≤ (c : ℝ) + k := by exact_mod_cast hnat
  linarith

theorem support_bound (I : Inst) :
    (I.m + I.n)^2 ≤ 1 * (bits I + 1)^2 := by
  have tab_bound {n k : ℕ} (f : Fin n → Word) (h : ∀ i, k ≤ (f i).length) :
      n * (k+1) ≤ (tab f).length := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h' := ih (fun i => f i.succ) (fun i => h i.succ)
      have h0 := h 0
      rw [Nat.succ_mul]
      simp only [tab, pack, List.ofFn_succ, List.flatMap_cons, List.length_append,
        frame, List.length_replicate, List.length_cons] at *
      omega
  let rows (i : Fin I.n) := tab fun g => ratBits (I.v i g)
  have hi (i : Fin I.n) : I.m ≤ (rows i).length := by
    simpa [rows] using tab_bound (k := 0) (fun g => ratBits (I.v i g)) (fun _ => Nat.zero_le _)
  have hlen : I.n * (I.m + 1) ≤ (tab rows).length := by
    exact tab_bound rows hi
  have hmul : I.m ≤ I.n * I.m := Nat.le_mul_of_pos_left _ I.hn
  have htab : (tab rows).length ≤ bits I := by
    change (tab rows).length ≤ (pack [natBits I.n, natBits I.m, tab rows]).length
    simp only [pack, List.flatMap_cons, List.flatMap_nil, List.length_append,
      frame, List.length_replicate, List.length_cons, List.length_nil]
    omega
  rw [Nat.mul_add, Nat.mul_one] at hlen
  rw [one_mul]
  exact Nat.pow_le_pow_left (by omega) _

theorem guarantee (I : Inst) (T : ℚ) (p : Mix I)
    (hd : distributionSC I p) (ht : opt I ≤ T)
    (hme : ∀ i, T ≤ (p.map fun t => t.1 * cappedUtility I T t.2 i).sum)
    (hw : ∀ t ∈ p, ∀ u ∈ p, ∀ i, cappedUtility I T t.2 i ≤ cappedUtility I T u.2 i + T) :
    agentGuarantee I p := by
  intro i
  have ht0 := (optimum I).1.trans ht
  refine ⟨ht.trans ((hme i).trans ?_), ?_⟩
  · exact List.sum_le_sum fun t h =>
      mul_le_mul_of_nonneg_left (utility_dominates I T t.2 i) (hd.1 t h).le
  · intro ε he _
    apply (success_bound I T p hd ht0 hme hw i ε he).trans_le
    refine List.sum_le_sum fun t h => ?_
    by_cases hT : ε * (T : ℝ) ≤ (util I t.2 i : ℝ)
    · have hr : reachesSC I t.2 ε i :=
        (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) he.le).trans hT
      simp [hT, hr]
    · rw [ite_eq_right hT]
      split
      · exact_mod_cast (hd.1 t h).le
      · exact le_rfl

/-- The implemented comparison only needs rationals, even for a threshold
index obtained by rounding up a real number. -/
def meets (I : Inst) (T : ℚ) (k : ℕ) (a : Alloc I) (i : Fin I.n) : Prop :=
  (k : ℚ) / I.n * T ≤ util I a i

open scoped Classical in
def tally (I : Inst) (T : ℚ) (k : ℕ) (a : Alloc I) : ℕ :=
  (Finset.univ.filter (meets I T k a)).card

open scoped Classical in
/-- Any maximizer of the observable tally works at all thresholds with
the specified ceiling, independently of the true optimum. -/
theorem selection (I : Inst) (T : ℚ) (p : Mix I)
    (hd : distributionSC I p) (ht : opt I ≤ T)
    (hme : ∀ i, T ≤ (p.map fun t => t.1 * cappedUtility I T t.2 i).sum)
    (hw : ∀ t ∈ p, ∀ u ∈ p, ∀ i, cappedUtility I T t.2 i ≤ cappedUtility I T u.2 i + T)
    (k : ℕ) (a : Alloc I) (ha : ∀ t ∈ p, tally I T k t.2 ≤ tally I T k a)
    (ε : ℝ) (he : 0 < ε) (hk : ⌈ε * I.n⌉₊ = k) : manyAgents I a ε := by
  have hn : 0 < (I.n : ℝ) := by exact_mod_cast I.hn
  let q : ℝ := k / (I.n : ℝ)
  have hq : ε ≤ q := by
    apply (le_div_iff₀ hn).mpr
    rw [← hk]
    exact Nat.le_ceil _
  have ht0 := (optimum I).1.trans ht
  have hm (b : Alloc I) (i : Fin I.n) :
      meets I T k b i ↔ q * (T : ℝ) ≤ (util I b i : ℝ) := by
    unfold meets q
    simpa using (show (k : ℚ) / I.n * T ≤ util I b i ↔
      (((k : ℚ) / I.n * T : ℚ) : ℝ) ≤ (util I b i : ℝ) from Rat.cast_le.symm)
  have hs (i : Fin I.n) :
      1 - q < (p.map fun t => if meets I T k t.2 i then (t.1 : ℝ) else 0).sum := by
    simp_rw [hm]
    exact success_bound I T p hd ht0 hme hw i q (he.trans_le hq)
  obtain ⟨t, htp, hcount⟩ := average_count I p (meets I T k) q hd hs
  have hnum : (I.n : ℝ) - k < (tally I T k a : ℝ) := by
    rw [sub_mul, one_mul, show q * I.n = (k : ℝ) from div_mul_cancel₀ _ hn.ne'] at hcount
    exact hcount.trans_le (by exact_mod_cast ha t htp)
  apply (transfer_count I.n k (tally I T k a) ε he hk hnum).trans_le
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have hm' := (hm a i).mp (Finset.mem_filter.mp hi).2
  exact le_trans (mul_le_mul hq (by exact_mod_cast ht) (by exact_mod_cast (optimum I).1)
    (he.le.trans hq)) hm'

/-- The mathematical lottery, including inputs with no goods. -/
theorem lottery_exists (I : Inst) : ∃ p : Mix I, distributionSC I p ∧
    p.length ≤ (I.m + I.n)^2 ∧ agentGuarantee I p := by
  rcases Nat.eq_zero_or_pos I.m with hm | hm
  · obtain ⟨_, hd, hl, hg⟩ := empty_goods I hm
    exact ⟨[(1, fun _ => none)], hd, hl, hg⟩
  obtain ⟨p, hd, hl, he, hw⟩ := rounded_target I (opt I) (optimum I).1 (opt_feasible I) hm
  exact ⟨p, hd, hl, guarantee I _ p hd le_rfl he hw⟩

/-- An index specifies an interval of real thresholds. Fix one maximizer
for that entire interval. In the empty instance every agent succeeds. -/
theorem deterministic_exists (I : Inst) (k : ℕ) :
    ∃ a : Alloc I, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ⌈ε * I.n⌉₊ = k → manyAgents I a ε := by
  classical
  rcases Nat.eq_zero_or_pos I.m with hm | hm
  · refine ⟨fun _ => none, fun ε he _ _ => ?_⟩
    obtain ⟨hz, _, _, _⟩ := empty_goods I hm
    have ha : ∀ i, reachesSC I (fun _ => none) ε i := by
      intro i
      simp [reachesSC, hz, util]
    have hn : 0 < (I.n : ℝ) := by exact_mod_cast I.hn
    simpa [manyAgents, ha] using
      (mul_lt_mul_of_pos_right (show 1 - ε < 1 by linarith) hn)
  obtain ⟨p, hd, _, he, hw⟩ := rounded_target I (opt I) (optimum I).1 (opt_feasible I) hm
  have hn : p.toFinset.Nonempty := by
    cases p with
    | nil => simp [distributionSC] at hd
    | cons t ts => exact ⟨t, by simp⟩
  obtain ⟨t, _, ht⟩ := Finset.exists_max_image p.toFinset (fun u => tally I (opt I) k u.2) hn
  exact ⟨t.2, fun ε hε _ hk => selection I _ p hd le_rfl he hw k t.2
    (fun u hu => ht u (List.mem_toFinset.mpr hu)) ε hε hk⟩

end Capped
end SantaClaus
