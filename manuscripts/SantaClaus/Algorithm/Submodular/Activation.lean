import SantaClaus.Algorithm.Submodular.Root
import SantaClaus.Algorithm.EstimatorBounds

/-! Deterministic activation and progress through the temporary node potential. -/
noncomputable section
open scoped Classical
namespace SantaClaus.Submodular

def temporary {s : SMExchangeInput} (a : ProcessState s) (u : FlowHistory s)
    (i : Agent s) : ℚ :=
  if sigma ≤ s.valuation i (a.setOfGoods u) then 0 else
    let loss : ℚ := lossSC s.projection.I.n s.projection.h
    (2 : ℚ) ^ ⌈loss * sigma⌉₊ *
      (1 - loss / (128 * (s.projection.I.m : ℚ))) ^ a.remaining u *
      ((a.selected u).map (fun r => 1 - loss * r.charge / 2)).prod

theorem ProcessState.mem_labels {s : SMExchangeInput} (a : ProcessState s) (i : Agent s) :
    i ∈ a.labels ↔ ∃ u ∈ a.active, u.head? = some i := by
  simp [ProcessState.labels]

theorem ProcessState.activate_active {s : SMExchangeInput} (a : ProcessState s)
    (v : FlowHistory s) : a.active ⊆ (a.activate v).active := by
  unfold ProcessState.activate
  split
  · exact Finset.Subset.rfl
  · split
    · exact Finset.Subset.rfl
    · exact Finset.subset_insert _ _

theorem ProcessState.activate_remaining {s : SMExchangeInput} (a : ProcessState s)
    {u v : FlowHistory s} (hu : u ∈ a.active) :
    (a.activate v).remaining u = a.remaining u := by
  unfold ProcessState.activate
  split
  · rfl
  · rename_i i hi
    split
    · rfl
    · rename_i hn
      have hv : u ≠ v := by
        intro h
        subst u
        exact hn ((a.mem_labels i).mpr ⟨v,hu,hi⟩)
      exact Function.update_of_ne hv _ _

private theorem activate_valid {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    {a : ProcessState s} (ha : a.valid D) {v : FlowHistory s}
    (hv : v ≠ [] ∧ v.length ≤ s.projection.h ∧ 0 < (t.flow v).mass) :
    (a.activate v).valid D := by
  unfold ProcessState.activate
  split
  · exact ha
  · rename_i i hi
    split
    · exact ha
    · rename_i hn
      have hlabel (u : FlowHistory s) (hu : u ∈ a.active) : u.head? ≠ some i :=
        fun h => hn ((a.mem_labels i).mpr ⟨u,hu,h⟩)
      refine ⟨?_,?_,?_,?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hv
        · exact ha.1 u hu
      · intro u w hu hw heq
        change u ∈ insert v a.active at hu
        change w ∈ insert v a.active at hw
        rcases Finset.mem_insert.mp hu with he | hu
        · subst u
          rcases Finset.mem_insert.mp hw with he | hw
          · exact he.symm
          · exact (hlabel w hw (heq.symm.trans hi)).elim
        · rcases Finset.mem_insert.mp hw with he | hw
          · subst w
            exact (hlabel u hu (heq.trans hi)).elim
          · exact ha.2.1 u w hu hw heq
      · intro u
        by_cases hu : u = v
        · subst u
          simp
        · simp only [Function.update_of_ne hu]
          exact ⟨(ha.2.2.1 u).1,fun h => (ha.2.2.1 u).2
            (fun g => h (Finset.mem_insert_of_mem g))⟩
      · intro r hr
        obtain ⟨h1,h2,h3⟩ := ha.2.2.2 r hr
        exact ⟨Finset.mem_insert_of_mem h1,h2,h3⟩

theorem step_valid {s : SMExchangeInput} {t : SMFlow s} (D : PathData t) (he : Explicit t)
    {a : ProcessState s} (ha : a.valid D) {u : FlowHistory s} (hu : u ∈ a.active)
    {p : Option (LocalPath s)} (hp : ∀ q, p = some q → q ∈ D.paths u) :
    (step a u p).valid D := by
  let b := { a with remaining := Function.update a.remaining u (a.remaining u - 1) }
  have hb : b.valid D := by
    refine ⟨ha.1,ha.2.1,?_,ha.2.2.2⟩
    intro v
    by_cases hv : v = u
    · subst v
      have hle : a.remaining u - 1 ≤ s.projection.I.m :=
        (Nat.sub_le _ _).trans ((ha.2.2.1 u).1)
      exact ⟨by simpa [b] using hle, fun hh => (hh hu).elim⟩
    · exact ⟨by simpa only [b, Function.update_of_ne hv] using (ha.2.2.1 v).1,
        fun h => by simpa only [b, Function.update_of_ne hv] using (ha.2.2.1 v).2 h⟩
  cases p with
  | none => exact hb
  | some p =>
    let c : ProcessState s :=
      { b with recorded := a.recorded ++ [RecordedPath.mk u p (gain (a.setOfGoods u) p)] }
    have hc : c.valid D := by
      refine ⟨hb.1,hb.2.1,hb.2.2.1,?_⟩
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact ha.2.2.2 r hr
      · have h := List.mem_singleton.mp hr
        subst r
        exact ⟨hu,hp p rfl,(s.valuation p.trail.1).marginal_nonneg _ _⟩
    change ((p.child u).elim c (fun v => c.activate v)).valid D
    cases h : p.child u with
    | none => exact hc
    | some v =>
      have hlive := ha.1 u hu
      exact activate_valid hc (D.child_live he hlive.1 hlive.2.1 hlive.2.2 (hp p rfl) h)

theorem path_gain_bounds {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (u : FlowHistory s) (p : LocalPath s) (hp : p ∈ D.paths u) (S : Finset (Good s)) :
    0 ≤ gain S p ∧ gain S p ≤ s.delta := by
  obtain ⟨g,gs,ht,_,hd,_⟩ := (D.legal u p hp).2.2
  have he : g = p.first := by simpa [ht] using p.first_eq
  have hs : s.valuation p.trail.1 {p.first} = s.projection.I.v p.trail.1 p.first :=
    (s.singleton p.trail.1 p.first).symm
  refine ⟨(s.valuation p.trail.1).marginal_nonneg _ _,
    ((s.valuation p.trail.1).marginal_le_singleton S p.first).trans ?_⟩
  rw [hs, ← he]
  exact hd.le

private theorem loss_rounds_lower {n h : ℕ} (hn : 0 < n) :
    256 * (roundsLog n + 4) ≤ lossSC n h := by
  have hL : 1 ≤ roundsLog n := (roundsLog_bounds hn).2.2.2.1
  have ha : roundsLog n + 4 ≤ (4 * roundsLog n)^2 := by nlinarith
  have hb : 256 ≤ 2^16 * congestionSC n h := by
    have hκ : 1 ≤ congestionSC n h := congestion_pos n h
    omega
  exact (Nat.mul_le_mul hb ha).trans (loss_reserve n h _ le_rfl)

private theorem initial_marker_bound {n h m : ℕ} (hn : 0 < n) (hm : lossSC n h < m) :
    (2 : ℚ) ^ ⌈(lossSC n h : ℚ) * sigma⌉₊ *
      (1 - (lossSC n h : ℚ) / (128 * (m : ℚ))) ^ m < 1 / (8 * (n : ℚ)) := by
  let G := lossSC n h
  let L := roundsLog n
  let k := ⌈(G : ℚ) * sigma⌉₊
  have hGR : (0 : ℝ) ≤ G := by positivity
  have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt hm
  have hmG : (G : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hceilQ : (k : ℚ) < (G : ℚ) * sigma + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by positivity) (by norm_num [sigma]))
  have hceil : (k : ℝ) < (G : ℝ) * (sigma : ℝ) + 1 := by exact_mod_cast hceilQ
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog' : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hsigma : (sigma : ℝ) = 1 / 512 := by norm_num [sigma]
  have hbase : (0 : ℝ) ≤ 1 - (G : ℝ) / (128 * (m : ℝ)) := by
    apply sub_nonneg.mpr
    exact (div_le_one₀ (by positivity)).mpr (by linarith)
  have hebase : (1 : ℝ) - (G : ℝ) / (128 * (m : ℝ)) ≤
      Real.exp (-(G : ℝ) / (128 * (m : ℝ))) := by
    convert Real.add_one_le_exp (-(G : ℝ) / (128 * (m : ℝ))) using 1
    ring
  have hp := pow_le_pow_left₀ hbase hebase m
  rw [← Real.exp_nat_mul, show (m : ℝ) * (-(G : ℝ) / (128 * (m : ℝ))) =
    -(G : ℝ) / 128 by field_simp] at hp
  have hL : (L : ℝ) + 4 ≤ (G : ℝ) / 256 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 256)).mpr
    have h : (256 : ℝ) * ((L : ℝ) + 4) ≤ (G : ℝ) := by exact_mod_cast loss_rounds_lower (h := h) hn
    linarith
  have hpow : (2 : ℝ) ^ k * (1 - (G : ℝ) / (128 * (m : ℝ))) ^ m ≤
      2 * Real.exp (-(G : ℝ) / 256) := calc
    _ ≤ (2 : ℝ) ^ k * Real.exp (-(G : ℝ) / 128) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = Real.exp ((k : ℝ) * Real.log 2 - (G : ℝ) / 128) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num),
        show -(G : ℝ) / 128 = -((G : ℝ) / 128) by ring, Real.exp_neg, ← div_eq_mul_inv]
    _ ≤ _ := by
      rw [show (2 : ℝ) = Real.exp (Real.log 2) by rw [Real.exp_log (by norm_num)],
        ← Real.exp_add, Real.log_exp]
      apply Real.exp_le_exp.mpr
      rw [hsigma] at hceil
      have h₁ := mul_le_mul_of_nonneg_right hceil.le hlog'
      have h₂ := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (G : ℝ) / 512 by positivity)
      nlinarith
  have hlarge : (16 : ℝ) * n < Real.exp ((G : ℝ) / 256) := calc
    _ < (2 : ℝ) ^ (L + 4) := by
      have hpowN := (roundsLog_bounds hn).2.2.2.2
      have hpowR : (2 : ℝ) * n ≤ (2 : ℝ)^L := by exact_mod_cast hpowN
      rw [pow_add]
      norm_num
      linarith
    _ = Real.exp (((L + 4 : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    _ ≤ _ := Real.exp_le_exp.mpr (by
      push_cast
      exact (mul_le_of_le_one_right (by positivity) hlog).trans hL)
  have hsmall : 2 * Real.exp (-(G : ℝ) / 256) < 1 / (8 * (n : ℝ)) := by
    rw [show -(G : ℝ) / 256 = -((G : ℝ) / 256) by ring, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_lt_div_iff₀ (Real.exp_pos _) (by positivity)).mpr (by linarith)
  change (2 : ℚ)^k * (1 - (G : ℚ) / (128 * (m : ℚ))) ^ m < 1 / (8 * (n : ℚ))
  apply (Rat.cast_lt (K := ℝ)).mp
  push_cast
  exact hpow.trans_lt hsmall

private theorem decay_products (G : ℚ) (l : List ℚ)
    (h : ∀ a ∈ l, 0 ≤ G * a ∧ G * a ≤ 1) :
    Real.exp (-Real.log 2 * (G : ℝ) * (l.sum : ℝ)) ≤
      ((l.map (fun a => 1 - G * a / 2)).prod : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    let z : ℝ := (G : ℝ) * (a : ℝ)
    have hz := h a List.mem_cons_self
    have hz₀ : 0 ≤ z := by dsimp [z]; exact_mod_cast hz.1
    have hz₁ : z ≤ 1 := by dsimp [z]; exact_mod_cast hz.2
    have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 2))
      (sub_nonneg.mpr hz₁) hz₀ (show 1 - z + z = 1 by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hc
    have hl : Real.exp (-Real.log 2 * (G : ℝ) * (a : ℝ)) ≤ 1 - z / 2 := by
      have harg : -Real.log 2 * (G : ℝ) * (a : ℝ) = z * -Real.log 2 := by dsimp [z]; ring
      rw [harg]
      linarith
    simp only [List.sum_cons, List.map_cons, List.prod_cons, Rat.cast_add, Rat.cast_mul,
      Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat]
    rw [mul_add, Real.exp_add]
    exact mul_le_mul hl (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
      (Real.exp_nonneg _) (by linarith)

private theorem depletion_marker_bound (G : ℚ) (hG : 0 ≤ G) (l : List ℚ)
    (h : ∀ a ∈ l, 0 ≤ G * a ∧ G * a ≤ 1) (hs : l.sum ≤ sigma) :
    1 ≤ (2 : ℚ) ^ ⌈G * sigma⌉₊ * (l.map (fun a => 1 - G * a / 2)).prod := by
  let k := ⌈G * sigma⌉₊
  have hsum : G * l.sum ≤ k := (mul_le_mul_of_nonneg_left hs hG).trans (Nat.le_ceil _)
  have hsum' : (G : ℝ) * (l.sum : ℝ) ≤ (k : ℝ) := by exact_mod_cast hsum
  have hpos := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  have hr := decay_products G l h
  have hfinal : (1 : ℝ) ≤ (2 : ℝ)^k * ((l.map fun a => 1 - G * a / 2).prod : ℝ) := calc
    _ ≤ Real.exp (((k : ℝ) - (G : ℝ) * (l.sum : ℝ)) * Real.log 2) :=
      Real.one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr hsum') hpos)
    _ = (2 : ℝ)^k * Real.exp (-Real.log 2 * (G : ℝ) * (l.sum : ℝ)) := by
      rw [sub_mul, Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num),
        div_eq_mul_inv, ← Real.exp_neg]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)
  exact_mod_cast hfinal

private theorem active_card_le {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    {a : ProcessState s} (ha : a.valid D) : a.active.card ≤ s.projection.I.n := by
  let first := fun u : FlowHistory s => u.head?.getD (⟨0,s.projection.I.hn⟩ : Agent s)
  have hinj : Set.InjOn first ↑a.active := by
    intro u hu v hv he
    apply ha.2.1 u v hu hv
    have hU := (ha.1 u hu).1
    have hV := (ha.1 v hv).1
    cases u with
    | nil => exact (hU rfl).elim
    | cons i u =>
      cases v with
      | nil => exact (hV rfl).elim
      | cons j v => exact congrArg some he
  calc
    a.active.card = (a.active.image first).card := (Finset.card_image_iff.mpr hinj).symm
    _ ≤ s.projection.I.n := by simpa using Finset.card_le_univ (a.active.image first)

def remainingWork {s : SMExchangeInput} (a : ProcessState s) : ℕ :=
  (s.projection.I.n - a.active.card) * s.projection.I.m +
    ∑ u ∈ a.active, a.remaining u

theorem remainingWork_le {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    {a : ProcessState s} (ha : a.valid D) :
    remainingWork a ≤ s.projection.I.n * s.projection.I.m := by
  have hsum : (∑ u ∈ a.active, a.remaining u) ≤ a.active.card * s.projection.I.m := calc
    _ ≤ ∑ _u ∈ a.active, s.projection.I.m := Finset.sum_le_sum fun u _ => (ha.2.2.1 u).1
    _ = _ := by simp
  unfold remainingWork
  refine (Nat.add_le_add_left hsum _).trans_eq ?_
  rw [← Nat.add_mul, Nat.sub_add_cancel (active_card_le ha)]

private theorem remainingWork_cancel {s : SMExchangeInput} (a : ProcessState s)
    (u : FlowHistory s) : remainingWork (cancel a u) ≤ remainingWork a := by
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro v _
  by_cases h : v = u
  · subst v
    simp [cancel]
  · simp [cancel, Function.update_of_ne h]

private theorem remainingWork_activate {s : SMExchangeInput} {t : SMFlow s}
    {D : PathData t} {a : ProcessState s} (ha : a.valid D) {v : FlowHistory s}
    (hv : v ≠ [] ∧ v.length ≤ s.projection.h ∧ 0 < (t.flow v).mass) :
    remainingWork (a.activate v) = remainingWork a := by
  have hcard := active_card_le (activate_valid ha hv)
  cases hi : v.head? with
  | none => simp [ProcessState.activate, hi]
  | some i =>
    by_cases hl : i ∈ a.labels
    · simp [ProcessState.activate, hi, hl]
    · have hv' : v ∉ a.active := fun h => hl ((a.mem_labels i).mpr ⟨v,h,hi⟩)
      simp only [ProcessState.activate, hi, hl, ite_false] at hcard ⊢
      change (insert v a.active).card ≤ s.projection.I.n at hcard
      rw [Finset.card_insert_of_notMem hv'] at hcard
      unfold remainingWork
      simp only [Finset.card_insert_of_notMem hv', Finset.sum_insert hv', Function.update_self]
      have he : (∑ u ∈ a.active, Function.update a.remaining v s.projection.I.m u) =
          ∑ u ∈ a.active, a.remaining u := by
        exact Finset.sum_congr rfl fun u hu => Function.update_of_ne (ne_of_mem_of_not_mem hu hv') _ _
      rw [he, show s.projection.I.n - a.active.card =
        (s.projection.I.n - (a.active.card + 1)) + 1 by omega, Nat.add_mul, one_mul]
      omega

private theorem step_remaining {s : SMExchangeInput} (a : ProcessState s)
    {u : FlowHistory s} (hu : u ∈ a.active) (p : Option (LocalPath s)) :
    (step a u p).remaining u = a.remaining u - 1 := by
  cases p with
  | none => simp [step]
  | some p =>
    let b : ProcessState s :=
      { a with remaining := Function.update a.remaining u (a.remaining u - 1)
               recorded := a.recorded ++ [⟨u,p,gain (a.setOfGoods u) p⟩] }
    change ((p.child u).elim b (fun v => b.activate v)).remaining u = a.remaining u - 1
    cases h : p.child u with
    | none =>
      simp only [Option.elim_none]
      exact Function.update_self _ _ _
    | some v =>
      simp only [Option.elim_some]
      rw [ProcessState.activate_remaining (a := b) (hu := hu)]
      exact Function.update_self _ _ _

private theorem selected_step_same {s : SMExchangeInput} (a : ProcessState s)
    (u : FlowHistory s) (p : LocalPath s) :
    (step a u (some p)).selected u =
      a.selected u ++ [⟨u,p,gain (a.setOfGoods u) p⟩] := by
  unfold ProcessState.selected
  rw [step_recorded]
  simp

private theorem selected_step_other {s : SMExchangeInput} (a : ProcessState s)
    {u v : FlowHistory s} (h : v ≠ u) (p : Option (LocalPath s)) :
    (step a u p).selected v = a.selected v := by
  cases p with
  | none => rfl
  | some p =>
    unfold ProcessState.selected
    rw [step_recorded]
    simp [h.symm]

theorem goods_step_same {s : SMExchangeInput} (a : ProcessState s)
    (u : FlowHistory s) (p : LocalPath s) :
    (step a u (some p)).setOfGoods u = insert p.first (a.setOfGoods u) := by
  unfold ProcessState.setOfGoods
  rw [selected_step_same]
  simp [List.toFinset_append, Finset.union_singleton]

private theorem gain_sum_step {s : SMExchangeInput} (a : ProcessState s)
    (u : FlowHistory s) (i : Agent s) (p : LocalPath s) (hi : p.trail.1 = i) :
    (((step a u (some p)).selected u).map RecordedPath.charge).sum -
        ((a.selected u).map RecordedPath.charge).sum =
      s.valuation i ((step a u (some p)).setOfGoods u) - s.valuation i (a.setOfGoods u) := by
  rw [selected_step_same, goods_step_same]
  simp [gain, hi, SMValuation.marginal]

private theorem support_append_old {m : ℕ} (f : SMValuation m) (order : List (Fin m))
    {k : Fin m} (hk : k ∈ order) (g : Fin m) :
    f.supportWeights (order ++ [g]) k = f.supportWeights order k := by
  have hmem : k ∈ order ++ [g] := List.mem_append_left _ hk
  simp only [SMValuation.supportWeights, hmem, hk, ite_true, List.idxOf_append_of_mem hk,
    List.take_append_of_le_length (List.idxOf_lt_length_iff.mpr hk).le]

private theorem support_append_fresh {m : ℕ} (f : SMValuation m) (order : List (Fin m))
    {g : Fin m} (hg : g ∉ order) :
    f.supportWeights (order ++ [g]) g = f.marginal order.toFinset g := by
  have hmem : g ∈ order ++ [g] := List.mem_append_right _ (List.mem_singleton.mpr rfl)
  simp only [SMValuation.supportWeights, hmem, ite_true, List.idxOf_append, hg, ite_false,
    List.idxOf_cons_self, zero_add, List.take_append_of_le_length le_rfl, List.take_length]

private theorem step_support {s : SMExchangeInput} (a : ProcessState s)
    (u : FlowHistory s) (p : Option (LocalPath s))
    (hf : ∀ q, p = some q → q.first ∉ a.setOfGoods u)
    (ho : ∀ v, ((a.selected v).map (fun x => x.path.first)).Nodup)
    (hs : ∀ v r, r ∈ a.selected v → r.charge = (s.valuation r.path.trail.1).supportWeights
      ((a.selected v).map (fun x => x.path.first)) r.path.first) :
    (∀ v, (((step a u p).selected v).map (fun x => x.path.first)).Nodup) ∧
    (∀ v r, r ∈ (step a u p).selected v →
      r.charge = (s.valuation r.path.trail.1).supportWeights
        (((step a u p).selected v).map (fun x => x.path.first)) r.path.first) := by
  cases p with
  | none => exact ⟨ho,hs⟩
  | some p =>
    have hf' : p.first ∉ ((a.selected u).map fun x => x.path.first) := by
      simpa [ProcessState.setOfGoods] using hf p rfl
    constructor
    · intro v
      by_cases hv : v = u
      · subst v
        rw [selected_step_same, List.map_append, List.nodup_append]
        refine ⟨ho u, by simp, fun k hk j hj he => hf' ?_⟩
        have hj' : j = p.first := List.mem_singleton.mp hj
        rwa [← hj', ← he]
      · rw [selected_step_other a hv]
        exact ho v
    · intro v r hr
      by_cases hv : v = u
      · subst v
        rw [selected_step_same] at hr ⊢
        rcases List.mem_append.mp hr with hr | hr
        · rw [List.map_append]
          change r.charge =
            (s.valuation r.path.trail.1).supportWeights
              (((a.selected u).map fun a => a.path.first) ++ [p.first]) r.path.first
          rw [support_append_old _ _ (List.mem_map.mpr ⟨r,hr,rfl⟩)]
          exact hs u r hr
        · have he := List.mem_singleton.mp hr
          subst r
          rw [List.map_append]
          change gain (a.setOfGoods u) p = (s.valuation p.trail.1).supportWeights
            (((a.selected u).map fun a => a.path.first) ++ [p.first]) p.first
          exact (support_append_fresh _ _ hf').symm
      · rw [selected_step_other a hv] at hr ⊢
        exact hs v r hr

def chargesOK {s : SMExchangeInput} (a : ProcessState s) : Prop :=
  ∀ r ∈ a.recorded, 0 ≤ r.charge ∧ (lossSC s.projection.I.n s.projection.h : ℚ) * r.charge ≤ 1

private theorem charge_gain {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (u : FlowHistory s) (p : LocalPath s) (hp : p ∈ D.paths u) (S : Finset (Good s)) :
    0 ≤ gain S p ∧ (lossSC s.projection.I.n s.projection.h : ℚ) * gain S p ≤ 1 := by
  have h := path_gain_bounds D u p hp S
  refine ⟨h.1,?_⟩
  have hl : 0 < lossSC s.projection.I.n s.projection.h :=
    lt_of_lt_of_le (by positivity) (loss_rounds_lower s.projection.I.hn)
  rw [mul_comm]
  exact (le_div_iff₀ (show (0 : ℚ) < lossSC s.projection.I.n s.projection.h
    by exact_mod_cast hl)).mp h.2

private theorem charges_step {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (a : ProcessState s) (ha : chargesOK a) (u : FlowHistory s) (p : Option (LocalPath s))
    (hp : ∀ q, p = some q → q ∈ D.paths u) : chargesOK (step a u p) := by
  cases p with
  | none => exact ha
  | some p =>
    intro r hr
    rw [step_recorded] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ha r hr
    · have h := List.mem_singleton.mp hr
      subst r
      exact charge_gain D u p (hp p rfl) _

private def decayRate (s : SMExchangeInput) : ℚ :=
  1 - (lossSC s.projection.I.n s.projection.h : ℚ) / (128 * (s.projection.I.m : ℚ))

private theorem decayRate_pos {s : SMExchangeInput}
    (hm : lossSC s.projection.I.n s.projection.h < s.projection.I.m) : 0 < decayRate s := by
  have hG : (lossSC s.projection.I.n s.projection.h : ℚ) < s.projection.I.m := by exact_mod_cast hm
  have hm' : (0 : ℚ) < s.projection.I.m := by exact_mod_cast Nat.zero_lt_of_lt hm
  exact sub_pos.mpr ((div_lt_one₀ (by positivity)).mpr (by linarith))

private theorem selected_charges {s : SMExchangeInput} {a : ProcessState s} (ha : chargesOK a)
    (u : FlowHistory s) {r : RecordedPath s} (hr : r ∈ a.selected u) :
    0 ≤ r.charge ∧ (lossSC s.projection.I.n s.projection.h : ℚ) * r.charge ≤ 1 :=
  ha r (List.mem_filter.mp hr).1

private theorem marker_nonneg {s : SMExchangeInput} {a : ProcessState s} (ha : chargesOK a)
    (hm : lossSC s.projection.I.n s.projection.h < s.projection.I.m)
    (u : FlowHistory s) (i : Agent s) : 0 ≤ temporary a u i := by
  unfold temporary
  split
  · exact le_rfl
  · change 0 ≤ (2 : ℚ)^_ * decayRate s ^ a.remaining u * _
    refine mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (decayRate_pos hm).le _)) ?_
    apply List.prod_nonneg
    intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    linarith [(selected_charges ha u hr).2]

private theorem marker_initial {s : SMExchangeInput} {a : ProcessState s} (u : FlowHistory s)
    (i : Agent s) (hs : a.selected u = []) (hr : a.remaining u = s.projection.I.m)
    (hm : lossSC s.projection.I.n s.projection.h < s.projection.I.m) :
    temporary a u i ≤ 1 / (8 * (s.projection.I.n : ℚ)) := by
  unfold temporary
  split
  · positivity
  · simp only [hs, hr, List.map_nil, List.prod_nil, mul_one]
    exact (initial_marker_bound s.projection.I.hn hm).le

private theorem marker_detects {s : SMExchangeInput} {a : ProcessState s} (ha : chargesOK a)
    (u : FlowHistory s) (i : Agent s) (hr : a.remaining u = 0)
    (hv : s.valuation i (a.setOfGoods u) < sigma)
    (hs : ((a.selected u).map RecordedPath.charge).sum = s.valuation i (a.setOfGoods u)) :
    1 ≤ temporary a u i := by
  rw [temporary, ite_eq_right (not_le_of_gt hv)]
  simp only [hr, pow_zero, mul_one]
  have hsum : ((a.selected u).map RecordedPath.charge).sum ≤ sigma := hs.trans_le hv.le
  have h := depletion_marker_bound (lossSC s.projection.I.n s.projection.h : ℚ) (by positivity)
    ((a.selected u).map RecordedPath.charge) (fun x hx => by
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
      obtain ⟨h0,h1⟩ := selected_charges ha u hr
      exact ⟨mul_nonneg (by positivity) h0,h1⟩) hsum
  simpa only [List.map_map, Function.comp_def] using h

private def outcomeGain {s : SMExchangeInput} (a : ProcessState s) (u : FlowHistory s)
    (p : Option (LocalPath s)) : ℚ :=
  p.elim 0 (gain (a.setOfGoods u))

private theorem marker_step {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (a : ProcessState s) (ha : chargesOK a) (u : FlowHistory s) (i : Agent s)
    (hu : u ∈ a.active) (hr : 0 < a.remaining u)
    (hm : lossSC s.projection.I.n s.projection.h < s.projection.I.m)
    (hv : s.valuation i (a.setOfGoods u) < sigma)
    (p : Option (LocalPath s)) (hp : ∀ q, p = some q → q ∈ D.paths u) :
    decayRate s * temporary (step a u p) u i ≤
      temporary a u i * (1 - (lossSC s.projection.I.n s.projection.h : ℚ) * outcomeGain a u p / 2) := by
  let G : ℚ := lossSC s.projection.I.n s.projection.h
  let f := fun q : RecordedPath s => 1 - G * q.charge / 2
  let d := outcomeGain a u p
  have hd : 0 ≤ 1 - G * d / 2 := by
    cases p with
    | none => norm_num [d,outcomeGain]
    | some q =>
      have h := (charge_gain D u q (hp q rfl) (a.setOfGoods u)).2
      change 0 ≤ 1 - G * gain (a.setOfGoods u) q / 2
      linarith
  by_cases hnew : sigma ≤ s.valuation i ((step a u p).setOfGoods u)
  · rw [temporary, ite_eq_left hnew, mul_zero]
    exact mul_nonneg (marker_nonneg ha hm u i) hd
  · simp only [temporary, hnew, not_le_of_gt hv, ite_false]
    change decayRate s * ((2 : ℚ)^⌈G * sigma⌉₊ * decayRate s ^ (step a u p).remaining u *
      (((step a u p).selected u).map f).prod) ≤
      (2 : ℚ)^⌈G * sigma⌉₊ * decayRate s ^ a.remaining u * ((a.selected u).map f).prod *
        (1 - G * d / 2)
    have hprod : (((step a u p).selected u).map f).prod =
        ((a.selected u).map f).prod * (1 - G * d / 2) := by
      cases p with
      | none =>
        change ((a.selected u).map f).prod =
          ((a.selected u).map f).prod * (1 - G * (0 : ℚ) / 2)
        ring
      | some q =>
        rw [selected_step_same]
        simp [f,d,outcomeGain]
    rw [step_remaining a hu, hprod,
      show decayRate s ^ a.remaining u =
        decayRate s ^ (a.remaining u - 1) * decayRate s by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_of_lt hr)]]
    apply le_of_eq
    ring

private theorem cancel_valid {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    {a : ProcessState s} (ha : a.valid D) (u : FlowHistory s) :
    (cancel a u).valid D := by
  refine ⟨ha.1,ha.2.1,?_,ha.2.2.2⟩
  intro v
  by_cases hv : v = u
  · subst v
    simp [cancel]
  · simpa only [cancel, Function.update_of_ne hv] using ha.2.2.1 v

private theorem work_update {s : SMExchangeInput} (a : ProcessState s)
    (u : FlowHistory s) (hu : u ∈ a.active) (j : ℕ) :
    remainingWork { a with remaining := Function.update a.remaining u j } + a.remaining u =
      remainingWork a + j := by
  unfold remainingWork
  rw [← Finset.sum_erase_add a.active _ hu, ← Finset.sum_erase_add a.active a.remaining hu]
  simp only [Function.update_self]
  have he : (∑ v ∈ a.active.erase u, Function.update a.remaining u j v) =
      ∑ v ∈ a.active.erase u, a.remaining v :=
    Finset.sum_congr rfl fun v hv => Function.update_of_ne (Finset.mem_erase.mp hv).1 _ _
  rw [he]
  omega

theorem work_cancel_lt {s : SMExchangeInput} (a : ProcessState s) (u : FlowHistory s)
    (hu : u ∈ a.active) (hr : 0 < a.remaining u) : remainingWork (cancel a u) < remainingWork a := by
  have h : remainingWork (cancel a u) + a.remaining u = remainingWork a + 0 := work_update a u hu 0
  omega

theorem work_step {s : SMExchangeInput} {t : SMFlow s} (D : PathData t) (he : Explicit t)
    (a : ProcessState s) (ha : a.valid D) (u : FlowHistory s)
    (hu : u ∈ a.active) (hr : 0 < a.remaining u) (p : Option (LocalPath s))
    (hp : ∀ q, p = some q → q ∈ D.paths u) :
    remainingWork (step a u p) + 1 = remainingWork a := by
  let b : ProcessState s := { a with remaining := Function.update a.remaining u (a.remaining u - 1) }
  have hb : b.valid D := step_valid D he ha hu (p := none) (by simp)
  have hw : remainingWork b + 1 = remainingWork a := by
    have h : remainingWork b + a.remaining u = remainingWork a + (a.remaining u - 1) :=
      work_update a u hu (a.remaining u - 1)
    omega
  cases p with
  | none => exact hw
  | some p =>
    let c : ProcessState s :=
      { b with recorded := a.recorded ++ [⟨u,p,gain (a.setOfGoods u) p⟩] }
    have hc : c.valid D := by
      refine ⟨hb.1,hb.2.1,hb.2.2.1,?_⟩
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact ha.2.2.2 r hr
      · have h := List.mem_singleton.mp hr
        subst r
        exact ⟨hu,hp p rfl,(s.valuation p.trail.1).marginal_nonneg _ _⟩
    change remainingWork ((p.child u).elim c (fun v => c.activate v)) + 1 = _
    cases hv : p.child u with
    | none => exact hw
    | some v =>
      simp only [Option.elim_some]
      have h := ha.1 u hu
      rw [remainingWork_activate hc (D.child_live he h.1 h.2.1 h.2.2 (hp p rfl) hv)]
      exact hw

private theorem step_remaining_other {s : SMExchangeInput} (a : ProcessState s)
    {u v : FlowHistory s} (hv : v ∈ a.active) (hvu : v ≠ u) (p : Option (LocalPath s)) :
    (step a u p).remaining v = a.remaining v := by
  cases p with
  | none => exact Function.update_of_ne hvu _ _
  | some p =>
    let b : ProcessState s :=
      { a with remaining := Function.update a.remaining u (a.remaining u - 1)
               recorded := a.recorded ++ [⟨u,p,gain (a.setOfGoods u) p⟩] }
    change ((p.child u).elim b (fun w => b.activate w)).remaining v = _
    cases h : p.child u with
    | none => exact Function.update_of_ne hvu _ _
    | some w =>
      simp only [Option.elim_some]
      rw [ProcessState.activate_remaining (a := b) (hu := hv)]
      exact Function.update_of_ne hvu _ _

private theorem step_active_change {s : SMExchangeInput} (a : ProcessState s)
    (u : FlowHistory s) (p : Option (LocalPath s)) :
    (step a u p).active = a.active ∨
      ∃ q v i, p = some q ∧ q.child u = some v ∧ v.head? = some i ∧ v ∉ a.active ∧
        (step a u p).active = insert v a.active ∧
        (step a u p).remaining v = s.projection.I.m := by
  cases p with
  | none => exact Or.inl rfl
  | some p =>
    cases hq : p.child u with
    | none =>
      left
      simp [step,hq]
    | some v =>
      cases hv : v.head? with
      | none =>
        left
        simp [step,ProcessState.activate,hq,hv]
      | some i =>
        have hl : ({ a with remaining := Function.update a.remaining u (a.remaining u - 1)
                            recorded := a.recorded ++ [⟨u,p,gain (a.setOfGoods u) p⟩] } :
            ProcessState s).labels = a.labels := rfl
        by_cases hi : i ∈ a.labels
        · exact Or.inl (by simp [step,ProcessState.activate,hq,hv,hl,hi])
        · have hnot : v ∉ a.active := fun hh => hi ((a.mem_labels i).mpr ⟨v,hh,hv⟩)
          exact Or.inr ⟨p,v,i,rfl,hq,hv,hnot,by simp [step,ProcessState.activate,hq,hv,hl,hi],
            by simp [step,ProcessState.activate,hq,hv,hl,hi]⟩

private theorem marker_average {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (a : ProcessState s) (ha : chargesOK a) (u : FlowHistory s) (i : Agent s)
    (hu : u ∈ a.active) (hr : 0 < a.remaining u)
    (hm : lossSC s.projection.I.n s.projection.h < s.projection.I.m)
    (hv : s.valuation i (a.setOfGoods u) < sigma)
    (law : AttemptLaw D u (a.setOfGoods u)) :
    (∑ k, law.probability k * temporary (step a u (k.map (D.paths u).get)) u i) ≤ temporary a u i := by
  let P := law.probability
  let d := fun k : Option (PathIndex D u) => outcomeGain a u (k.map (D.paths u).get)
  let G : ℚ := lossSC s.projection.I.n s.projection.h
  let m : ℚ := s.projection.I.m
  have hm' : 0 < m := by dsimp [m]; exact_mod_cast Nat.zero_lt_of_lt hm
  have hmean : 1 / (64 * m) ≤ ∑ k, P k * d k := by
    rw [Fintype.sum_option]
    simpa [P,d,outcomeGain] using law.mean_gain
  have hdec : (∑ k, P k * (1 - G * d k / 2)) ≤ decayRate s := by
    have hsum : (∑ k, P k * (1 - G * d k / 2)) = 1 - (G / 2) * (∑ k, P k * d k) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [show ∑ k, P k = 1 from law.total, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]
    change _ ≤ 1 - G / (128 * m)
    have h := mul_le_mul_of_nonneg_left hmean (show 0 ≤ G / 2 by positivity)
    have he : G / 2 * (1 / (64 * m)) = G / (128 * m) := by
      field_simp
      ring
    rw [he] at h
    linarith
  have h := marker_nonneg ha hm u i
  apply le_of_mul_le_mul_left _ (decayRate_pos hm)
  calc
    _ = ∑ k, P k * (decayRate s * temporary (step a u (k.map (D.paths u).get)) u i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ∑ k, P k * (temporary a u i * (1 - G * d k / 2)) := by
      apply Finset.sum_le_sum
      intro k _
      have hp : ∀ q, k.map (D.paths u).get = some q → q ∈ D.paths u := by
        cases k
        · simp
        · intro q heq
          obtain rfl := Option.some.inj heq
          exact (D.paths u).get_mem _
      exact mul_le_mul_of_nonneg_left (marker_step D a ha u i hu hr hm hv _ hp)
        (law.nonnegative k)
    _ = temporary a u i * (∑ k, P k * (1 - G * d k / 2)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hdec h

private theorem exists_weighted_choice {α : Type*} [Fintype α] (p f : α → ℚ)
    (hp : ∀ k, 0 ≤ p k) (hp' : ∑ k, p k = 1) {x : ℚ} (hf : (∑ k, p k * f k) ≤ x) :
    ∃ k, 0 < p k ∧ f k ≤ x := by
  classical
  by_contra h
  push Not at h
  have hex : ∃ k, 0 < p k := by
    by_contra hnot
    push Not at hnot
    have hs := Finset.sum_nonpos (s := Finset.univ) fun k _ => hnot k
    linarith
  obtain ⟨k,hk⟩ := hex
  have hstrict : (∑ k, p k * x) < ∑ k, p k * f k := by
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : 0 < p j
      · exact mul_le_mul_of_nonneg_left (h j hj).le (hp j)
      · rw [le_antisymm (le_of_not_gt hj) (hp j), zero_mul, zero_mul]
    · exact ⟨k,Finset.mem_univ _,mul_lt_mul_of_pos_left (h k hk) hk⟩
  rw [← Finset.sum_mul, hp', one_mul] at hstrict
  exact (not_lt_of_ge hf) hstrict

theorem choose_attempt {s : SMExchangeInput} {t : SMFlow s} (D : PathData t) (he : Explicit t)
    (a : ProcessState s) (ha : a.valid D) (hc : chargesOK a) (u : FlowHistory s) (i : Agent s)
    (hu : u ∈ a.active) (hr : 0 < a.remaining u)
    (hm : lossSC s.projection.I.n s.projection.h < s.projection.I.m)
    (hv : s.valuation i (a.setOfGoods u) < sigma)
    (law : AttemptLaw D u (a.setOfGoods u)) :
    ∃ k, 0 < law.probability k ∧
      phi D (step a u (k.map (D.paths u).get)) + temporary (step a u (k.map (D.paths u).get)) u i ≤
        phi D a + temporary a u i := by
  apply exists_weighted_choice _ _ law.nonnegative law.total
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (oneStep D he (Nat.zero_lt_of_lt hm) a ha u hu hr law)
    (marker_average D a hc u i hu hr hm hv law)

private def nodeMarker {s : SMExchangeInput} (a : ProcessState s) (u : FlowHistory s) : ℚ :=
  u.head?.elim 0 (temporary a u)

private def combined {s : SMExchangeInput} {t : SMFlow s} (D : PathData t) (a : ProcessState s) : ℚ :=
  phi D a + ∑ u ∈ a.active, nodeMarker a u

private def allowance (s : SMExchangeInput) : ℚ := 1 / (8 * (s.projection.I.n : ℚ))

private theorem allowance_nonneg (s : SMExchangeInput) : 0 ≤ allowance s := by
  unfold allowance
  positivity

private theorem phi_nonneg {s : SMExchangeInput} {t : SMFlow s} (D : PathData t) (he : Explicit t)
    {a : ProcessState s} (ha : a.valid D) : 0 ≤ phi D a := by
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro g _
  have h (u : FlowHistory s) (hu : u ∈ a.active) :=
    (subtreeCharges D he).1 u g (ha.1 u hu).1 (ha.1 u hu).2.1
  refine mul_nonneg (mul_nonneg (by positivity) ?_) ?_
  · exact Finset.prod_nonneg fun u hu => pow_nonneg
      (add_nonneg zero_le_one (div_nonneg (h u hu).1 (by positivity))) _
  · refine add_nonneg (by split <;> norm_num) (mul_nonneg (by norm_num [sigma]) ?_)
    exact add_nonneg (ProcessState.risk_nonneg ha g)
      (Finset.sum_nonneg fun u hu => mul_nonneg (by positivity) (h u hu).2.2.1)

private theorem nodeMarker_nonneg {s : SMExchangeInput} {a : ProcessState s} (ha : chargesOK a)
    (hm : lossSC s.projection.I.n s.projection.h < s.projection.I.m) (u : FlowHistory s) :
    0 ≤ nodeMarker a u := by
  unfold nodeMarker
  cases u.head?
  · exact le_rfl
  · exact marker_nonneg ha hm _ _

private theorem combined_limit {s : SMExchangeInput} {t : SMFlow s} {D : PathData t} {a : ProcessState s}
    (ha : a.valid D) : 1/8 + (a.active.card : ℚ) * allowance s ≤ 1/4 := by
  have h := mul_le_mul_of_nonneg_right
    (show (a.active.card : ℚ) ≤ s.projection.I.n by exact_mod_cast active_card_le ha)
    (allowance_nonneg s)
  have hn : (s.projection.I.n : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt s.projection.I.hn
  have he : (s.projection.I.n : ℚ) * allowance s = 1/8 := by unfold allowance; field_simp
  rw [he] at h
  linarith

private theorem combined_initial {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    (r : RootChoice D) (hp : phi D r.state < 1/8)
    (hm : lossSC s.projection.I.n s.projection.h < s.projection.I.m) :
    combined D r.state < 1/8 + (r.state.active.card : ℚ) * allowance s := by
  have hsum : (∑ u ∈ r.state.active, nodeMarker r.state u) ≤
      ∑ _u ∈ r.state.active, allowance s := by
    apply Finset.sum_le_sum
    intro u hu
    unfold nodeMarker
    cases h : u.head? with
    | none => exact allowance_nonneg s
    | some i =>
      have hr : r.state.remaining u = s.projection.I.m := ite_eq_left hu
      exact marker_initial u i rfl hr hm
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  exact add_lt_add_of_lt_of_le hp hsum

private theorem selected_inactive {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    {a : ProcessState s} (ha : a.valid D) {u : FlowHistory s} (hu : u ∉ a.active) :
    a.selected u = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r hr
  obtain ⟨hr',he⟩ := List.mem_filter.mp hr
  have h : r.node = u := of_decide_eq_true he
  exact hu (h ▸ (ha.2.2.2 r hr').1)

private theorem nodeMarker_unchanged {s : SMExchangeInput} (a : ProcessState s)
    {u v : FlowHistory s} (hv : v ∈ a.active) (hne : v ≠ u) (p : Option (LocalPath s)) :
    nodeMarker (step a u p) v = nodeMarker a v := by
  unfold nodeMarker temporary ProcessState.setOfGoods
  rw [selected_step_other a hne p, step_remaining_other a hv hne p]

private theorem combined_step {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    {a : ProcessState s} (ha : a.valid D) (u : FlowHistory s) (i : Agent s)
    (hu : u ∈ a.active) (hi : u.head? = some i)
    (hm : lossSC s.projection.I.n s.projection.h < s.projection.I.m)
    (p : Option (LocalPath s))
    (hp : phi D (step a u p) + temporary (step a u p) u i ≤ phi D a + temporary a u i)
    (hstart : combined D a < 1/8 + (a.active.card : ℚ) * allowance s) :
    combined D (step a u p) < 1/8 + ((step a u p).active.card : ℚ) * allowance s := by
  let b := step a u p
  have hsum : (∑ v ∈ a.active.erase u, nodeMarker b v) =
      ∑ v ∈ a.active.erase u, nodeMarker a v :=
    Finset.sum_congr rfl fun v hv => nodeMarker_unchanged a (Finset.mem_erase.mp hv).2
      (Finset.mem_erase.mp hv).1 p
  have hbase : phi D b + (∑ v ∈ a.active, nodeMarker b v) ≤ combined D a := by
    unfold combined
    rw [← Finset.sum_erase_add a.active (nodeMarker b) hu,
      ← Finset.sum_erase_add a.active (nodeMarker a) hu, hsum]
    simp only [nodeMarker,hi,Option.elim_some]
    linarith
  rcases step_active_change a u p with he | ⟨q,v,j,hp',hchild,hhead,hnot,hactive,hrem⟩
  · unfold combined
    rw [he]
    exact hbase.trans_lt hstart
  · have hne : v ≠ u := fun he => hnot (he.symm ▸ hu)
    have hsel : b.selected v = [] :=
      (selected_step_other a hne p).trans (selected_inactive ha hnot)
    have hmark : nodeMarker b v ≤ allowance s := by
      simp only [nodeMarker,hhead,Option.elim_some]
      exact marker_initial v j hsel hrem hm
    unfold combined
    rw [hactive, Finset.sum_insert hnot, Finset.card_insert_of_notMem hnot]
    push_cast
    linarith

private theorem combined_cancel {s : SMExchangeInput} {t : SMFlow s} {D : PathData t} (he : Explicit t)
    {a : ProcessState s} (ha : a.valid D) (u : FlowHistory s) (i : Agent s)
    (hi : u.head? = some i) (hv : sigma ≤ s.valuation i (a.setOfGoods u)) :
    combined D (cancel a u) ≤ combined D a := by
  have hf (v : FlowHistory s) : nodeMarker (cancel a u) v = nodeMarker a v := by
    by_cases h : v = u
    · subst v
      unfold nodeMarker
      rw [hi]
      have he : (cancel a u).setOfGoods u = a.setOfGoods u := rfl
      simp only [Option.elim_some, temporary, he, hv, ite_true]
    · unfold nodeMarker temporary
      have he : (cancel a u).setOfGoods v = a.setOfGoods v := rfl
      have hs : (cancel a u).selected v = a.selected v := rfl
      rw [he,hs]
      simp only [cancel, Function.update_of_ne h]
  have hs : (∑ v ∈ (cancel a u).active, nodeMarker (cancel a u) v) =
      ∑ v ∈ a.active, nodeMarker a v := Finset.sum_congr rfl fun v _ => hf v
  unfold combined
  rw [hs]
  exact add_le_add (cancel_le D he a ha u) le_rfl

private theorem step_active_subset {s : SMExchangeInput} (a : ProcessState s)
    (u : FlowHistory s) (p : Option (LocalPath s)) : a.active ⊆ (step a u p).active := by
  rcases step_active_change a u p with h | ⟨q,v,i,he,hv,hi,hn,hs,hr⟩
  · rw [h]
  · rw [hs]
    exact Finset.subset_insert _ _

private theorem labels_mono {s : SMExchangeInput} {a b : ProcessState s} (h : a.active ⊆ b.active) :
    a.labels ⊆ b.labels := by
  intro i hi
  obtain ⟨u,hu,hu'⟩ := (a.mem_labels i).mp hi
  exact (b.mem_labels i).mpr ⟨u,h hu,hu'⟩

private theorem trail_end_owner {s : SMExchangeInput} {p : Trail s} {i : Agent s}
    (hn : p.2 ≠ []) (hi : trailEndpoint p = some i) : i ∈ Augment.Owners s.projection.M := by
  unfold trailEndpoint at hi
  cases hx : p.2.getLast? with
  | none => exact (hn (List.getLast?_eq_none_iff.mp hx)).elim
  | some g => exact (Augment.mem _ _).mpr ⟨g,by simpa only [hx] using hi⟩

private theorem step_end_label {s : SMExchangeInput} (a : ProcessState s)
    (u : FlowHistory s) (p : LocalPath s) (i : Agent s) (hi : trailEndpoint p.trail = some i) :
    i ∈ (step a u (some p)).labels := by
  have hc : p.child u = some (i :: u) := by simp [LocalPath.child,hi]
  have hhead : (i :: u).head? = some i := rfl
  by_cases hl : i ∈ a.labels
  · exact labels_mono (step_active_subset a u (some p)) hl
  · apply ((step a u (some p)).mem_labels i).mpr
    refine ⟨i::u,?_,hhead⟩
    have hx : ({ a with remaining := Function.update a.remaining u (a.remaining u - 1)
                        recorded := a.recorded ++ [⟨u,p,gain (a.setOfGoods u) p⟩] } :
      ProcessState s).labels = a.labels := rfl
    simp [step, hc, ProcessState.activate, hx, hl]

private theorem step_label_source {s : SMExchangeInput} (a : ProcessState s)
    (u : FlowHistory s) (p : Option (LocalPath s)) :
    (step a u p).labels ⊆ a.labels ∪ Augment.Owners s.projection.M := by
  intro i hi
  obtain ⟨v,hv,hhead⟩ := ((step a u p).mem_labels i).mp hi
  apply Finset.mem_union.mpr
  rcases step_active_change a u p with he | ⟨q,w,j,hq,hchild,hwhead,hn,hs,hr⟩
  · exact Or.inl ((a.mem_labels i).mpr ⟨v,he ▸ hv,hhead⟩)
  · rw [hs] at hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · right
      obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp hchild
      have hi' : k = i := Option.some.inj hhead
      rw [← hi']
      exact trail_end_owner (p := q.trail) (by
        intro hz
        have hf := q.first_eq
        simp [hz] at hf) hk
    · exact Or.inl ((a.mem_labels i).mpr ⟨v,hv,hhead⟩)

theorem root_state_labels {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    (r : RootChoice D) : r.state.labels = r.endpoints := by
  ext i
  rw [r.state.mem_labels]
  constructor
  · rintro ⟨u,hu,hi⟩
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
    have he : j = i := Option.some.inj hi
    exact he ▸ hj
  · intro hi
    exact ⟨[i],Finset.mem_image.mpr ⟨i,hi,rfl⟩,rfl⟩

private theorem root_eligible {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    (r : RootChoice D) : r.state.labels ⊆ Augment.Owners s.projection.M ∪ s.projection.R := by
  intro i hi
  rw [root_state_labels] at hi
  obtain ⟨p,hp,ht⟩ := r.terminal_exact i hi
  obtain ⟨j,gs⟩ := p
  have h := trailEndpoint_of_big ht
  cases gs with
  | nil =>
    have hj : j = i := Option.some.inj h
    exact Finset.mem_union_right _ (hj ▸ r.initial_legal.2.2.2 _ hp)
  | cons g gs =>
    exact Finset.mem_union_left _ (trail_end_owner (List.cons_ne_nil _ _) h)

private def telescope {s : SMExchangeInput} (a : ProcessState s) : Prop :=
  ∀ u ∈ a.active, ∀ i, u.head? = some i →
    ((a.selected u).map RecordedPath.charge).sum = s.valuation i (a.setOfGoods u)

private theorem telescope_step {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    {a : ProcessState s} (ha : a.valid D) (hs : telescope a) {u : FlowHistory s}
    (hu : u ∈ a.active) (p : Option (LocalPath s))
    (hp : ∀ q, p = some q → q ∈ D.paths u) : telescope (step a u p) := by
  intro v hv i hi
  by_cases he : v = u
  · subst v
    cases p with
    | none => exact hs u hu i hi
    | some p =>
      have hj : p.trail.1 = i := Option.some.inj ((D.labels u p (hp p rfl)).symm.trans hi)
      have ht := gain_sum_step a u i p hj
      linarith [hs u hu i hi]
  · have hsel := selected_step_other a he p
    have hgoods : (step a u p).setOfGoods v = a.setOfGoods v := by
      unfold ProcessState.setOfGoods
      rw [hsel]
    rw [hsel,hgoods]
    by_cases h : v ∈ a.active
    · exact hs v h i hi
    · have hnil := selected_inactive ha h
      have hgoods' : a.setOfGoods v = ∅ := by simp [ProcessState.setOfGoods,hnil]
      simp [hnil,hgoods',(s.valuation i).empty]

theorem selected_small {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    {a : ProcessState s} (ha : a.valid D) (u : FlowHistory s) (i : Agent s)
    (hi : u.head? = some i) : a.setOfGoods u ⊆ s.small i := by
  intro g hg
  obtain ⟨r,hr,hg'⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
  obtain ⟨hr',he⟩ := List.mem_filter.mp hr
  have hnode : r.node = u := of_decide_eq_true he
  have hp : r.path ∈ D.paths u := hnode ▸ (ha.2.2.2 r hr').2.1
  have hi' : r.path.trail.1 = i := Option.some.inj ((D.labels u r.path hp).symm.trans hi)
  obtain ⟨k,ks,ht,hk,hd,_⟩ := (D.legal u r.path hp).2.2
  have hfirst : k = r.path.first := by simpa [ht] using r.path.first_eq
  rw [hi',hfirst,hg'] at hk hd
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk,hd⟩

structure RoundingInvariant {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    (r : RootChoice D) (a : ProcessState s) : Prop where
  valid : a.valid D
  charges : chargesOK a
  initial : r.state.active ⊆ a.active
  endpoints : ∀ p ∈ a.recorded, ∀ i, trailEndpoint p.path.trail = some i → i ∈ a.labels
  eligible : a.labels ⊆ Augment.Owners s.projection.M ∪ s.projection.R
  uncovered : a.labels ∩ s.projection.R = r.endpoints ∩ s.projection.R
  firstFresh : ∀ u, ((a.selected u).map (fun p => p.path.first)).Nodup
  actual : ∀ u p, p ∈ a.selected u → p.charge = (s.valuation p.path.trail.1).supportWeights
    ((a.selected u).map (fun r => r.path.first)) p.path.first
  sum_exact : telescope a
  potential : combined D a < 1/8 + (a.active.card : ℚ) * allowance s

theorem initial_invariant {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    (r : RootChoice D) (ha : r.state.valid D) (hp : phi D r.state < 1/8)
    (hm : lossSC s.projection.I.n s.projection.h < s.projection.I.m) :
    RoundingInvariant r r.state := by
  refine ⟨ha,?_,Finset.Subset.rfl,?_,root_eligible r,?_,?_,?_,?_,combined_initial r hp hm⟩
  · intro p hp'
    simp [RootChoice.state] at hp'
  · intro p hp'
    simp [RootChoice.state] at hp'
  · rw [root_state_labels]
  · intro u
    simp [ProcessState.selected,RootChoice.state]
  · intro u p hp'
    simp [ProcessState.selected,RootChoice.state] at hp'
  · intro u hu i hi
    simp [ProcessState.setOfGoods, ProcessState.selected,RootChoice.state,(s.valuation i).empty]

theorem invariant_cancel {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    (he : Explicit t) {r : RootChoice D} {a : ProcessState s} (ha : RoundingInvariant r a)
    (u : FlowHistory s) (i : Agent s) (hi : u.head? = some i)
    (hv : sigma ≤ s.valuation i (a.setOfGoods u)) :
    RoundingInvariant r (cancel a u) :=
  ⟨cancel_valid ha.valid u,ha.charges,ha.initial,ha.endpoints,ha.eligible,ha.uncovered,
    ha.firstFresh,ha.actual,ha.sum_exact,(combined_cancel he ha.valid u i hi hv).trans_lt ha.potential⟩

theorem invariant_step {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    (he : Explicit t) {r : RootChoice D} {a : ProcessState s} (ha : RoundingInvariant r a)
    (hm : lossSC s.projection.I.n s.projection.h < s.projection.I.m)
    (u : FlowHistory s) (i : Agent s) (hu : u ∈ a.active) (hi : u.head? = some i)
    (p : Option (LocalPath s)) (hp : ∀ q, p = some q → q ∈ D.paths u)
    (hf : ∀ q, p = some q → q.first ∉ a.setOfGoods u)
    (hcost : phi D (step a u p) + temporary (step a u p) u i ≤ phi D a + temporary a u i) :
    RoundingInvariant r (step a u p) := by
  let b := step a u p
  have hinc : a.active ⊆ b.active := step_active_subset a u p
  have hlabels : a.labels ⊆ b.labels := labels_mono hinc
  have hsource : b.labels ⊆ a.labels ∪ Augment.Owners s.projection.M := step_label_source a u p
  obtain ⟨hfresh,hactual⟩ := step_support a u p hf ha.firstFresh ha.actual
  refine ⟨step_valid D he ha.valid hu hp, charges_step D a ha.charges u p hp,ha.initial.trans hinc,
    ?_,?_,?_,hfresh,hactual,telescope_step D ha.valid ha.sum_exact hu p hp,
    combined_step ha.valid u i hu hi hm p hcost ha.potential⟩
  · intro P hP j hj
    cases p with
    | none => exact hlabels (ha.endpoints P hP j hj)
    | some q =>
      change P ∈ (step a u (some q)).recorded at hP
      rw [step_recorded] at hP
      rcases List.mem_append.mp hP with hP | hP
      · exact hlabels (ha.endpoints P hP j hj)
      · have h := List.mem_singleton.mp hP
        subst P
        exact step_end_label a u q j hj
  · intro j hj
    rcases Finset.mem_union.mp (hsource hj) with hj | hj
    · exact ha.eligible hj
    · exact Finset.mem_union_left _ hj
  · have he : b.labels ∩ s.projection.R = a.labels ∩ s.projection.R := by
      ext j
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hj,hR⟩
        rcases Finset.mem_union.mp (hsource hj) with hj | hj
        · exact ⟨hj,hR⟩
        · obtain ⟨g,hg⟩ := (Augment.mem _ _).mp hj
          exact (s.projection.unmatched j hR g hg).elim
      · exact fun h => ⟨hlabels h.1,h.2⟩
    exact he.trans ha.uncovered

inductive RoundAction (s : SMExchangeInput) where
  | attempt (node : FlowHistory s) (path : Option (LocalPath s))
  | cancelRemaining (node : FlowHistory s)

def RoundAction.apply {s : SMExchangeInput} (a : ProcessState s) :
    RoundAction s → ProcessState s
  | .attempt u p => step a u p
  | .cancelRemaining u => cancel a u

def RoundAction.isAttempt {s : SMExchangeInput} : RoundAction s → Bool
  | .attempt _ _ => true
  | .cancelRemaining _ => false

structure Finished {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    (r : RootChoice D) where
  actions : List (RoundAction s)
  state : ProcessState s
  replay : state = actions.foldl RoundAction.apply r.state
  attempt_count : (actions.filter RoundAction.isAttempt).length ≤
    s.projection.I.n * s.projection.I.m
  valid : state.valid D
  includes_initial : r.state.active ⊆ state.active
  endpoints_active : ∀ p ∈ state.recorded, ∀ i,
    trailEndpoint p.path.trail = some i → i ∈ state.labels
  eligible : state.labels ⊆ Augment.Owners s.projection.M ∪ s.projection.R
  uncovered_exact : state.labels ∩ s.projection.R = r.endpoints ∩ s.projection.R
  remaining_zero : ∀ u, state.remaining u = 0
  adequate : ∀ u ∈ state.active, ∀ i, u.head? = some i →
    sigma ≤ s.valuation i (state.setOfGoods u)
  first_fresh : ∀ u, ((state.selected u).map (fun p => p.path.first)).Nodup
  actual_support : ∀ u P, P ∈ state.selected u →
    P.charge = (s.valuation P.path.trail.1).supportWeights
      ((state.selected u).map (fun p => p.path.first)) P.path.first
  potential : phi D state < 1 / 4

private theorem finish_from {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    (he : Explicit t) (hm : lossSC s.projection.I.n s.projection.h < s.projection.I.m)
    {r : RootChoice D} (a : ProcessState s) (ha : RoundingInvariant r a) :
    (∃ k : CutId s, ¬ Cut t k) ∨
      ∃ (acts : List (RoundAction s)) (b : ProcessState s),
        b = acts.foldl RoundAction.apply a ∧ acts.length ≤ remainingWork a ∧
        RoundingInvariant r b ∧ ∀ v, b.remaining v = 0 := by
  generalize hn : remainingWork a = n
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases hz : ∀ v, a.remaining v = 0
    · exact Or.inr ⟨[],a,rfl,by simp,ha,hz⟩
    push Not at hz
    obtain ⟨u,hzero⟩ := hz
    have hr : 0 < a.remaining u := Nat.pos_of_ne_zero hzero
    have hu : u ∈ a.active := by
      by_contra h
      exact hzero ((ha.valid.2.2.1 u).2 h)
    obtain ⟨i,hi⟩ : ∃ i, u.head? = some i := by
      cases h : u.head? with
      | none => exact ((ha.valid.1 u hu).1 (List.head?_eq_none_iff.mp h)).elim
      | some i => exact ⟨i,rfl⟩
    have advance (A : RoundAction s) (hA : RoundingInvariant r (A.apply a))
        (hl : remainingWork (A.apply a) < remainingWork a) :
        (∃ k : CutId s, ¬ Cut t k) ∨
          ∃ (acts : List (RoundAction s)) (b : ProcessState s),
            b = acts.foldl RoundAction.apply a ∧ acts.length ≤ n ∧
            RoundingInvariant r b ∧ ∀ v, b.remaining v = 0 := by
      have hl' : remainingWork (A.apply a) < n := hn ▸ hl
      rcases ih (remainingWork (A.apply a)) hl' (A.apply a) hA rfl with hc | ⟨acts,b,hb,hL,hv,hzero⟩
      · exact Or.inl hc
      · exact Or.inr ⟨A :: acts,b,hb,by simp only [List.length_cons]; omega,hv,hzero⟩
    by_cases hv : sigma ≤ s.valuation i (a.setOfGoods u)
    · exact advance (.cancelRemaining u) (invariant_cancel he ha u i hi hv) (work_cancel_lt a u hu hr)
    · let v : FlowNode s := ⟨u,(ha.valid.1 u hu).2.1⟩
      rcases oneAttempt D he (Nat.zero_lt_of_lt hm) v i hi (ha.valid.1 u hu).2.2
          (a.setOfGoods u) (selected_small D ha.valid u i hi) (lt_of_not_ge hv) with hc | hlaw
      · obtain ⟨k,_,_,hk⟩ := hc
        exact Or.inl ⟨k,hk⟩
      · obtain ⟨law⟩ := hlaw
        obtain ⟨k,hk,hcost⟩ := choose_attempt D he a ha.valid ha.charges u i hu hr hm (lt_of_not_ge hv) law
        let p := k.map (D.paths u).get
        have hmem : ∀ q, p = some q → q ∈ D.paths u := by
          cases k with
          | none => simp [p]
          | some j =>
            intro q hq
            have hj : (D.paths u).get j = q := Option.some.inj hq
            exact hj ▸ (D.paths u).get_mem j
        have hfresh : ∀ q, p = some q → q.first ∉ a.setOfGoods u := by
          cases k with
          | none => simp [p]
          | some j =>
            intro q hq
            have hj : (D.paths u).get j = q := Option.some.inj hq
            exact hj ▸ law.fresh j hk
        have hfuel := work_step D he a ha.valid u hu hr p hmem
        exact advance (.attempt u p) (invariant_step he ha hm u i hu hi p hmem hfresh hcost) (by
          change remainingWork (step a u p) < remainingWork a
          omega)

theorem finishReplay_exact {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    (he : Explicit t) (hm : lossSC s.projection.I.n s.projection.h < s.projection.I.m)
    {r : RootChoice D} (acts : List (RoundAction s)) (a : ProcessState s)
    (hReplay : a = acts.foldl RoundAction.apply r.state)
    (hCount : acts.length ≤ s.projection.I.n * s.projection.I.m)
    (ha : RoundingInvariant r a) (hzero : ∀ u, a.remaining u = 0) :
    (∃ fin : Finished r, fin.state = a) := by
  have hbound : combined D a < 1/4 := ha.potential.trans_le (combined_limit ha.valid)
  have hnon (u : FlowHistory s) : 0 ≤ nodeMarker a u := nodeMarker_nonneg ha.charges hm u
  have hphi : phi D a ≤ combined D a :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun u _ => hnon u)
  refine ⟨{
    actions := acts
    state := a
    replay := hReplay
    attempt_count := (List.length_filter_le _ _).trans hCount
    valid := ha.valid
    includes_initial := ha.initial
    endpoints_active := ha.endpoints
    eligible := ha.eligible
    uncovered_exact := ha.uncovered
    remaining_zero := hzero
    adequate := ?_
    first_fresh := ha.firstFresh
    actual_support := ha.actual
    potential := hphi.trans_lt hbound }, rfl⟩
  intro u hu i hi
  by_contra! hv
  have hm := marker_detects ha.charges u i (hzero u) hv (ha.sum_exact u hu i hi)
  have hs := Finset.single_le_sum (fun v _ => hnon v) hu
  have heq : nodeMarker a u = temporary a u i := by simp [nodeMarker,hi]
  have hp := phi_nonneg D he ha.valid
  unfold combined at hbound
  linarith


theorem finishReplay {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    (he : Explicit t) (hm : lossSC s.projection.I.n s.projection.h < s.projection.I.m)
    {r : RootChoice D} (acts : List (RoundAction s)) (a : ProcessState s)
    (hReplay : a = acts.foldl RoundAction.apply r.state)
    (hCount : acts.length ≤ s.projection.I.n * s.projection.I.m)
    (ha : RoundingInvariant r a) (hzero : ∀ u, a.remaining u = 0) :
    Nonempty (Finished r) := by
  obtain ⟨fin,_⟩ := finishReplay_exact he hm acts a hReplay hCount ha hzero
  exact ⟨fin⟩

-- uses: oneAttempt oneStep cancel_le loss_reserve
theorem finishNodes {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    (he : Explicit t) (ht : lossSC s.projection.I.n s.projection.h < s.projection.I.m)
    (r : RootChoice D) (hr : r.state.valid D) (hp : phi D r.state < 1 / 8) :
    (∃ k : CutId s, ¬ Cut t k) ∨ Nonempty (Finished r) := by
  rcases finish_from he ht r.state (initial_invariant r hr hp ht) with cut | ⟨acts,a,hreplay,hlen,ha,hzero⟩
  · exact Or.inl cut
  · exact Or.inr (finishReplay he ht acts a hreplay (hlen.trans (remainingWork_le hr)) ha hzero)

end SantaClaus.Submodular
