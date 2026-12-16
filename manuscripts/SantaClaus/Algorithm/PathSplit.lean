import SantaClaus.Algorithm.Normalize

/-! Simple path decomposition by returning all terminal arcs to one source.
Diagonal slack and a single doubly stochastic decomposition suffice. Keep
the cycle of the source in each permutation and discard the other cycles. -/
noncomputable section
namespace SantaClaus.ExchangeTree.PathSplit

open FairDivision.LinearAlgebra.CountedBirkhoff
open scoped Classical

abbrev Vertex (s : ExchangeInput) := Option (Good s)
abbrev Cycle (s : ExchangeInput) := Equiv.Perm (Vertex s)
abbrev Tape (s : ExchangeInput) := List (ℚ × Cycle s)
variable {s : ExchangeInput}

def scale (s : ExchangeInput) : ℚ := s.I.m + (1 : ℚ)

def source (f : Flow s) (g : Good s) := ∑ i, f.first i g

def sink (f : Flow s) (g : Good s) := (s.M g).elim (f.load g) f.stop

def arc (f : Flow s) (g k : Good s) := (s.M g).elim 0 (fun i => f.more i k)

def rate (f : Flow s) : Vertex s → ℚ
  | none => ∑ g, source f g
  | some g => f.load g

def weight (f : Flow s) : Vertex s → Vertex s → ℚ
  | none, none => 0
  | none, some g => source f g
  | some g, none => sink f g
  | some g, some k => arc f g k

def matrix (f : Flow s) : Matrix (Vertex s) (Vertex s) ℚ :=
  Matrix.of fun x y => (weight f x y + if x = y then scale s - rate f x else 0) / scale s

theorem scale_pos (s : ExchangeInput) : 0 < scale s := by
  unfold scale
  positivity

theorem mass_le (T : History s → Flow s) (h : Feasible T) (v : History s)
    (hv : v.length ≤ s.h) : (T v).mass ≤ 1 := by
  induction v with
  | nil => exact h.root.le
  | cons i v ih =>
    have hl : v.length < s.h := by simpa using hv
    rw [h.child v hl]
    exact (h.stop_le _ hl.le i).trans (ih hl.le)

variable {f : Flow s} {u : History s}

theorem arrival (f : Flow s) (g : Good s) (i : Agent s) (hm : s.M g = some i) :
    f.arrival i = f.load g := by
  rw [Flow.arrival,Finset.sum_eq_single_of_mem g (Finset.mem_univ _),ite_eq_left hm]
  exact fun k _ hk => ite_eq_right (fun h => hk (s.single i k g h hm))

theorem balance (h : Local u f) (hne : u ≠ []) (i : Agent s) :
    f.stop i + ∑ g, f.more i g = f.arrival i := by
  rw [h.balance,(h.empty i).2 (fun a => hne a.1),zero_add]

theorem pull (q : Agent s → ℚ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ f.arrival i) :
    (∑ g, (s.M g).elim 0 q) = ∑ i, q i := by
  have he (g : Good s) :
      (s.M g).elim 0 q = ∑ i, if s.M g = some i then q i else 0 := by
    cases hg : s.M g <;> simp
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hm : ∃ g, s.M g = some i
  · obtain ⟨g,hg⟩ := hm
    rw [Finset.sum_eq_single_of_mem g (Finset.mem_univ _),ite_eq_left hg]
    exact fun k _ hk => ite_eq_right (fun h => hk (s.single i k g h hg))
  · have ha : f.arrival i = 0 :=
      Finset.sum_eq_zero fun g _ => ite_eq_right (fun h => hm ⟨g,h⟩)
    have hz := (hq i).1.antisymm ((hq i).2.trans_eq ha)
    simp [←hz]

theorem row (h : Local u f) (hne : u ≠ []) (x : Vertex s) :
    (∑ y, weight f x y) = rate f x := by
  rw [Fintype.sum_option]
  cases x with
  | none => simp [weight,rate]
  | some g =>
    cases hm : s.M g with
    | none => simp [weight,rate,sink,arc,hm]
    | some i =>
      simpa [weight,rate,sink,arc,hm,arrival f g i hm] using balance h hne i

theorem column (h : Local u f) (hne : u ≠ []) (x : Vertex s) :
    (∑ y, weight f y x) = rate f x := by
  have he (g : Good s) : (∑ y, weight f y (some g)) = rate f (some g) := by
    rw [Fintype.sum_option]
    have hq (i : Agent s) : 0 ≤ f.more i g ∧ f.more i g ≤ f.arrival i := by
      rw [←balance h hne i]
      have hb := Finset.single_le_sum (f := f.more i) (fun k _ => (h.big i k).1)
        (Finset.mem_univ g)
      exact ⟨(h.big i g).1,hb.trans (le_add_of_nonneg_left (h.endAt i))⟩
    simp only [weight,arc,source,rate,Flow.load,Finset.sum_add_distrib]
    rw [pull (f := f) (fun i => f.more i g) hq]
  cases x with
  | some g => exact he g
  | none =>
    have hh : (∑ x, ∑ y, weight f y x) = ∑ x, rate f x := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun y _ => row h hne y)
    rw [Fintype.sum_option,Fintype.sum_option (rate f)] at hh
    simp_rw [he] at hh
    exact add_right_cancel hh

theorem ds (h : Local u f) (hne : u ≠ []) (hb : ∀ g, f.load g ≤ 1) :
    matrix f ∈ doublyStochastic ℚ (Vertex s) := by
  have hn (x y : Vertex s) : 0 ≤ weight f x y := by
    cases x with
    | none =>
      cases y with
      | none => exact le_rfl
      | some g => exact Finset.sum_nonneg (fun i _ => (h.initial i g).1)
    | some g =>
      cases y with
      | none =>
        cases hm : s.M g with
        | none =>
          simp only [weight,sink,hm,Option.elim_none,Flow.load]
          exact Finset.sum_nonneg fun i _ => add_nonneg (h.initial i g).1 (h.big i g).1
        | some i => simpa [weight,sink,hm] using h.endAt i
      | some k =>
        cases hm : s.M g with
        | none => simp [weight,arc,hm]
        | some i => simpa [weight,arc,hm] using (h.big i k).1
  have hr (x : Vertex s) : rate f x ≤ scale s := by
    cases x with
    | some g => exact (hb g).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
    | none =>
      calc
        _ ≤ ∑ _g : Good s, (1 : ℚ) := by
          apply Finset.sum_le_sum
          intro g _
          exact (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
            le_add_of_nonneg_right (h.big i g).1).trans (hb g)
        _ ≤ _ := by simp [Good,scale]
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨?_,?_,?_⟩
  · intro x y
    exact div_nonneg (add_nonneg (hn x y) (by split; exact sub_nonneg.mpr (hr x); exact le_rfl))
      (scale_pos s).le
  · intro x
    simp only [matrix,Matrix.of_apply,←Finset.sum_div,Finset.sum_add_distrib,row h hne]
    simp [div_self (scale_pos s).ne']
  · intro y
    simp only [matrix,Matrix.of_apply,←Finset.sum_div,Finset.sum_add_distrib,column h hne]
    simp [div_self (scale_pos s).ne']

def integrate (l : Tape s) (F : Cycle s → ℚ) :=
  (l.map fun t => (scale s * t.1) * F t.2).sum

def Supported (l : Tape s) (σ : Cycle s) := ∃ a, (a,σ) ∈ l

def path (σ : Cycle s) : List (Good s) := (σ.toList none).filterMap id

def terminal (σ : Cycle s) : Option (Agent s) := (σ.symm none).bind s.M

def reward (v : History s) (σ : Cycle s) :=
  v.head?.elim (0 : ℚ) fun i => (σ none).elim 0 (s.I.v i)

def parts (L : History s → Tape s) : Parts s where
  childUse v i g := integrate (L v) fun σ => mark (terminal σ = some i ∧ g ∈ path σ)
  childValue v i := integrate (L v) fun σ => mark (terminal σ = some i) * reward v σ
  freeUse v g := integrate (L v) fun σ => mark (terminal σ = none ∧ g ∈ path σ)
  freeValue v g := integrate (L v) fun σ =>
    mark (terminal σ = none ∧ σ.symm none = some g) * reward v σ

variable {l : Tape s}

theorem linear (l : Tape s) (F G : Cycle s → ℚ) :
    integrate l (fun σ => F σ + G σ) = integrate l F + integrate l G := by
  simp only [integrate,mul_add,List.sum_map_add]

theorem linear_sum {α : Type} [Fintype α] (l : Tape s) (F : α → Cycle s → ℚ) :
    integrate l (fun σ => ∑ a, F a σ) = ∑ a, integrate l (F a) := by
  unfold integrate
  simp only [Finset.mul_sum]
  exact SlotInput.sum_over_list l (fun t a => scale s * t.1 * F a t.2)

theorem linear_mul (l : Tape s) (c : ℚ) (F : Cycle s → ℚ) :
    integrate l (fun σ => c * F σ) = c * integrate l F := by
  unfold integrate
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  exact List.map_congr_left fun _ _ => mul_left_comm _ _ _

theorem monotone (h : GreedyTrace (matrix f) l) (F G : Cycle s → ℚ)
    (hb : ∀ σ, Supported l σ → F σ ≤ G σ) :
    integrate l F ≤ integrate l G := by
  apply List.sum_le_sum
  intro t ht
  have hn := h.coefficients_pos t ht
  exact mul_le_mul_of_nonneg_left (hb t.2 ⟨t.1,ht⟩) (mul_pos (scale_pos s) hn).le

theorem positive (h : GreedyTrace (matrix f) l) (F : Cycle s → ℚ)
    (hb : ∀ σ, Supported l σ → 0 ≤ F σ) : 0 ≤ integrate l F := by
  have he : integrate l (fun _ => 0) = 0 := by simp [integrate]
  exact he.ge.trans (monotone h _ F hb)

theorem marginal (h : GreedyTrace (matrix f) l) (x y : Vertex s) :
    integrate l (fun σ => mark (σ x = y)) =
      weight f x y + if x = y then scale s - rate f x else 0 := by
  have he : integrate l (fun σ => mark (σ x = y)) =
      scale s * (l.map fun t => if t.2 x = y then t.1 else 0).sum := by
    unfold integrate
    rw [←List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    by_cases ht : t.2 x = y <;> simp [mark,ht]
  rw [he,SlotInput.trace_marginal h,matrix,Matrix.of_apply,mul_div_cancel₀ _ (scale_pos s).ne']

theorem uses_arc (h : GreedyTrace (matrix f) l) (σ : Cycle s) (hs : Supported l σ)
    (x : Vertex s) (hne : σ x ≠ x) : 0 < weight f x (σ x) := by
  obtain ⟨a,ha⟩ := hs
  let F (t : ℚ × Cycle s) := (scale s * t.1) * mark (t.2 x = σ x)
  have hsum : F (a,σ) ≤ (l.map F).sum := by
    apply List.single_le_sum _ _ (List.mem_map.mpr ⟨(a,σ),ha,rfl⟩)
    intro b hb
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hb
    exact mul_nonneg (mul_pos (scale_pos s) (h.coefficients_pos _ ht)).le (mark_nonneg _)
  have hp : 0 < F (a,σ) := by
    simp [F,mark,mul_pos (scale_pos s) (show 0 < a from h.coefficients_pos _ ha)]
  have hb : 0 < integrate l (fun p => mark (p x = σ x)) := hp.trans_le hsum
  rwa [marginal h,ite_eq_right hne.symm,add_zero] at hb

theorem mem_path (σ : Cycle s) (g : Good s) :
    g ∈ path σ ↔ some g ∈ σ.toList none := by
  simp [path]

theorem moves {σ : Cycle s} {g : Good s} (hg : g ∈ path σ) : σ (some g) ≠ some g := by
  obtain ⟨h₁,h₂⟩ := Equiv.Perm.mem_toList_iff.mp ((mem_path _ _).mp hg)
  exact Equiv.Perm.mem_support.mp (h₁.mem_support_iff.mp h₂)

theorem last_mem {σ : Cycle s} {g : Good s} (hg : σ.symm none = some g) :
    g ∈ path σ := by
  have hn : σ none ≠ none := by
    intro h
    rw [←h,Equiv.symm_apply_apply] at hg
    contradiction
  rw [mem_path,Equiv.Perm.mem_toList_iff,←hg]
  exact ⟨Equiv.Perm.SameCycle.rfl.symm_apply_right,Equiv.Perm.mem_support.mpr hn⟩

theorem total (a : Local u f) (hne : u ≠ []) (h : GreedyTrace (matrix f) l) :
    integrate l (fun _ => 1) = scale s := by
  have he : (fun _ : Cycle s => (1 : ℚ)) = (fun σ => ∑ y : Vertex s, mark (σ none = y)) := by
    funext σ
    rw [sum_mark _ (fun i j hi hj => hi.symm.trans hj)]
    exact (ite_eq_left (show ∃ y, σ none = y from ⟨_,rfl⟩)).symm
  rw [he,linear_sum l (fun y σ => mark (σ none = y))]
  simp only [marginal h,Finset.sum_add_distrib,row a hne]
  simp

theorem first_value {i : Agent s} {v : History s} (a : Local (i :: v) f) (g : Good s) :
    source f g = f.first i g ∧ (0 < source f g →
      0 < s.I.v i g ∧ s.I.v i g < 1 / loss s) := by
  have hpos (j : Agent s) (hg : f.first j g ≠ 0) : legal (i :: v) j g := by
    by_contra hl
    exact hg ((a.initial j g).2 hl)
  have he : source f g = f.first i g := by
    rw [source, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    intro j _ hj
    by_contra hn
    have h := hpos j hn
    simp [legal,hj.symm] at h
  refine ⟨he,?_⟩
  rw [he]
  intro hn
  simpa [legal] using hpos i hn.ne'

theorem moved (a : Local u f) (hne : u ≠ []) (h : GreedyTrace (matrix f) l) (g : Good s) :
    integrate l (fun σ => mark (g ∈ path σ)) ≤ f.load g := by
  have hb := monotone h (fun σ => mark (g ∈ path σ) + mark (σ (some g) = some g))
    (fun _ => 1) (by
      intro σ _
      by_cases hg : g ∈ path σ
      · simp [mark,hg,moves hg]
      · simp only [mark,hg,ite_false,zero_add]
        split <;> norm_num)
  rw [linear l (fun σ => mark (g ∈ path σ)) (fun σ => mark (σ (some g) = some g)),
    marginal h, total a hne h, ite_eq_left rfl, rate, weight] at hb
  have ha : 0 ≤ arc f g g := by
    cases hm : s.M g with
    | none => simp [arc,hm]
    | some i => simpa [arc,hm] using (a.big i g).1
  linarith

theorem target (h : Local u f) (hne : u ≠ []) (ht : GreedyTrace (matrix f) l)
    (i : Agent s) : integrate l (fun σ => mark (terminal σ = some i)) = f.stop i := by
  have he : (fun σ : Cycle s => mark (terminal σ = some i)) =
      (fun σ => ∑ g : Good s, mark (s.M g = some i) * mark (σ (some g) = none)) := by
    funext σ
    simp only [terminal, ← σ.eq_symm_apply]
    cases hm : σ.symm none with
    | none => simp [mark]
    | some k => simp [mark]
  rw [he,linear_sum l (fun g σ => mark (s.M g = some i) * mark (σ (some g) = none))]
  simp only [linear_mul,marginal ht,weight,ite_false,add_zero,reduceCtorEq]
  by_cases hm : ∃ g, s.M g = some i
  · obtain ⟨g,hg⟩ := hm
    rw [Finset.sum_eq_single_of_mem g (Finset.mem_univ _)]
    · simp [mark,sink,hg]
    · intro k _ hkg
      have ha : s.M k ≠ some i := fun hk => hkg (s.single _ _ _ hk hg)
      simp [mark,ha]
  · push Not at hm
    have hz : f.arrival i = 0 := by simp [Flow.arrival,hm]
    have hn : f.stop i = 0 := by
      have hb := balance h hne i
      have hsum : 0 ≤ ∑ g, f.more i g := Finset.sum_nonneg (fun g _ => (h.big i g).1)
      linarith [h.endAt i]
    simp [mark,hm,hn]

theorem reward_bounds (h : Local u f) (hne : u ≠ [])
    (ht : GreedyTrace (matrix f) l) (σ : Cycle s) (hs : Supported l σ) :
    0 ≤ reward u σ ∧ reward u σ ≤ 1 / loss s := by
  cases u with
  | nil => contradiction
  | cons i v =>
    cases hg : σ none with
    | none =>
      have hl : 0 < loss s := by linarith [loss_lower s]
      simp [reward,hg,hl.le]
    | some g =>
      have ha := uses_arc ht σ hs none (by rw [hg]; simp)
      rw [hg,weight] at ha
      obtain ⟨hb,hc⟩ := (first_value h g).2 ha
      simpa [reward,hg] using And.intro hb.le hc.le

theorem reward_sum (h : Local u f) (hne : u ≠ []) (ht : GreedyTrace (matrix f) l) :
    integrate l (reward u) = f.value := by
  cases u with
  | nil => contradiction
  | cons i v =>
    have e : reward (i :: v) = fun σ => ∑ g, s.I.v i g * mark (σ none = some g) := by
      funext σ
      cases hg : σ none <;> simp [reward,mark,hg]
    rw [e,linear_sum l (fun g σ => s.I.v i g * mark (σ none = some g)), Flow.value,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · apply Finset.sum_congr rfl
      intro g _
      rw [linear_mul, marginal ht]
      simp [weight,(first_value h g).1]
    · intro j _ hj
      refine Finset.sum_eq_zero fun g _ => ?_
      rw [(h.initial j g).2 (by simp [legal,hj.symm]),mul_zero]

theorem split_at (L : History s → Tape s) (h : Local u f) (hne : u ≠ [])
    (ht : GreedyTrace (matrix f) (L u)) :
    SplitAt u f (parts L) := by
  have hn : 0 ≤ 1 / loss s := one_div_nonneg.mpr (by linarith [loss_lower s])
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i g
    constructor
    · exact positive ht _ fun _ _ => mark_nonneg _
    · rw [←target h hne ht i]
      apply monotone ht
      intro σ _
      by_cases hh : terminal σ = some i
      · simp only [mark,hh,ite_true]
        split <;> norm_num
      · simp [mark,hh]
  · intro i
    constructor
    · exact positive ht _ fun σ hs => mul_nonneg (mark_nonneg _) (reward_bounds h hne ht σ hs).1
    · rw [←target h hne ht i,←linear_mul]
      apply monotone ht
      intro σ hs
      rw [mul_comm (mark _)]
      exact mul_le_mul_of_nonneg_right (reward_bounds h hne ht σ hs).2 (mark_nonneg _)
  · exact fun g => positive ht _ fun _ _ => mark_nonneg _
  · intro g
    constructor
    · exact positive ht _ fun σ hs => mul_nonneg (mark_nonneg _) (reward_bounds h hne ht σ hs).1
    · simp only [parts,←linear_mul]
      apply monotone ht
      intro σ hs
      by_cases he : terminal σ = none ∧ σ.symm none = some g
      · have hg := last_mem he.2
        simpa [mark,he.1,he.2,hg] using (reward_bounds h hne ht σ hs).2
      · rw [show mark (terminal σ = none ∧ σ.symm none = some g) = 0 from ite_eq_right he,
          zero_mul]
        exact mul_nonneg hn (mark_nonneg _)
  · intro g hg
    have hn (σ : Cycle s) : ¬ (terminal σ = none ∧ σ.symm none = some g) := by
      rintro ⟨ht,he⟩
      exact hg (by simpa [terminal,he] using ht)
    simp [parts,integrate,mark,hn]
  · intro g
    change integrate (L u) (fun σ => mark (terminal σ = none ∧ g ∈ path σ)) +
      (∑ i, integrate (L u) (fun σ => mark (terminal σ = some i ∧ g ∈ path σ))) ≤ _
    rw [←linear_sum (L u) (fun i σ => mark (terminal σ = some i ∧ g ∈ path σ)),←linear]
    have eq (σ : Cycle s) : mark (terminal σ = none ∧ g ∈ path σ) +
        (∑ i, mark (terminal σ = some i ∧ g ∈ path σ)) = mark (g ∈ path σ) := by
      rw [sum_mark _ (fun i j a b => Option.some.inj (a.1.symm.trans b.1))]
      cases e : terminal σ <;> simp [mark]
    simp only [eq]
    exact moved h hne ht g
  · simp only [parts]
    rw [←linear_sum (L u)
        (fun g σ => mark (terminal σ = none ∧ σ.symm none = some g) * reward u σ),
      ←linear_sum (L u) (fun i σ => mark (terminal σ = some i) * reward u σ),
      ←linear,←reward_sum h hne ht]
    apply congrArg (integrate (L u))
    funext σ
    rw [←Finset.sum_mul,←Finset.sum_mul]
    rw [sum_mark _ (fun i j a b => Option.some.inj (a.2.symm.trans b.2)),
      sum_mark _ (fun i j a b => Option.some.inj (a.symm.trans b))]
    cases he : terminal σ with
    | some i => simp [mark]
    | none =>
      cases hg : σ.symm none with
      | none =>
        have hs : σ none = none := by simpa using congrArg σ hg.symm
        cases u <;> simp [reward,hs,mark]
      | some g => simp [mark]

theorem partition (T : History s → Flow s) (h : Feasible T) :
    ∃ L : History s → Tape s, Partition T (parts L) ∧
      ∀ u : History s, u.length ≤ s.h → u ≠ [] →
        GreedyTrace (matrix (T u)) (L u) ∧ (L u).length ≤ (s.I.m+1)^2 := by
  have ex (u : History s) : ∃ l : Tape s, u.length ≤ s.h → u ≠ [] →
      GreedyTrace (matrix (T u)) l ∧ l.length ≤ (s.I.m + 1)^2 := by
    by_cases hu : u.length ≤ s.h ∧ u ≠ []
    · obtain ⟨l,hl,hb,_⟩ := exists_greedy_decomposition (ds (h.localFlow u hu.1) hu.2
        (fun g => (h.load_le u hu.1 g).trans (mass_le T h u hu.1)))
      exact ⟨l,fun _ _ => ⟨hl,by simpa [Vertex,Good] using hb⟩⟩
    · exact ⟨[],fun a b => (hu ⟨a,b⟩).elim⟩
  choose L hL using ex
  exact ⟨L,fun u hu hn => split_at L (h.localFlow u hu) hn (hL u hu hn).1,hL⟩

def walk (σ : Cycle s) (x : Vertex s) : List (Good s) → Prop
  | [] => σ x = none
  | g :: gs => σ x = some g ∧ walk σ (some g) gs

theorem walk_iterate (σ : Cycle s) (x : Vertex s) (n : ℕ)
    (h : (σ ^ (n+1)) x = none) (hn : none ∉ List.iterate σ (σ x) n) :
    walk σ x ((List.iterate σ (σ x) n).filterMap id) := by
  induction n generalizing x with
  | zero =>
    simpa [walk] using h
  | succ n ih =>
    rw [pow_succ,Equiv.Perm.mul_apply] at h
    change none ∉ σ x :: List.iterate σ (σ (σ x)) n at hn
    change walk σ x ((σ x :: List.iterate σ (σ (σ x)) n).filterMap id)
    cases hg : σ x with
    | none => simp [hg] at hn
    | some g =>
      rw [hg] at hn h
      have hne : none ∉ List.iterate σ (σ (some g)) n :=
        fun hc => hn (List.mem_cons_of_mem _ hc)
      exact ⟨hg,ih _ h hne⟩

theorem walk_path (σ : Cycle s) : walk σ none (path σ) := by
  have hh := σ.pow_mod_card_support_cycleOf_self_apply ((σ.cycleOf none).support.card) none
  rw [Nat.mod_self,pow_zero,Equiv.Perm.one_apply] at hh
  have hd := σ.nodup_toList none
  unfold path Equiv.Perm.toList
  unfold Equiv.Perm.toList at hd
  cases he : (σ.cycleOf none).support.card with
  | zero =>
    have hn : σ.toList none = [] := by simp [Equiv.Perm.toList,he]
    exact Equiv.Perm.notMem_support.mp (Equiv.Perm.toList_eq_nil_iff.mp hn)
  | succ n =>
    rw [he] at hh hd
    change (none :: List.iterate σ (σ none) n).Nodup at hd
    exact walk_iterate σ none n hh.symm (List.nodup_cons.mp hd).1

theorem path_nodup (σ : Cycle s) : (path σ).Nodup := by
  exact (σ.nodup_toList none).filterMap (fun _ _ _ h h' => Eq.trans h (Eq.symm h'))

theorem first_path (σ : Cycle s) : (path σ).head? = σ none := by
  have h := walk_path σ
  cases he : path σ with
  | nil =>
    rw [he,walk] at h
    exact h.symm
  | cons g xs =>
    rw [he,walk] at h
    exact h.1.symm

theorem continuation (h : Local u f) (ht : GreedyTrace (matrix f) l)
    (σ : Cycle s) (hs : Supported l σ) (g : Good s) (xs : List (Good s))
    (hw : walk σ (some g) xs) (hd : (g :: xs).Nodup) :
    match s.M g with
    | none => xs = [] ∧ terminal σ = none
    | some j => bigTrail s j xs (terminal σ) := by
  induction xs generalizing g with
  | nil =>
    rw [walk] at hw
    have he : terminal σ = s.M g := by
      have ht' : σ.symm none = some g := σ.symm_apply_eq.mpr hw.symm
      simp [terminal,ht']
    rw [he]
    cases hm : s.M g <;> simp [bigTrail]
  | cons k xs ih =>
    rw [walk] at hw
    have hg : k ≠ g := by
      intro e
      exact (List.nodup_cons.mp hd).1 (by simp [e])
    have hp := uses_arc ht σ hs (some g) (by rw [hw.1]; exact fun e => hg (Option.some.inj e))
    rw [hw.1,weight,arc] at hp
    cases hm : s.M g with
    | none => simp [hm] at hp
    | some j =>
      have hz : 0 < f.more j k := by simpa [hm] using hp
      change bigTrail s j (k :: xs) (terminal σ)
      rw [bigTrail]
      exact ⟨le_of_not_gt (fun ha => hz.ne' ((h.big j k).2 ha)),
        ih k hw.2 (List.nodup_cons.mp hd).2⟩

theorem free_endpoint (ht : GreedyTrace (matrix f) l)
    (σ : Cycle s) (hs : Supported l σ) {g : Good s}
    (hg : g ∈ path σ) (hm : s.M g = none) : σ.symm none = some g := by
  have hp := uses_arc ht σ hs (some g) (moves hg)
  rw [σ.symm_apply_eq]
  cases he : σ (some g) with
  | none => rfl
  | some k => simp [he,weight,arc,hm] at hp

theorem path_valid {i : Agent s} {v : History s} (h : Local (i :: v) f)
    (ht : GreedyTrace (matrix f) l) (σ : Cycle s) (hs : Supported l σ)
    (hn : σ none ≠ none) (X : Finset (Agent s)) (hi : i ∈ X)
    (he : ∀ j, terminal σ = some j → j ∈ X) :
    smallTrail s X (i,path σ) ∧
      (path σ).head?.elim 0 (s.I.v i) = reward (i :: v) σ := by
  refine ⟨⟨hi,path_nodup σ,?_⟩,?_⟩
  · have hw := walk_path σ
    have hd := path_nodup σ
    cases e : path σ with
    | nil =>
      rw [e,walk] at hw
      exact (hn hw).elim
    | cons g xs =>
      rw [e,walk] at hw
      rw [e] at hd
      have hp := uses_arc ht σ hs none hn
      rw [hw.1,weight] at hp
      obtain ⟨ha,hb⟩ := (first_value h g).2 hp
      refine ⟨g,xs,rfl,ha,hb,?_⟩
      have hc := continuation h ht σ hs g xs hw.2 hd
      cases hm : s.M g with
      | none =>
        rw [hm] at hc
        exact hc.1
      | some j =>
        rw [hm] at hc
        exact ⟨terminal σ,hc,he⟩
  · rw [first_path]
    rfl

-- uses: tree_feasible partition
theorem tree_with_paths (s : ExchangeInput) (ha : 1 ≤ opt s.I)
    (hn : ¬ ∃ p, initialSC s p ∧ ∀ t ∈ p, bigTrail s t.1 t.2 none) :
    ∃ (T : History s → Flow s) (L : History s → Tape s), Feasible T ∧ Partition T (parts L) ∧
      ∀ u : History s, u.length ≤ s.h → u ≠ [] →
        GreedyTrace (matrix (T u)) (L u) ∧ (L u).length ≤ (s.I.m+1)^2 := by
  obtain ⟨T,h⟩ := tree_feasible s ha hn
  obtain ⟨L,p,hL⟩ := partition T h
  exact ⟨T,L,h,p,hL⟩

end SantaClaus.ExchangeTree.PathSplit
