import EF1FPO.StronglyPolynomial.TrialModel
import EF1FPO.Core.DirectedPaths
import EF1FPO.Core.Contraction

/-! The policy graph realizes a greatest point as short named-cost paths and
repairs an approximate postfixed point when the primitive costs are integral. -/

set_option autoImplicit false

namespace EF1FPO.V5Trial

variable {ι κ α : Type*}

namespace Expr

variable [LinearOrder α] [Add α]

@[simp] theorem eval_leaf (c : κ → α) (x : ι → α) (l : Leaf ι κ) :
    (Expr.leaf l).eval c x = l.eval c x := rfl

@[simp] theorem eval_min (c : κ → α) (x : ι → α) (a b : Expr ι κ) :
    (Expr.min a b).eval c x = Min.min (a.eval c x) (b.eval c x) := rfl

@[simp] theorem eval_max (c : κ → α) (x : ι → α) (a b : Expr ι κ) :
    (Expr.max a b).eval c x = Max.max (a.eval c x) (b.eval c x) := rfl

theorem select_attains (e : Expr ι κ) (c : κ → α) (z : ι → α) :
    ∃ l ∈ e.select c z, l.eval c z = e.eval c z := by
  induction e with
  | leaf l => exact ⟨l, by simp [select], rfl⟩
  | min a b ha hb =>
    by_cases h : a.eval c z ≤ b.eval c z
    · obtain ⟨l, hl, he⟩ := ha
      exact ⟨l, List.mem_append_left _ hl, by simpa [min_eq_left h] using he⟩
    · obtain ⟨l, hl, he⟩ := hb
      exact ⟨l, List.mem_append_right _ hl, by simpa [min_eq_right (le_of_not_ge h)] using he⟩
  | max a b ha hb =>
    by_cases h : b.eval c z ≤ a.eval c z
    · simpa [select, h, max_eq_left h] using ha
    · simpa [select, h, max_eq_right (le_of_not_ge h)] using hb

theorem eval_le_selected (e : Expr ι κ) (c : κ → α) (z : ι → α) {l : Leaf ι κ}
    (hl : l ∈ e.select c z) : e.eval c z ≤ l.eval c z := by
  induction e with
  | leaf l' => simp [show l = l' by simpa [select] using hl]
  | min a b ha hb =>
    rcases List.mem_append.mp hl with h | h
    · exact (min_le_left _ _).trans (ha h)
    · exact (min_le_right _ _).trans (hb h)
  | max a b ha hb =>
    by_cases h : b.eval c z ≤ a.eval c z
    · simpa [max_eq_left h] using ha (by simpa [select, h] using hl)
    · simpa [max_eq_right (le_of_not_ge h)] using hb (by simpa [select, h] using hl)

theorem le_eval_of_selected (e : Expr ι κ) (c d : κ → α) (z x : ι → α) (t : α)
    (h : ∀ l ∈ e.select c z, t ≤ l.eval d x) : t ≤ e.eval d x := by
  induction e with
  | leaf l => exact h l (by simp [select])
  | min a b ha hb =>
    exact le_min (ha (fun l hl => h l (List.mem_append_left _ hl)))
      (hb (fun l hl => h l (List.mem_append_right _ hl)))
  | max a b ha hb =>
    by_cases h' : b.eval c z ≤ a.eval c z
    · exact (ha (fun l hl => h l (by simpa [select, h'] using hl))).trans (le_max_left _ _)
    · exact (hb (fun l hl => h l (by simpa [select, h'] using hl))).trans (le_max_right _ _)

end Expr

theorem Expr.eval_mono (e : Expr ι κ) {c d : κ → ℝ} {x y : ι → ℝ}
    (hc : c ≤ d) (hx : x ≤ y) : e.eval c x ≤ e.eval d y := by
  induction e with
  | leaf l =>
    cases l with
    | mk j k =>
      cases j with
      | none => exact hc k
      | some j => exact add_le_add (hx j) (hc k)
  | min _ _ ha hb => exact min_le_min ha hb
  | max _ _ ha hb => exact max_le_max ha hb

theorem Expr.eval_dist (e : Expr ι κ) (c : κ → ℝ) {x y : ι → ℝ} {D : ℝ}
    (hD : 0 ≤ D) (h : ∀ i, |x i - y i| ≤ D) : |e.eval c x - e.eval c y| ≤ D := by
  induction e with
  | leaf l =>
    cases l with
    | mk j k =>
      cases j with
      | none => simpa [Leaf.eval] using hD
      | some j => simpa [Leaf.eval, add_sub_add_right_eq_sub] using h j
  | min _ _ ha hb => exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le ha hb)
  | max _ _ ha hb => exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le ha hb)

namespace System

variable (G : System ι κ)

theorem eval_bounds (c : κ → ℝ) (x : ι → ℝ) (i : ι) :
    min (c (G.lower i)) (c (G.upper i)) ≤ G.eval c x i ∧ G.eval c x i ≤ c (G.upper i) :=
  ⟨le_min (min_le_right _ _) ((min_le_left _ _).trans (le_max_left _ _)), min_le_left _ _⟩

theorem eval_mono {c d : κ → ℝ} {x y : ι → ℝ} (hc : c ≤ d) (hx : x ≤ y) :
    G.eval c x ≤ G.eval d y := fun i => (G.expr i).eval_mono hc hx

theorem exists_greatest (c : κ → ℝ) : ∃ y, G.Greatest c y ∧ G.eval c y = y := by
  let S (i : ι) : Set ℝ := {t | ∃ x, G.Feasible c x ∧ t = x i}
  let lo : ι → ℝ := fun i => min (c (G.lower i)) (c (G.upper i))
  have hlo : G.Feasible c lo := fun i => (G.eval_bounds c lo i).1
  have hn (i : ι) : (S i).Nonempty := ⟨lo i, lo, hlo, rfl⟩
  have hb (i : ι) : BddAbove (S i) := ⟨c (G.upper i), by
    rintro t ⟨x, hx, rfl⟩
    exact (hx i).trans (G.eval_bounds c x i).2⟩
  let y : ι → ℝ := fun i => sSup (S i)
  have hmax (x : ι → ℝ) (hx : G.Feasible c x) : x ≤ y := fun i =>
    le_csSup (hb i) ⟨x, hx, rfl⟩
  have hy : G.Feasible c y := by
    intro i
    apply csSup_le (hn i)
    rintro t ⟨x, hx, rfl⟩
    exact (hx i).trans (G.eval_mono le_rfl (hmax x hx) i)
  exact ⟨y, ⟨hy, hmax⟩, le_antisymm (hmax _ (G.eval_mono le_rfl hy)) hy⟩

theorem upper_mem_policy (c : κ → ℝ) (z : ι → ℝ) (i : ι) :
    (⟨none, G.upper i⟩ : Leaf ι κ) ∈ G.policy c z i := List.mem_append_left _ (by simp [Expr.select])

end System

namespace Policy

variable (P : Policy ι κ)

private theorem no_sink_edge {j : Option ι} (e : P.Arrow none j) : False := PEmpty.elim e

private theorem finite_arrow (a b : Option ι) : Finite (P.Arrow a b) := by
  classical
  cases a with
  | none => change Finite PEmpty; infer_instance
  | some i =>
    have hf : {l : Leaf ι κ | l ∈ P i ∧ l.target = b}.Finite :=
      ((P i).toFinset.finite_toSet).subset (fun l h => List.mem_toFinset.mpr h.1)
    exact hf.to_subtype

/-- Every edge of the policy is counted by its original primitive name. -/
theorem pathCosts_spec {a b : Option ι} (p : P.Path a b) (c : κ → α) [AddMonoid α] :
    letI := P.quiver
    (P.pathCosts p).length = p.length ∧ ((P.pathCosts p).map c).sum = p.addWeight (P.weight c) := by
  letI := P.quiver
  induction p with
  | nil => simp [pathCosts]
  | cons p e ih =>
    change (P.pathCosts p ++ [P.name e]).length = (p.cons e).length ∧
      ((P.pathCosts p ++ [P.name e]).map c).sum = (p.cons e).addWeight (P.weight c)
    simp [ih.1, ih.2, weight]

private theorem path_approx {c : κ → ℝ} {z : Option ι → ℝ} {ε : ℝ}
    (h : ∀ {a b : Option ι} (e : P.Arrow a b), z a ≤ P.weight c e + z b + ε)
    {a b : Option ι} (p : P.Path a b) :
    letI := P.quiver
    z a ≤ p.addWeight (P.weight c) + z b + p.length * ε := by
  letI := P.quiver
  induction p with
  | nil => simp
  | cons p e ih =>
    simp only [Quiver.Path.addWeight_cons, Quiver.Path.length_cons, Nat.cast_succ]
    linarith [h e]

private theorem path_length_le [Fintype ι] {a b : Option ι} (p : P.Path a b) :
    letI := P.quiver
    p.vertices.Nodup → p.length ≤ Fintype.card ι := by
  letI := P.quiver
  intro hp
  have h := hp.length_le_card
  simpa [Quiver.Path.vertices_length, Fintype.card_option] using h

private def CycleNonnegative (c : κ → ℝ) : Prop :=
  letI := P.quiver
  ∀ {a b : Option ι} (p : P.Path a b) (e : P.Arrow b a),
    p.vertices.Nodup → 0 ≤ (p.cons e).addWeight (P.weight c)

private theorem shorten {c : κ → ℝ} (hcycle : P.CycleNonnegative c)
    {a b : Option ι} (p : P.Path a b) :
    letI := P.quiver
    ∃ q : P.Path a b, q.vertices.Nodup ∧ q.addWeight (P.weight c) ≤ p.addWeight (P.weight c) := by
  letI := P.quiver
  let w : ∀ {a b : Option ι}, (P.Arrow a b) → Multiplicative ℝ := fun e => .ofAdd (P.weight c e)
  have hw {a b : Option ι} (p : P.Path a b) : p.weight w = .ofAdd (p.addWeight (P.weight c)) := by
    induction p with
    | nil => simp only [Quiver.Path.weight_nil, Quiver.Path.addWeight_nil, ofAdd_zero]
    | cons p e ih => simp only [Quiver.Path.weight_cons, Quiver.Path.addWeight_cons, ih, w, ofAdd_add]
  have hl (x : Multiplicative ℝ) : Monotone (x * ·) := by
    intro y z h
    change x.toAdd + y.toAdd ≤ x.toAdd + z.toAdd
    exact add_le_add le_rfl h
  have hr (x : Multiplicative ℝ) : Monotone (· * x) := by
    intro y z h
    change y.toAdd + x.toAdd ≤ z.toAdd + x.toAdd
    exact add_le_add h le_rfl
  obtain ⟨q, hq, hle⟩ := DirectedPaths.exists_nodup_path_weight_le w hl hr
    (fun p e hp => by rw [hw]; exact hcycle p e hp) p
  rw [hw, hw] at hle
  exact ⟨q, hq, hle⟩

private theorem exists_shortest [Fintype ι] (c : κ → ℝ) (i : ι)
    (hterminal : Nonempty (P.Arrow (some i) none))
    (hcycle : P.CycleNonnegative c) : ∃ t, P.IsShortest c i t := by
  classical
  letI := P.quiver
  let w : ∀ {a b : Option ι}, (P.Arrow a b) → Multiplicative ℝ := fun e => .ofAdd (P.weight c e)
  have hw {a b : Option ι} (p : P.Path a b) : p.weight w = .ofAdd (p.addWeight (P.weight c)) := by
    induction p with
    | nil => simp only [Quiver.Path.weight_nil, Quiver.Path.addWeight_nil, ofAdd_zero]
    | cons p e ih => simp only [Quiver.Path.weight_cons, Quiver.Path.addWeight_cons, ih, w, ofAdd_add]
  let S : Set (Multiplicative ℝ) := {t | ∃ p : P.Path (some i) none, p.vertices.Nodup ∧ p.weight w = t}
  have hf : S.Finite := (@DirectedPaths.finite_bounded_weights (Option ι) (Multiplicative ℝ) P.quiver _ _
    P.finite_arrow w (some i) none (Fintype.card ι)).subset
    (by rintro _ ⟨p, hp, rfl⟩; exact ⟨p, P.path_length_le p hp, rfl⟩)
  obtain ⟨e⟩ := hterminal
  obtain ⟨q, hq, _⟩ := P.shorten hcycle (Quiver.Path.nil.cons e)
  have hn : hf.toFinset.Nonempty := ⟨q.weight w, hf.mem_toFinset.mpr ⟨q, hq, rfl⟩⟩
  let t := hf.toFinset.min' hn
  have ht : t ∈ S := hf.mem_toFinset.mp (Finset.min'_mem _ _)
  obtain ⟨p, hp, hpEq⟩ := ht
  refine ⟨p.addWeight (P.weight c), ⟨p, hp, P.path_length_le p hp, rfl⟩, fun r => ?_⟩
  obtain ⟨q, hq, hqr⟩ := P.shorten hcycle r
  have hpq : p.weight w ≤ q.weight w := by
    rw [hpEq]
    exact Finset.min'_le _ _ (hf.mem_toFinset.mpr ⟨q, hq, rfl⟩)
  rw [hw, hw] at hpq
  exact (show p.addWeight (P.weight c) ≤ q.addWeight (P.weight c) from hpq).trans hqr

end Policy

namespace System

variable (G : System ι κ)

private theorem policy_approx {c : κ → ℝ} {z : ι → ℝ} {ε : ℝ}
    (hz : ∀ i, z i ≤ G.eval c z i + ε) {a b : Option ι}
    (e : (G.policy c z).Arrow a b) :
    a.elim 0 z ≤ (G.policy c z).weight c e + b.elim 0 z + ε := by
  cases a with
  | none => exact (Policy.no_sink_edge _ e).elim
  | some i =>
    have h := hz i
    change z i ≤ (G.expr i).eval c z + ε at h
    have h' := (G.expr i).eval_le_selected c z e.property.1
    cases e with
    | mk l hl =>
      obtain ⟨hmem, rfl⟩ := hl
      cases l with
      | mk j k =>
        cases j <;> simp [Leaf.eval, Policy.weight, Policy.name] at h' ⊢ <;> linarith

private theorem feasible_of_policy {c : κ → ℝ} {z x : ι → ℝ}
    (he : ∀ {a b : Option ι} (e : (G.policy c z).Arrow a b),
      a.elim 0 x ≤ (G.policy c z).weight c e + b.elim 0 x) : G.Feasible c x := by
  intro i
  refine (G.expr i).le_eval_of_selected c c z x (x i) (fun l hl => ?_)
  let e : (G.policy c z).Arrow (some i) l.target := ⟨l, hl, rfl⟩
  have h := he e
  cases l with
  | mk j k => cases j <;> simpa [e, Leaf.eval, Policy.weight, Policy.name, add_comm] using h

/-- At a greatest point every coordinate is the weight of a simple shortest
path to the terminal in its attaining policy. -/
theorem greatest_paths [Fintype ι] (c : κ → ℝ) :
    ∃ y : ι → ℝ, G.Greatest c y ∧ G.eval c y = y ∧
      ∀ i, (G.policy c y).IsShortest c i (y i) := by
  classical
  obtain ⟨y, hy, hfix⟩ := G.exists_greatest c
  let P := G.policy c y
  letI := P.quiver
  let y' : Option ι → ℝ := fun a => a.elim 0 y
  have ha {a b : Option ι} (e : P.Arrow a b) : y' a ≤ P.weight c e + y' b + 0 :=
    G.policy_approx (fun i => (hy.1 i).trans (by simp)) e
  have hc {a b : Option ι} (p : P.Path a b) (e : P.Arrow b a) (_ : p.vertices.Nodup) :
      0 ≤ (p.cons e).addWeight (P.weight c) := by
    linarith [P.path_approx ha (p.cons e)]
  have hterminal (i : ι) : Nonempty (P.Arrow (some i) none) :=
    ⟨⟨⟨none, G.upper i⟩, G.upper_mem_policy c y i, rfl⟩⟩
  choose x hx using fun i => P.exists_shortest c i (hterminal i) hc
  have hxy : y ≤ x := by
    intro i
    obtain ⟨p, _, _, hp⟩ := (hx i).1
    simpa [y', hp] using P.path_approx ha p
  have hfeas : G.Feasible c x := by
    apply G.feasible_of_policy (z := y)
    intro a b e
    cases a with
    | none => exact (P.no_sink_edge e).elim
    | some i =>
      cases b with
      | none =>
        simpa [Quiver.Hom.toPath] using (hx i).2 (Quiver.Path.nil.cons e)
      | some j =>
        obtain ⟨q, _, _, hq⟩ := (hx j).1
        simpa [hq, Quiver.Hom.toPath, add_assoc] using (hx i).2 ((Quiver.Path.nil.cons e).comp q)
  have heq : x = y := le_antisymm (hy.2 _ hfeas) hxy
  exact ⟨y, hy, hfix, fun i => by simpa only [heq] using hx i⟩

/-- Integer cycle costs and strict total slack below one permit downward
repair, with at most one error term per agent. -/
theorem repair_approx_postfixed [Fintype ι] (c : κ → ℤ) (z : ι → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (hsmall : (Fintype.card ι : ℝ) * ε < 1)
    (hz : ∀ i, z i ≤ G.eval (fun k => (c k : ℝ)) z i + ε) :
    ∃ x : ι → ℝ, G.Feasible (fun k => (c k : ℝ)) x ∧
      ∀ i, z i - (Fintype.card ι : ℝ) * ε ≤ x i ∧ x i ≤ z i := by
  classical
  let r : κ → ℝ := fun k => c k
  let P := G.policy r z
  letI := P.quiver
  let z' : Option ι → ℝ := fun a => a.elim 0 z
  have ha {a b : Option ι} (e : P.Arrow a b) : z' a ≤ P.weight r e + z' b + ε :=
    G.policy_approx hz e
  have hint {a b : Option ι} (p : P.Path a b) :
      p.addWeight (P.weight r) = ((p.addWeight (P.weight c) : ℤ) : ℝ) := by
    induction p with
    | nil => simp
    | cons p e ih => simp [Quiver.Path.addWeight_cons, ih, Policy.weight, r]
  have hc {a b : Option ι} (p : P.Path a b) (e : P.Arrow b a) (hp : p.vertices.Nodup) :
      0 ≤ (p.cons e).addWeight (P.weight r) := by
    have hb : b ≠ none := by rintro rfl; exact P.no_sink_edge e
    have hvertices {a b : Option ι} (q : P.Path a b) (hb : b ≠ none) :
        ∀ v ∈ q.vertices, v ≠ none := by
      induction q with
      | nil => simpa using hb
      | @cons b' c' q f ih =>
        intro v hv
        rcases (Quiver.Path.mem_vertices_cons q f).mp hv with hv | rfl
        · exact ih (by rintro rfl; exact P.no_sink_edge f) v hv
        · exact hb
    have hsub : p.vertices.toFinset ⊆ (Finset.univ.erase none : Finset (Option ι)) := by
      intro v hv
      exact Finset.mem_erase.mpr ⟨hvertices p hb v (List.mem_toFinset.mp hv), Finset.mem_univ _⟩
    have hlen : (p.cons e).length ≤ Fintype.card ι := by
      have h := Finset.card_mono hsub
      simpa [List.toFinset_card_of_nodup hp, Quiver.Path.vertices_length,
        Finset.card_erase_of_mem (Finset.mem_univ _)] using h
    have hle := mul_le_mul_of_nonneg_right (by exact_mod_cast hlen :
      ((p.cons e).length : ℝ) ≤ Fintype.card ι) hε
    have happrox := P.path_approx ha (p.cons e)
    have hgap : (-1 : ℝ) < ((p.cons e).addWeight (P.weight c) : ℤ) := by
      rw [← hint]
      linarith
    have hgap' : (-1 : ℤ) < (p.cons e).addWeight (P.weight c) := by exact_mod_cast hgap
    have hnonneg : 0 ≤ (p.cons e).addWeight (P.weight c) := by omega
    rw [hint]
    exact_mod_cast hnonneg
  let S (a : Option ι) : Set ℝ := {t | ∃ b, ∃ p : P.Path a b,
    t = p.addWeight (P.weight r) + z' b}
  have hzero (a : Option ι) : z' a ∈ S a := ⟨a, Quiver.Path.nil, by simp⟩
  have hn (a : Option ι) : (S a).Nonempty := ⟨_, hzero a⟩
  have hlo (a : Option ι) (t : ℝ) (ht : t ∈ S a) : z' a - (Fintype.card ι : ℝ) * ε ≤ t := by
    obtain ⟨b, p, rfl⟩ := ht
    obtain ⟨q, hq, hqp⟩ := P.shorten hc p
    have hlen : (q.length : ℝ) ≤ Fintype.card ι := by exact_mod_cast P.path_length_le q hq
    linarith [P.path_approx ha q, mul_le_mul_of_nonneg_right hlen hε]
  have hb (a : Option ι) : BddBelow (S a) := ⟨_, fun t ht => hlo a t ht⟩
  let v (a : Option ι) : ℝ := sInf (S a)
  have hzhi (a : Option ι) : v a ≤ z' a := csInf_le (hb a) (hzero a)
  have hnone : v none = 0 := by
    apply le_antisymm (hzhi none)
    apply le_csInf (hn none)
    intro t ht
    obtain ⟨b, p, rfl⟩ := ht
    have hnil {a b : Option ι} (p : P.Path a b) (ha : a = none) :
        p.addWeight (P.weight r) + z' b = 0 := by
      induction p with
      | nil => simp [ha, z']
      | @cons b' c' p e ih =>
        have hstart {a b : Option ι} (q : P.Path a b) : a = none → b = none := by
          induction q with
          | nil => exact id
          | cons q e ih => intro h; obtain rfl := ih h; exact (P.no_sink_edge e).elim
        obtain rfl := hstart p ha
        exact (P.no_sink_edge e).elim
    exact (hnil p rfl).ge
  have he {a b : Option ι} (e : P.Arrow a b) : v a ≤ P.weight r e + v b := by
    have h : v a - P.weight r e ≤ v b := by
      apply le_csInf (hn b)
      rintro t ⟨j, p, rfl⟩
      have ht : P.weight r e + (p.addWeight (P.weight r) + z' j) ∈ S a :=
        ⟨j, (Quiver.Path.nil.cons e).comp p, by simp [add_assoc]⟩
      linarith [csInf_le (hb a) ht]
    linarith
  let x : ι → ℝ := fun i => v (some i)
  refine ⟨x, G.feasible_of_policy (z := z) (fun {a b} e => ?_), fun i =>
    ⟨le_csInf (hn (some i)) (hlo (some i)), hzhi (some i)⟩⟩
  have eq (a : Option ι) : a.elim 0 x = v a := by cases a <;> simp [x, hnone]
  simpa only [eq] using he e

theorem greatest_integral [Fintype ι] (c : κ → ℤ) : ∃ y : ι → ℤ,
    G.Greatest (fun k => (c k : ℝ)) (fun i => (y i : ℝ)) := by
  classical
  obtain ⟨y, hy, _, hpath⟩ := G.greatest_paths (fun k => (c k : ℝ))
  have hInt (i : ι) : ∃ n : ℤ, (n : ℝ) = y i := by
    let P := G.policy (fun k => (c k : ℝ)) y
    obtain ⟨p, _, _, hp⟩ := (hpath i).1
    refine ⟨((P.pathCosts p).map c).sum, ?_⟩
    rw [Int.cast_list_sum, List.map_map, Function.comp_def, (P.pathCosts_spec p (fun k => (c k : ℝ))).2]
    exact hp
  choose n hn using hInt
  exact ⟨n, by simpa only [hn] using hy⟩

end System


section Bias

variable {n : ℕ} (G : System (Fin n) κ)

noncomputable def normalizedBias (c : κ → ℝ) (C : ℝ) (b : ℕ) (x : Vector n) : Vector n :=
  fun i => ((1 - precisionError b) * G.eval c (fun j => C * x j) i + precisionError b * C) / C

private theorem precision_bounds (b : ℕ) : 0 < precisionError b ∧ precisionError b ≤ 1 := by
  have hp : (0 : ℝ) < 2 ^ b := by positivity
  exact ⟨inv_pos.mpr hp, (inv_le_one₀ hp).2 (one_le_pow₀ (by norm_num))⟩

private theorem bounds_of_cost_bound {c : κ → ℝ} {C : ℝ} (h : ∀ k, |c k| ≤ C)
    (z : Vector n) (i : Fin n) : -C ≤ G.eval c z i ∧ G.eval c z i ≤ C := by
  have hlo := abs_le.mp (h (G.lower i))
  have hhi := abs_le.mp (h (G.upper i))
  exact ⟨(le_min hlo.1 hhi.1).trans (G.eval_bounds c z i).1,
    (G.eval_bounds c z i).2.trans hhi.2⟩

theorem normalizedBias_contracts (c : κ → ℝ) (C : ℝ) (b : ℕ) (hC : 0 < C)
    (hcost : ∀ k, |c k| ≤ C) : MonotoneContraction (normalizedBias G c C b) b := by
  let θ : ℝ := precisionError b
  have hθ := precision_bounds b
  have hf : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
  refine ⟨?_, ?_, ?_⟩
  · intro x _ i
    have h := bounds_of_cost_bound G hcost (fun j => C * x j) i
    change -1 ≤ ((1 - θ) * G.eval c (fun j => C * x j) i + θ * C) / C ∧
      ((1 - θ) * G.eval c (fun j => C * x j) i + θ * C) / C ≤ 1
    constructor
    · apply (le_div_iff₀ hC).2
      linarith [mul_le_mul_of_nonneg_left h.1 hf, mul_nonneg hθ.1.le hC.le]
    · apply (div_le_iff₀ hC).2
      linarith [mul_le_mul_of_nonneg_left h.2 hf]
  · intro x y _ _ hxy i
    have h := G.eval_mono (c := c) (d := c) le_rfl
      (fun j => mul_le_mul_of_nonneg_left (hxy j) hC.le)
    apply div_le_div_of_nonneg_right _ hC.le
    exact add_le_add (mul_le_mul_of_nonneg_left (h i) hf) (le_refl (θ * C))
  · intro x y _ _
    refine (dist_pi_le_iff (mul_nonneg hf dist_nonneg)).2 (fun i => ?_)
    have hcoord (j : Fin n) : |C * x j - C * y j| ≤ C * dist x y := by
      rw [← mul_sub, abs_mul, abs_of_pos hC]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using dist_le_pi_dist x y j) hC.le
    have h := (G.expr i).eval_dist c (mul_nonneg hC.le dist_nonneg) hcoord
    change |G.eval c (fun j => C * x j) i - G.eval c (fun j => C * y j) i| ≤ C * dist x y at h
    rw [Real.dist_eq]
    have heq : normalizedBias G c C b x i - normalizedBias G c C b y i =
        (1 - θ) * (G.eval c (fun j => C * x j) i - G.eval c (fun j => C * y j) i) / C := by
      simp only [normalizedBias, ← sub_div, θ]
      ring
    rw [heq, abs_div, abs_mul, abs_of_pos hC, abs_of_nonneg hf]
    apply (div_le_iff₀ hC).2
    exact (mul_le_mul_of_nonneg_left h hf).trans_eq (by ring)

private theorem postfixed_le_contraction_fixed {f : Vector n → Vector n} {b : ℕ}
    (hf : MonotoneContraction f b) {u v : Vector n} (hu : unitCube u) (hv : unitCube v)
    (hpost : u ≤ f u) (hfix : f v = v) : u ≤ v := by
  let w : Vector n := fun i => max (u i) (v i)
  have huw : u ≤ w := fun _ => le_max_left _ _
  have hvw : v ≤ w := fun _ => le_max_right _ _
  have hw : unitCube w := fun i => ⟨(hu i).1.trans (huw i), max_le (hu i).2 (hv i).2⟩
  have hfw : v ≤ f w := hfix ▸ hf.2.1 _ _ hv hw hvw
  have hwf : w ≤ f w := fun i => max_le ((hpost i).trans (hf.2.1 _ _ hu hw huw i)) (hfw i)
  have hd : dist w v ≤ dist (f w) (f v) := by
    refine (dist_pi_le_iff dist_nonneg).2 (fun i => ?_)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hvw i)), hfix]
    calc
      w i - v i ≤ f w i - v i := sub_le_sub_right (hwf i) _
      _ ≤ dist (f w) v := by
        have h := dist_le_pi_dist (f w) v i
        simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hfw i))] using h
  have hc := hf.2.2 _ _ hw hv
  have hzero : dist w v = 0 := by
    apply le_antisymm ?_ dist_nonneg
    by_contra! hpos
    linarith [mul_pos (precision_bounds b).1 hpos]
  exact (dist_eq_zero.mp hzero) ▸ huw

/-- Exact recovery from the accuracy required of the published dyadic driver.
The callback and its arithmetic charges are separate from this postcondition. -/
theorem short_trial (c : κ → ℤ) (C : ℝ) (b k : ℕ) (hC : 0 < C)
    (hcost : ∀ e, |(c e : ℝ)| ≤ C)
    (hb : (n : ℝ) * (2 * C * precisionError b) ≤ 1 / 8) (hk : C * precisionError k ≤ 1 / 8) :
    ∃ f : Vector n → Vector n, MonotoneContraction f b ∧
      ∃ z : Vector n, unitCube z ∧ f z = z ∧
        ∀ q : Vector n, dist q z ≤ precisionError k →
          G.Greatest (fun e => (c e : ℝ)) (fun i => (⌊C * q i + 1 / 2⌋ : ℤ)) := by
  let r : κ → ℝ := fun e => c e
  let θ : ℝ := precisionError b
  let f := normalizedBias G r C b
  have hf := normalizedBias_contracts G r C b hC hcost
  obtain ⟨z, ⟨hz, hzfix⟩, _⟩ := monotone_contraction_fixed_point f hf
  obtain ⟨yi, hy⟩ := G.greatest_integral c
  let y : Vector n := fun i => yi i
  have hyfix : G.eval r y = y := le_antisymm (hy.2 _ (G.eval_mono le_rfl hy.1)) hy.1
  let yn : Vector n := fun i => y i / C
  have hyb (i : Fin n) : -C ≤ y i ∧ y i ≤ C := hyfix ▸ bounds_of_cost_bound G hcost y i
  have hyn : unitCube yn := fun i => ⟨(le_div_iff₀ hC).2 (by simpa using (hyb i).1),
    (div_le_iff₀ hC).2 (by simpa using (hyb i).2)⟩
  have hscale : (fun i => C * yn i) = y := funext fun i => mul_div_cancel₀ _ hC.ne'
  have hypost : yn ≤ f yn := by
    intro i
    change _ ≤ (((1 - θ) * G.eval r (fun j => C * yn j) i + θ * C) / C)
    rw [hscale, hyfix]
    apply div_le_div_of_nonneg_right _ hC.le
    linarith [mul_le_mul_of_nonneg_left (hyb i).2 (precision_bounds b).1.le]
  have hylo := postfixed_le_contraction_fixed hf hyn hz hypost hzfix
  let w : Vector n := fun i => C * z i
  have hlo (i : Fin n) : y i ≤ w i := by
    simpa [yn, w, mul_comm C] using (div_le_iff₀ hC).1 (hylo i)
  have hnear (i : Fin n) : w i ≤ G.eval r w i + (2 * C * θ) := by
    have hEq : (1 - θ) * G.eval r w i + θ * C = w i := by
      simpa [w, mul_comm C] using (div_eq_iff hC.ne').1 (congrFun hzfix i)
    linarith [mul_le_mul_of_nonneg_left (bounds_of_cost_bound G hcost w i).1
      (precision_bounds b).1.le]
  have hslack : (Fintype.card (Fin n) : ℝ) * (2 * C * θ) < 1 := by
    simpa [θ] using hb.trans_lt (by norm_num : (1 / 8 : ℝ) < 1)
  obtain ⟨x, hx, hclose⟩ := G.repair_approx_postfixed c w (2 * C * θ) (by
    exact mul_nonneg (by positivity) (precision_bounds b).1.le) hslack hnear
  have hhi (i : Fin n) : w i ≤ y i + 1 / 8 := by
    have hi := hy.2 x hx i
    have h := (hclose i).1
    simp only [Fintype.card_fin] at h
    linarith
  refine ⟨f, hf, z, hz, hzfix, fun q hq => ?_⟩
  have hround (i : Fin n) : ⌊C * q i + 1 / 2⌋ = yi i := by
    have hi : |q i - z i| ≤ dist q z := by
      simpa only [Real.dist_eq] using dist_le_pi_dist q z i
    have hd := hi.trans hq
    have hs := abs_le.mp hd
    have hs₁ := mul_le_mul_of_nonneg_left hs.1 hC.le
    have hs₂ := mul_le_mul_of_nonneg_left hs.2 hC.le
    apply Int.floor_eq_iff.mpr
    change y i ≤ C * q i + 1 / 2 ∧ C * q i + 1 / 2 < y i + 1
    constructor <;> linarith [hlo i, hhi i, hk, show w i = C * z i from rfl]
  simpa only [hround] using hy

end Bias

end EF1FPO.V5Trial
