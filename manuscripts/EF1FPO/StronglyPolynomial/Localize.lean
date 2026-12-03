import EF1FPO.Core.Weights
import EF1FPO.Core.Cutoff
import EF1FPO.Core.DirectedPaths

/-! Semantics and localization of the ceiling weights through finite spending tests. -/
set_option autoImplicit false

namespace EF1FPO.V5Localize

structure Clauses (A C K : Type*) where
  active : A → C → Prop
  edge : A → C → K → Prop
  target : K → A
  gain : A → K → ℝ

def Holds {A C K : Type*} (Q : Clauses A C K) (x : A → ℝ) (a : A) (s : C) : Prop :=
  ∃ k, Q.edge a s k ∧ x a ≤ Q.gain a k * x (Q.target k)

def Witness {A C K : Type*} (Q : Clauses A C K) (i : A) : Prop :=
  ∃ x : A → ℝ, 0 < x i ∧ (∀ j, 0 ≤ x j) ∧
    ∀ a s, Q.active a s → (x a = 0 ∨ Holds Q x a s)

def Clipped {A C K : Type*} (Q : Clauses A C K) (z : ℝ) (x : A → ℝ) : Prop :=
  (∀ j, z ≤ x j ∧ x j ≤ 1) ∧
    ∀ a s, Q.active a s → (x a ≤ z ∨ Holds Q x a s)

def GainBounds {A C K : Type*} (Q : Clauses A C K) (G : ℝ) : Prop :=
  ∀ a s k, Q.edge a s k → G⁻¹ ≤ Q.gain a k ∧ Q.gain a k ≤ G

section Abstract
variable {A C K : Type*} [Fintype A] {Q : Clauses A C K} {G : ℝ}

private theorem inv_pow_antitone (hG : 1 ≤ G) {a b : ℕ} (h : a ≤ b) :
    (G ^ b)⁻¹ ≤ (G ^ a)⁻¹ :=
  (inv_le_inv₀ (pow_pos (by linarith) _) (pow_pos (by linarith) _)).2
    (pow_le_pow_right₀ hG h)

private theorem path_short {A : Type*} [Fintype A] [Quiver A] {a b : A}
    {p : Quiver.Path a b} (hp : p.vertices.Nodup) : p.length ≤ Fintype.card A - 1 := by
  have h := hp.length_le_card
  rw [Quiver.Path.vertices_length] at h
  omega

theorem normalize [Finite K] (hG : 1 ≤ G) (hb : GainBounds Q G) (i : A)
    (h : Witness Q i) : ∃ x : A → ℝ,
      (∀ j, x j = 0 ∨ ((G ^ (Fintype.card A - 1))⁻¹ ≤ x j ∧ x j ≤ 1)) ∧
      0 < x i ∧ ∀ a s, Q.active a s → (x a = 0 ∨ Holds Q x a s) := by
  classical
  obtain ⟨u, hui, _, hu⟩ := h
  let E (a b : A) := {k : K // Q.target k = b ∧ (∃ s, Q.edge a s k) ∧
    0 < u a ∧ u a ≤ Q.gain a k * u b}
  letI : Quiver A := ⟨E⟩
  letI (a b : A) : Finite (a ⟶ b) := inferInstanceAs (Finite (E a b))
  have edgeBounds {a b : A} (e : a ⟶ b) : G⁻¹ ≤ Q.gain a e.val ∧ Q.gain a e.val ≤ G := by
    obtain ⟨s, hs⟩ := e.property.2.1
    exact hb a s e.val hs
  let cost : ∀ {a b : A}, (a ⟶ b) → NNReal := fun {a b} e =>
    ⟨Q.gain a e.val, (inv_nonneg.mpr (by linarith : 0 ≤ G)).trans (edgeBounds e).1⟩
  have path_le {a b : A} (p : Quiver.Path a b) : u a ≤ ((p.weight cost : NNReal) : ℝ) * u b := by
    induction p with
    | nil => simp
    | cons p e ih =>
      have he := e.property.2.2.2
      rw [Quiver.Path.weight_cons, NNReal.coe_mul, mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left he (NNReal.coe_nonneg _))
  have cycle_le {a b : A} (p : Quiver.Path a b) (e : b ⟶ a) :
      1 ≤ (p.cons e).weight cost := by
    have ha : 0 < u a := by
      have he : 0 < u b := e.property.2.2.1
      by_contra! h
      exact he.not_ge (e.property.2.2.2.trans
        (mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg (cost e)) h))
    exact_mod_cast (show (1 : ℝ) ≤ (((p.cons e).weight cost : NNReal) : ℝ) from
      (mul_le_mul_iff_of_pos_right ha).1 (by simpa only [one_mul] using path_le (p.cons e)))
  have path_lower {a b : A} (p : Quiver.Path a b) :
      (G⁻¹) ^ p.length ≤ ((p.weight cost : NNReal) : ℝ) := by
    induction p with
    | nil => simp
    | cons p e ih =>
      rw [Quiver.Path.length_cons, Quiver.Path.weight_cons, NNReal.coe_mul, pow_succ]
      exact mul_le_mul ih (edgeBounds e).1
        (inv_nonneg.mpr (by linarith)) (NNReal.coe_nonneg _)
  let V (a : A) : Set NNReal := ⋃ b : A,
    {c | ∃ p : Quiver.Path a b, p.length ≤ Fintype.card A - 1 ∧ p.weight cost = c}
  have finiteV (a : A) : (V a).Finite :=
    Set.finite_iUnion (fun b => DirectedPaths.finite_bounded_weights cost a b _)
  have oneV (a : A) : (1 : NNReal) ∈ V a :=
    Set.mem_iUnion.mpr ⟨a, Quiver.Path.nil, Nat.zero_le _, by simp⟩
  have nonemptyV (a : A) : (finiteV a).toFinset.Nonempty :=
    ⟨1, (finiteV a).mem_toFinset.mpr (oneV a)⟩
  let pot (a : A) := (finiteV a).toFinset.min' (nonemptyV a)
  have potV (a : A) : pot a ∈ V a := (finiteV a).mem_toFinset.mp (Finset.min'_mem _ _)
  have pot_le (a : A) (c : NNReal) (hc : c ∈ V a) : pot a ≤ c :=
    Finset.min'_le _ _ ((finiteV a).mem_toFinset.mpr hc)
  have pot_lower (a : A) : (G ^ (Fintype.card A - 1))⁻¹ ≤ (pot a : ℝ) := by
    obtain ⟨b, p, hp, he⟩ := Set.mem_iUnion.mp (potV a)
    rw [← he]
    exact (inv_pow_antitone hG hp).trans (by simpa only [inv_pow] using path_lower p)
  have pot_step {a b : A} (e : a ⟶ b) : (pot a : ℝ) ≤ Q.gain a e.val * (pot b : ℝ) := by
    obtain ⟨c, p, _, hp⟩ := Set.mem_iUnion.mp (potV b)
    let q := (Quiver.Path.nil.cons e).comp p
    obtain ⟨r, hr, hrq⟩ := DirectedPaths.exists_nodup_path_weight_le cost
      (fun x _ _ h => mul_le_mul_of_nonneg_left h (zero_le : 0 ≤ x))
      (fun x _ _ h => mul_le_mul_of_nonneg_right h (zero_le : 0 ≤ x))
      (fun p e _ => cycle_le p e) q
    have hrV : r.weight cost ∈ V a := Set.mem_iUnion.mpr ⟨c, r, path_short hr, rfl⟩
    have hle := (pot_le a _ hrV).trans hrq
    have heq : q.weight cost = cost e * pot b := by
      simp [q, Quiver.Path.weight_comp, Quiver.Path.weight_cons, hp]
    rw [heq] at hle
    change (pot a : ℝ) ≤ (cost e : ℝ) * (pot b : ℝ)
    exact_mod_cast hle
  let x : A → ℝ := fun a => if 0 < u a then (pot a : ℝ) else 0
  refine ⟨x, ?_, ?_, ?_⟩
  · intro a
    by_cases ha : 0 < u a
    · exact Or.inr ⟨by simpa [x, ha] using pot_lower a, by
        simpa [x, ha] using (show (pot a : ℝ) ≤ (1 : ℝ) by
          exact_mod_cast pot_le a 1 (oneV a))⟩
    · simp [x, ha]
  · simpa [x, hui] using (inv_pos.mpr (pow_pos (by linarith : 0 < G) _)).trans_le (pot_lower i)
  · intro a s hs
    by_cases ha : 0 < u a
    · obtain ⟨k, hk, hcomp⟩ := (hu a s hs).resolve_left ha.ne'
      let e : a ⟶ Q.target k := ⟨k, rfl, ⟨s, hk⟩, ha, hcomp⟩
      have ht : 0 < u (Q.target k) := by
        by_contra! h
        exact ha.not_ge (hcomp.trans
          (mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg (cost e)) h))
      exact Or.inr ⟨k, hk, by simpa [x, ha, ht] using pot_step e⟩
    · exact Or.inl (by simp [x, ha])

theorem restrict (hG : 1 ≤ G) (hb : GainBounds Q G) {x : A → ℝ} {b : ℝ}
    (i : A) (hxi : b ≤ x i) (hbpos : 0 < b)
    (step : ∀ a s, b * (G ^ (Fintype.card A - 1))⁻¹ ≤ x a →
      Q.active a s → Holds Q x a s) : Witness Q i := by
  classical
  have hGp : 0 < G := by linarith
  let E (a j : A) := PLift (∃ s k, Q.active a s ∧ Q.edge a s k ∧ Q.target k = j ∧
    x a ≤ Q.gain a k * x j)
  letI : Quiver A := ⟨E⟩
  have prop {a : A} (p : Quiver.Path i a) : b * (G ^ p.length)⁻¹ ≤ x a := by
    induction p with
    | nil => simpa using hxi
    | @cons a j p e ih =>
      obtain ⟨s, k, _, hk, _, h⟩ := e.down
      have hp : 0 < x a := (mul_pos hbpos (inv_pos.mpr (pow_pos hGp _))).trans_le ih
      have hgain : 0 < Q.gain a k := (inv_pos.mpr hGp).trans_le (hb a s k hk).1
      have hj : 0 < x j := by
        by_contra! hn
        exact hp.not_ge (h.trans (mul_nonpos_of_nonneg_of_nonpos hgain.le hn))
      have hnext := ih.trans (h.trans (mul_le_mul_of_nonneg_right (hb a s k hk).2 hj.le))
      rw [Quiver.Path.length_cons, pow_succ, mul_inv, ← mul_assoc]
      exact (mul_inv_le_iff₀ hGp).2 (by simpa only [mul_comm G (x j)] using hnext)
  have bound {a : A} (p : Quiver.Path i a) : b * (G ^ (Fintype.card A - 1))⁻¹ ≤ x a := by
    let c : ∀ {v w : A}, (v ⟶ w) → NNReal := fun _ => 1
    have eqOne {v w : A} (q : Quiver.Path v w) : q.weight c = 1 := by
      induction q with
      | nil => simp
      | cons q e ih => simp [ih, c]
    obtain ⟨q, hq, _⟩ := DirectedPaths.exists_nodup_path_weight_le c
      (fun y _ _ h => mul_le_mul_of_nonneg_left h (zero_le : 0 ≤ y))
      (fun y _ _ h => mul_le_mul_of_nonneg_right h (zero_le : 0 ≤ y))
      (fun q e _ => (eqOne (q.cons e)).ge) p
    exact (mul_le_mul_of_nonneg_left (inv_pow_antitone hG (path_short hq)) hbpos.le).trans (prop q)
  let y : A → ℝ := fun a => if Nonempty (Quiver.Path i a) then x a else 0
  refine ⟨y, ?_, ?_, ?_⟩
  · simpa [y, show Nonempty (Quiver.Path i i) from ⟨Quiver.Path.nil⟩] using hbpos.trans_le hxi
  · intro a
    by_cases h : Nonempty (Quiver.Path i a)
    · have hx := (mul_pos hbpos (inv_pos.mpr (pow_pos hGp _))).le.trans (bound h.some)
      simpa [y, h] using hx
    · simp [y, h]
  · intro a s hs
    by_cases h : Nonempty (Quiver.Path i a)
    · obtain ⟨k, hk, hc⟩ := step a s (bound h.some) hs
      let e : a ⟶ Q.target k := ⟨⟨s, k, hs, hk, rfl, hc⟩⟩
      have hnext : Nonempty (Quiver.Path i (Q.target k)) := ⟨h.some.cons e⟩
      exact Or.inr ⟨k, hk, by simpa [y, h, hnext] using hc⟩
    · exact Or.inl (by simp [y, h])

theorem clipped_decision [Finite K] (hG : 2 ≤ G) (hb : GainBounds Q G) (i : A)
    {x : A → ℝ} (hx : IsGreatest {u | Clipped Q (G ^ (2 * Fintype.card A))⁻¹ u} x) :
    Witness Q i ↔ (G ^ Fintype.card A)⁻¹ ≤ x i := by
  classical
  let n := Fintype.card A
  let z := (G ^ (2 * n))⁻¹
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨i⟩
  have hG₁ : 1 ≤ G := by linarith
  have hG₀ : 0 < G := by linarith
  have hz : z ≤ 1 := by
    change (G ^ (2 * n))⁻¹ ≤ 1
    simpa using inv_pow_antitone hG₁ (Nat.zero_le (2 * n))
  constructor
  · intro h
    obtain ⟨u, hu, hui, hoc⟩ := normalize hG₁ hb i h
    let y : A → ℝ := fun a => max z (u a)
    have hy : Clipped Q z y := by
      refine ⟨fun a => ⟨le_max_left _ _, max_le hz ?_⟩, ?_⟩
      · rcases hu a with he | he
        · simp [he]
        · exact he.2
      · intro a s hs
        by_cases h : u a ≤ z
        · exact Or.inl (max_eq_left h).le
        · have hpos : 0 < u a := (inv_pos.mpr (pow_pos hG₀ _)).trans (lt_of_not_ge h)
          obtain ⟨k, hk, he⟩ := (hoc a s hs).resolve_left hpos.ne'
          exact Or.inr ⟨k, hk, (show y a = u a from max_eq_right (le_of_not_ge h)).symm ▸
            he.trans (mul_le_mul_of_nonneg_left (le_max_right _ _)
              ((inv_nonneg.mpr hG₀.le).trans (hb a s k hk).1))⟩
    have hil := (hu i).resolve_left hui.ne'
    exact (inv_pow_antitone hG₁ (Nat.sub_le n 1)).trans
      (hil.1.trans ((le_max_right z (u i)).trans (hx.2 hy i)))
  · intro hi
    apply restrict hG₁ hb i hi (inv_pos.mpr (pow_pos hG₀ _))
    intro a s hxa hs
    have hlt : z < (G ^ n)⁻¹ * (G ^ (n - 1))⁻¹ := by
      rw [← mul_inv, ← pow_add]
      exact (inv_lt_inv₀ (pow_pos hG₀ _) (pow_pos hG₀ _)).2
        (pow_lt_pow_right₀ (by linarith : 1 < G) (by omega : n + (n - 1) < 2 * n))
    exact (hx.1.2 a s hs).resolve_left ((hlt.trans_le hxa).not_ge)
end Abstract
structure Factors (I : Instance) where
  rho : I.Weights
  kappa : I.Good → ℝ
  phi : ℝ
  rho_pos : I.Positive rho
  kappa_pos : ∀ g, 0 < kappa g
  phi_ge : 1 ≤ phi
  ratio_bounds : ∀ i g, 0 < I.value i g →
    phi⁻¹ ≤ rho i * I.value i g / kappa g ∧ rho i * I.value i g / kappa g ≤ phi

def PrivateCap (I : Instance) (cap : I.Weights) : Prop :=
  ∀ i, ∃ g, 0 < I.value i g ∧ (∀ j, j ≠ i → I.value j g = 0) ∧ (I.value i g)⁻¹ ≤ cap i

noncomputable def clauses {I : Instance} (f : Factors I) (t : ℝ) :
    Clauses I.Agent (Finset I.Good) (I.Agent × I.Good) where
  active a s := s ∈ I.positiveBundles a ∧ 1 < f.rho a * t * I.utility a s
  edge a s k := k.2 ∈ s ∧ k.1 ≠ a ∧ 0 < I.value a k.2 ∧ 0 < I.value k.1 k.2
  target := Prod.fst
  gain a k := f.rho k.1 * I.value k.1 k.2 / (f.rho a * I.value a k.2)

abbrev Decision {I : Instance} (f : Factors I) (i : I.Agent) (t : ℝ) : Prop :=
  Witness (clauses f t) i

def Postfixed (I : Instance) (w : I.Weights) : Prop :=
  ∀ i s, s ∈ I.positiveBundles i →
    w i ≤ (I.utility i s)⁻¹ ∨ ∃ g ∈ s, ∃ j, j ≠ i ∧ 0 < I.value j g ∧
      w i ≤ I.bid w j g / I.value i g

variable {I : Instance} {cap w : I.Weights} (f : Factors I)

private theorem singleton_bundle {i : I.Agent} {g : I.Good} (hg : 0 < I.value i g) :
    {g} ∈ I.positiveBundles i := by
  have hq : 0 < I.v i g := by exact_mod_cast hg
  simp [Instance.positiveBundles, Instance.positiveGoods, hq]

private theorem bundle_nonempty {i : I.Agent} {s : Finset I.Good}
    (hs : s ∈ I.positiveBundles i) : s.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs).1

private theorem bundle_pos {i : I.Agent} {s : Finset I.Good}
    (hs : s ∈ I.positiveBundles i) {g : I.Good} (hg : g ∈ s) : 0 < I.value i g := by
  have hm := Finset.mem_powerset.mp (Finset.mem_erase.mp hs).2 hg
  simpa [Instance.positiveGoods] using hm

private theorem bundle_utility_pos {i : I.Agent} {s : Finset I.Good}
    (hs : s ∈ I.positiveBundles i) : 0 < I.utility i s :=
  Finset.sum_pos (fun _ hg => bundle_pos hs hg) (bundle_nonempty hs)

private theorem private_row (hp : PrivateCap I cap) (i : I.Agent) : I.PositiveRow i := by
  obtain ⟨g, hg, _, _⟩ := hp i
  exact ⟨g, hg⟩

private theorem threshold_postfixed (hp : PrivateCap I cap) (hw : I.Positive w) :
    Postfixed I w ↔ ∀ i, w i ≤ I.threshold w i := by
  classical
  have hne (i : I.Agent) : (I.positiveBundles i).Nonempty := by
    obtain ⟨g, hg, _, _⟩ := hp i
    exact ⟨{g}, singleton_bundle hg⟩
  have hchar (i : I.Agent) (s : Finset I.Good) (hs : s ∈ I.positiveBundles i) :
      w i ≤ max (I.utility i s)⁻¹ (s.sup' (bundle_nonempty hs) (I.rivalThreshold w i)) ↔
      (w i ≤ (I.utility i s)⁻¹ ∨ ∃ g ∈ s, ∃ j, j ≠ i ∧ 0 < I.value j g ∧
        w i ≤ I.bid w j g / I.value i g) := by
    rw [le_max_iff]
    apply or_congr Iff.rfl
    constructor
    · intro h
      obtain ⟨g, hg, he⟩ := Finset.exists_mem_eq_sup' (bundle_nonempty hs) (I.rivalThreshold w i)
      rw [he] at h
      let term := fun j : I.Agent => if j = i then 0 else I.bid w j g / I.value i g
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' ⟨i, Finset.mem_univ _⟩ term
      change w i ≤ Finset.univ.sup' ⟨i, Finset.mem_univ _⟩ term at h
      rw [hj] at h
      have hji : j ≠ i := by
        intro heq
        simp [term, heq] at h
        exact (hw i).not_ge h
      have hcomp : w i ≤ I.bid w j g / I.value i g := by simpa [term, hji] using h
      have hv : 0 < I.value j g := by
        have hbpos := (hw i).trans_le hcomp
        have hbid : 0 < I.bid w j g := (div_pos_iff_of_pos_right (bundle_pos hs hg)).1 hbpos
        exact (mul_pos_iff_of_pos_left (hw j)).1 hbid
      exact ⟨g, hg, j, hji, hv, hcomp⟩
    · rintro ⟨g, hg, j, hj, _, h⟩
      have hterm : I.bid w j g / I.value i g ≤ I.rivalThreshold w i g := by
        simpa [Instance.rivalThreshold, hj] using
          (Finset.le_sup' (fun k : I.Agent => if k = i then 0 else I.bid w k g / I.value i g)
            (Finset.mem_univ j))
      exact h.trans (hterm.trans (Finset.le_sup' _ hg))
  constructor
  · intro h i
    rw [Instance.threshold, dite_eq_left (hne i)]
    apply Finset.le_inf' (hne i)
    intro s hs
    simpa only [dite_eq_left (bundle_nonempty hs)] using (hchar i s hs).2 (h i s hs)
  · intro h i s hs
    apply (hchar i s hs).1
    have hi := h i
    rw [Instance.threshold, dite_eq_left (hne i)] at hi
    have hInf := Finset.inf'_le (fun s : Finset I.Good => max (I.utility i s)⁻¹
      (if hn : s.Nonempty then s.sup' hn (I.rivalThreshold w i) else 0)) hs
    exact hi.trans (by simpa only [dite_eq_left (bundle_nonempty hs)] using hInf)

theorem postfixed_iff_forced (hp : PrivateCap I cap) (hw : I.Positive w) :
    Postfixed I w ↔ I.ForcedFeasible w := by
  rw [threshold_postfixed hp hw]
  exact forall_congr' (fun i => (I.forced_spending_le_one_iff w i hw (private_row hp i)).symm)

private theorem private_cap_le (hp : PrivateCap I cap) {x : I.Weights}
    (hx : Postfixed I x) : x ≤ cap := by
  intro i
  obtain ⟨g, hg, hprivate, hc⟩ := hp i
  rcases hx i {g} (singleton_bundle hg) with h | ⟨g', hg', j, hj, hv, _⟩
  · exact (by simpa [FairDivision.additiveValue] using h : x i ≤ (I.value i g)⁻¹).trans hc
  · have hEq : g' = g := Finset.mem_singleton.mp hg'
    subst g'
    rw [hprivate j hj] at hv
    exact hv.false.elim

private theorem postfixed_join {x y : I.Weights} (hx : Postfixed I x) (hy : Postfixed I y) :
    Postfixed I (x ⊔ y) := by
  intro i s hs
  let z := x ⊔ y
  have compare (a : I.Weights) (ha : Postfixed I a) (haz : a ≤ z) (he : z i = a i) :
      z i ≤ (I.utility i s)⁻¹ ∨ ∃ g ∈ s, ∃ j, j ≠ i ∧ 0 < I.value j g ∧
        z i ≤ I.bid z j g / I.value i g := by
    rw [he]
    rcases ha i s hs with h | ⟨g, hg, j, hj, hv, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨g, hg, j, hj, hv, h.trans ?_⟩
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (haz j) hv.le)
        (bundle_pos hs hg).le
  rcases le_total (x i) (y i) with h | h
  · exact compare y hy le_sup_right (max_eq_right h)
  · exact compare x hx le_sup_left (max_eq_left h)

theorem greatest_weights_at_private_cap (hcap : I.Positive cap) (hp : PrivateCap I cap) :
    ∃ w, I.IsGreatestFeasible cap w ∧ I.Covers w := by
  classical
  choose A hA using (I.exists_highest_bidder cap)
  have hCov : I.Covers cap := by
    refine ⟨A, hA, fun i => ?_⟩
    obtain ⟨g, hg, hprivate, hc⟩ := hp i
    have hbid : 1 ≤ I.bid cap i g := by
      have hh : 1 / I.value i g ≤ cap i := by simpa [one_div] using hc
      simpa [Instance.bid] using (div_le_iff₀ hg).1 hh
    have hOwner : A g = i := by
      by_contra hn
      have hcmp := hA g i
      change I.bid cap i g ≤ cap (A g) * I.value (A g) g at hcmp
      rw [hprivate (A g) hn, mul_zero] at hcmp
      exact (zero_lt_one.trans_le (hbid.trans hcmp)).false
    have hm : g ∈ FairDivision.bundle A i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOwner⟩
    exact (hbid.trans (I.bid_le_price cap i g)).trans
      (Finset.single_le_sum (fun k _ => I.price_nonneg cap hcap k) hm)
  obtain ⟨w, hw, hc, _⟩ := I.greatest_weights cap hcap hCov
  exact ⟨w, hw, hc⟩

theorem nonneg_postfixed_le (hcap : I.Positive cap) (hp : PrivateCap I cap)
    (hw : I.IsGreatestFeasible cap w) {x : I.Weights} (_hn : ∀ a, 0 ≤ x a)
    (hx : Postfixed I x) : x ≤ w := by
  obtain ⟨a, ha⟩ := I.exists_feasible cap hcap
  have hle : a ≤ x ⊔ a := le_sup_right
  have hapos : I.Positive (x ⊔ a) := fun i => (ha.1 i).trans_le (hle i)
  have hj := postfixed_join hx ((postfixed_iff_forced hp ha.1).2 ha.2.2)
  have hfeas : I.IsFeasible cap (x ⊔ a) :=
    ⟨hapos, sup_le (private_cap_le hp hx) ha.2.1, (postfixed_iff_forced hp hapos).1 hj⟩
  exact le_sup_left.trans (hw.2 hfeas)

theorem gain_bounds (f : Factors I) (t : ℝ) : GainBounds (clauses f t) (f.phi ^ 2) := by
  rintro a s ⟨j, g⟩ ⟨_, _, ha, hj⟩
  let A := f.rho a * I.value a g
  let B := f.rho j * I.value j g
  let C := f.kappa g
  have hA : 0 < A := mul_pos (f.rho_pos a) ha
  have hB : 0 < B := mul_pos (f.rho_pos j) hj
  have hC : 0 < C := f.kappa_pos g
  have hP : 0 < f.phi := zero_lt_one.trans_le f.phi_ge
  have ha' := f.ratio_bounds a g ha
  have hb' := f.ratio_bounds j g hj
  change (f.phi ^ 2)⁻¹ ≤ B / A ∧ B / A ≤ f.phi ^ 2
  have hr : B / A = (B / C) / (A / C) := by field_simp [hA.ne', hC.ne']
  rw [hr]
  constructor
  · calc
      (f.phi ^ 2)⁻¹ = f.phi⁻¹ / f.phi := by rw [pow_two, mul_inv, div_eq_mul_inv]
      _ ≤ (B / C) / (A / C) :=
        div_le_div₀ (div_nonneg hB.le hC.le) hb'.1 (div_pos hA hC) ha'.2
  · calc
      _ ≤ f.phi / f.phi⁻¹ := div_le_div₀ hP.le hb'.2 (inv_pos.mpr hP) ha'.1
      _ = f.phi ^ 2 := by rw [div_inv_eq_mul, pow_two]

theorem strict_cutoff_iff {G : Type} [DecidableEq G] (goods : Finset G) (level : G → ℝ)
    (overweight : Finset G → Prop) (mono : Monotone overweight) (x : ℝ) :
    (∀ S : Finset G, S.Nonempty → S ⊆ goods → overweight S → ∃ g ∈ S, x ≤ level g) ↔
    (∀ g ∈ goods, overweight (cutoff goods level g) → x ≤ level g) := by
  classical
  constructor
  · intro h g hg hs
    have hm : g ∈ cutoff goods level g := Finset.mem_filter.mpr ⟨hg, le_rfl⟩
    obtain ⟨k, hk, hl⟩ := h _ ⟨g, hm⟩ (fun _ h => (Finset.mem_filter.mp h).1) hs
    exact hl.trans (Finset.mem_filter.mp hk).2
  · intro h s hne hsub hs
    obtain ⟨g, hg, he⟩ := Finset.exists_mem_eq_sup' hne level
    have hi : s ⊆ cutoff goods level g := fun k hk =>
      Finset.mem_filter.mpr ⟨hsub hk, by rw [← he]; exact Finset.le_sup' level hk⟩
    exact ⟨g, hg, h g (hsub hg) (mono hi hs)⟩

private noncomputable def breakpoint (f : Factors I) (p : I.Agent × Finset I.Good) : ℝ :=
  (f.rho p.1 * I.utility p.1 p.2)⁻¹

private theorem breakpoint_pos (f : Factors I) {p : I.Agent × Finset I.Good}
    (hp : p.2 ∈ I.positiveBundles p.1) : 0 < breakpoint f p :=
  inv_pos.mpr (mul_pos (f.rho_pos _) (bundle_utility_pos hp))

private theorem active_iff (f : Factors I) (t : ℝ) (p : I.Agent × Finset I.Good)
    (hp : p.2 ∈ I.positiveBundles p.1) : (clauses f t).active p.1 p.2 ↔ breakpoint f p < t := by
  have hpos := mul_pos (f.rho_pos p.1) (bundle_utility_pos hp)
  change (p.2 ∈ I.positiveBundles p.1 ∧ 1 < f.rho p.1 * t * I.utility p.1 p.2) ↔ _
  rw [and_iff_right hp, breakpoint, ← one_div, div_lt_iff₀ hpos]
  ring_nf

theorem exists_endpoint_breakpoint (hp : PrivateCap I cap) (i : I.Agent) :
    ∃ T : ℝ, 0 < T ∧ (∀ t : ℝ, 0 < t → (Decision f i t ↔ t ≤ T)) ∧
      ∃ (j : I.Agent) (S : Finset I.Good),
        S ∈ I.positiveBundles j ∧ T = (f.rho j * I.utility j S)⁻¹ := by
  classical
  let P := I.Agent × Finset I.Good
  let F : Finset P := Finset.univ.filter (fun p => p.2 ∈ I.positiveBundles p.1)
  have memF (p : P) : p ∈ F ↔ p.2 ∈ I.positiveBundles p.1 := by simp [F]
  obtain ⟨g, hgv, hpr, _⟩ := hp i
  let p₀ : P := (i, {g})
  have hp₀ : p₀ ∈ F := (memF _).2 (singleton_bundle hgv)
  have hF : F.Nonempty := ⟨p₀, hp₀⟩
  have extend {t u : ℝ} (h : ∀ p ∈ F, breakpoint f p < u → breakpoint f p < t) :
      Decision f i t → Decision f i u := by
    rintro ⟨x, hi, hn, hs⟩
    refine ⟨x, hi, hn, fun a s ha => ?_⟩
    have hmem : s ∈ I.positiveBundles a := ha.1
    exact hs a s ((active_iff f t (a,s) hmem).2
      (h (a,s) ((memF _).2 hmem) ((active_iff f u (a,s) hmem).1 ha)))
  have small : Decision f i (F.inf' hF (breakpoint f)) := by
    refine ⟨fun _ => 1, zero_lt_one, fun _ => zero_le_one, ?_⟩
    intro a s ha
    have hmem : s ∈ I.positiveBundles a := ha.1
    have he := Finset.inf'_le (breakpoint f) ((memF (a,s)).2 hmem)
    exact (((active_iff f _ (a,s) hmem).1 ha).not_ge he).elim
  have privateBound {t : ℝ} (ht : Decision f i t) : t ≤ breakpoint f p₀ := by
    by_contra! hn
    obtain ⟨x, hx, _, h⟩ := ht
    have hh := (active_iff f t p₀ (singleton_bundle hgv)).2 hn
    obtain ⟨⟨j, k⟩, ⟨hkg, hj, _, hv⟩, _⟩ := (h i {g} hh).resolve_left hx.ne'
    have hk : k = g := Finset.mem_singleton.mp hkg
    subst k
    rw [hpr j hj] at hv
    exact hv.false
  let B := F.filter fun p => Decision f i (breakpoint f p)
  have hB : B.Nonempty := by
    obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_inf' hF (breakpoint f)
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, he ▸ small⟩⟩
  let T := B.sup' hB (breakpoint f)
  obtain ⟨pT, hpT, heT⟩ := Finset.exists_mem_eq_sup' hB (breakpoint f)
  change T = breakpoint f pT at heT
  have HT : Decision f i T := heT.symm ▸ (Finset.mem_filter.mp hpT).2
  have hpTB : pT.2 ∈ I.positiveBundles pT.1 := (memF pT).1 (Finset.mem_filter.mp hpT).1
  refine ⟨T, heT.symm ▸ breakpoint_pos f hpTB, ?_, pT.1, pT.2, hpTB, heT⟩
  intro t _
  constructor
  · intro ht
    let U := F.filter fun p => t ≤ breakpoint f p
    have hU : U.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, privateBound ht⟩⟩
    obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_inf' hU (breakpoint f)
    have hfound : Decision f i (breakpoint f p) := by
      apply extend _ ht
      intro q hq hlt
      by_contra! htq
      have hqU : q ∈ U := Finset.mem_filter.mpr ⟨hq, htq⟩
      exact hlt.not_ge (he ▸ Finset.inf'_le (breakpoint f) hqU)
    exact (Finset.mem_filter.mp hp).2.trans
      (Finset.le_sup' (breakpoint f) (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, hfound⟩))
  · intro ht
    exact extend (fun _ _ h => h.trans_le ht) HT

theorem exists_endpoint (hp : PrivateCap I cap) (i : I.Agent) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, 0 < t → (Decision f i t ↔ t ≤ T) := by
  obtain ⟨T, pos, closed, _⟩ := exists_endpoint_breakpoint f hp i
  exact ⟨T, pos, closed⟩

private theorem budget_iff (f : Factors I) (t : ℝ) {a : I.Agent} {s : Finset I.Good}
    (hs : s ∈ I.positiveBundles a) :
    (I.utility a s)⁻¹ < f.rho a * t ↔ 1 < f.rho a * t * I.utility a s := by
  rw [← one_div, div_lt_iff₀ (bundle_utility_pos hs)]

private theorem scale_edge (f : Factors I) {t : ℝ} (ht : 0 < t) (x : I.Weights)
    {a j : I.Agent} {g : I.Good} (ha : 0 < I.value a g) :
    f.rho a * t * x a ≤ (clauses f t).gain a (j,g) * (f.rho a * t) * x j ↔
    f.rho a * t * x a ≤ I.bid (fun k => f.rho k * t * x k) j g / I.value a g := by
  have hEq : (clauses f t).gain a (j,g) * (f.rho a * t) * x j =
      I.bid (fun k => f.rho k * t * x k) j g / I.value a g := by
    change (f.rho j * I.value j g / (f.rho a * I.value a g)) * (f.rho a * t) * x j =
      (f.rho j * t * x j) * I.value j g / I.value a g
    field_simp [(f.rho_pos a).ne', ha.ne']
  rw [hEq]

private theorem scale_edge_iff (f : Factors I) {t : ℝ} (ht : 0 < t) (x : I.Weights)
    {a j : I.Agent} {g : I.Good} (ha : 0 < I.value a g) :
    x a ≤ (clauses f t).gain a (j,g) * x j ↔
    f.rho a * t * x a ≤ I.bid (fun k => f.rho k * t * x k) j g / I.value a g := by
  rw [← scale_edge f ht x ha, mul_right_comm ((clauses f t).gain a (j,g)),
    mul_comm ((clauses f t).gain a (j,g) * x j)]
  exact (mul_le_mul_iff_of_pos_left (mul_pos (f.rho_pos a) ht)).symm

theorem locate (hcap : I.Positive cap) (hp : PrivateCap I cap)
    (hw : I.IsGreatestFeasible cap w) (i : I.Agent) {T : ℝ} (hT : 0 < T)
    (hend : ∀ t : ℝ, 0 < t → (Decision f i t ↔ t ≤ T)) :
    T * (f.phi ^ (2 * I.n))⁻¹ ≤ w i / f.rho i ∧
    w i / f.rho i ≤ T * f.phi ^ (2 * I.n) := by
  let G := f.phi ^ 2
  have hG : 1 ≤ G := one_le_pow₀ f.phi_ge
  have hGp : 0 < G := zero_lt_one.trans_le hG
  have hePow : ∀ d : ℕ, G ^ d = f.phi ^ (2 * d) := fun d => (pow_mul _ _ _).symm
  have hn (n : ℕ) : Fintype.card (Fin n) = n := Fintype.card_fin n
  rw [← hePow]
  constructor
  · have hdec := (hend T hT).2 le_rfl
    obtain ⟨x, hx, hxi, hs⟩ := normalize hG (gain_bounds f T) i hdec
    let y : I.Weights := fun j => f.rho j * T * x j
    have hbase : 0 ≤ (G ^ (I.n - 1))⁻¹ := inv_nonneg.mpr (pow_nonneg hGp.le _)
    have xnonneg (j : I.Agent) : 0 ≤ x j := by
      rcases hx j with hh | hh
      · simp [hh]
      · exact hbase.trans (by simpa [hn] using hh.1)
    have hy : Postfixed I y := by
      intro a s hm
      by_cases ha : x a = 0
      · exact Or.inl (by simp [y, ha, inv_nonneg.mpr (bundle_utility_pos hm).le])
      by_cases hactive : (clauses f T).active a s
      · obtain ⟨⟨j, g⟩, ⟨hg, hj, hga, hgj⟩, hc⟩ := (hs a s hactive).resolve_left ha
        exact Or.inr ⟨g, hg, j, hj, hgj, (scale_edge_iff f hT x hga).1 hc⟩
      · have hb : f.rho a * T ≤ (I.utility a s)⁻¹ := by
          by_contra! h
          exact hactive ⟨hm, (budget_iff f T hm).1 h⟩
        exact Or.inl ((mul_le_of_le_one_right (mul_nonneg (f.rho_pos a).le hT.le)
          ((hx a).resolve_left ha).2).trans hb)
    have hyw := nonneg_postfixed_le hcap hp hw
      (fun j => mul_nonneg (mul_nonneg (f.rho_pos j).le hT.le) (xnonneg j)) hy i
    have hxi' : (G ^ (I.n - 1))⁻¹ ≤ x i := by
      simpa [hn] using ((hx i).resolve_left hxi.ne').1
    have hdiv : T * x i ≤ w i / f.rho i := by
      apply (le_div_iff₀ (f.rho_pos i)).2
      simpa [y, mul_assoc, mul_comm, mul_left_comm] using hyw
    exact (mul_le_mul_of_nonneg_left ((inv_pow_antitone hG (Nat.sub_le _ _)).trans hxi') hT.le).trans hdiv
  · let η : I.Weights := fun a => w a / f.rho a
    have hwpos : I.Positive w := hw.1.1
    have hη : 0 < η i := div_pos (hwpos i) (f.rho_pos i)
    let t := η i * (G ^ I.n)⁻¹
    have ht : 0 < t := mul_pos hη (inv_pos.mpr (pow_pos hGp _))
    have hdec : Decision f i t := by
      apply restrict hG (gain_bounds f t) i le_rfl hη
      intro a s hb ha
      have hle : t ≤ η a := by
        apply (mul_le_mul_of_nonneg_left (inv_pow_antitone hG (Nat.sub_le I.n 1)) hη.le).trans
        simpa [hn] using hb
      have hscale (a : I.Agent) : f.rho a * 1 * η a = w a := by
        simpa only [mul_one] using mul_div_cancel₀ (w a) (f.rho_pos a).ne'
      have hwge : f.rho a * t ≤ w a := by
        rw [← hscale a, mul_one]
        exact mul_le_mul_of_nonneg_left hle (f.rho_pos a).le
      have hban := ((budget_iff f t ha.1).2 ha.2).trans_le hwge
      obtain ⟨g, hg, j, hj, hv, hcmp⟩ :=
        (((postfixed_iff_forced hp hwpos).2 hw.1.2.2) a s ha.1).resolve_left hban.not_ge
      have hg' := bundle_pos ha.1 hg
      refine ⟨(j,g), ⟨hg, hj, hg', hv⟩, ?_⟩
      change η a ≤ (clauses f 1).gain a (j,g) * η j
      apply (scale_edge_iff f zero_lt_one η hg').2
      rw [hscale a, show (fun k => f.rho k * 1 * η k) = w from funext hscale]
      exact hcmp
    exact (mul_inv_le_iff₀ (pow_pos hGp _)).1 ((hend t ht).1 hdec)

theorem decision_exact (i : I.Agent) (t : ℝ) (x : I.Weights)
    (hx : IsGreatest {u | Clipped (clauses f t) ((max 2 (f.phi ^ 2)) ^ (2 * I.n))⁻¹ u} x) :
    Decision f i t ↔ ((max 2 (f.phi ^ 2)) ^ I.n)⁻¹ ≤ x i := by
  have hb : GainBounds (clauses f t) (max 2 (f.phi ^ 2)) := by
    intro a s k h
    have hh := gain_bounds f t a s k h
    have hp : 0 < f.phi ^ 2 := pow_pos (zero_lt_one.trans_le f.phi_ge) _
    exact ⟨(inv_anti₀ hp (le_max_right _ _)).trans hh.1, hh.2.trans (le_max_right _ _)⟩
  have hx' : IsGreatest {u | Clipped (clauses f t)
      ((max 2 (f.phi ^ 2)) ^ (2 * Fintype.card I.Agent))⁻¹ u} x := by
    simpa only [Fintype.card_fin] using hx
  simpa only [Fintype.card_fin] using clipped_decision (le_max_left _ _) hb i hx'

end EF1FPO.V5Localize
