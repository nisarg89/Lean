import EF1FPO.Core.Prices
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Forests of retained agent-good pairs and the powered test for an entry to delete. -/

set_option autoImplicit false

namespace EF1FPO.V5Forest

abbrev Vertex (I : Instance) := I.Agent ⊕ I.Good

def retainedGraph (I : Instance) : SimpleGraph (Vertex I) :=
  SimpleGraph.fromRel fun a b => match a, b with
    | .inl i, .inr g => 0 < I.v i g
    | _, _ => False

def Spanning (I : Instance) (F : SimpleGraph (Vertex I)) : Prop :=
  F ≤ retainedGraph I ∧ F.IsAcyclic ∧ F.Reachable = (retainedGraph I).Reachable

structure Factors (I : Instance) where
  rho : I.Agent → ℚ
  kappa : I.Good → ℚ
  rho_pos : ∀ i, 0 < rho i
  kappa_pos : ∀ g, 0 < kappa g

def Factors.Normalized {I : Instance} (f : Factors I) (F : SimpleGraph (Vertex I)) : Prop :=
  ∀ i g, F.Adj (.inl i) (.inr g) → f.rho i * I.v i g = f.kappa g

def Factors.ratio {I : Instance} (f : Factors I) (i : I.Agent) (g : I.Good) : ℚ :=
  f.rho i * I.v i g / f.kappa g

def Factors.discrepancy {I : Instance} (f : Factors I) (i : I.Agent) (g : I.Good) : ℚ :=
  if 0 < I.v i g then max (f.ratio i g) (f.ratio i g)⁻¹ else 1

def Factors.phi {I : Instance} (f : Factors I) : ℚ :=
  (insert 1 ((Finset.univ : Finset (I.Agent × I.Good)).image (fun e => f.discrepancy e.1 e.2))).sup'
    (Finset.insert_nonempty 1 _) id

inductive AgentPath {I : Instance} (F : SimpleGraph (Vertex I)) : I.Agent → I.Agent → ℕ → Prop
  | nil (i) : AgentPath F i i 0
  | cons {i j k g t} : F.Adj (.inl i) (.inr g) → F.Adj (.inl j) (.inr g) →
      AgentPath F j k t → AgentPath F i k (t + 1)

def BoundedPaths (I : Instance) (F : SimpleGraph (Vertex I)) : Prop :=
  ∀ i g, 0 < I.v i g → ∃ j t, F.Adj (.inl j) (.inr g) ∧
    AgentPath F i j t ∧ t < I.n

def PoweredBad (I : Instance) (Φ : ℝ) (widehat : I.Weights) (i : I.Agent) (g : I.Good) : Prop :=
  0 < I.v i g ∧ ∃ j, Φ * I.bid widehat i g ^ (I.n + 1) < I.bid widehat j g ^ (I.n + 1)

def poweredPrice (I : Instance) (W : I.Agent → ℚ) (g : I.Good) : ℚ :=
  Finset.univ.sup' ⟨⟨0, I.hn⟩, Finset.mem_univ _⟩ fun j => W j * I.v j g ^ (I.n + 1)

def scanEntries (I : Instance) : List (I.Agent × I.Good) :=
  (List.finRange I.n).flatMap fun i => (List.finRange I.m).map fun g => (i, g)

def poweredScan (I : Instance) (Φ : ℚ) (W : I.Agent → ℚ) : Option (I.Agent × I.Good) :=
  (scanEntries I).find? fun e => decide (0 < I.v e.1 e.2 ∧
    Φ * (W e.1 * I.v e.1 e.2 ^ (I.n + 1)) < poweredPrice I W e.2)


variable {I : Instance} {F : SimpleGraph (Vertex I)}

@[simp] theorem retainedGraph_adj (i : I.Agent) (g : I.Good) :
    (retainedGraph I).Adj (.inl i) (.inr g) ↔ 0 < I.v i g := by
  simp [retainedGraph, SimpleGraph.fromRel]

private theorem Factors.discrepancy_le_phi (f : Factors I) (i : I.Agent) (g : I.Good) :
    f.discrepancy i g ≤ f.phi := by
  unfold Factors.phi
  have hm : f.discrepancy i g ∈ (Finset.univ : Finset (I.Agent × I.Good)).image
      (fun e => f.discrepancy e.1 e.2) := Finset.mem_image_of_mem _ (Finset.mem_univ (i, g))
  exact Finset.le_sup' (fun x : ℚ => x) (Finset.mem_insert_of_mem hm)

theorem Factors.one_le_phi (f : Factors I) : 1 ≤ f.phi := by
  unfold Factors.phi
  exact Finset.le_sup' id (Finset.mem_insert_self _ _)

private theorem Factors.ratio_pos (f : Factors I) {i : I.Agent} {g : I.Good}
    (h : 0 < I.v i g) : 0 < f.ratio i g :=
  div_pos (mul_pos (f.rho_pos _) h) (f.kappa_pos _)

theorem Factors.ratio_bounds (f : Factors I) {i : I.Agent} {g : I.Good} (h : 0 < I.v i g) :
    f.phi⁻¹ ≤ f.ratio i g ∧ f.ratio i g ≤ f.phi := by
  have hmax := f.discrepancy_le_phi i g
  rw [Factors.discrepancy, ite_eq_left h, max_le_iff] at hmax
  exact ⟨(inv_le_comm₀ (zero_lt_one.trans_le f.one_le_phi) (f.ratio_pos h)).2 hmax.2, hmax.1⟩

private theorem Factors.phi_attained (f : Factors I) (hΦ : 1 < f.phi) :
    ∃ i g, 0 < I.v i g ∧ (f.phi = f.ratio i g ∨ f.phi = (f.ratio i g)⁻¹) := by
  unfold Factors.phi at hΦ ⊢
  obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_sup' (Finset.insert_nonempty (1 : ℚ)
    ((Finset.univ : Finset (I.Agent × I.Good)).image (fun e => f.discrepancy e.1 e.2))) id
  change _ = a at heq
  rw [heq] at hΦ ⊢
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact (lt_irrefl _ hΦ).elim
  obtain ⟨⟨i, g⟩, -, rfl⟩ := Finset.mem_image.mp ha
  by_cases h : 0 < I.v i g
  · refine ⟨i, g, h, ?_⟩
    rw [Factors.discrepancy, ite_eq_left h]
    exact max_choice _ _
  · simp [Factors.discrepancy, h] at hΦ

theorem Factors.gain_bounds (f : Factors I) {i j : I.Agent} {g : I.Good}
    (hi : 0 < I.v i g) (hj : 0 < I.v j g) :
    ((f.phi : ℝ) ^ 2)⁻¹ ≤
      ((f.rho j : ℝ) * I.value j g) / ((f.rho i : ℝ) * I.value i g) ∧
    ((f.rho j : ℝ) * I.value j g) / ((f.rho i : ℝ) * I.value i g) ≤ (f.phi : ℝ) ^ 2 := by
  have hΦ : 0 < f.phi := zero_lt_one.trans_le f.one_le_phi
  have hp := f.ratio_pos hi
  have heq : f.ratio j g / f.ratio i g = f.rho j * I.v j g / (f.rho i * I.v i g) := by
    unfold Factors.ratio
    field_simp [(f.kappa_pos g).ne', (f.rho_pos i).ne', hi.ne']
  have hib := f.ratio_bounds hi
  have hjb := f.ratio_bounds hj
  have hlow : (f.phi ^ 2)⁻¹ ≤ f.ratio j g / f.ratio i g := by
    apply (le_div_iff₀ hp).2
    calc
      (f.phi ^ 2)⁻¹ * f.ratio i g ≤ (f.phi ^ 2)⁻¹ * f.phi :=
        mul_le_mul_of_nonneg_left hib.2 (by positivity)
      _ = f.phi⁻¹ := by field_simp [hΦ.ne']
      _ ≤ _ := hjb.1
  have hhigh : f.ratio j g / f.ratio i g ≤ f.phi ^ 2 := by
    apply (div_le_iff₀ hp).2
    calc
      f.ratio j g ≤ f.phi := hjb.2
      _ = f.phi ^ 2 * f.phi⁻¹ := by field_simp [hΦ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hib.1 (by positivity)
  rw [heq] at hlow hhigh
  constructor
  · simpa only [Rat.cast_inv, Rat.cast_pow, Rat.cast_div, Rat.cast_mul] using
      (Rat.cast_le.mpr hlow : (↑((f.phi ^ 2)⁻¹ : ℚ) : ℝ) ≤ ↑(f.rho j * I.v j g / (f.rho i * I.v i g)))
  · simpa only [Rat.cast_inv, Rat.cast_pow, Rat.cast_div, Rat.cast_mul] using
      (Rat.cast_le.mpr hhigh : (↑(f.rho j * I.v j g / (f.rho i * I.v i g)) : ℝ) ≤ ↑(f.phi ^ 2))

private theorem AgentPath.power_le {Φ : ℝ} {u : I.Agent → ℝ}
    (hΦ : 0 ≤ Φ) (hstep : ∀ i j g, F.Adj (.inl i) (.inr g) →
      F.Adj (.inl j) (.inr g) → u i ≤ Φ * u j)
    {i j : I.Agent} {t : ℕ} (p : AgentPath F i j t) :
    u i ≤ Φ ^ t * u j ∧ u j ≤ Φ ^ t * u i := by
  induction p with
  | nil i => simp
  | @cons i j k g t hi hj _ ih =>
    constructor
    · calc
        u i ≤ Φ * u j := hstep i j g hi hj
        _ ≤ Φ * (Φ ^ t * u k) := mul_le_mul_of_nonneg_left ih.1 hΦ
        _ = Φ ^ (t + 1) * u k := by rw [pow_succ]; ring
    · calc
        u k ≤ Φ ^ t * u j := ih.2
        _ ≤ Φ ^ t * (Φ * u i) := mul_le_mul_of_nonneg_left (hstep j i g hj hi) (pow_nonneg hΦ _)
        _ = Φ ^ (t + 1) * u i := by rw [pow_succ]; ring

theorem powered_exists (f : Factors I) (hF : F ≤ retainedGraph I) (hnorm : f.Normalized F)
    (hpaths : BoundedPaths I F) {widehat : I.Weights} (hw : I.Positive widehat)
    (hΦ : 1 < f.phi) : ∃ i g, PoweredBad I (f.phi : ℝ) widehat i g := by
  by_contra hnone
  let Φ : ℝ := f.phi
  let K := I.n + 1
  let u : I.Agent → ℝ := fun i => (widehat i / (f.rho i : ℝ)) ^ K
  let k : I.Good → ℝ := fun g => (f.kappa g : ℝ) ^ K
  have hΦ' : 1 < Φ := by dsimp [Φ]; exact_mod_cast hΦ
  have hΦ0 := zero_lt_one.trans hΦ'
  have hu (i : I.Agent) : 0 < u i :=
    pow_pos (div_pos (hw i) (by exact_mod_cast f.rho_pos i)) _
  have hk (g : I.Good) : 0 < k g := pow_pos (by exact_mod_cast f.kappa_pos g) _
  have hcmp (i j : I.Agent) (g : I.Good) (hj : 0 < I.v j g) :
      I.bid widehat i g ^ K ≤ Φ * I.bid widehat j g ^ K :=
    le_of_not_gt fun h => hnone ⟨j, g, hj, i, h⟩
  have hbid (i : I.Agent) (g : I.Good) :
      I.bid widehat i g ^ K = ((f.ratio i g : ℚ) : ℝ) ^ K * u i * k g := by
    have hρ : (f.rho i : ℝ) ≠ 0 := by exact_mod_cast (f.rho_pos i).ne'
    have hκ : (f.kappa g : ℝ) ≠ 0 := by exact_mod_cast (f.kappa_pos g).ne'
    unfold u k
    rw [← mul_pow, ← mul_pow]
    congr 1
    simp only [Instance.bid, Factors.ratio, Rat.cast_div, Rat.cast_mul]
    field_simp
  have htree (i : I.Agent) (g : I.Good) (h : F.Adj (.inl i) (.inr g)) :
      I.bid widehat i g ^ K = u i * k g := by
    have heq : f.ratio i g = 1 := by
      rw [Factors.ratio, hnorm i g h, div_self (f.kappa_pos g).ne']
    simp [hbid, heq]
  have hstep (i j : I.Agent) (g : I.Good) (hi : F.Adj (.inl i) (.inr g))
      (hj : F.Adj (.inl j) (.inr g)) : u i ≤ Φ * u j := by
    have hc := hcmp i j g ((retainedGraph_adj j g).mp (hF hj))
    rw [htree i g hi, htree j g hj, ← mul_assoc] at hc
    exact le_of_mul_le_mul_right hc (hk g)
  obtain ⟨i, g,hi,ha⟩ := f.phi_attained hΦ
  obtain ⟨j, t, hj, p, ht⟩ := hpaths i g hi
  obtain ⟨hij,hji⟩ := p.power_le hΦ0.le hstep
  have hforward := hcmp i j g ((retainedGraph_adj j g).mp (hF hj))
  rw [hbid i g, htree j g hj, ← mul_assoc] at hforward
  have hforward := le_of_mul_le_mul_right hforward (hk g)
  have hback := hcmp j i g hi
  rw [htree j g hj, hbid i g, ← mul_assoc] at hback
  have hback := le_of_mul_le_mul_right hback (hk g)
  have hpow : Φ ^ (t + 1) < Φ ^ K := pow_lt_pow_right₀ hΦ' (by dsimp [K]; omega)
  rcases ha with h | h
  · have hr : ((f.ratio i g : ℚ) : ℝ) = Φ := by dsimp [Φ]; exact_mod_cast h.symm
    rw [hr] at hforward
    have hc := calc
      Φ ^ K * u i ≤ Φ * u j := hforward
      _ ≤ Φ * (Φ ^ t * u i) := mul_le_mul_of_nonneg_left hji hΦ0.le
      _ = Φ ^ (t + 1) * u i := by rw [pow_succ]; ring
    exact (not_lt_of_ge (le_of_mul_le_mul_right hc (hu i))) hpow
  · have hr : ((f.ratio i g : ℚ) : ℝ) = Φ⁻¹ := by
      have h' : Φ = ((f.ratio i g : ℚ) : ℝ)⁻¹ := by dsimp [Φ]; exact_mod_cast h
      rw [h', inv_inv]
    rw [hr, inv_pow] at hback
    have hc := calc
      u i ≤ Φ ^ t * u j := hij
      _ ≤ Φ ^ t * (Φ * ((Φ ^ K)⁻¹ * u i)) :=
        mul_le_mul_of_nonneg_left hback (pow_nonneg hΦ0.le _)
      _ = (Φ ^ (t + 1) * (Φ ^ K)⁻¹) * u i := by rw [pow_succ]; ring
    have hc := le_of_mul_le_mul_right (show 1 * u i ≤ _ from by simpa only [one_mul] using hc) (hu i)
    exact (not_le_of_gt hpow) (by simpa [div_eq_mul_inv] using
      (le_div_iff₀ (pow_pos hΦ0 K)).1 (show 1 ≤ Φ ^ (t + 1) / Φ ^ K from hc))

theorem powered_deletion_sound {Φ : ℝ} {w widehat : I.Weights} (hw : I.Positive w)
    (hLo : ∀ i, w i ≤ widehat i) (hHi : ∀ i, widehat i ^ (I.n + 1) ≤ Φ * w i ^ (I.n + 1))
    {i : I.Agent} {g : I.Good} (h : PoweredBad I Φ widehat i g) :
    I.bid w i g < I.price w g := by
  obtain ⟨_, j,hbad⟩ := h
  have hv (a : I.Agent) : 0 ≤ I.value a g := by exact_mod_cast I.nonneg a g
  have hlo : I.bid w i g ≤ I.bid widehat i g := mul_le_mul_of_nonneg_right (hLo i) (hv i)
  have hloP := pow_le_pow_left₀ (mul_nonneg (hw i).le (hv i)) hlo (I.n + 1)
  have hhi : I.bid widehat j g ^ (I.n + 1) ≤ Φ * I.bid w j g ^ (I.n + 1) := by
    simp only [Instance.bid, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hHi j) (pow_nonneg (hv j) _)
  have hΦ : 0 < Φ := by
    have hp : 0 < widehat j ^ (I.n + 1) := pow_pos ((hw j).trans_le (hLo j)) _
    exact pos_of_mul_pos_left (hp.trans_le (hHi j)) (pow_nonneg (hw j).le _)
  have hlt : I.bid w i g ^ (I.n + 1) < I.bid w j g ^ (I.n + 1) :=
    lt_of_mul_lt_mul_left ((mul_le_mul_of_nonneg_left hloP hΦ.le).trans_lt (hbad.trans_le hhi)) hΦ.le
  have hlt' : I.bid w i g < I.bid w j g := lt_of_not_ge fun hge =>
    not_lt_of_ge (pow_le_pow_left₀ (mul_nonneg (hw j).le (hv j)) hge _) hlt
  exact hlt'.trans_le (I.bid_le_price w j g)

theorem exists_spanning (I : Instance) : ∃ F : SimpleGraph (Vertex I), Spanning I F :=
  (retainedGraph I).exists_isAcyclic_reachable_eq_le

private theorem adj_left_false (hF : F ≤ retainedGraph I) {i j : I.Agent}
    (h : F.Adj (.inl i) (.inl j)) : False := by
  simpa [retainedGraph, SimpleGraph.fromRel] using hF h

private theorem adj_right_false (hF : F ≤ retainedGraph I) {g k : I.Good}
    (h : F.Adj (.inr g) (.inr k)) : False := by
  simpa [retainedGraph, SimpleGraph.fromRel] using hF h

private def Compressed (F : SimpleGraph (Vertex I)) (a : Vertex I) (j : I.Agent) (t : ℕ) : Prop :=
  match a with
  | .inl i => AgentPath F i j t
  | .inr g => ∃ i, F.Adj (.inl i) (.inr g) ∧ AgentPath F i j t

private theorem walk_compress (hF : F ≤ retainedGraph I) {a b : Vertex I} (p : F.Walk a b) :
    ∀ j, b = Sum.inl j →
      let t := (p.support.filterMap Sum.getLeft?).length
      0 < t ∧ Compressed F a j (t - 1) := by
  induction p with
  | @nil a =>
    intro j hj
    subst a
    exact ⟨by simp [Sum.getLeft?], AgentPath.nil j⟩
  | @cons a c b h p ih =>
    intro j hj
    subst b
    have ih := ih j rfl
    cases a with
    | inl i =>
      cases c with
      | inl k => exact (adj_left_false hF h).elim
      | inr g =>
        obtain ⟨ht, k, hk, hp⟩ := ih
        simp only [SimpleGraph.Walk.support_cons, List.filterMap_cons, Sum.getLeft?,
          List.length_cons, Compressed]
        refine ⟨by omega, ?_⟩
        have he : (p.support.filterMap Sum.getLeft?).length - 1 + 1 =
            (p.support.filterMap Sum.getLeft?).length := by omega
        simpa only [Nat.add_sub_cancel] using he ▸ AgentPath.cons h hk hp
    | inr g =>
      cases c with
      | inl k =>
        obtain ⟨ht, hp⟩ := ih
        simpa only [SimpleGraph.Walk.support_cons, List.filterMap_cons, Sum.getLeft?, Compressed]
          using And.intro ht (show ∃ l, F.Adj (.inl l) (.inr g) ∧
            AgentPath F l j ((p.support.filterMap Sum.getLeft?).length - 1) from ⟨k, h.symm, hp⟩)
      | inr k => exact (adj_right_false hF h).elim

theorem Spanning.boundedPaths (hF : Spanning I F) : BoundedPaths I F := by
  intro i g hv
  have hreach : F.Reachable (.inl i) (.inr g) := by
    rw [hF.2.2]
    exact ((retainedGraph_adj i g).2 hv).reachable
  obtain ⟨p,hp⟩ := hreach.exists_isPath
  cases p with
  | cons h p =>
    obtain ⟨v,q,hv,heq⟩ := SimpleGraph.Walk.exists_cons_eq_concat h p
    cases v with
    | inr g' => exact (adj_right_false hF.1 hv).elim
    | inl j =>
      rw [heq] at hp
      have hq : q.IsPath := hp.of_append_left
      have hnodup := hq.support_nodup.filterMap (f := Sum.getLeft?) (by
        intro a b x ha hb
        cases a <;> cases b <;> simp_all [Sum.getLeft?])
      have hcard : (q.support.filterMap Sum.getLeft?).length ≤ I.n := by
        simpa only [Fintype.card_fin] using hnodup.length_le_card
      obtain ⟨ht,hq'⟩ := walk_compress hF.1 q j rfl
      exact ⟨j, _, hv, hq', by omega⟩

private def edgeGain (I : Instance) : Vertex I → Vertex I → ℚ
  | .inl i, .inr g => I.v i g
  | .inr g, .inl i => (I.v i g)⁻¹
  | _, _ => 1

private def walkGain {a b : Vertex I} : F.Walk a b → ℚ
  | .nil => 1
  | @SimpleGraph.Walk.cons _ _ a c _ _ p => edgeGain I a c * walkGain p

private theorem walkGain_pos (hF : F ≤ retainedGraph I) {a b : Vertex I} (p : F.Walk a b) :
    0 < walkGain p := by
  induction p with
  | nil => simp [walkGain]
  | @cons a c _ h p ih =>
    apply mul_pos _ ih
    cases a <;> cases c
    · exact (adj_left_false hF h).elim
    · exact (retainedGraph_adj _ _).1 (hF h)
    · exact inv_pos.mpr ((retainedGraph_adj _ _).1 (hF h.symm))
    · exact (adj_right_false hF h).elim

private theorem walkGain_concat {a b c : Vertex I} (p : F.Walk a b) (h : F.Adj b c) :
    walkGain (p.concat h) = walkGain p * edgeGain I b c := by
  induction p with
  | nil => simp [walkGain, SimpleGraph.Walk.concat_nil]
  | cons _ _ ih => simp [walkGain, ih, mul_assoc]

private theorem adjacent_path_gains (hF : Spanning I F) {r : Vertex I} {i : I.Agent}
    {g : I.Good} (h : F.Adj (.inl i) (.inr g)) {p : F.Walk r (.inl i)}
    {q : F.Walk r (.inr g)} (hp : p.IsPath) (hq : q.IsPath) :
    walkGain p * I.v i g = walkGain q := by
  by_cases hm : Sum.inl i ∈ q.support
  · rw [hF.2.1.path_concat hp hq h hm, walkGain_concat]
    rfl
  · have he := Subtype.mk.inj (hF.2.1.subsingleton_path r (.inl i) |>.elim
        ⟨p,hp⟩ ⟨q.concat h.symm,hq.concat hm h.symm⟩)
    have hv := (retainedGraph_adj _ _).1 (hF.1 h)
    rw [he, walkGain_concat]
    change walkGain q * (I.v i g)⁻¹ * I.v i g = walkGain q
    rw [mul_assoc, inv_mul_cancel₀ hv.ne', mul_one]

theorem Spanning.exists_factors (hF : Spanning I F) : ∃ f : Factors I, f.Normalized F := by
  classical
  have hrep (c : F.ConnectedComponent) : ∃ r, F.connectedComponentMk r = c := c.exists_rep
  choose root hroot using hrep
  let p (r v : Vertex I) (h : F.Reachable r v) : F.Walk r v := h.exists_isPath.choose
  have hp (r v : Vertex I) (h : F.Reachable r v) : (p r v h).IsPath := h.exists_isPath.choose_spec
  let value (r v : Vertex I) : ℚ := if h : F.Reachable r v then walkGain (p r v h) else 1
  have hpos (r v : Vertex I) : 0 < value r v := by
    unfold value
    split
    · exact walkGain_pos hF.1 _
    · simp
  let scale (v : Vertex I) := value (root (F.connectedComponentMk v)) v
  refine ⟨⟨fun i => scale (.inl i), fun g => scale (.inr g), fun _ => hpos _ _, fun _ => hpos _ _⟩,
    ?_⟩
  intro i g h
  change scale (.inl i) * I.v i g = scale (.inr g)
  have he := SimpleGraph.ConnectedComponent.sound h.reachable
  have hr : F.Reachable (root (F.connectedComponentMk (.inl i))) (.inl i) :=
    SimpleGraph.ConnectedComponent.exact (hroot _)
  unfold scale value
  rw [← he, dite_eq_left hr, dite_eq_left (hr.trans h.reachable)]
  exact adjacent_path_gains hF h (hp _ _ hr) (hp _ _ (hr.trans h.reachable))

theorem scanEntries_length (I : Instance) : (scanEntries I).length = I.n * I.m := by
  simp [scanEntries, List.length_flatMap]

theorem poweredScan_some {Φ : ℚ} {W : I.Agent → ℚ} {e : I.Agent × I.Good}
    (h : poweredScan I Φ W = some e) :
    0 < I.v e.1 e.2 ∧ Φ * (W e.1 * I.v e.1 e.2 ^ (I.n + 1)) < poweredPrice I W e.2 := by
  unfold poweredScan at h
  have ht := List.find?_some h
  exact of_decide_eq_true ht

theorem poweredScan_ne_none {Φ : ℚ} {W : I.Agent → ℚ} {i : I.Agent} {g : I.Good}
    (h : 0 < I.v i g ∧ Φ * (W i * I.v i g ^ (I.n + 1)) < poweredPrice I W g) :
    poweredScan I Φ W ≠ none := by
  intro hnone
  have hm : (i, g) ∈ scanEntries I := by simp [scanEntries]
  exact (List.find?_eq_none.mp hnone (i, g) hm) (decide_eq_true h)

private theorem poweredBad_iff {Φ : ℚ} {widehat : I.Weights} {W : I.Agent → ℚ}
    (hW : ∀ i, (W i : ℝ) = widehat i ^ (I.n + 1)) (i : I.Agent) (g : I.Good) :
    PoweredBad I (Φ : ℝ) widehat i g ↔
       0 < I.v i g ∧ Φ * (W i * I.v i g ^ (I.n + 1)) < poweredPrice I W g := by
  have hbid (j : I.Agent) : ((W j * I.v j g ^ (I.n + 1) : ℚ) : ℝ) =
      I.bid widehat j g ^ (I.n + 1) := by
    simp only [Rat.cast_mul, Rat.cast_pow, hW, Instance.bid, mul_pow]
  have htest (j : I.Agent) : Φ * I.bid widehat i g ^ (I.n + 1) < I.bid widehat j g ^ (I.n + 1) ↔
      Φ * (W i * I.v i g ^ (I.n + 1)) < W j * I.v j g ^ (I.n + 1) := by
    rw [← hbid, ← hbid]; exact_mod_cast Iff.rfl
  unfold PoweredBad poweredPrice
  constructor
  · rintro ⟨hi, j,hj⟩
    exact ⟨hi, ((htest j).mp hj).trans_le (Finset.le_sup' (fun j => W j * I.v j g ^ (I.n + 1)) (Finset.mem_univ j))⟩
  · rintro ⟨hi,h⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' _ (fun j : I.Agent => W j * I.v j g ^ (I.n + 1))
    exact ⟨hi, j,(htest j).mpr (hj ▸ h)⟩

theorem poweredScan_correct (f : Factors I) (hF : F ≤ retainedGraph I) (hnorm : f.Normalized F)
    (hpaths : BoundedPaths I F) {widehat : I.Weights} (hw : I.Positive widehat)
    (hΦ : 1 < f.phi) {W : I.Agent → ℚ} (hW : ∀ i, (W i : ℝ) = widehat i ^ (I.n + 1)) :
    ∃ e, poweredScan I f.phi W = some e ∧ PoweredBad I (f.phi : ℝ) widehat e.1 e.2 := by
  obtain ⟨i, g,he⟩ := powered_exists f hF hnorm hpaths hw hΦ
  have hne := poweredScan_ne_none ((poweredBad_iff hW i g).1 he)
  cases hc : poweredScan I f.phi W with
  | none => exact (hne hc).elim
  | some e => exact ⟨e, rfl, (poweredBad_iff hW e.1 e.2).2 (poweredScan_some hc)⟩

end EF1FPO.V5Forest
