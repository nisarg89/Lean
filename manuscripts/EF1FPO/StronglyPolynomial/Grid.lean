import EF1FPO.StronglyPolynomial.TrialModel
import EF1FPO.Core.Weights
import EF1FPO.Core.Cutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

namespace EF1FPO.V5Grid

open scoped BigOperators

variable (n : ℕ)

abbrev exponent := n + 1
abbrev radius := 2 * n * exponent n
abbrev Index := Fin (2 * radius n + 1)

def last : Index n := Fin.last _

noncomputable def gamma (p : ℚ) : ℝ := (p : ℝ) ^ ((exponent n : ℝ)⁻¹)

def low (b p : ℚ) : ℚ := b / p ^ (2 * n)

def level (b p : ℚ) (a : Index n) : ℚ := low n b p ^ exponent n * p ^ a.val

theorem card_index : Fintype.card (Index n) = 4 * n ^ 2 + 4 * n + 1 := by
  simp only [Fintype.card_fin]
  unfold radius exponent
  ring

theorem level_signed (b p : ℚ) (hp : 0 < p) (a : Index n) :
    level n b p a = b ^ exponent n * p ^ ((a.val : ℤ) - radius n) := by
  unfold level low
  rw [div_pow, ← pow_mul, zpow_sub₀ (ne_of_gt hp)]
  change b ^ exponent n / p ^ radius n * p ^ a.val =
    b ^ exponent n * (p ^ (a.val : ℤ) / p ^ ((radius n : ℕ) : ℤ))
  simp only [zpow_natCast]
  ring

theorem gamma_pow (p : ℚ) (hp : 0 < p) : gamma n p ^ exponent n = (p : ℝ) := by
  exact Real.rpow_inv_natCast_pow (by exact_mod_cast hp.le) (Nat.succ_ne_zero n)

theorem level_endpoints (b p : ℚ) (hp : 0 < p) :
    level n b p 0 = (b / p ^ (2*n)) ^ exponent n ∧
    level n b p (last n) = (b * p ^ (2*n)) ^ exponent n := by
  constructor
  · simp [level, low]
  · simp only [level, low, last, Fin.val_last, div_pow, mul_pow, ← pow_mul]
    have hs : p ^ radius n ≠ 0 := pow_ne_zero _ (ne_of_gt hp)
    change b ^ exponent n / p ^ radius n * p ^ (2 * radius n) = b ^ exponent n * p ^ radius n
    rw [two_mul, pow_add]
    field_simp
    rw [pow_add, pow_two]

noncomputable def weakGate {G V : Type} [DecidableEq G] [LinearOrder V]
    (goods : Finset G) (lo hi : V) (y : G → V) (accept : Finset G → Prop) : V := by
  classical
  exact if h : goods.Nonempty then
    goods.inf' h (fun g => max (if accept (cutoff goods y g) then lo else hi) (y g))
  else hi

theorem le_weakGate_iff {G V : Type} [DecidableEq G] [LinearOrder V]
    (goods : Finset G) (lo hi : V) (y : G → V) (accept : Finset G → Prop)
    (hmono : ∀ {A B}, A ⊆ B → accept A → accept B)
    (hlo : ∀ g ∈ goods, lo ≤ y g) (hhi : ∀ g ∈ goods, y g ≤ hi) {t : V}
    (ht : t ≤ hi) :
    t ≤ weakGate goods lo hi y accept ↔
      ∀ S ⊆ goods, S.Nonempty → accept S → ∃ g ∈ S, t ≤ y g := by
  classical
  by_cases hg : goods.Nonempty
  · let cost : Finset G → V := fun S => if accept S then lo else hi
    have hilo : lo ≤ hi := by
      obtain ⟨g, h⟩ := hg
      exact (hlo _ h).trans (hhi _ h)
    have hcost : ∀ A B : Finset G, A.Nonempty → A ⊆ B → B ⊆ goods → cost B ≤ cost A := by
      intro A B _ hab _
      by_cases ha : accept A
      · simp [cost, ha, hmono hab ha]
      · by_cases hb : accept B <;> simp [cost, ha, hb, hilo]
    have hbundles : (goods.powerset.erase ∅).Nonempty :=
      ⟨goods, Finset.mem_erase.mpr ⟨hg.ne_empty, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩⟩
    rw [weakGate, dite_eq_left hg, ← cutoff_minimum goods hg y cost hcost hbundles, Finset.le_inf'_iff]
    constructor
    · intro H S hS hs haccept
      have hmem := Finset.mem_erase.mpr ⟨hs.ne_empty, Finset.mem_powerset.mpr hS⟩
      have hsup : lo ≤ S.sup' hs y := by
        obtain ⟨g, h⟩ := hs
        exact (hlo _ (hS h)).trans (Finset.le_sup' y h)
      have h := H S hmem
      rw [subsetScore, dite_eq_left hs, show cost S = lo by simp [cost, haccept], max_eq_right hsup] at h
      obtain ⟨g, hg, heq⟩ := Finset.exists_mem_eq_sup' hs y
      exact ⟨g, hg, heq ▸ h⟩
    · intro H S hS
      have hsub := Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2
      have hne := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
      by_cases ha : accept S
      · obtain ⟨g, hg, ht⟩ := H S hsub hne ha
        rw [subsetScore, dite_eq_left hne]
        exact ht.trans ((Finset.le_sup' y hg).trans (le_max_right _ _))
      · exact ht.trans (by simpa [subsetScore, cost, ha] using (le_max_left (cost S)
          (if h : S.Nonempty then S.sup' h y else cost S)))
  · rw [weakGate, dite_eq_right hg]
    exact ⟨fun _ S hS hs _ => (hg (hs.mono hS)).elim, fun _ => ht⟩

variable (I : Instance)

def accept (b p : ℚ) (i : I.Agent) (a : Index I.n) (S : Finset I.Good) : Prop :=
  1 ≤ level I.n b p a * (∑ g ∈ S, I.v i g) ^ exponent I.n

def gain (i j : I.Agent) (g : I.Good) : ℚ :=
  (I.v j g / I.v i g) ^ exponent I.n

noncomputable def rival (W : I.Weights) (i : I.Agent) (g : I.Good) : ℝ :=
  Finset.univ.sup' ⟨i, Finset.mem_univ _⟩
    (fun j => if j = i then 0 else W j * (gain I i j g : ℝ))

noncomputable def rowMap (b : I.Agent → ℚ) (p : ℚ) (W : I.Weights) (i : I.Agent) : ℝ := by
  classical
  let hi : ℝ := level I.n (b i) p (last I.n)
  let lo : ℝ := level I.n (b i) p 0
  exact min hi (max lo (Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ fun a : Index I.n =>
    max (level I.n (b i) p a : ℝ)
      (weakGate (I.positiveGoods i) 0 hi (fun g => min hi (rival I W i g))
        (accept I (b i) p i a))))

def PoweredPostfixed (b : I.Agent → ℚ) (p : ℚ) (W : I.Weights) : Prop :=
  I.Positive W ∧ W ≤ rowMap I b p W

theorem poweredPostfixed_iff (b : I.Agent → ℚ) (p : ℚ) (hb : ∀ i, 0 < b i) (hp : 1 ≤ p)
    (W : I.Weights) : PoweredPostfixed I b p W ↔ I.Positive W ∧
      (∀ i, W i ≤ (level I.n (b i) p (last I.n) : ℝ)) ∧
      ∀ i (a : Index I.n) (S : Finset I.Good), S ⊆ I.positiveGoods i → S.Nonempty →
        accept I (b i) p i a S → W i ≤ (level I.n (b i) p a : ℝ) ∨
          ∃ g ∈ S, W i ≤ rival I W i g := by
  classical
  have hl (i : I.Agent) (a : Index I.n) :
      level I.n (b i) p 0 ≤ level I.n (b i) p a := by
    simp only [level, Fin.val_zero, pow_zero, mul_one]
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hp (n := a.val))
      (show 0 ≤ low I.n (b i) p ^ exponent I.n by
        unfold low
        have hp' : 0 < p := lt_of_lt_of_le zero_lt_one hp
        exact pow_nonneg (div_nonneg (hb i).le (pow_nonneg hp'.le _)) _)
    simpa only [mul_one] using h
  have hlev (i : I.Agent) (a : Index I.n) : 0 ≤ level I.n (b i) p a := by
    unfold level low
    have hp' : 0 < p := lt_of_lt_of_le zero_lt_one hp
    have := hb i
    positivity
  have hg (i : I.Agent) (a : Index I.n) {A B : Finset I.Good} (h : A ⊆ B)
      (ha : accept I (b i) p i a A) : accept I (b i) p i a B := by
    have hn : ∀ g ∈ B, 0 ≤ I.v i g := fun g _ => I.nonneg i g
    have hA : 0 ≤ ∑ g ∈ A, I.v i g := Finset.sum_nonneg fun g _ => I.nonneg i g
    exact ha.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hA (Finset.sum_le_sum_of_subset_of_nonneg h (fun g hB _ => hn g hB)) _)
      (hlev i a))
  have hgate (i : I.Agent) (a : Index I.n) (hw : I.Positive W)
      (ht : W i ≤ (level I.n (b i) p (last I.n) : ℝ)) :
      W i ≤ weakGate (I.positiveGoods i) 0 (level I.n (b i) p (last I.n) : ℝ)
          (fun g => min (level I.n (b i) p (last I.n) : ℝ) (rival I W i g))
          (accept I (b i) p i a) ↔
        ∀ S ⊆ I.positiveGoods i, S.Nonempty → accept I (b i) p i a S →
          ∃ g ∈ S, W i ≤ rival I W i g := by
    have hzero (g : I.Good) : 0 ≤ rival I W i g := by
      unfold rival
      simpa using (Finset.le_sup' (fun j : I.Agent => if j = i then 0 else
        W j * (gain I i j g : ℝ)) (Finset.mem_univ i))
    rw [le_weakGate_iff _ _ _ _ _ (hg i a) (fun g _ => le_min (by exact_mod_cast hlev i (last I.n)) (hzero g))
      (fun _ _ => min_le_left _ _) ht]
    simp only [le_min_iff, ht, true_and]
  have hpoint (i : I.Agent) (hw : I.Positive W) :
      W i ≤ rowMap I b p W i ↔
      W i ≤ (level I.n (b i) p (last I.n) : ℝ) ∧
      ∀ (a : Index I.n) (S : Finset I.Good), S ⊆ I.positiveGoods i → S.Nonempty →
        accept I (b i) p i a S → W i ≤ (level I.n (b i) p a : ℝ) ∨
          ∃ g ∈ S, W i ≤ rival I W i g := by
    unfold rowMap
    rw [le_min_iff]
    constructor
    · rintro ⟨hhi, H⟩
      refine ⟨hhi, ?_⟩
      intro a S hS hne hac
      rcases le_max_iff.mp H with H | H
      · exact Or.inl (H.trans (by exact_mod_cast hl i a))
      · rcases le_max_iff.mp ((Finset.le_inf'_iff _ _).mp H a (Finset.mem_univ _)) with h | h
        · exact Or.inl h
        · exact Or.inr ((hgate i a hw hhi).mp h S hS hne hac)
    · rintro ⟨hhi, H⟩
      refine ⟨hhi, le_max_of_le_right ((Finset.le_inf'_iff _ _).mpr ?_)⟩
      intro a _
      by_cases ha : W i ≤ (level I.n (b i) p a : ℝ)
      · exact le_max_of_le_left ha
      · exact le_max_of_le_right ((hgate i a hw hhi).mpr (fun S hS hne hac =>
          (H a S hS hne hac).resolve_left ha))
  constructor
  · rintro ⟨hw, H⟩
    exact ⟨hw, fun i => ((hpoint i hw).mp (H i)).1, fun i => ((hpoint i hw).mp (H i)).2⟩
  · rintro ⟨hw, hh, H⟩
    exact ⟨hw, fun i => (hpoint i hw).mpr ⟨hh i, H i⟩⟩

theorem accept_iff (b p : ℚ) (hb : 0 < b) (hp : 0 < p) (i : I.Agent)
    (a : Index I.n) (S : Finset I.Good) : accept I b p i a S ↔
      1 ≤ ((low I.n b p : ℚ) : ℝ) * gamma I.n p ^ a.val * I.utility i S := by
  have hg := gamma_pow I.n p hp
  have hlow : 0 < (low I.n b p : ℝ) := by
    have : 0 < low I.n b p := by unfold low; positivity
    exact_mod_cast this
  have hgpos : 0 < gamma I.n p := by
    unfold gamma
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    positivity
  have hu : 0 ≤ I.utility i S := Finset.sum_nonneg fun g _ => by exact_mod_cast I.nonneg i g
  have heq : (level I.n b p a : ℝ) = ((low I.n b p : ℝ) * gamma I.n p ^ a.val) ^ exponent I.n := by
    rw [mul_pow, ← pow_mul, mul_comm a.val (exponent I.n), pow_mul, hg]
    simp [level]
  have hh : 0 ≤ (low I.n b p : ℝ) * gamma I.n p ^ a.val * I.utility i S := by positivity
  have hn := Nat.succ_ne_zero I.n
  constructor <;> intro H
  · have H' : (1 : ℝ) ≤ (level I.n b p a : ℝ) * (I.utility i S) ^ exponent I.n := by
      unfold accept at H
      change (1 : ℝ) ≤ (level I.n b p a : ℝ) * (∑ g ∈ S, (I.v i g : ℝ)) ^ exponent I.n
      exact_mod_cast H
    rw [heq, ← mul_pow] at H'
    apply (pow_le_pow_iff_left₀ zero_le_one hh hn).mp
    simpa only [one_pow] using H'
  · have H' := pow_le_pow_left₀ zero_le_one H (exponent I.n)
    rw [one_pow, mul_pow, ← heq] at H'
    change (1 : ℝ) ≤ (level I.n b p a : ℝ) * (∑ g ∈ S, (I.v i g : ℝ)) ^ exponent I.n at H'
    unfold accept
    exact_mod_cast H'

private theorem gamma_gt_one (p : ℚ) (hp : 1 < p) : 1 < gamma I.n p := by
  unfold gamma
  exact Real.one_lt_rpow (by exact_mod_cast hp) (by positivity)

private theorem level_power (b p : ℚ) (hp : 0 < p) (a : Index I.n) :
    (level I.n b p a : ℝ) = ((low I.n b p : ℝ) * gamma I.n p ^ a.val) ^ exponent I.n := by
  rw [mul_pow, ← pow_mul, mul_comm a.val (exponent I.n), pow_mul, gamma_pow I.n p hp]
  simp [level]

private theorem rival_power (x : I.Weights) (hx : I.Positive x) (i : I.Agent) (g : I.Good) :
    rival I (fun j => x j ^ exponent I.n) i g = I.rivalThreshold x i g ^ exponent I.n := by
  classical
  let Y : I.Agent → ℝ := fun j => if j = i then 0 else I.bid x j g / I.value i g
  have hY (j : I.Agent) : 0 ≤ Y j := by
    have hvi : 0 ≤ I.value i g := by exact_mod_cast I.nonneg i g
    have hvj : 0 ≤ I.value j g := by exact_mod_cast I.nonneg j g
    dsimp [Y]
    split <;> (first | exact le_rfl | unfold Instance.bid; exact div_nonneg (mul_nonneg (hx j).le hvj) hvi)
  have hYpow (j : I.Agent) : (if j = i then 0 else x j ^ exponent I.n * (gain I i j g : ℝ)) =
      Y j ^ exponent I.n := by
    by_cases h : j = i
    · simp [Y, h, exponent]
    · simp [Y, h, gain, Instance.bid, Rat.cast_pow, Rat.cast_div, div_pow, mul_pow, mul_div_assoc]
  unfold rival Instance.rivalThreshold
  change (Finset.univ.sup' _ _) = (Finset.univ.sup' _ Y) ^ exponent I.n
  simp only [hYpow]
  refine le_antisymm (Finset.sup'_le _ _ fun j hj =>
    pow_le_pow_left₀ (hY j) (Finset.le_sup' Y hj) _) ?_
  obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_sup' (⟨i, Finset.mem_univ i⟩ :
    (Finset.univ : Finset I.Agent).Nonempty) Y
  rw [heq]
  exact Finset.le_sup' (fun j => Y j ^ exponent I.n) hj

private theorem rival_mono (x y : I.Weights) (hxy : x ≤ y) (i : I.Agent) (g : I.Good) :
    I.rivalThreshold x i g ≤ I.rivalThreshold y i g := by
  classical
  have hvi : 0 ≤ I.value i g := by exact_mod_cast I.nonneg i g
  unfold Instance.rivalThreshold
  refine Finset.sup'_le _ _ fun j hj => le_trans ?_ (Finset.le_sup' _ hj)
  by_cases h : j = i
  · simp [h]
  · have hvj : 0 ≤ I.value j g := by exact_mod_cast I.nonneg j g
    simp only [h, ite_false, Instance.bid]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hxy j) hvj) hvi

private theorem rival_scale (x : I.Weights) (s : ℝ) (hs : 0 < s) (i : I.Agent) (g : I.Good) :
    I.rivalThreshold (fun j => x j / s) i g = I.rivalThreshold x i g / s := by
  classical
  let Y : I.Agent → ℝ := fun j => if j = i then 0 else I.bid x j g / I.value i g
  have he (j : I.Agent) : (if j = i then 0 else
      I.bid (fun k => x k / s) j g / I.value i g) = Y j / s := by
    by_cases h : j = i
    · simp [Y, h]
    · simp only [Y, h, ite_false, Instance.bid]
      ring
  unfold Instance.rivalThreshold
  change Finset.univ.sup' _ _ = Finset.univ.sup' _ Y / s
  simp only [he]
  refine le_antisymm (Finset.sup'_le _ _ fun j hj =>
    div_le_div_of_nonneg_right (Finset.le_sup' Y hj) hs.le) ?_
  obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_sup' (⟨i, Finset.mem_univ i⟩ :
    (Finset.univ : Finset I.Agent).Nonempty) Y
  rw [heq]
  exact Finset.le_sup' (fun j => Y j / s) hj

private theorem forced_iff_bundles (x : I.Weights) (hx : I.Positive x)
    (hrow : ∀ i, I.PositiveRow i) : I.ForcedFeasible x ↔
      ∀ i (S : Finset I.Good), S ⊆ I.positiveGoods i → S.Nonempty →
        x i * I.utility i S ≤ 1 ∨ ∃ g ∈ S, x i ≤ I.rivalThreshold x i g := by
  classical
  have hr (i : I.Agent) : (I.positiveBundles i).Nonempty := by
    obtain ⟨g, hg⟩ := hrow i
    have hmem : g ∈ I.positiveGoods i := by simpa [Instance.positiveGoods] using hg
    exact ⟨{g}, Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty _,
      Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hmem)⟩⟩
  have hutil (i : I.Agent) (S : Finset I.Good) (hS : S ⊆ I.positiveGoods i)
      (hne : S.Nonempty) : 0 < I.utility i S := by
    apply Finset.sum_pos _ hne
    intro g hg
    simpa [Instance.positiveGoods] using hS hg
  have hforce : I.ForcedFeasible x ↔ ∀ i, x i ≤ I.threshold x i :=
    ⟨fun h i => (I.forced_spending_le_one_iff x i hx (hrow i)).mp (h i),
      fun h i => (I.forced_spending_le_one_iff x i hx (hrow i)).mpr (h i)⟩
  rw [hforce]
  constructor
  · intro H i S hS hne
    have hi := H i
    rw [Instance.threshold, dite_eq_left (hr i), Finset.le_inf'_iff] at hi
    have ht := hi S (Finset.mem_erase.mpr ⟨hne.ne_empty, Finset.mem_powerset.mpr hS⟩)
    rw [dite_eq_left hne, le_max_iff, inv_eq_one_div, le_div_iff₀ (hutil i S hS hne)] at ht
    exact ht.imp_right (fun h => by
      obtain ⟨g, hg, heq⟩ := Finset.exists_mem_eq_sup' hne (I.rivalThreshold x i)
      exact ⟨g, hg, heq ▸ h⟩)
  · intro H i
    rw [Instance.threshold, dite_eq_left (hr i), Finset.le_inf'_iff]
    intro S hS
    have hs := Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2
    have hne := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
    rw [dite_eq_left hne, le_max_iff, inv_eq_one_div, le_div_iff₀ (hutil i S hs hne)]
    exact (H i S hs hne).imp_right (fun ⟨g, hg, h⟩ => h.trans (Finset.le_sup' _ hg))

/-- When the discrepancy is one the sandwich already determines the weights. -/
theorem unit_discrepancy (b : I.Agent → ℚ) (w : I.Weights)
    (hs : ∀ i, (b i : ℝ) / (1 : ℝ) ^ (2 * I.n) ≤ w i ∧
      w i ≤ (b i : ℝ) * (1 : ℝ) ^ (2 * I.n)) : w = fun i => (b i : ℝ) := by
  funext i
  exact le_antisymm (by simpa using (hs i).2) (by simpa using (hs i).1)

/-- A retained private good makes the original cap redundant on positive feasible vectors. -/
theorem cap_of_private (hprivate : ∀ i, ∃ g, I.v i g = 1/4 ∧ ∀ j, j ≠ i → I.v j g = 0)
    {w : I.Weights} (hw : I.Positive w) (hf : I.ForcedFeasible w) : w ≤ I.cap := by
  classical
  have hrow (i : I.Agent) : I.PositiveRow i := by
    obtain ⟨g, hg, _⟩ := hprivate i
    refine ⟨g, ?_⟩
    change (0 : ℝ) < (I.v i g : ℝ)
    rw [hg]
    norm_num
  intro i
  obtain ⟨g, hg, hv⟩ := hprivate i
  have hgs : ({g} : Finset I.Good) ⊆ I.positiveGoods i := by
    intro f hf
    have : f = g := Finset.mem_singleton.mp hf
    subst f
    simp [Instance.positiveGoods, hg]
  rcases (forced_iff_bundles I w hw hrow).mp hf i {g} hgs (Finset.singleton_nonempty _) with H | H
  · have hval : I.value i g = (1 : ℝ) / 4 := by
      change (I.v i g : ℝ) = (1 : ℝ) / 4
      rw [hg]; norm_num
    simp only [FairDivision.additiveValue, Finset.sum_singleton, hval] at H
    change w i ≤ 4
    linarith
  · obtain ⟨f, hf, h⟩ := H
    have heq : f = g := Finset.mem_singleton.mp hf
    subst f
    have hz : I.rivalThreshold w i g ≤ 0 := by
      unfold Instance.rivalThreshold
      refine Finset.sup'_le _ _ fun j _ => ?_
      by_cases hji : j = i
      · simp [hji]
      · simp [hji, Instance.bid, Instance.value, hv j hji]
    exact ((hw i).not_ge (h.trans hz)).elim

theorem grid_bounds (b : I.Agent → ℚ) (p : ℚ) (hb : ∀ i, 0 < b i) (hp : 1 < p)
    (w W : I.Weights) (hw : I.IsGreatestFeasible I.cap w)
    (hrow : ∀ i, I.PositiveRow i)
    (hcap : ∀ x, I.Positive x → I.ForcedFeasible x → x ≤ I.cap)
    (hs : ∀ i, (b i : ℝ) / (p : ℝ) ^ (2*I.n) ≤ w i ∧
      w i ≤ (b i : ℝ) * (p : ℝ) ^ (2*I.n))
    (hW : IsGreatest {X | PoweredPostfixed I b p X} W) :
    ∃ x : I.Weights, I.Positive x ∧ (∀ i, W i = x i ^ exponent I.n) ∧
      w ≤ x ∧ ∀ i, x i ≤ gamma I.n p * w i ∧
        W i ≤ (p : ℝ) * w i ^ exponent I.n := by
  classical
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hg1 := gamma_gt_one I p hp
  have hg0 : 0 < gamma I.n p := lt_trans zero_lt_one hg1
  have hn : exponent I.n ≠ 0 := Nat.succ_ne_zero _
  have hw0 : I.Positive w := hw.1.1
  have hW0 : I.Positive W := hW.1.1
  let x : I.Weights := fun i => W i ^ ((exponent I.n : ℝ)⁻¹)
  have hx : I.Positive x := fun i => Real.rpow_pos_of_pos (hW0 i) _
  have hroot (i : I.Agent) : W i = x i ^ exponent I.n :=
    (Real.rpow_inv_natCast_pow (hW0 i).le hn).symm
  let L (i : I.Agent) (a : ℕ) : ℝ := (low I.n (b i) p : ℝ) * gamma I.n p ^ a
  have hL0 (i : I.Agent) : 0 < (low I.n (b i) p : ℝ) := by
    have h := hb i
    exact_mod_cast (show 0 < low I.n (b i) p by unfold low; positivity)
  have hLpos (i : I.Agent) (a : ℕ) : 0 < L i a := by exact mul_pos (hL0 i) (pow_pos hg0 a)
  have hLp (i : I.Agent) (a : Index I.n) : (level I.n (b i) p a : ℝ) = L i a.val ^ exponent I.n :=
    level_power I (b i) p hp0 a
  have hLlo (i : I.Agent) : L i 0 ≤ w i := by simpa [L, low] using (hs i).1
  have hhigh (i : I.Agent) : (level I.n (b i) p (last I.n) : ℝ) =
      ((b i : ℝ) * (p : ℝ) ^ (2 * I.n)) ^ exponent I.n := by
    rw [(level_endpoints I.n (b i) p hp0).2]
    push_cast
    rfl
  have hRpos (s : I.Weights) (i : I.Agent) (g : I.Good) : 0 ≤ I.rivalThreshold s i g := by
    unfold Instance.rivalThreshold
    simpa using (Finset.le_sup' (fun j : I.Agent => if j = i then 0 else I.bid s j g / I.value i g)
      (Finset.mem_univ i))
  have hwP : PoweredPostfixed I b p (fun i => w i ^ exponent I.n) := by
    apply (poweredPostfixed_iff I b p hb hp.le _).mpr
    refine ⟨fun i => pow_pos (hw0 i) _, ?_, ?_⟩
    · intro i
      rw [hhigh]
      exact pow_le_pow_left₀ (hw0 i).le (hs i).2 _
    · intro i a S hS hne ha
      rcases (forced_iff_bundles I w hw0 hrow).mp hw.1.2.2 i S hS hne with hu | ⟨g, hg, h⟩
      · left
        rw [hLp]
        have hac := (accept_iff I (b i) p (hb i) hp0 i a S).mp ha
        have hup : 0 < I.utility i S := by
          apply Finset.sum_pos _ hne
          intro g hg
          simpa [Instance.positiveGoods] using hS hg
        exact pow_le_pow_left₀ (hw0 i).le (le_of_mul_le_mul_right (hu.trans hac) hup) _
      · right
        exact ⟨g, hg, by rw [rival_power I w hw0]; exact pow_le_pow_left₀ (hw0 i).le h _⟩
  have hwx (i : I.Agent) : w i ≤ x i := by
    have hi := hW.2 hwP i
    rw [hroot i] at hi
    exact (pow_le_pow_iff_left₀ (hw0 i).le (hx i).le hn).mp hi
  have hpW := (poweredPostfixed_iff I b p hb hp.le W).mp hW.1
  have hxhi (i : I.Agent) : x i ≤ L i (2 * radius I.n) := by
    have H := hpW.2.1 i
    rw [hroot i, hLp i (last I.n)] at H
    exact (pow_le_pow_iff_left₀ (hx i).le (hLpos i _).le hn).mp H
  let z : I.Weights := fun i => max (w i) (x i / gamma I.n p)
  have hwz : w ≤ z := fun _ => le_max_left _ _
  have hxz : (fun i => x i / gamma I.n p) ≤ z := fun _ => le_max_right _ _
  have hz0 : I.Positive z := fun i => (hw0 i).trans_le (hwz i)
  have hzf : I.ForcedFeasible z := by
    apply (forced_iff_bundles I z hz0 hrow).mpr
    intro i S hS hne
    by_cases hwi : x i / gamma I.n p ≤ w i
    · rcases (forced_iff_bundles I w hw0 hrow).mp hw.1.2.2 i S hS hne with H | ⟨g, hg, H⟩
      · exact Or.inl (by simpa only [z, max_eq_left hwi] using H)
      · exact Or.inr ⟨g, hg, by simpa only [z, max_eq_left hwi] using H.trans (rival_mono I w z hwz i g)⟩
    have hzi : z i = x i / gamma I.n p := max_eq_right (le_of_not_ge hwi)
    by_cases hbudget : z i * I.utility i S ≤ 1
    · exact Or.inl hbudget
    right
    have hex : ∃ k : ℕ, x i ≤ L i k := ⟨_, hxhi i⟩
    let k := Nat.find hex
    have hk : x i ≤ L i k := Nat.find_spec hex
    have hkb : k ≤ 2 * radius I.n := Nat.find_min' hex (hxhi i)
    have hk0 : 0 < k := by
      by_contra! H
      have h := (hk.trans (by simpa [Nat.eq_zero_of_le_zero H] using hLlo i))
      apply hwi
      exact (div_le_iff₀ hg0).mpr (h.trans (by nlinarith [hw0 i]))
    let a : Index I.n := ⟨k - 1, by omega⟩
    have halt : L i a.val < x i := lt_of_not_ge (Nat.find_min hex (show a.val < k by dsimp [a]; omega))
    have hsucc : a.val + 1 = k := by dsimp [a]; omega
    have hstep : L i k = L i a.val * gamma I.n p := by
      rw [← hsucc]
      simp [L, pow_succ, mul_assoc]
    have hzL : z i ≤ L i a.val := by rw [hzi]; exact (div_le_iff₀ hg0).mpr (hstep ▸ hk)
    have hac : accept I (b i) p i a S := by
      apply (accept_iff I (b i) p (hb i) hp0 i a S).mpr
      have hup : 0 ≤ I.utility i S := Finset.sum_nonneg fun g _ => by exact_mod_cast I.nonneg i g
      exact (le_of_not_ge hbudget).trans (mul_le_mul_of_nonneg_right hzL hup)
    have h := hpW.2.2 i a S hS hne hac
    rw [hroot i, hLp i a] at h
    rcases h with H | ⟨g, hg, H⟩
    · exact (not_le_of_gt halt ((pow_le_pow_iff_left₀ (hx i).le (hLpos i _).le hn).mp H)).elim
    · have hrw : W = fun j => x j ^ exponent I.n := funext hroot
      rw [hrw, rival_power I x hx] at H
      have hr := (pow_le_pow_iff_left₀ (hx i).le (hRpos x i g) hn).mp H
      refine ⟨g, hg, ?_⟩
      rw [hzi]
      exact (div_le_div_of_nonneg_right hr hg0.le).trans (by
        rw [← rival_scale I x (gamma I.n p) hg0 i g]
        exact rival_mono I _ z hxz i g)
  have hzw : z ≤ w := hw.2 ⟨hz0, hcap z hz0 hzf, hzf⟩
  refine ⟨x, hx, hroot, hwx, fun i => ⟨?_, ?_⟩⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hg0).mp ((hxz i).trans (hzw i))
  · rw [hroot i, ← gamma_pow I.n p hp0, ← mul_pow]
    exact pow_le_pow_left₀ (hx i).le (by rw [mul_comm]; exact (div_le_iff₀ hg0).mp ((hxz i).trans (hzw i))) _

namespace Solver

open V5Trial

variable {ι κ : Type}

private def terminal (c : κ) : Expr ι κ := .leaf ⟨none, c⟩

private def minimum (seed : Expr ι κ) : List (Expr ι κ) → Expr ι κ
  | [] => seed
  | a :: as => .min a (minimum seed as)

private def maximum (seed : Expr ι κ) : List (Expr ι κ) → Expr ι κ
  | [] => seed
  | a :: as => .max a (maximum seed as)

private theorem le_minimum (c : κ → ℝ) (x : ι → ℝ) (s : Expr ι κ)
    (as : List (Expr ι κ)) (t : ℝ) :
    t ≤ (minimum s as).eval c x ↔ t ≤ s.eval c x ∧ ∀ a ∈ as, t ≤ a.eval c x := by
  induction as with
  | nil => simp [minimum]
  | cons a as ih => simp [minimum, Expr.eval, ih, and_left_comm]

private theorem le_maximum (c : κ → ℝ) (x : ι → ℝ) (s : Expr ι κ)
    (as : List (Expr ι κ)) (t : ℝ) :
    t ≤ (maximum s as).eval c x ↔ t ≤ s.eval c x ∨ ∃ a ∈ as, t ≤ a.eval c x := by
  induction as with
  | nil => simp [maximum]
  | cons a as ih => simp [maximum, Expr.eval, le_max_iff, ih, or_left_comm]

variable (I : Instance)

abbrev Primitive := (I.Agent × Index I.n) ⊕ (I.Agent × I.Agent × I.Good)

namespace Primitive

def level (i : I.Agent) (a : Index I.n) : Primitive I := .inl (i, a)

def gain (i j : I.Agent) (g : I.Good) : Primitive I := .inr (i, j, g)

end Primitive

def primitiveValue (b : I.Agent → ℚ) (p : ℚ) : Primitive I → ℚ
  | .inl (i, a) => level I.n (b i) p a
  | .inr (i, j, g) => if 0 < gain I i j g then gain I i j g else 1

theorem primitiveValue_pos (b : I.Agent → ℚ) (p : ℚ) (hb : ∀ i, 0 < b i)
    (hp : 0 < p) (k : Primitive I) : 0 < primitiveValue I b p k := by
  rcases k with ⟨i, a⟩ | ⟨i, j, g⟩
  · have := hb i
    unfold primitiveValue level low
    positivity
  · change 0 < (if 0 < gain I i j g then gain I i j g else (1 : ℚ))
    split
    · assumption
    · exact zero_lt_one

noncomputable def logCosts (b : I.Agent → ℚ) (p : ℚ) (k : Primitive I) : ℝ :=
  Real.log (primitiveValue I b p k : ℝ)

private noncomputable def rivals (i : I.Agent) (S : Finset I.Good) :
    Finset (I.Good × I.Agent) := by
  classical
  exact (S ×ˢ Finset.univ).filter (fun gj => gj.2 ≠ i ∧ 0 < I.v gj.2 gj.1)

private def edge (i : I.Agent) (gj : I.Good × I.Agent) : Expr I.Agent (Primitive I) :=
  .leaf ⟨some gj.2, Primitive.gain I i gj.2 gj.1⟩

private noncomputable def accepted (b : I.Agent → ℚ) (p : ℚ) (i : I.Agent) :
    Finset (Index I.n × Finset I.Good) := by
  classical
  exact (Finset.univ ×ˢ I.positiveBundles i).filter (fun aS => accept I (b i) p i aS.1 aS.2)

private noncomputable def term (i : I.Agent) (aS : Index I.n × Finset I.Good) :
    Expr I.Agent (Primitive I) :=
  maximum (terminal (Primitive.level I i aS.1)) ((rivals I i aS.2).toList.map (edge I i))

/-- A structural expansion only. At runtime `weakGate` evaluates the same
frozen bundle tests by cutoffs rather than enumerating subsets. -/
noncomputable def system (b : I.Agent → ℚ) (p : ℚ) : System I.Agent (Primitive I) where
  lower i := Primitive.level I i 0
  upper i := Primitive.level I i (last I.n)
  body i := minimum (terminal (Primitive.level I i (last I.n))) ((accepted I b p i).toList.map (term I i))

theorem trialFeasible_iff (b : I.Agent → ℚ) (p : ℚ) (hb : ∀ i, 0 < b i) (hp : 1 ≤ p)
    (x : I.Weights) : (system I b p).Feasible (logCosts I b p) x ↔
      PoweredPostfixed I b p (fun i => Real.exp (x i)) := by
  classical
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hl (i : I.Agent) (a : Index I.n) : 0 < (level I.n (b i) p a : ℝ) := by
    have := hb i
    exact_mod_cast (show 0 < level I.n (b i) p a by unfold level low; positivity)
  have hlev (i : I.Agent) (a : Index I.n) :
      x i ≤ (terminal (Primitive.level I i a) : Expr I.Agent (Primitive I)).eval (logCosts I b p) x ↔
        Real.exp (x i) ≤ (level I.n (b i) p a : ℝ) := by
    change x i ≤ Real.log (level I.n (b i) p a : ℝ) ↔ _
    rw [← Real.exp_le_exp, Real.exp_log (hl i a)]
  have hlo (i : I.Agent) (a : Index I.n) :
      (level I.n (b i) p 0 : ℝ) ≤ level I.n (b i) p a := by
    have := hb i
    exact_mod_cast (show level I.n (b i) p 0 ≤ level I.n (b i) p a by
      simp only [level, Fin.val_zero, pow_zero, mul_one]
      exact (le_mul_iff_one_le_right (by unfold low; positivity)).mpr (one_le_pow₀ hp))
  have hr (i : I.Agent) (S : Finset I.Good) (hS : S ⊆ I.positiveGoods i) :
      (∃ r ∈ rivals I i S, x i ≤ (edge I i r).eval (logCosts I b p) x) ↔
        ∃ g ∈ S, Real.exp (x i) ≤ rival I (fun j => Real.exp (x j)) i g := by
    let f (g : I.Good) (j : I.Agent) := if j = i then (0 : ℝ) else
      Real.exp (x j) * (gain I i j g : ℝ)
    have hf (g : I.Good) (j : I.Agent) (hg : g ∈ S)
        (hji : j ≠ i) (hv : 0 < I.v j g) :
        x i ≤ (edge I i (g,j)).eval (logCosts I b p) x ↔ Real.exp (x i) ≤ f g j := by
      have hvi : 0 < I.v i g := by simpa [Instance.positiveGoods] using hS hg
      have hp : 0 < (gain I i j g : ℝ) := by
        exact_mod_cast (show 0 < gain I i j g by unfold gain; positivity)
      change x i ≤ x j + Real.log (primitiveValue I b p (Primitive.gain I i j g) : ℝ) ↔ _
      have hgain : 0 < gain I i j g := by exact_mod_cast hp
      rw [show primitiveValue I b p (Primitive.gain I i j g) = gain I i j g by simp [primitiveValue, Primitive.gain, hgain]]
      rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log hp]
      simp [f, hji]
    constructor
    · rintro ⟨⟨g,j⟩, hm, h⟩
      simp only [rivals, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hm
      exact ⟨g, hm.1, ((hf g j hm.1 hm.2.1 hm.2.2).mp h).trans (Finset.le_sup' (f g) (Finset.mem_univ j))⟩
    · rintro ⟨g,hg,h⟩
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (⟨i, Finset.mem_univ _⟩ :
        (Finset.univ : Finset I.Agent).Nonempty) (f g)
      change Finset.univ.sup' _ (f g) = _ at hj
      change Real.exp (x i) ≤ Finset.univ.sup' _ (f g) at h
      rw [hj] at h
      have hji : j ≠ i := by
        intro hji
        simp [f, hji, (Real.exp_pos (x i)).not_ge] at h
      have hvj : 0 < I.v j g := by
        by_contra! hh
        have hz := le_antisymm hh (I.nonneg j g)
        simp [f, hji, gain, hz, exponent, (Real.exp_pos (x i)).not_ge] at h
      exact ⟨(g,j), by simp [rivals, hg, hji, hvj], (hf g j hg hji hvj).mpr h⟩
  rw [poweredPostfixed_iff I b p hb hp]
  let c := logCosts I b p
  have hterm (i : I.Agent) (a : Index I.n) (S : Finset I.Good) (hS : S ⊆ I.positiveGoods i) :
      x i ≤ (term I i (a,S)).eval c x ↔ Real.exp (x i) ≤ (level I.n (b i) p a : ℝ) ∨
        ∃ g ∈ S, Real.exp (x i) ≤ rival I (fun j => Real.exp (x j)) i g := by
    rw [term, le_maximum]
    rw [hlev, ← hr i S hS]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨_, hlist, h⟩
      obtain ⟨r, hm, he⟩ := List.mem_map.mp hlist
      exact ⟨r, Finset.mem_toList.mp hm, he.symm ▸ h⟩
    · rintro ⟨r, hm, h⟩
      exact ⟨_, List.mem_map.mpr ⟨r, Finset.mem_toList.mpr hm, rfl⟩, h⟩
  have hmem (i : I.Agent) (a : Index I.n) (S : Finset I.Good) :
      (a,S) ∈ accepted I b p i ↔ S ⊆ I.positiveGoods i ∧ S.Nonempty ∧ accept I (b i) p i a S := by
    simp only [accepted, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Instance.positiveBundles, Finset.mem_erase, Finset.mem_powerset, Finset.nonempty_iff_ne_empty]
    tauto
  have H (i : I.Agent) : x i ≤ (system I b p).eval c x i ↔
      Real.exp (x i) ≤ (level I.n (b i) p (last I.n) : ℝ) ∧
      ∀ a S, S ⊆ I.positiveGoods i → S.Nonempty → accept I (b i) p i a S →
        Real.exp (x i) ≤ (level I.n (b i) p a : ℝ) ∨
          ∃ g ∈ S, Real.exp (x i) ≤ rival I (fun j => Real.exp (x j)) i g := by
    change (x i ≤ min ((terminal (Primitive.level I i (last I.n))).eval c x)
      (max ((terminal (Primitive.level I i 0)).eval c x)
        ((minimum (terminal (Primitive.level I i (last I.n)))
          ((accepted I b p i).toList.map (term I i))).eval c x))) ↔ _
    simp only [c, le_min_iff, le_max_iff, le_minimum, hlev, List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨hhi, h | ⟨_, h⟩⟩
      · exact ⟨hhi, fun a _ _ _ _ => Or.inl (h.trans (hlo i a))⟩
      · refine ⟨hhi, fun a S hS hne ha => (hterm i a S hS).mp ?_⟩
        exact h _ ⟨(a,S), (hmem i a S).mpr ⟨hS, hne, ha⟩, rfl⟩
    · rintro ⟨hhi,H⟩
      refine ⟨hhi, Or.inr ⟨hhi, ?_⟩⟩
      rintro _ ⟨⟨a,S⟩, hm, rfl⟩
      obtain ⟨hS, hne, ha⟩ := (hmem i a S).mp hm
      exact (hterm i a S hS).mpr (H a S hS hne ha)
  exact ⟨fun h => ⟨fun i => Real.exp_pos _, fun i => ((H i).mp (h i)).1,
    fun i => ((H i).mp (h i)).2⟩, fun ⟨_, huv, h⟩ i => (H i).mpr ⟨huv i, h i⟩⟩

theorem trialGreatest (b : I.Agent → ℚ) (p : ℚ) (hb : ∀ i, 0 < b i) (hp : 1 ≤ p)
    (x : I.Weights) (hx : (system I b p).Greatest (logCosts I b p) x) :
    IsGreatest {W | PoweredPostfixed I b p W} (fun i => Real.exp (x i)) := by
  refine ⟨(trialFeasible_iff I b p hb hp x).mp hx.1, ?_⟩
  intro W hW
  have hW0 : I.Positive W := hW.1
  have he : (fun i => Real.exp (Real.log (W i))) = W := funext (fun i => Real.exp_log (hW0 i))
  have hfeas := (trialFeasible_iff I b p hb hp (fun i => Real.log (W i))).mpr (he.symm ▸ hW)
  intro i
  rw [← he]
  exact Real.exp_le_exp.mpr (hx.2 _ hfeas i)

/-- Threshold characterization of the same frozen grid row at exact short costs. -/
theorem le_eval_short_iff (I : Instance) (b : I.Agent → ℚ) (p : ℚ)
    (c : Primitive I → ℚ) (x : I.Agent → ℚ) (i : I.Agent) (z : ℚ) :
    z ≤ (system I b p).eval c x i ↔ z ≤ c (Primitive.level I i (last I.n)) ∧
      (z ≤ c (Primitive.level I i 0) ∨ ∀ a S, S ⊆ I.positiveGoods i → S.Nonempty →
        accept I (b i) p i a S → z ≤ c (Primitive.level I i a) ∨
          ∃ g ∈ S, ∃ j, j ≠ i ∧ 0 < I.v j g ∧ z ≤ x j + c (Primitive.gain I i j g)) := by
  classical
  have minList (s : Expr I.Agent (Primitive I)) (ls : List (Expr I.Agent (Primitive I))) :
      z ≤ (minimum s ls).eval c x ↔ z ≤ s.eval c x ∧ ∀ a ∈ ls, z ≤ a.eval c x := by
    induction ls with
    | nil => simp [minimum]
    | cons h t ih => simp [minimum, Expr.eval, ih, and_left_comm]
  have maxList (s : Expr I.Agent (Primitive I)) (ls : List (Expr I.Agent (Primitive I))) :
      z ≤ (maximum s ls).eval c x ↔ z ≤ s.eval c x ∨ ∃ a ∈ ls, z ≤ a.eval c x := by
    induction ls with
    | nil => simp [maximum]
    | cons h t ih => simp [maximum, Expr.eval, le_max_iff, ih, or_left_comm]
  have termTest (a : Index I.n) (S : Finset I.Good) : z ≤ (term I i (a,S)).eval c x ↔
      z ≤ c (Primitive.level I i a) ∨ ∃ g ∈ S, ∃ j, j ≠ i ∧ 0 < I.v j g ∧
        z ≤ x j + c (Primitive.gain I i j g) := by
    rw [term, maxList]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨e, he, hz⟩
      obtain ⟨⟨g,j⟩, hm, rfl⟩ := List.mem_map.mp he
      have h := Finset.mem_toList.mp hm
      simp only [rivals, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at h
      exact ⟨g, h.1, j, h.2.1, h.2.2, hz⟩
    · rintro ⟨g, hg, j, hij, hv, hz⟩
      refine ⟨_, List.mem_map.mpr ⟨(g,j), ?_, rfl⟩, hz⟩
      apply Finset.mem_toList.mpr
      simp [rivals, hg, hij, hv]
  have gate (a : Index I.n) (S : Finset I.Good) : (a,S) ∈ accepted I b p i ↔
      S ⊆ I.positiveGoods i ∧ S.Nonempty ∧ accept I (b i) p i a S := by
    simp only [accepted, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Instance.positiveBundles, Finset.mem_erase, Finset.mem_powerset, Finset.nonempty_iff_ne_empty]
    tauto
  change z ≤ min (c (Primitive.level I i (last I.n)))
    (max (c (Primitive.level I i 0)) ((minimum (terminal (Primitive.level I i (last I.n)))
      ((accepted I b p i).toList.map (term I i))).eval c x)) ↔ _
  rw [le_min_iff, le_max_iff, minList]
  constructor
  · rintro ⟨hhi, hlo | ⟨_, ht⟩⟩
    · exact ⟨hhi, Or.inl hlo⟩
    · refine ⟨hhi, Or.inr (fun a S hS hn ha => (termTest a S).mp ?_)⟩
      exact ht _ (List.mem_map.mpr ⟨(a,S), Finset.mem_toList.mpr ((gate a S).mpr ⟨hS,hn,ha⟩), rfl⟩)
  · rintro ⟨hhi, hlo | H⟩
    · exact ⟨hhi, Or.inl hlo⟩
    · refine ⟨hhi, Or.inr ⟨hhi, ?_⟩⟩
      intro e he
      obtain ⟨⟨a,S⟩, hm, rfl⟩ := List.mem_map.mp he
      obtain ⟨hS, hn, ha⟩ := (gate a S).mp (Finset.mem_toList.mp hm)
      exact (termTest a S).mpr (H a S hS hn ha)

end Solver

end EF1FPO.V5Grid
