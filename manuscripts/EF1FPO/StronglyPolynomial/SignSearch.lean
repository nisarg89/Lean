import Lax109476Proofs.SmallFeasiblePoint
import Lax109476Proofs.EllipsoidTermination
import Lax109476Proofs.EllipsoidStateSize
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

open scoped BigOperators Topology
open Filter Set

namespace EF1FPO.V5SignSearch

variable {D M : ℕ}

def dot (a : Fin D → ℤ) (s : Fin D → ℝ) : ℝ := ∑ i, (a i : ℝ) * s i

def Bounded (M : ℕ) (a : Fin D → ℤ) : Prop := ∑ i, (a i).natAbs ≤ M

def products (r : Fin D → ℚ) (a : Fin D → ℤ) : ℚ × ℚ :=
  (∏ i, r i ^ (a i).toNat, ∏ i, r i ^ (-a i).toNat)

def highest : {D : ℕ} → (Fin D → ℤ) → ℤ
  | 0, _ => 0
  | D + 1, a => if a (Fin.last D) = 0 then highest (a ∘ Fin.castSucc) else a (Fin.last D)

def sign (r : Fin D → ℚ) (a : Fin D → ℤ) : Ordering :=
  let p := products r a
  match compare p.2 p.1 with
  | .eq => compare 0 (highest a)
  | s => s

noncomputable def logs (r : Fin D → ℚ) : Fin D → ℝ := fun i => Real.log (r i)

noncomputable def direction (M : ℕ) (i : Fin D) : ℝ := (2 * (M : ℝ) + 1) ^ i.val

noncomputable def perturb (M : ℕ) (r : Fin D → ℚ) (ε : ℝ) : Fin D → ℝ :=
  fun i => logs r i + ε * direction M i

def witnessCap (D M : ℕ) : ℕ := (3 * D + 1).factorial * ((3 * D + 1) * M ^ 2 + 1) ^ (3 * D + 1)

private theorem compare_congr {α β : Type*} [LinearOrder α] [LinearOrder β]
    {a b : α} {c d : β} (hlt : a < b ↔ c < d) (heq : a = b ↔ c = d) :
    compare a b = compare c d := by
  rcases lt_trichotomy a b with hab | hab | hab
  · rw [compare_lt_iff_lt.mpr hab, compare_lt_iff_lt.mpr (hlt.mp hab)]
  · rw [compare_eq_iff_eq.mpr hab, compare_eq_iff_eq.mpr (heq.mp hab)]
  · rw [compare_gt_iff_gt.mpr hab, compare_gt_iff_gt.mpr]
    rcases lt_trichotomy c d with hc | hc | hc
    · exact (hab.not_gt (hlt.mpr hc)).elim
    · exact (hab.ne (heq.mpr hc).symm).elim
    · exact hc

theorem products_compare (r : Fin D → ℚ) (hr : ∀ i, 0 < r i) (a : Fin D → ℤ) :
    compare (products r a).2 (products r a).1 = compare 0 (dot a (logs r)) := by
  have hpos (f : Fin D → ℕ) : 0 < ∏ i, (r i : ℝ) ^ f i :=
    Finset.prod_pos fun i _ => pow_pos (by exact_mod_cast hr i) _
  have hlog (f : Fin D → ℕ) : Real.log (∏ i, (r i : ℝ) ^ f i) =
      ∑ i, (f i : ℝ) * Real.log (r i) := by
    rw [Real.log_prod (fun i _ => (pow_pos (by exact_mod_cast hr i) (f i)).ne')]
    simp_rw [Real.log_pow]
  have hd : dot a (logs r) = Real.log (∏ i, (r i : ℝ) ^ (a i).toNat) -
      Real.log (∏ i, (r i : ℝ) ^ (-a i).toNat) := by
    rw [hlog, hlog, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_mul]
    congr 1
    exact_mod_cast (show a i = ((a i).toNat : ℤ) - ((-a i).toNat : ℤ) by omega)
  apply compare_congr <;> rw [hd] <;> unfold products
  · rw [sub_pos, Real.log_lt_log_iff (hpos _) (hpos _)]
    norm_cast
  · rw [eq_comm (a := (0 : ℝ)), sub_eq_zero]
    have he := Real.log_injOn_pos.eq_iff (hpos (fun i => (a i).toNat))
      (hpos (fun i => (-a i).toNat))
    rw [he]
    norm_cast
    exact eq_comm

private theorem abs_dot_direction (a : Fin D → ℤ) (ha : ∀ i, (a i).natAbs ≤ M) :
    |dot a (direction M)| < (2 * (M : ℝ) + 1) ^ D := by
  induction D with
  | zero => simp [dot]
  | succ D ih =>
    let b : ℝ := 2 * M + 1
    have hb : 0 < b := by dsimp [b]; positivity
    have hprev := ih (a ∘ Fin.castSucc) (fun i => ha _)
    change |dot a (direction M)| < b ^ (D + 1)
    change |dot (a ∘ Fin.castSucc) (direction M)| < b ^ D at hprev
    have hsplit : dot a (direction M) =
        dot (a ∘ Fin.castSucc) (direction M) + (a (Fin.last D) : ℝ) * b ^ D := by
      simp [dot, Fin.sum_univ_castSucc, direction, b]
    have hlast : |(a (Fin.last D) : ℝ)| ≤ M := by
      exact_mod_cast (show |a (Fin.last D)| ≤ (M : ℤ) by
        rw [← Int.natCast_natAbs]; exact_mod_cast ha (Fin.last D))
    rw [hsplit, pow_succ]
    calc
      _ ≤ |dot (a ∘ Fin.castSucc) (direction M)| + |(a (Fin.last D) : ℝ) * b ^ D| := abs_add_le ..
      _ < b ^ D + (M : ℝ) * b ^ D := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ b ^ D)]
        exact add_lt_add_of_lt_of_le hprev (mul_le_mul_of_nonneg_right hlast (by positivity))
      _ ≤ b ^ D * b := by
        rw [← one_add_mul, mul_comm (b ^ D)]
        exact mul_le_mul_of_nonneg_right (by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) M]) (by positivity)

private theorem Bounded.coord {a : Fin D → ℤ} (ha : Bounded M a) (i : Fin D) :
    (a i).natAbs ≤ M :=
  (Finset.single_le_sum (f := fun i => (a i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ha

private theorem highest_compare_aux (a : Fin D → ℤ) (ha : ∀ i, (a i).natAbs ≤ M) :
    compare 0 (highest a) = compare 0 (dot a (direction M)) := by
  induction D with
  | zero => simp [highest, dot]
  | succ D ih =>
    let b : ℝ := 2 * M + 1
    have hb : 0 < b := by dsimp [b]; positivity
    have hprev := abs_dot_direction (M := M) (a ∘ Fin.castSucc) (fun i => ha _)
    change |dot (a ∘ Fin.castSucc) (direction M)| < b ^ D at hprev
    have hsplit : dot a (direction M) =
        dot (a ∘ Fin.castSucc) (direction M) + (a (Fin.last D) : ℝ) * b ^ D := by
      simp [dot, Fin.sum_univ_castSucc, direction, b]
    rw [highest, hsplit]
    rcases lt_trichotomy (a (Fin.last D)) 0 with hl | he | hg
    · rw [ite_eq_right hl.ne, compare_gt_iff_gt.mpr hl, eq_comm, compare_gt_iff_gt]
      have hle : (a (Fin.last D) : ℝ) ≤ -1 := by exact_mod_cast (show a (Fin.last D) ≤ -1 by omega)
      have hh := mul_le_mul_of_nonneg_right hle (show 0 ≤ b ^ D by positivity)
      linarith [(abs_lt.mp hprev).2]
    · simpa [he] using ih (a ∘ Fin.castSucc) (fun i => ha _)
    · rw [ite_eq_right hg.ne', compare_lt_iff_lt.mpr hg, eq_comm, compare_lt_iff_lt]
      have hge : (1 : ℝ) ≤ a (Fin.last D) := by exact_mod_cast (show 1 ≤ a (Fin.last D) by omega)
      have hh := mul_le_mul_of_nonneg_right hge (show 0 ≤ b ^ D by positivity)
      linarith [(abs_lt.mp hprev).1]

theorem highest_compare (a : Fin D → ℤ) (ha : Bounded M a) :
    compare 0 (highest a) = compare 0 (dot a (direction M)) := highest_compare_aux a ha.coord

private theorem dot_perturb (r : Fin D → ℚ) (a : Fin D → ℤ) (ε : ℝ) :
    dot a (perturb M r ε) = dot a (logs r) + ε * dot a (direction M) := by
  simp only [dot, perturb, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem continuous_dot (a : Fin D → ℤ) : Continuous (dot a) := by
  unfold dot
  fun_prop

private theorem continuous_perturb (r : Fin D → ℚ) : Continuous (perturb M r) := by
  unfold perturb
  fun_prop

@[simp] private theorem perturb_zero (r : Fin D → ℚ) : perturb M r 0 = logs r :=
  funext fun i => by simp [perturb]

private theorem mem_right_zero : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε :=
  self_mem_nhdsWithin

theorem eventual_sign (r : Fin D → ℚ) (hr : ∀ i, 0 < r i) (a : Fin D → ℤ)
    (ha : Bounded M a) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), sign r a = compare 0 (dot a (perturb M r ε)) := by
  simp only [sign, products_compare r hr, highest_compare a ha]
  have hlim : Tendsto (fun ε => dot a (perturb M r ε)) (𝓝[>] (0 : ℝ)) (𝓝 (dot a (logs r))) := by
    have hs : ContinuousWithinAt (fun ε => dot a (perturb M r ε)) (Set.Ioi 0) 0 :=
      ((continuous_dot a).comp (continuous_perturb (M := M) r)).continuousAt.continuousWithinAt
    change Tendsto _ _ (𝓝 (dot a (perturb M r 0))) at hs
    simpa only [perturb_zero] using hs
  rcases lt_trichotomy (dot a (logs r)) 0 with hl | he | hg
  · rw [compare_gt_iff_gt.mpr hl]
    exact (hlim.eventually (eventually_lt_nhds hl)).mono fun _ h => (compare_gt_iff_gt.mpr h).symm
  · rw [he, compare_eq_iff_eq.mpr (rfl : (0 : ℝ) = 0)]
    filter_upwards [mem_right_zero] with ε hε
    rw [dot_perturb, he, zero_add]
    exact compare_congr (by simp [hε])
      (by simp [eq_comm, hε.ne'])
  · rw [compare_lt_iff_lt.mpr hg]
    exact (hlim.eventually (eventually_gt_nhds hg)).mono fun _ h => (compare_lt_iff_lt.mpr h).symm

private theorem finite_bounded : {a : Fin D → ℤ | Bounded M a}.Finite := by
  classical
  apply (Set.Finite.pi (fun _ : Fin D => Set.finite_Icc (a := -(M : ℤ)) (b := (M : ℤ)))).subset
  intro a ha i _
  have h := Bounded.coord ha i
  exact abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast h)

theorem eventual_all_signs (r : Fin D → ℚ) (hr : ∀ i, 0 < r i) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a, Bounded M a →
      sign r a = compare 0 (dot a (perturb M r ε)) :=
  finite_bounded.eventually_all.mpr (fun a ha => eventual_sign r hr a ha)

theorem limit_greatest {ι : Type*} (r : Fin D → ℚ)
    (G : (Fin D → ℝ) → (ι → ℝ) → (ι → ℝ)) (p : (Fin D → ℝ) → (ι → ℝ))
    (hG : Continuous (fun z : (Fin D → ℝ) × (ι → ℝ) => G z.1 z.2))
    (hp : Continuous p) (hmono : ∀ x, Monotone (fun c => G c x))
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsGreatest {x | x ≤ G (perturb M r ε) x} (p (perturb M r ε))) :
    IsGreatest {x | x ≤ G (logs r) x} (p (logs r)) := by
  have hρ : Tendsto (perturb M r) (𝓝[>] (0 : ℝ)) (𝓝 (logs r)) := by
    have hs : ContinuousWithinAt (perturb M r) (Set.Ioi 0) 0 :=
      (continuous_perturb (M := M) r).continuousAt.continuousWithinAt
    change Tendsto _ _ (𝓝 (perturb M r 0)) at hs
    simpa only [perturb_zero] using hs
  have hpρ := hp.continuousAt.tendsto.comp hρ
  refine ⟨?_, ?_⟩
  · exact le_of_tendsto_of_tendsto hpρ (hG.continuousAt.tendsto.comp (hρ.prodMk_nhds hpρ))
      (h.mono fun _ ht => ht.1)
  · intro x hx
    apply ge_of_tendsto hpρ
    filter_upwards [h, mem_right_zero] with ε ht hε
    apply ht.2
    refine le_trans hx (hmono x fun i => le_add_of_nonneg_right ?_)
    unfold direction
    positivity


private theorem rational_margin (S : Finset (Fin D → ℤ)) {x : Fin D → ℝ}
    (hx : ∀ a ∈ S, 0 < dot a x) :
    ∃ q : Fin D → ℚ, ∀ a ∈ S, 1 < dot a (fun j => q j) := by
  have hscale : ∀ᶠ t : ℝ in atTop, ∀ a ∈ S, 1 < dot a (fun j => t * x j) := by
    apply (eventually_all_finset S).mpr
    intro a ha
    filter_upwards [eventually_gt_atTop (dot a x)⁻¹] with t ht
    have hd : dot a (fun j => t * x j) = t * dot a x := by
      simp only [dot, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hd]
    exact (inv_lt_iff_one_lt_mul₀ (hx a ha)).mp ht
  obtain ⟨t, ht⟩ := hscale.exists
  let U : Set (Fin D → ℝ) := ⋂ a ∈ S, {y | 1 < dot a y}
  have hU : IsOpen U := isOpen_biInter_finset fun a _ => isOpen_lt continuous_const (continuous_dot a)
  have hdense : DenseRange (fun (q : Fin D → ℚ) j => (q j : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := Dense.exists_mem_open hdense hU
    ⟨fun j => t * x j, by simpa [U] using ht⟩
  exact ⟨q, by simpa [U] using hq⟩

private theorem rational_abs_le_of_num (q : ℚ) (Z : ℕ) (h : q.num.natAbs ≤ Z) :
    |(q : ℝ)| ≤ Z := by
  rw [← Rat.num_div_den q, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, abs_div]
  rw [show |(q.den : ℝ)| = (q.den : ℝ) from abs_of_nonneg (Nat.cast_nonneg q.den)]
  have hd : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hnum : |(q.num : ℝ)| ≤ (Z : ℝ) := by
    exact_mod_cast (show |q.num| ≤ (Z : ℤ) by rw [← Int.natCast_natAbs]; exact_mod_cast h)
  exact (div_le_iff₀ (by positivity)).mpr (hnum.trans (le_mul_of_one_le_right (by positivity) hd))

private theorem small_subfamily (T : Finset (Fin D → ℤ)) (hb : ∀ a ∈ T, Bounded M a)
    (hM : 1 ≤ M) (hcard : T.card ≤ D + 1) (q : Fin D → ℚ)
    (hq : ∀ a ∈ T, 1 < dot a (fun j => q j)) :
    ∃ x : Fin D → ℝ, (∀ j, |x j| ≤ witnessCap D M) ∧ (∀ a ∈ T, 1 ≤ dot a x) := by
  classical
  let A : Matrix T (Fin D ⊕ Fin D) ℤ := fun a => Sum.elim (fun j => -a.val j) a.val
  let b : T → ℤ := fun _ => -1
  let K := 3 * D + 1
  have hc : Fintype.card (Fin D ⊕ Fin D) + Fintype.card T ≤ K := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, K]
    omega
  have hA : ∀ a j, (A a j).natAbs ≤ M := by
    intro a j
    cases j with
    | inl j => simpa [A] using (hb a.val a.property).coord j
    | inr j => exact (hb a.val a.property).coord j
  let split (x : Fin D ⊕ Fin D → ℚ) (j : Fin D) := x (.inl j) - x (.inr j)
  have hrel (x : Fin D ⊕ Fin D → ℚ) (a : T) :
      (∑ j, (A a j : ℚ) * x j) ≤ (b a : ℚ) ↔ 1 ≤ dot a.val (fun j => split x j) := by
    have heq : ((∑ j, (A a j : ℚ) * x j : ℚ) : ℝ) = -dot a.val (fun j => split x j) := by
      push_cast
      simp only [Fintype.sum_sum_type, A, Sum.elim_inl, Sum.elim_inr, Int.cast_neg,
        neg_mul, Finset.sum_neg_distrib, dot, split, Rat.cast_sub, mul_sub, Finset.sum_sub_distrib]
      ring
    have hcast : ((b a : ℚ) : ℝ) = -1 := by simp [b]
    rw [← Rat.cast_le (K := ℝ), heq, hcast]
    exact neg_le_neg_iff
  obtain ⟨w, hw, hrow, hcap⟩ :=
    Lax109476Proofs.SmallFeasiblePoint.exists_capped_integer_inequality_point A b M K hM hc hA
      (fun _ => hM) (by
        let v := Sum.elim (fun j => max (q j) 0) (fun j => max (-q j) 0)
        refine ⟨v, ?_, fun a => (hrel v a).mpr ?_⟩
        · intro j; cases j with
          | inl j => exact le_max_right ..
          | inr j => exact le_max_right ..
        have hv : split v = q := by
          funext j
          change max (q j) 0 - max (-q j) 0 = q j
          rcases le_total (q j) 0 with hq | hq
          · rw [max_eq_right hq, max_eq_left (neg_nonneg.mpr hq)]; ring
          · rw [max_eq_left hq, max_eq_right (neg_nonpos.mpr hq)]; ring
        simpa [hv] using (hq a.val a.property).le)
  refine ⟨fun j => split w j, ?_, fun a ha => (hrel w ⟨a, ha⟩).mp (hrow ⟨a, ha⟩)⟩
  intro j
  have hp : (0 : ℝ) ≤ w (.inl j) := by exact_mod_cast hw (.inl j)
  have hn : (0 : ℝ) ≤ w (.inr j) := by exact_mod_cast hw (.inr j)
  have hp' := rational_abs_le_of_num _ _ (hcap (.inl j)).1
  have hn' := rational_abs_le_of_num _ _ (hcap (.inr j)).1
  rw [abs_of_nonneg hp] at hp'
  rw [abs_of_nonneg hn] at hn'
  simp only [split, Rat.cast_sub]
  change |(w (.inl j) : ℝ) - w (.inr j)| ≤ ((K.factorial * (K * M ^ 2 + 1) ^ K : ℕ) : ℝ)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem small_witness (S : Finset (Fin D → ℤ)) (hb : ∀ a ∈ S, Bounded M a)
    (hM : 1 ≤ M) (hf : ∃ x : Fin D → ℝ, ∀ a ∈ S, 0 < dot a x) :
    ∃ x : Fin D → ℝ, (∀ j, |x j| ≤ witnessCap D M) ∧ (∀ a ∈ S, 1 ≤ dot a x) := by
  classical
  by_cases hS : S.Nonempty
  · let Z : ℝ := witnessCap D M
    let F (a : Fin D → ℤ) : Set (Fin D → ℝ) := {x | ∀ j, |x j| ≤ Z} ∩
      {x | 1 ≤ dot a x}
    have hF (a : Fin D → ℤ) (x : Fin D → ℝ) : x ∈ F a ↔
        (∀ j, |x j| ≤ Z) ∧ 1 ≤ dot a x := by simp [F]
    have hconv : ∀ a ∈ S, Convex ℝ (F a) := by
      intro a _
      apply Convex.inter
      · intro x hx y hy c d hc hd he j
        change |c * x j + d * y j| ≤ Z
        have hx' := abs_le.mp (hx j)
        have hy' := abs_le.mp (hy j)
        have he' : c * Z + d * Z = Z := by rw [← add_mul, he, one_mul]
        apply abs_le.mpr
        constructor
        · linarith only [he', mul_le_mul_of_nonneg_left hx'.1 hc, mul_le_mul_of_nonneg_left hy'.1 hd]
        · linarith only [he', mul_le_mul_of_nonneg_left hx'.2 hc, mul_le_mul_of_nonneg_left hy'.2 hd]
      · apply convex_halfSpace_ge
        constructor
        · intro x y; simp [dot, mul_add, Finset.sum_add_distrib]
        · intro c x; simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
    obtain ⟨x₀, hx₀⟩ := hf
    obtain ⟨q, hq⟩ := rational_margin S hx₀
    obtain ⟨x, hx⟩ := Convex.helly_theorem' (𝕜 := ℝ) hconv (by
      intro T hTS hT
      have hcard : T.card ≤ D + 1 := by simpa [Module.finrank_pi] using hT
      obtain ⟨w, hw, hw'⟩ := small_subfamily T (fun a ha => hb a (hTS ha)) hM hcard q
        (fun a ha => hq a (hTS ha))
      exact ⟨w, Set.mem_iInter₂.mpr fun a ha => (hF a w).mpr ⟨hw, hw' a ha⟩⟩)
    obtain ⟨a, ha⟩ := hS
    exact ⟨x, ((hF a x).mp (Set.mem_iInter₂.mp hx a ha)).1,
      fun a ha => ((hF a x).mp (Set.mem_iInter₂.mp hx a ha)).2⟩
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.notMem_empty, false_implies,
      implies_true, and_true]
    exact ⟨0, fun _ => by simp⟩

/-- A verifier may require only its recorded comparisons; agreement on all bounded rows is a
sufficient input to such a verifier, not an instruction to enumerate the rows. -/
theorem greatest_of_replay {ι : Type*} (r : Fin D → ℚ) (hr : ∀ i, 0 < r i)
    (G : (Fin D → ℝ) → (ι → ℝ) → (ι → ℝ)) (p : (Fin D → ℝ) → (ι → ℝ))
    (hG : Continuous (fun z : (Fin D → ℝ) × (ι → ℝ) => G z.1 z.2))
    (hp : Continuous p) (hmono : ∀ x, Monotone (fun c => G c x))
    (hpass : ∀ c, (∀ a, Bounded M a → sign r a = compare 0 (dot a c)) →
      IsGreatest {x | x ≤ G c x} (p c)) :
    IsGreatest {x | x ≤ G (logs r) x} (p (logs r)) :=
  limit_greatest (M := M) r G p hG hp hmono
    ((eventual_all_signs r hr).mono fun ε hε => hpass (perturb M r ε) hε)

/-- The search never needs real log values to return an exactly reconstructed path product. -/
theorem exp_path_product (r : Fin D → ℚ) (hr : ∀ i, 0 < r i) (p : List (Fin D)) :
    Real.exp (p.map (logs r)).sum = ((p.map r).prod : ℝ) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    have h : 0 < (r a : ℝ) := by exact_mod_cast hr a
    simp [logs, Real.exp_add, Real.exp_log h, ih]

private theorem highest_eq_zero (a : Fin D → ℤ) : highest a = 0 ↔ a = 0 := by
  induction D with
  | zero => simp only [highest, true_iff]; ext i; exact Fin.elim0 i
  | succ D ih =>
    rw [highest]
    constructor
    · intro ha
      split at ha
      next h =>
        have ht := (ih _).mp ha
        funext j
        refine Fin.lastCases h (fun i => congrFun ht i) j
      next h => exact (h ha).elim
    · rintro rfl
      simp [(ih (0 : Fin D → ℤ)).mpr rfl]

@[simp] theorem sign_zero (r : Fin D → ℚ) : sign r (0 : Fin D → ℤ) = .eq := by
  simp [sign, products, (highest_eq_zero _).mpr rfl]

private theorem dot_neg (a : Fin D → ℤ) (s : Fin D → ℝ) : dot (-a) s = -dot a s := by
  simp [dot, Finset.sum_neg_distrib]

private theorem dot_add (a : Fin D → ℤ) (s t : Fin D → ℝ) : dot a (s + t) = dot a s + dot a t := by
  simp [dot, mul_add, Finset.sum_add_distrib]

private theorem dot_sub (a : Fin D → ℤ) (s t : Fin D → ℝ) : dot a (s - t) = dot a s - dot a t := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

def Failed (r : Fin D → ℚ) (M : ℕ) (q : Fin D → ℚ) (a : Fin D → ℤ) : Prop :=
  Bounded M a ∧ sign r a = .lt ∧ dot a (fun j => q j) ≤ 0

theorem failed_of_mismatch (r : Fin D → ℚ) (hr : ∀ i, 0 < r i) (q : Fin D → ℚ)
    (a : Fin D → ℤ) (ha : Bounded M a)
    (h : sign r a ≠ compare 0 (dot a (fun j => q j))) :
    Failed r M q a ∨ Failed r M q (-a) := by
  obtain ⟨ε, he⟩ := ((eventual_sign r hr a ha).and
    (eventual_sign r hr (-a) (by simpa [Bounded] using ha))).exists
  rcases lt_trichotomy (dot a (perturb M r ε)) 0 with hl | heq | hg
  · right
    refine ⟨by simpa [Bounded] using ha, he.2.trans ?_, ?_⟩
    · rw [dot_neg]; exact compare_lt_iff_lt.mpr (neg_pos.mpr hl)
    · rw [dot_neg, neg_nonpos]
      exact le_of_not_gt fun hq => h (he.1.trans ((compare_gt_iff_gt.mpr hl).trans
        (compare_gt_iff_gt.mpr hq).symm))
  · exfalso
    have hz : a = 0 := by
      have hsg : sign r a = .eq := he.1.trans (compare_eq_iff_eq.mpr heq.symm)
      simp only [sign] at hsg
      split at hsg <;> try contradiction
      exact (highest_eq_zero _).mp ((compare_eq_iff_eq.mp hsg).symm)
    subst a
    exact h (by simp [dot])
  · left
    exact ⟨ha, he.1.trans (compare_lt_iff_lt.mpr hg), le_of_not_gt fun hq =>
      h (he.1.trans ((compare_lt_iff_lt.mpr hg).trans (compare_lt_iff_lt.mpr hq).symm))⟩

def ballScale (D M : ℕ) : ℕ := 4 * D * (witnessCap D M + 1)

def bitBudget (D M : ℕ) : ℕ :=
  let N := 2 * ballScale D M * M
  if N ≤ 1 then 0 else (N - 1).log2 + 1

theorem bitBudget_spec (D M : ℕ) : 2 * ballScale D M * M ≤ 2 ^ bitBudget D M := by
  let N := 2 * ballScale D M * M
  change N ≤ 2 ^ (if N ≤ 1 then 0 else (N - 1).log2 + 1)
  split
  next h => simpa using h
  next h =>
    have ht := Nat.lt_log2_self (n := N - 1)
    omega

theorem bitBudget_minimal (D M k : ℕ) (hk : 2 * ballScale D M * M ≤ 2 ^ k) :
    bitBudget D M ≤ k := by
  let N := 2 * ballScale D M * M
  change N ≤ 2 ^ k at hk
  change (if N ≤ 1 then 0 else (N - 1).log2 + 1) ≤ k
  split
  · exact Nat.zero_le _
  · have hn : N - 1 ≠ 0 := by omega
    have hl : N - 1 < 2 ^ k := by omega
    exact (Nat.log2_lt hn).mpr hl

def queryBudget (D M : ℕ) : ℕ := 4 * (D + 1) * (bitBudget D M * D + 1)

open scoped Matrix
open Lax109476.RationalCertificates
open Lax109476Proofs

private theorem ball_witness (hD : 2 ≤ D) (hM : 1 ≤ M) (r : Fin D → ℚ)
    (hr : ∀ i, 0 < r i) :
    ∃ z : Fin D → ℝ, ∀ e : Fin D → ℝ, e ⬝ᵥ e ≤ (((2 : ℝ) ^ bitBudget D M)⁻¹) ^ 2 →
      (z + e) ⬝ᵥ (z + e) ≤ 1 ∧ ∀ a, Bounded M a → sign r a = .lt → 0 < dot a (z + e) := by
  classical
  let S := (finite_bounded (D := D) (M := M)).toFinset.filter (fun a => sign r a = .lt)
  have hS (a : Fin D → ℤ) : a ∈ S ↔ Bounded M a ∧ sign r a = .lt := by simp [S]
  obtain ⟨ε, hε⟩ := (eventual_all_signs (M := M) r hr).exists
  obtain ⟨x, hbox, hmarg⟩ := small_witness S (fun a ha => ((hS a).mp ha).1) hM
    ⟨perturb M r ε, fun a ha => compare_lt_iff_lt.mp ((hε _ ((hS a).mp ha).1).symm.trans ((hS a).mp ha).2)⟩
  let C : ℝ := ballScale D M
  let ρ : ℝ := ((2 : ℝ) ^ bitBudget D M)⁻¹
  let z : Fin D → ℝ := fun j => x j / C
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hC : C = 4 * (D : ℝ) * ((witnessCap D M : ℝ) + 1) := by simp [C, ballScale]
  have hCp : 0 < C := by rw [hC]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ' : ρ ≤ (2 * C * (M : ℝ))⁻¹ := by
    apply inv_anti₀ (show 0 < 2 * C * (M : ℝ) by positivity)
    change 2 * C * (M : ℝ) ≤ (2 : ℝ) ^ bitBudget D M
    dsimp only [C]
    exact_mod_cast bitBudget_spec D M
  have hCt : 4 * (D : ℝ) ≤ C := by rw [hC]; exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hz (j) : |z j| ≤ (4 * (D : ℝ))⁻¹ := by
    rw [show z j = x j / C from rfl, abs_div, abs_of_pos hCp, div_le_iff₀ hCp, hC]
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity : (4 * (D : ℝ)) ≠ 0), one_mul]
    exact (hbox j).trans (by linarith)
  have hρD : ρ ≤ (4 * (D : ℝ))⁻¹ := hρ'.trans <| inv_anti₀ (by positivity) <| by
    calc
      4 * (D : ℝ) ≤ C := hCt
      _ ≤ 2 * C := by linarith
      _ ≤ 2 * C * (M : ℝ) := le_mul_of_one_le_right (by positivity) hM'
  refine ⟨z, fun e he => ?_⟩
  have e_le (j) : |e j| ≤ ρ := by
    have hs := Finset.single_le_sum (f := fun i => e i * e i) (fun i _ => mul_self_nonneg (e i)) (Finset.mem_univ j)
    change (∑ i, e i * e i) ≤ ρ ^ 2 at he
    have hsq : (e j)^2 ≤ ρ^2 := by rw [pow_two]; exact hs.trans he
    exact (sq_le_sq₀ (abs_nonneg _) hρ.le).mp (by simpa only [sq_abs] using hsq)
  constructor
  · have hbound (j) : |(z + e) j| ≤ (D : ℝ)⁻¹ := by
      change |z j + e j| ≤ _
      refine (abs_add_le ..).trans ((add_le_add (hz j) ((e_le j).trans hρD)).trans ?_)
      have hn : (D : ℝ) ≠ 0 := by positivity
      field_simp
      linarith
    have hsq (j) : (z + e) j * (z + e) j ≤ (D : ℝ)⁻¹ := by
      have h₁ := hbound j
      have h₂ : |(z + e) j| ≤ 1 := h₁.trans ((inv_le_one₀ (by positivity)).mpr hD')
      rw [← abs_mul_abs_self]
      exact (mul_le_of_le_one_right (abs_nonneg _) h₂).trans h₁
    calc
      _ ≤ ∑ _j : Fin D, (D : ℝ)⁻¹ := Finset.sum_le_sum fun j _ => hsq j
      _ = 1 := by simp [show (D : ℝ) ≠ 0 by positivity] 
  · intro a ha hsign
    have hm : 1 ≤ dot a x := hmarg _ ((hS a).mpr ⟨ha, hsign⟩)
    have hdot_z : dot a z = dot a x / C := by
      simp only [z, dot, Finset.sum_div, mul_div_assoc]
    have hn : -(ρ * (M : ℝ)) ≤ dot a e := by
      have hi (j : Fin D) : -(ρ * (a j).natAbs) ≤ (a j : ℝ) * e j := by
        have hab : |(a j : ℝ)| = ((a j).natAbs : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        have hh := mul_le_mul_of_nonneg_left (e_le j) (abs_nonneg (a j : ℝ))
        rw [← abs_mul, hab, mul_comm _ ρ] at hh
        exact (abs_le.mp hh).1
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hi j
      simp only [Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
      exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_left (by exact_mod_cast ha) hρ.le)) hsum
    have hsmall : ρ * (M : ℝ) ≤ C⁻¹ / 2 := by
      refine (mul_le_mul_of_nonneg_right hρ' (by positivity)).trans_eq ?_
      field_simp
    rw [dot_add, hdot_z]
    have hz' : C⁻¹ ≤ dot a x / C := by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hm hCp.le
    linarith [inv_pos.mpr hCp]
private def defaultNormal (D : ℕ) (i : Fin D) : ℤ := if i.val = 0 then 1 else 0

private def cutNormal {α : Type*} (reply : Sum α (Fin D → ℤ)) : Fin D → ℤ :=
  match reply with
  | .inl _ => defaultNormal D
  | .inr a => -a

private def castNormal (a : Fin D → ℤ) : Fin D → ℚ := fun i => a i
abbrev State (D : ℕ) := Matrix (Fin D) (Fin D) ℚ × (Fin D → ℚ)

def advance {α : Type*} (k : ℕ) (st : State D) (reply : Sum α (Fin D → ℤ)) : State D :=
  let a := castNormal (cutNormal reply)
  let d := EllipsoidPrecision.gridDenominator (2 * k + 2) (2 * D + 4) D
  (EllipsoidCenter.roundedStepShape D st.1 a d (EllipsoidIteration.stepAccuracy D),
    EllipsoidCenter.roundedCenter D st.1 a st.2 d)

def searchState {α : Type*} (query : (Fin D → ℚ) → Sum α (Fin D → ℤ)) : ℕ → State D
  | 0 => (1, 0)
  | k + 1 =>
    let st := searchState query k
    advance k st (query st.2)


private theorem normal_sq (a : Fin D → ℤ) (h : a ≠ 0) :
    1 ≤ realVector (castNormal a) ⬝ᵥ realVector (castNormal a) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra! hn
    exact h (funext hn)
  have hsq : (1 : ℤ) ≤ a j * a j := by
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · nlinarith [show a j ≤ -1 by omega]
    · nlinarith [show 1 ≤ a j by omega]
  have hcast : (1 : ℝ) ≤ (a j : ℝ) * (a j : ℝ) := by exact_mod_cast hsq
  change 1 ≤ ∑ i, realVector (castNormal a) i * realVector (castNormal a) i
  refine hcast.trans ?_
  simpa [realVector, castNormal] using
    (Finset.single_le_sum (f := fun i => (a i : ℝ) * (a i : ℝ))
      (fun i _ => mul_self_nonneg (a i : ℝ)) (Finset.mem_univ j))

private def normals {α : Type*} (query : (Fin D → ℚ) → Sum α (Fin D → ℤ)) (k : ℕ) : Fin D → ℚ :=
  castNormal (cutNormal (query (searchState query k).2))

private theorem state_eq {α : Type*} (query : (Fin D → ℚ) → Sum α (Fin D → ℤ)) (k : ℕ) :
    searchState query k =
      (EllipsoidSequence.shapes D (normals query) k, EllipsoidSequence.centers D (normals query) 0 k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs : (searchState query k).1 = EllipsoidSequence.shapes D (normals query) k := congrArg Prod.fst ih
    have hc : (searchState query k).2 = EllipsoidSequence.centers D (normals query) 0 k := congrArg Prod.snd ih
    simp only [searchState, EllipsoidSequence.shapes, EllipsoidSequence.centers, ← hs, ← hc, advance, normals]

private theorem norm_bound {α : Type*} (hD : 2 ≤ D) (r : Fin D → ℚ)
    (query : (Fin D → ℚ) → Sum α (Fin D → ℤ))
    (hquery : ∀ q a, query q = .inr a → Failed r M q a) (k : ℕ) :
    1 ≤ realVector (normals query k) ⬝ᵥ realVector (normals query k) := by
  apply normal_sq
  cases he : query (searchState query k).2 with
  | inl y =>
    intro h
    have hz := congrFun h ⟨0, by omega⟩
    simp [cutNormal, defaultNormal] at hz
  | inr A =>
    have hf := hquery _ _ he
    have hA : A ≠ 0 := fun h => by
      have hs := hf.2.1
      simp [h] at hs
    simpa [he, cutNormal] using hA

/-- Linear bit lengths for the actual stored shape and center, in the Lax rational encoding. -/
theorem searchState_encoding_size {α : Type*} (hD : 2 ≤ D) (r : Fin D → ℚ)
    (query : (Fin D → ℚ) → Sum α (Fin D → ℤ))
    (hquery : ∀ q a, query q = .inr a → Failed r M q a) (k : ℕ) :
    let enc := Lax109476.RationalEncoding.encodeRational
    let bits := Lax759944.BinaryWordEncoding.bitSize
    (∀ i j, bits (enc ((searchState query k).1 i j)) ≤ 60 + 6 * k + 14 * D) ∧
    (∀ i, bits (enc ((searchState query k).2 i)) ≤ 60 + 6 * k + 14 * D) := by
  dsimp only
  rw [state_eq query k]
  exact ⟨EllipsoidStateSize.shapes_encoding_size D hD (normals query) (norm_bound hD r query hquery) k,
    EllipsoidStateSize.centers_encoding_size D hD (normals query) (norm_bound hD r query hquery) k⟩

theorem adaptive_search {α : Type*} (hD : 2 ≤ D) (hM : 1 ≤ M)
    (r : Fin D → ℚ) (hr : ∀ i, 0 < r i)
    (query : (Fin D → ℚ) → Sum α (Fin D → ℤ))
    (hquery : ∀ q a, query q = .inr a → Failed r M q a) :
    ∃ k < queryBudget D M, ∃ y, query (searchState query k).2 = .inl y := by
  classical
  let a := normals query
  have ha := norm_bound hD r query hquery
  obtain ⟨z, hz⟩ := ball_witness hD hM r hr
  by_contra! hn
  apply Lax109476Proofs.EllipsoidTermination.cannot_retain_ball D hD a ha 0 z (bitBudget D M)
  · intro e he
    have hz0 : realVector (0 : Fin D → ℚ) = 0 := by ext i; simp [realVector]
    simpa only [hz0, sub_zero] using (hz e he).1
  · intro k hk e he
    change k < queryBudget D M at hk
    cases hq : query (searchState query k).2 with
    | inl y => exact (hn k hk y hq).elim
    | inr A =>
      have hf := hquery _ _ hq
      have hpos := (hz e he).2 _ hf.1 hf.2.1
      have hcent : (searchState query k).2 = EllipsoidSequence.centers D a 0 k :=
        congrArg Prod.snd (state_eq query k)
      rw [← hcent]
      have hEq : realVector (a k) ⬝ᵥ (z + e - realVector (searchState query k).2) =
          dot (-A) (z + e - fun i => ((searchState query k).2 i : ℝ)) := by
        simp [a, normals, hq, cutNormal, castNormal, realVector, dotProduct, dot]
      rw [hEq, dot_neg, dot_sub]
      linarith [hf.2.2]
private def runFrom {α : Type*} (query : (Fin D → ℚ) → Sum α (Fin D → ℤ)) :
    ℕ → ℕ → State D → Option α
  | 0, _, _ => none
  | fuel + 1, k, st =>
    match query st.2 with
    | .inl y => some y
    | .inr a => runFrom query fuel (k + 1) (advance k st (.inr a : Sum α _))

def runSearch {α : Type*} (query : (Fin D → ℚ) → Sum α (Fin D → ℤ)) (M : ℕ) : Option α :=
  runFrom query (queryBudget D M) 0 (1, 0)

private theorem runFrom_of_hit {α : Type*} (query : (Fin D → ℚ) → Sum α (Fin D → ℤ))
    {fuel k j : ℕ} (hj : j < fuel) {y : α}
    (hy : query (searchState query (k + j)).2 = .inl y) :
    ∃ z, runFrom query fuel k (searchState query k) = some z := by
  induction fuel generalizing k j with
  | zero => omega
  | succ fuel ih =>
    cases he : query (searchState query k).2 with
    | inl z => exact ⟨z, by simp [runFrom, he]⟩
    | inr a =>
      have hj0 : j ≠ 0 := by
        rintro rfl
        simp [he] at hy
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have ht : query (searchState query ((k + 1) + j)).2 = .inl y := by
        rw [show k + 1 + j = k + (j + 1) by omega]
        exact hy
      obtain ⟨z, hz⟩ := ih (k := k + 1) (j := j) (by omega) ht
      refine ⟨z, ?_⟩
      simpa only [runFrom, he, searchState] using hz

theorem runSearch_succeeds {α : Type*} (hD : 2 ≤ D) (hM : 1 ≤ M)
    (r : Fin D → ℚ) (hr : ∀ i, 0 < r i)
    (query : (Fin D → ℚ) → Sum α (Fin D → ℤ))
    (hquery : ∀ q a, query q = .inr a → Failed r M q a) :
    ∃ y, runSearch query M = some y := by
  obtain ⟨k, hk, y, hy⟩ := adaptive_search hD hM r hr query hquery
  obtain ⟨z, hz⟩ := runFrom_of_hit query (k := 0) hk (y := y) (by simpa using hy)
  exact ⟨z, hz⟩

theorem product_factor_bound (a : Fin D → ℤ) (ha : Bounded M a) :
    (∑ i, (a i).toNat) + (∑ i, (-a i).toNat) ≤ M := by
  rw [← Finset.sum_add_distrib]
  simpa only [Int.toNat_add_toNat_neg_eq_natAbs, Bounded] using ha

def budgetExponent (D L : ℕ) : ℕ :=
  let h := 3 * D + 1
  5 + D + h * h + h * (h + 2 * L + 1) + L

theorem bitBudget_le (D M : ℕ) : bitBudget D M ≤ budgetExponent D (M.log2 + 1) := by
  let h := 3 * D + 1
  let L := M.log2 + 1
  let E := h * h + h * (h + 2 * L + 1)
  have hM : M ≤ 2 ^ L := Nat.lt_log2_self.le
  have hD : D ≤ 2 ^ D := Nat.lt_two_pow_self.le
  have hh : h ≤ 2 ^ h := Nat.lt_two_pow_self.le
  have hp : h * M ^ 2 ≤ 2 ^ (h + 2 * L) := by
    rw [pow_add, mul_comm 2 L, pow_mul]
    exact Nat.mul_le_mul hh (Nat.pow_le_pow_left hM 2)
  have hp' : h * M ^ 2 + 1 ≤ 2 ^ (h + 2 * L + 1) := by
    have hpos : 1 ≤ (2 : ℕ) ^ (h + 2 * L) := Nat.succ_le_of_lt (by positivity)
    calc
      _ ≤ 2 ^ (h + 2 * L) + 2 ^ (h + 2 * L) := Nat.add_le_add hp hpos
      _ = _ := by rw [pow_succ, Nat.mul_two]
  have hZ : witnessCap D M ≤ 2 ^ E := by
    change h.factorial * (h * M ^ 2 + 1) ^ h ≤ 2 ^ E
    calc
      _ ≤ ((2 : ℕ) ^ h) ^ h * ((2 : ℕ) ^ (h + 2 * L + 1)) ^ h :=
        Nat.mul_le_mul ((Nat.factorial_le_pow h).trans (Nat.pow_le_pow_left hh _))
          (Nat.pow_le_pow_left hp' _)
      _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 2; exact Nat.mul_comm _ _
  have hZ' : witnessCap D M + 1 ≤ 2 ^ (E + 1) := by
    have hpos : 1 ≤ (2 : ℕ) ^ E := Nat.succ_le_of_lt (by positivity)
    calc
      _ ≤ 2 ^ E + 2 ^ E := Nat.add_le_add hZ hpos
      _ = _ := by rw [pow_succ, Nat.mul_two]
  let N := 2 * ballScale D M * M
  have hN : N ≤ 2 ^ (3 + D + (E + 1) + L) := by
    change 2 * (4 * D * (witnessCap D M + 1)) * M ≤ _
    rw [show 2 * (4 * D * (witnessCap D M + 1)) * M =
      8 * D * (witnessCap D M + 1) * M by ring]
    simp only [pow_add, show 2 ^ 3 = 8 by decide]
    -- Keep the `E + 1` factor in its original form.
    simpa only [pow_add] using Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 8) hD) hZ') hM
  have hle := bitBudget_minimal D M _ hN
  apply hle.trans
  change 3 + D + (E + 1) + L ≤ 5 + D + h * h + h * (h + 2 * L + 1) + L
  dsimp only [E]
  omega

theorem queryBudget_le (D M : ℕ) :
    queryBudget D M ≤ 4 * (D + 1) * (budgetExponent D (M.log2 + 1) * D + 1) :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (bitBudget_le D M)) 1)


def rationalDot (a : Fin D → ℤ) (q : Fin D → ℚ) : ℚ := ∑ i, (a i : ℚ) * q i

@[simp] theorem rationalDot_cast (a : Fin D → ℤ) (q : Fin D → ℚ) :
    (rationalDot a q : ℝ) = dot a (fun i => q i) := by
  simp [rationalDot, dot]

private theorem compare_rationalDot (a : Fin D → ℤ) (q : Fin D → ℚ) :
    compare 0 (rationalDot a q) = compare 0 (dot a (fun i => q i)) := by
  rw [← rationalDot_cast]
  apply compare_congr <;> norm_cast

/-- Orient a recorded comparison which disagrees with its target sign; no logarithms are used. -/
def comparisonCut (r q : Fin D → ℚ) (a : Fin D → ℤ) : Option (Fin D → ℤ) :=
  if sign r a = compare 0 (rationalDot a q) then none
  else some (if sign r a = .lt then a else -a)

theorem comparisonCut_sound (r q : Fin D → ℚ) (hr : ∀ i, 0 < r i)
    (a b : Fin D → ℤ) (ha : Bounded M a) (h : comparisonCut r q a = some b) :
    Failed r M q b := by
  unfold comparisonCut at h
  by_cases hm : sign r a = compare 0 (rationalDot a q)
  · simp [hm] at h
  have hm' : sign r a ≠ compare 0 (dot a (fun i => q i)) := by
    rwa [← compare_rationalDot]
  by_cases ht : sign r a = .lt
  · have hb : a = b := by simpa only [ite_eq_right hm, ite_eq_left ht, Option.some.injEq] using h
    subst b
    refine ⟨ha, ht, le_of_not_gt fun hp => hm' ?_⟩
    exact ht.trans (compare_lt_iff_lt.mpr hp).symm
  · have hb : -a = b := by simpa only [ite_eq_right hm, ite_eq_right ht, Option.some.injEq] using h
    subst b
    exact (failed_of_mismatch r hr q a ha hm').resolve_left fun hf => ht hf.2.1

private theorem runFrom_some_hit {α : Type*} (query : (Fin D → ℚ) → Sum α (Fin D → ℤ))
    {fuel k : ℕ} {y : α} (hy : runFrom query fuel k (searchState query k) = some y) :
    ∃ j < fuel, query (searchState query (k + j)).2 = .inl y := by
  induction fuel generalizing k with
  | zero => simp [runFrom] at hy
  | succ fuel ih =>
    cases hq : query (searchState query k).2 with
    | inl w =>
      have hw : w = y := by simpa [runFrom, hq] using hy
      exact ⟨0, Nat.zero_lt_succ _, by simpa [hw] using hq⟩
    | inr a =>
      have hh : runFrom query fuel (k + 1) (searchState query (k + 1)) = some y := by
        simpa only [runFrom, hq, searchState] using hy
      obtain ⟨j, hj, hjhit⟩ := ih hh
      refine ⟨j + 1, by omega, ?_⟩
      rw [show k + (j + 1) = k + 1 + j by omega]
      exact hjhit

theorem runSearch_success_hit {α : Type*} (query : (Fin D → ℚ) → Sum α (Fin D → ℤ))
    {y : α} (hy : runSearch query M = some y) :
    ∃ k < queryBudget D M, query (searchState query k).2 = .inl y := by
  obtain ⟨j, hj, hhit⟩ := runFrom_some_hit query (k := 0) hy
  exact ⟨j, hj, by simpa using hhit⟩

end EF1FPO.V5SignSearch
