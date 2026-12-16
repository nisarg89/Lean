import Algorithms.SC.Sources
import SantaClaus.Hardness.Parameters

/-! A finite minimum gives a time bound for one uniform machine. -/
noncomputable section
namespace SantaClaus.Trial
open Filter
open scoped Classical

variable {X : Type} (raw : X → Word) (P : X → Prop) (k W : X → ℕ)

def Fast (L : X → Prop) : Prop :=
  ∃ (M : Machine) (f : ℕ → ℝ), (∀ j, 0 ≤ f j) ∧
    Tendsto (fun j : ℕ => f j / j) atTop (nhds 0) ∧
    ∀ x, L x → Runs M (raw x) [decide (P x)] ((W x : ℝ)^f (k x))

theorem finite_min (a r : ℕ → ℝ) (D : ℕ → ℕ → Prop)
    (h : ∀ n, ∃ t, t ≤ n+1 ∧ D n t) (he : ∀ t, 1 ≤ t → ∀ᶠ n in atTop, D n t)
    (hr : Tendsto r atTop (nhds 0)) :
    ∃ f : ℕ → ℝ, (∀ j, 0 ≤ f j) ∧ Tendsto (fun j : ℕ => f j / j) atTop (nhds 0) ∧
      ∀ n, ∃ t, D n t ∧ a t + r t * n ≤ f n := by
  let S (n : ℕ) := (Finset.range (n+2)).filter (D n)
  have hn (n : ℕ) : (S n).Nonempty := by
    obtain ⟨t,ht,hd⟩ := h n
    exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hd⟩⟩
  let price (n t : ℕ) := max 0 (a t + r t * n)
  choose u hu hmin using fun n => Finset.exists_min_image (S n) (price n) (hn n)
  let f n := price n (u n)
  have hf (n : ℕ) : 0 ≤ f n := le_max_left _ _
  refine ⟨f,hf,?_,fun n => ⟨u n,(Finset.mem_filter.mp (hu n)).2,le_max_right _ _⟩⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨t,ht,h1⟩ := ((hr.eventually (gt_mem_nhds (show 0 < ε from hε))).and
    (eventually_ge_atTop 1)).exists
  have hlim : Tendsto (fun n : ℕ => a t / (n:ℝ) + r t) atTop (nhds (r t)) := by
    simpa using ((tendsto_const_nhds (x := a t)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).add (tendsto_const_nhds (x := r t))
  filter_upwards [he t h1,eventually_ge_atTop t,hlim.eventually (gt_mem_nhds ht)]
    with n hn htn hlt
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (hf n) hp.le)]
  apply (div_lt_iff₀ hp).mpr
  apply lt_of_le_of_lt (hmin n t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn⟩))
  apply max_lt (by positivity)
  have hv := (div_lt_iff₀ hp).mp (lt_sub_iff_add_lt.mpr hlt)
  linarith

theorem sweep {L : X → Prop} (M : Machine) (a r : ℕ → ℝ) (D : ℕ → ℕ → Prop)
    (h : ∀ n, ∃ t, t ≤ n+1 ∧ D n t) (he : ∀ t, 1 ≤ t → ∀ᶠ n in atTop, D n t)
    (hr : Tendsto r atTop (nhds 0)) (hw : ∀ x, L x → 2 ≤ W x)
    (run : ∀ x, L x → ∀ t, D (k x) t →
      Runs M (raw x) [decide (P x)] ((W x : ℝ)^(a t + r t * k x))) :
    Fast raw P k W L := by
  obtain ⟨f,hf,hl,hf'⟩ := finite_min a r D h he hr
  refine ⟨M,f,hf,hl,?_⟩
  intro x hx
  obtain ⟨t,ht,hu⟩ := hf' (k x)
  exact (run x hx t ht).mono (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ W x by have := hw x hx; omega)) hu)

theorem clique_fast
    (h : Fast cliqueBits IsCliqueYes CliqueInput.k (fun G => max 2 G.V) (fun G => G.k ≤ G.V)) :
    CliqueFast := by
  obtain ⟨M,f,hf,hlim,run⟩ := h
  obtain ⟨C,hC⟩ := exists_nat_ge ((2:ℝ)^f 0 + (2:ℝ)^f 1 + 1)
  refine ⟨M,C,f,hf,?_,?_⟩
  · intro ε hε
    obtain ⟨K,hK⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
    exact ⟨K+1,fun k hk => ((div_lt_iff₀ (by exact_mod_cast (show 0 < k by omega) : (0:ℝ) < k)).mp
      (hK k (by omega))).le⟩
  intro G hg
  refine ⟨_,(run G hg).mono ?_,decide_eq_true_iff.symm⟩
  have h₀ : 0 < (2:ℝ)^f 0 := by positivity
  have h₁ : 0 < (2:ℝ)^f 1 := by positivity
  dsimp only
  by_cases hv : 2 ≤ G.V
  · rw [max_eq_right hv,max_eq_right (by exact_mod_cast (show 1 ≤ G.V by omega) :
      (1:ℝ) ≤ G.V)]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  · rw [max_eq_left (by omega : G.V ≤ 2),Nat.cast_ofNat,
      max_eq_left (by exact_mod_cast (show G.V ≤ 1 by omega) : (G.V:ℝ) ≤ 1),
      Real.one_rpow,mul_one]
    rcases show G.k = 0 ∨ G.k = 1 by omega with hk | hk <;> rw [hk] <;> linarith

end SantaClaus.Trial
