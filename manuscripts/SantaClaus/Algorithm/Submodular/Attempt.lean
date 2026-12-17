import SantaClaus.Algorithm.Submodular.Decomposition
import SantaClaus.Algorithm.Submodular.Layout

/-! A tested cut or a rational next-step distribution. -/
noncomputable section
open scoped Classical
namespace SantaClaus.Submodular

abbrev PathIndex {s : SMExchangeInput} {t : SMFlow s} (D : PathData t) (u : FlowHistory s) :=
  Fin (D.paths u).length

def gain {s : SMExchangeInput} (S : Finset (Good s)) (p : LocalPath s) : ℚ :=
  (s.valuation p.trail.1).marginal S p.first

def attemptProbability {s : SMExchangeInput} (S : Finset (Good s)) (p : LocalPath s) : ℚ :=
  if 0 < gain S p then
    p.mass / (16 * (s.projection.I.m : ℚ)) * min 1 (p.budget / gain S p)
  else 0

-- uses: SMValuation.marginal_nonneg
theorem attemptProbability_bounds {s : SMExchangeInput} (hm : 0 < s.projection.I.m)
    (S : Finset (Good s)) (p : LocalPath s) (hp : 0 ≤ p.mass) (hc : 0 ≤ p.budget) :
    0 ≤ attemptProbability S p ∧
      attemptProbability S p ≤ p.mass / (16 * (s.projection.I.m : ℚ)) ∧
      attemptProbability S p * gain S p =
        p.mass / (16 * (s.projection.I.m : ℚ)) * min p.budget (gain S p) := by
  have hb : 0 ≤ p.mass / (16 * (s.projection.I.m : ℚ)) := by positivity
  by_cases h : 0 < gain S p
  · rw [attemptProbability, ite_eq_left h]
    refine ⟨mul_nonneg hb (le_min zero_le_one (div_nonneg hc h.le)),?_,?_⟩
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left (1 : ℚ) _) hb
    · rw [mul_assoc, min_mul_of_nonneg _ _ h.le, one_mul, div_mul_cancel₀ _ h.ne', min_comm]
  · have hgain : gain S p = 0 :=
      le_antisymm (le_of_not_gt h) ((s.valuation p.trail.1).marginal_nonneg S p.first)
    simp [attemptProbability, hgain, min_eq_right hc, hb]

theorem attemptProbability_fresh {s : SMExchangeInput} (S : Finset (Good s)) (p : LocalPath s)
    (h : 0 < attemptProbability S p) : p.first ∉ S := by
  intro hp
  have hz : gain S p = 0 := by
    simp [gain, SMValuation.marginal, Finset.insert_eq_of_mem hp]
  simp [attemptProbability, hz] at h

def attemptCut {s : SMExchangeInput} (t : SMFlow s) (u : FlowNode s) (i : Agent s)
    (hi : u.val.head? = some i) (S : Finset (Good s)) (hS : S ⊆ s.small i) : CutId s :=
  ⟨u,i,hi,S,(s.small i).filter (fun g => firstFlow t u.val g *
      up s.projection.I.m ((s.valuation i).marginal S g) ≤ t.budget u.val g),
    hS,Finset.filter_subset _ _⟩

private theorem cutLowerBound {s : SMExchangeInput} {t : SMFlow s}
    (he : Explicit t) (hm : 0 < s.projection.I.m) (u : FlowNode s) (i : Agent s)
    (hi : u.val.head? = some i) (hx : 0 < (t.flow u.val).mass)
    (S : Finset (Good s)) (hS : S ⊆ s.small i) (hv : s.valuation i S < sigma)
    (hc : Cut t (attemptCut t u i hi S hS)) :
    (t.flow u.val).mass / 4 ≤
      ∑ g, min (t.budget u.val g) (firstFlow t u.val g * (s.valuation i).marginal S g) := by
  let x := (t.flow u.val).mass
  let m := s.projection.I.m
  let d : Good s → ℚ := fun g => (s.valuation i).marginal S g
  let y : Good s → ℚ := firstFlow t u.val
  let c : Good s → ℚ := t.budget u.val
  let err : ℚ := 1 / (64 * (m : ℚ))
  let J := (s.small i).filter (fun g => y g * up m (d g) ≤ c g)
  have hcut := hc
  change x / 2 ≤ x * up m (s.valuation i S) +
    (∑ g ∈ J, y g * up m (d g)) + ∑ g ∈ s.small i \ J, c g at hcut
  have hu : u.val.length ≤ s.projection.h := u.property
  have hy (g : Good s) : 0 ≤ y g :=
    Finset.sum_nonneg fun j _ => ((he.localFlow u.val hu).2.1 j g).1
  have hround : (∑ g ∈ J, y g * up m (d g)) + ∑ g ∈ s.small i \ J, c g =
      ∑ g ∈ s.small i, min (c g) (y g * up m (d g)) := by
    have hsub : J ⊆ s.small i := Finset.filter_subset _ _
    have hdiff := Finset.sum_sdiff (f := fun g => min (c g) (y g * up m (d g))) hsub
    rw [← hdiff, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro g hg
      obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp hg
      exact (min_eq_left (le_of_not_ge fun h => hn (Finset.mem_filter.mpr ⟨hs,h⟩))).symm
    · apply Finset.sum_congr rfl
      intro g hg
      exact (min_eq_right (Finset.mem_filter.mp hg).2).symm
  rw [add_assoc, hround] at hcut
  have herr : 0 ≤ err := by positivity
  have hloss (g : Good s) :
      min (c g) (y g * up m (d g)) ≤ min (c g) (y g * d g) + y g * err := by
    by_cases hg : c g ≤ y g * d g
    · rw [min_eq_left hg]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg (hy g) herr))
    · rw [min_eq_right (le_of_not_ge hg), ← mul_add]
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (up_bounds hm (d g)).2.le (hy g))
  have hroundsum := Finset.sum_le_sum (s := s.small i) (fun g _ => hloss g)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hroundsum
  have hmass : (∑ g ∈ s.small i, y g) ≤ (m : ℚ) * x := calc
    (∑ g ∈ s.small i, y g) ≤ ∑ g, y g :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun g _ _ => hy g)
    _ ≤ ∑ _g : Good s, x := Finset.sum_le_sum fun g _ =>
      (firstFlow_le_load he u.val hu g).trans (he.load_le u.val hu g)
    _ = (m : ℚ) * x := by simp [m]
  have herr₁ : (m : ℚ) * err = 1 / 64 := by
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    dsimp [err]
    field_simp
  have herr₂ : err ≤ 1 / 64 := by
    have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
    calc
      err = (1 : ℚ) * err := (one_mul _).symm
      _ ≤ (m : ℚ) * err := mul_le_mul_of_nonneg_right hm' herr
      _ = _ := herr₁
  have hval : up m (s.valuation i S) ≤ sigma + 1 / 64 :=
    (up_bounds hm (s.valuation i S)).2.le.trans (add_le_add hv.le herr₂)
  have hr := mul_le_mul_of_nonneg_left hval hx.le
  have hme := mul_le_mul_of_nonneg_right hmass herr
  rw [mul_right_comm, herr₁] at hme
  have huniv : (∑ g ∈ s.small i, min (c g) (y g * d g)) ≤
      ∑ g, min (c g) (y g * d g) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun g _ _ =>
      le_min (he.budget_le u.val hu g).1
        (mul_nonneg (hy g) ((s.valuation i).marginal_nonneg S g))
  unfold sigma at hr
  linarith

theorem sumAtPositions {α : Type*} (ps : List α) (f : α → ℚ) :
    (∑ k, f (ps.get k)) = (ps.map f).sum := by
  have h := congrArg (fun l : List α => (l.map f).sum) (List.ofFn_get ps)
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using h

private theorem normalizedGain {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (he : Explicit t) (u : FlowNode s) (i : Agent s) (hi : u.val.head? = some i)
    (hx : 0 < (t.flow u.val).mass) (S : Finset (Good s)) :
    (∑ k : PathIndex D u.val, ((D.paths u.val).get k).mass *
      min ((D.paths u.val).get k).budget (gain S ((D.paths u.val).get k))) =
      (∑ g, min (t.budget u.val g) (firstFlow t u.val g * (s.valuation i).marginal S g)) /
        (t.flow u.val).mass := by
  let ps := D.paths u.val
  let y := firstFlow t u.val
  let a := t.budget u.val
  let x := (t.flow u.val).mass
  let d : Good s → ℚ := fun g => (s.valuation i).marginal S g
  let w : Good s → ℚ := fun g => min (a g / y g) (d g)
  have hn : u.val ≠ [] := by
    intro hz
    simp [hz] at hi
  change (∑ k, (ps.get k).mass * min (ps.get k).budget (gain S (ps.get k))) =
    (∑ g, min (a g) (y g * d g)) / x
  rw [sumAtPositions ps (fun p => p.mass * min p.budget (gain S p))]
  have hword : (ps.map fun p => p.mass * min p.budget (gain S p)).sum =
      (ps.map fun p => p.mass * w p.first).sum := by
    congr 1
    apply List.map_congr_left
    intro p hp
    have hi' := Option.some.inj ((D.labels u.val p hp).symm.trans hi)
    simp only [gain, hi', D.budget_eq u.val p hp]
    rfl
  rw [hword, sumByFirst ps w, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro g _
  rw [D.first_exact u.val hn u.property hx g]
  change y g / x * min (a g / y g) (d g) = min (a g) (y g * d g) / x
  have hy : 0 ≤ y g :=
    Finset.sum_nonneg fun j _ => ((he.localFlow u.val u.property).2.1 j g).1
  rw [div_mul_eq_mul_div, mul_min_of_nonneg _ _ hy]
  by_cases hg : y g = 0
  · have hb := he.budget_le u.val u.property g
    change 0 ≤ a g ∧ a g ≤ s.delta * y g at hb
    rw [hg, mul_zero] at hb
    simp [hg, le_antisymm hb.2 hb.1]
  · rw [mul_div_cancel₀ _ hg]

structure AttemptLaw {s : SMExchangeInput} {t : SMFlow s}
    (D : PathData t) (u : FlowHistory s) (S : Finset (Good s)) where
  probability : Option (PathIndex D u) → ℚ
  nonnegative : ∀ k, 0 ≤ probability k
  total : ∑ k, probability k = 1
  exact : ∀ k : PathIndex D u, probability (some k) = attemptProbability S ((D.paths u).get k)
  path_le : ∀ k : PathIndex D u, probability (some k) ≤
    ((D.paths u).get k).mass / (16 * (s.projection.I.m : ℚ))
  charge_le : ∀ k : PathIndex D u,
    probability (some k) * gain S ((D.paths u).get k) ≤
      ((D.paths u).get k).mass * ((D.paths u).get k).budget / (16 * (s.projection.I.m : ℚ))
  mean_gain : 1 / (64 * (s.projection.I.m : ℚ)) ≤
    ∑ k : PathIndex D u, probability (some k) * gain S ((D.paths u).get k)
  fresh : ∀ k : PathIndex D u, 0 < probability (some k) → ((D.paths u).get k).first ∉ S

theorem attemptLaw_of_cut {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (he : Explicit t) (hm : 0 < s.projection.I.m) (u : FlowNode s) (i : Agent s)
    (hi : u.val.head? = some i) (hx : 0 < (t.flow u.val).mass)
    (S : Finset (Good s)) (hS : S ⊆ s.small i) (hv : s.valuation i S < sigma)
    (hc : Cut t (attemptCut t u i hi S hS)) : Nonempty (AttemptLaw D u.val S) := by
  let ps := D.paths u.val
  let m : ℚ := s.projection.I.m
  let c : ℚ := 16 * m
  let P : PathIndex D u.val → ℚ := fun k => attemptProbability S (ps.get k)
  have hm' : 0 < m := by dsimp [m]; exact_mod_cast hm
  have hc' : 0 < c := by dsimp [c]; positivity
  have hmass (k : PathIndex D u.val) : 0 ≤ (ps.get k).mass :=
    (D.positive u.val _ (ps.get_mem k)).1.le
  have hbudget (k : PathIndex D u.val) : 0 ≤ (ps.get k).budget :=
    (D.budget_bound u.val _ (ps.get_mem k)).1
  have hbounds (k : PathIndex D u.val) :=
    attemptProbability_bounds hm S (ps.get k) (hmass k) (hbudget k)
  have htotal : (∑ k, P k) ≤ 1 := calc
    (∑ k, P k) ≤ ∑ k, (ps.get k).mass / c :=
      Finset.sum_le_sum fun k _ => (hbounds k).2.1
    _ = ((ps.map LocalPath.mass).sum) / c := by
      rw [← Finset.sum_div, sumAtPositions ps LocalPath.mass]
    _ ≤ 1 := (div_le_one₀ hc').mpr ((D.mass_total u.val).trans (by dsimp [c]; linarith))
  let prob : Option (PathIndex D u.val) → ℚ :=
    fun p => p.elim (1 - ∑ k, P k) P
  refine ⟨{
    probability := prob
    nonnegative := ?_
    total := ?_
    exact := fun _ => rfl
    path_le := fun k => (hbounds k).2.1
    charge_le := ?_
    mean_gain := ?_
    fresh := fun k hk => attemptProbability_fresh S (ps.get k) hk }⟩
  · rintro (_ | k)
    · exact sub_nonneg.mpr htotal
    · exact (hbounds k).1
  · rw [Fintype.sum_option]
    change (1 - ∑ k, P k) + (∑ k, P k) = 1
    exact sub_add_cancel _ _
  · intro k
    change P k * gain S (ps.get k) ≤ (ps.get k).mass * (ps.get k).budget / c
    rw [(hbounds k).2.2, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (div_nonneg (hmass k) hc'.le)
  · let M := ∑ k : PathIndex D u.val,
      (ps.get k).mass * min (ps.get k).budget (gain S (ps.get k))
    have hmean : 1 / 4 ≤ M := by
      change 1 / 4 ≤ ∑ k : PathIndex D u.val,
        ((D.paths u.val).get k).mass *
          min ((D.paths u.val).get k).budget (gain S ((D.paths u.val).get k))
      rw [normalizedGain D he u i hi hx S]
      apply (le_div_iff₀ hx).mpr
      have h := cutLowerBound he hm u i hi hx S hS hv hc
      linarith
    change 1 / (64 * m) ≤ ∑ k, P k * gain S (ps.get k)
    calc
      1 / (64 * m) = (1 / 4) / c := by
        have hne : m ≠ 0 := hm'.ne'
        dsimp [c]
        field_simp
        ring
      _ ≤ M / c := div_le_div_of_nonneg_right hmean hc'.le
      _ = ∑ k, P k * gain S (ps.get k) := by
        rw [show M = ∑ k : PathIndex D u.val,
          (ps.get k).mass * min (ps.get k).budget (gain S (ps.get k)) from rfl,
          Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ => (div_mul_eq_mul_div _ _ _).symm.trans
          (hbounds k).2.2.symm

-- uses: queryMarginals normalizedPaths
theorem oneAttempt {s : SMExchangeInput} {t : SMFlow s} (D : PathData t)
    (he : Explicit t) (hm : 0 < s.projection.I.m) (u : FlowNode s) (i : Agent s)
    (hi : u.val.head? = some i) (hx : 0 < (t.flow u.val).mass)
    (S : Finset (Good s)) (hS : S ⊆ s.small i) (hv : s.valuation i S < sigma) :
    (∃ k : CutId s, k.node = u ∧ k.setOfGoods = S ∧ ¬ Cut t k) ∨
      Nonempty (AttemptLaw D u.val S) := by
  by_cases hc : Cut t (attemptCut t u i hi S hS)
  · exact Or.inr (attemptLaw_of_cut D he hm u i hi hx S hS hv hc)
  · exact Or.inl ⟨attemptCut t u i hi S hS,rfl,rfl,hc⟩

theorem AttemptLaw.blank_exact {s : SMExchangeInput} {t : SMFlow s} {D : PathData t}
    {u : FlowHistory s} {S : Finset (Good s)} (law : AttemptLaw D u S) :
    law.probability none = 1 - ∑ k : PathIndex D u, attemptProbability S ((D.paths u).get k) := by
  have h := law.total
  rw [Fintype.sum_option] at h
  simp only [law.exact] at h
  linarith

end SantaClaus.Submodular
