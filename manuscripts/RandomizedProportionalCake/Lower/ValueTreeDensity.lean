import FairDivision.Cake.Model
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases

/-!
Shared finite ternary value tree for the deterministic appendix. The balanced
positive bounded-density construction follows Farhadi–Hajiaghayi, Section 4.
Here the increment is parameterized by the desired density threshold.
-/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.ValueTree

open FairDivision.Cake

open Set
open scoped BigOperators

abbrev Child := Fin 3
abbrev Path := List Child

/-- Only choices at paths shorter than the depth affect the tree. -/
abbrev Selector := Path → Child

structure Parameters where
  depth : ℕ
  C : ℝ
  one_le_C : 1 ≤ C
  four_C_le_depth : 4 * C ≤ (depth : ℝ)

def Parameters.beta (P : Parameters) : ℝ := 1 + P.C / P.depth

def Parameters.light (P : Parameters) : ℝ := 1 - P.C / (2 * (P.depth : ℝ))

def Parameters.Critical (P : Parameters) (density : ℝ) : Prop := 2 < P.beta * density

def Parameters.multiplier (P : Parameters) (density : ℝ) (heavy child : Child) : ℝ :=
  if 2 < P.beta * density then 1 else if child = heavy then P.beta else P.light

def Parameters.fraction (P : Parameters) (density : ℝ) (heavy child : Child) : ℝ :=
  P.multiplier density heavy child / 3

def width (p : Path) : ℝ := 1 / (3 : ℝ) ^ p.length

def index (p : Path) : ℕ := p.foldl (fun k c => 3 * k + c.val) 0

def left (p : Path) : ℝ := index p * width p

def right (p : Path) : ℝ := left p + width p

def physicalCell (p : Path) : Set Point := {x | left p ≤ x.val ∧ x.val ≤ right p}

/-- Fold the path from the root, carrying the density and the left mass rank. -/
def nodeData (P : Parameters) (T : Selector) (p : Path) : Path × ℝ × ℝ :=
  p.foldl (fun s c =>
    let parent := s.1
    let d := s.2.1
    let offset := ∑ b : Child, if b < c then P.fraction d (T parent) b else 0
    (parent ++ [c], d * P.multiplier d (T parent) c, s.2.2 + d * width parent * offset))
    ([], 1, 0)

def density (P : Parameters) (T : Selector) (p : Path) : ℝ := (nodeData P T p).2.1

def massLeft (P : Parameters) (T : Selector) (p : Path) : ℝ := (nodeData P T p).2.2

def massRight (P : Parameters) (T : Selector) (p : Path) : ℝ :=
  massLeft P T p + density P T p * width p

def massCell (P : Parameters) (T : Selector) (p : Path) : Set Point :=
  {y | massLeft P T p ≤ y.val ∧ y.val ≤ massRight P T p}

def heavyCount (T : Selector) (p : Path) : ℕ :=
  ((List.range p.length).filter (fun j => p[j]? == some (T (p.take j)))).length

@[simp] theorem width_nil : width [] = 1 := by simp [width]

@[simp] theorem left_nil : left [] = 0 := by simp [left, index]

@[simp] theorem right_nil : right [] = 1 := by simp [right]

theorem width_pos (p : Path) : 0 < width p := by unfold width; positivity

theorem width_child (p : Path) (c : Child) : width (p ++ [c]) = width p / 3 := by
  simp [width, pow_succ, div_eq_mul_inv, mul_comm]

private theorem index_child (p : Path) (c : Child) :
    index (p ++ [c]) = 3 * index p + c.val := by simp [index, List.foldl_append]

theorem physical_child (p : Path) (c : Child) :
    left (p ++ [c]) = left p + c.val * (width p / 3) ∧
      right (p ++ [c]) = left p + (c.val + 1) * (width p / 3) := by
  have hl : left (p ++ [c]) = left p + c.val * (width p / 3) := by
    simp only [left, index_child, width_child, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  refine ⟨hl, ?_⟩
  rw [right, hl, width_child]
  ring

theorem physical_child_bounds (p : Path) (c : Child) :
    left p ≤ left (p ++ [c]) ∧ right (p ++ [c]) ≤ right p := by
  obtain ⟨hl, hr⟩ := physical_child p c
  have hc : ((c.val : ℝ) + 1) ≤ 3 := by exact_mod_cast (show c.val + 1 ≤ 3 by omega)
  have hp := (width_pos p).le
  refine ⟨?_, ?_⟩
  · rw [hl]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg c.val) (div_nonneg hp (by norm_num)))
  · rw [hr, right]
    have h := mul_le_mul_of_nonneg_right hc (div_nonneg hp (by norm_num : (0 : ℝ) ≤ 3))
    linarith only [h]

theorem physical_children_cover (p : Path) {x : Point} (hx : x ∈ physicalCell p) :
    ∃ c : Child, x ∈ physicalCell (p ++ [c]) := by
  have hL : left p ≤ x.val := hx.1
  have hR : x.val ≤ left p + width p := hx.2
  by_cases h₀ : x.val ≤ left p + width p / 3
  · refine ⟨0, ?_⟩
    change left (p ++ [0]) ≤ x.val ∧ x.val ≤ right (p ++ [0])
    rw [(physical_child p 0).1, (physical_child p 0).2]
    norm_num
    exact ⟨hL, h₀⟩
  by_cases h₁ : x.val ≤ left p + 2 * (width p / 3)
  · refine ⟨1, ?_⟩
    change left (p ++ [1]) ≤ x.val ∧ x.val ≤ right (p ++ [1])
    rw [(physical_child p 1).1, (physical_child p 1).2]
    norm_num
    exact ⟨(le_of_not_ge h₀), h₁⟩
  · refine ⟨2, ?_⟩
    change left (p ++ [2]) ≤ x.val ∧ x.val ≤ right (p ++ [2])
    rw [(physical_child p 2).1, (physical_child p 2).2]
    norm_num
    exact ⟨le_of_not_ge h₁, by linarith only [hR]⟩

/-- Each generation is the equal-width ternary grid, including its junctions. -/
theorem gridGeometry :
    (∀ p, 0 ≤ left p ∧ left p < right p ∧ right p ≤ 1) ∧
    (∀ p (c : Child), left (p ++ [c]) = left p + c.val * (width p / 3) ∧
      right (p ++ [c]) = left p + (c.val + 1) * (width p / 3)) ∧
    ∀ (d : ℕ) (x : Point), ∃ p : Path, p.length = d ∧ x ∈ physicalCell p := by
  refine ⟨?_, physical_child, ?_⟩
  · intro p
    induction p using List.reverseRecOn with
    | nil => norm_num
    | append_singleton p c ih =>
      obtain ⟨hl, hr⟩ := physical_child_bounds p c
      refine ⟨ih.1.trans hl, ?_, hr.trans ih.2.2⟩
      exact lt_add_of_pos_right _ (width_pos _)
  · intro d x
    induction d with
    | zero =>
      refine ⟨[], rfl, ?_⟩
      change left [] ≤ x.val ∧ x.val ≤ right []
      rw [left_nil, right_nil]
      exact x.property
    | succ d ih =>
      obtain ⟨p, hlen, hp⟩ := ih
      obtain ⟨c, hc⟩ := physical_children_cover p hp
      exact ⟨p ++ [c], by simp [hlen], hc⟩

private theorem depth_pos (P : Parameters) : (0 : ℝ) < P.depth := by
  linarith [P.one_le_C, P.four_C_le_depth]

private theorem ratio_pos (P : Parameters) : 0 < P.C / (P.depth : ℝ) :=
  div_pos (by linarith [P.one_le_C]) (depth_pos P)

private theorem ratio_le (P : Parameters) : P.C / (P.depth : ℝ) ≤ 1 / 4 :=
  (div_le_iff₀ (depth_pos P)).mpr (by linarith [P.four_C_le_depth])

private theorem light_eq (P : Parameters) : P.light = 1 - (P.C / (P.depth : ℝ)) / 2 := by
  unfold Parameters.light
  field_simp [(depth_pos P).ne']

private theorem beta_le (P : Parameters) : P.beta ≤ 5 / 4 := by
  unfold Parameters.beta
  linarith [ratio_le P]

private theorem light_pos (P : Parameters) : 0 < P.light := by
  rw [light_eq]
  linarith [ratio_le P]

private theorem beta_pos (P : Parameters) : 0 < P.beta := by
  unfold Parameters.beta
  linarith [ratio_pos P]

private theorem light_le_one (P : Parameters) : P.light ≤ 1 := by
  rw [light_eq]
  linarith [ratio_pos P]

private theorem beta_two_light (P : Parameters) : P.beta + 2 * P.light = 3 := by
  rw [Parameters.beta, light_eq]
  ring

/-- All children receive positive fractions, each at most one half. -/
theorem fractions (P : Parameters) (d : ℝ) (h : Child) :
    (∀ c, 0 < P.fraction d h c ∧ P.fraction d h c ≤ 1 / 2) ∧
    (∑ c : Child, P.fraction d h c) = 1 := by
  by_cases hcrit : 2 < P.beta * d
  · constructor
    · intro c
      norm_num [Parameters.fraction, Parameters.multiplier, hcrit]
    · norm_num [Fin.sum_univ_three, Parameters.fraction, Parameters.multiplier, hcrit]
  · constructor
    · intro c
      by_cases hc : c = h
      · simp only [Parameters.fraction, Parameters.multiplier, ite_eq_right hcrit, ite_eq_left hc]
        exact ⟨by linarith [beta_pos P], by linarith [beta_le P]⟩
      · simp only [Parameters.fraction, Parameters.multiplier, ite_eq_right hcrit, ite_eq_right hc]
        exact ⟨by linarith [light_pos P], by linarith [light_le_one P]⟩
    · fin_cases h <;>
        simp [Fin.sum_univ_three, Parameters.fraction, Parameters.multiplier, hcrit] <;>
        linarith only [beta_two_light P]

private theorem nodeData_path (P : Parameters) (T : Selector) (p : Path) :
    (nodeData P T p).1 = p := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p c ih =>
    rw [nodeData, List.foldl_append]
    change (nodeData P T p).1 ++ [c] = p ++ [c]
    rw [ih]

private theorem sum_le_eq_lt_add (f : Child → ℝ) (c : Child) :
    (∑ b : Child, if b ≤ c then f b else 0) = (∑ b : Child, if b < c then f b else 0) + f c := by
  classical
  have hs : (∑ b : Child, if b = c then f b else 0) = f c := by simp
  rw [← hs, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rcases lt_trichotomy b c with hb | rfl | hb
  · simp [hb.le, hb, hb.ne]
  · simp
  · simp [hb.not_ge, hb.not_gt, hb.ne.symm]

theorem childCharts (P : Parameters) (T : Selector) (p : Path) (c : Child) :
    let d := density P T p
    let mass := d * width p
    let a := massLeft P T p
    density P T (p ++ [c]) = d * P.multiplier d (T p) c ∧
      massLeft P T (p ++ [c]) =
        a + mass * (∑ b : Child, if b < c then P.fraction d (T p) b else 0) ∧
      massRight P T (p ++ [c]) =
        a + mass * (∑ b : Child, if b ≤ c then P.fraction d (T p) b else 0) := by
  dsimp only
  have hd : density P T (p ++ [c]) = density P T p * P.multiplier (density P T p) (T p) c := by
    unfold density
    rw [nodeData, List.foldl_append]
    change (nodeData P T p).2.1 * P.multiplier (nodeData P T p).2.1 (T (nodeData P T p).1) c = _
    rw [nodeData_path]
  have hm : massLeft P T (p ++ [c]) = massLeft P T p + density P T p * width p *
      (∑ b : Child, if b < c then P.fraction (density P T p) (T p) b else 0) := by
    unfold massLeft
    rw [nodeData, List.foldl_append]
    change (nodeData P T p).2.2 + (nodeData P T p).2.1 * width (nodeData P T p).1 *
      (∑ b : Child, if b < c then P.fraction (nodeData P T p).2.1 (T (nodeData P T p).1) b else 0) = _
    rw [nodeData_path]
    rfl
  refine ⟨hd, hm, ?_⟩
  rw [massRight, hm, hd, width_child, sum_le_eq_lt_add, Parameters.fraction]
  ring

theorem treeBounds (P : Parameters) (T : Selector) (p : Path) :
    0 < density P T p ∧ density P T p ≤ 2 ∧
    0 ≤ massLeft P T p ∧ massLeft P T p < massRight P T p ∧ massRight P T p ≤ 1 := by
  induction p using List.reverseRecOn with
  | nil => norm_num [density, massLeft, massRight, nodeData]
  | append_singleton p c ih =>
    obtain ⟨hpos, hcap, hleft, _, hright⟩ := ih
    obtain ⟨hd, hl, hr⟩ := childCharts P T p c
    obtain ⟨hfrac, hsum⟩ := fractions P (density P T p) (T p)
    have hmul : 0 < P.multiplier (density P T p) (T p) c := by
      have h := (hfrac c).1
      unfold Parameters.fraction at h
      linarith only [h]
    have hcpos := hd ▸ mul_pos hpos hmul
    have hccap : density P T (p ++ [c]) ≤ 2 := by
      rw [hd, Parameters.multiplier]
      split
      · simpa using hcap
      · rename_i hcrit
        split
        · rw [mul_comm]
          exact le_of_not_gt hcrit
        · exact (mul_le_of_le_one_right hpos.le (light_le_one P)).trans hcap
    have hMass : 0 ≤ density P T p * width p := mul_nonneg hpos.le (width_pos p).le
    have hprefix₁ : 0 ≤ ∑ b : Child, if b < c then P.fraction (density P T p) (T p) b else 0 :=
      Finset.sum_nonneg fun b _ => by split <;> simp [(hfrac b).1.le]
    have hprefix₂ : (∑ b : Child, if b ≤ c then P.fraction (density P T p) (T p) b else 0) ≤ 1 := by
      rw [← hsum]
      refine Finset.sum_le_sum fun b _ => ?_
      split <;> simp [(hfrac b).1.le]
    refine ⟨hcpos, hccap, ?_, ?_, ?_⟩
    · rw [hl]
      exact add_nonneg hleft (mul_nonneg hMass hprefix₁)
    · unfold massRight
      exact lt_add_of_pos_right _ (mul_pos hcpos (width_pos _))
    · rw [hr]
      have hm := mul_le_mul_of_nonneg_left hprefix₂ hMass
      unfold massRight at hright
      linarith only [hm, hright]

private theorem heavyCount_child (T : Selector) (p : Path) (c : Child) :
    heavyCount T (p ++ [c]) = heavyCount T p + if c = T p then 1 else 0 := by
  have hfilter := List.filter_congr (l := List.range p.length)
    (p := fun j => (p ++ [c])[j]? == some (T ((p ++ [c]).take j)))
    (q := fun j => p[j]? == some (T (p.take j))) (fun j hj => by
      have h := List.mem_range.mp hj
      rw [List.getElem?_append_left h, List.take_append_of_le_length h.le])
  unfold heavyCount
  rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
    List.length_append, hfilter]
  have hget : (p ++ [c])[p.length]? = some c := by
    rw [List.getElem?_append_right (le_refl p.length), Nat.sub_self]
    rfl
  have htake : (p ++ [c]).take p.length = p := by
    rw [List.take_append_of_le_length (le_refl p.length), List.take_length]
  simp only [List.filter_cons, hget, htake, List.filter_nil]
  by_cases h : c = T p <;> simp [h]

private theorem heavyCount_prefix (T : Selector) (p rest : Path) :
    heavyCount T p ≤ heavyCount T (p ++ rest) := by
  induction rest using List.reverseRecOn with
  | nil => simp
  | append_singleton rest c ih =>
    rw [← List.append_assoc, heavyCount_child]
    exact ih.trans (Nat.le_add_right _ _)

private theorem density_exp_bound (P : Parameters) (T : Selector) (p : Path) (penalty : ℝ)
    (hlight : P.light ≤ Real.exp (-penalty))
    (hcrit : ∀ q : Path, (∃ rest, q ++ rest = p) → P.Critical (density P T q) → penalty = 0) :
    density P T p ≤ Real.exp ((heavyCount T p : ℝ) * (P.C / (P.depth : ℝ)) -
      (p.length - (heavyCount T p : ℝ)) * penalty) := by
  induction p using List.reverseRecOn with
  | nil => simp [density, nodeData, heavyCount]
  | append_singleton p c ih =>
    have hparent (q : Path) (hq : ∃ rest, q ++ rest = p) (hc : P.Critical (density P T q)) :
        penalty = 0 := by
      obtain ⟨rest, hrest⟩ := hq
      exact hcrit q ⟨rest ++ [c], by rw [← List.append_assoc, hrest]⟩ hc
    have hb := ih hparent
    have hnonneg : 0 ≤ P.multiplier (density P T p) (T p) c := by
      have hf := ((fractions P (density P T p) (T p)).1 c).1
      unfold Parameters.fraction at hf
      linarith only [hf]
    let δ := P.C / (P.depth : ℝ)
    have hβ : P.beta ≤ Real.exp δ := by
      unfold Parameters.beta δ
      simpa only [add_comm] using Real.add_one_le_exp (P.C / (P.depth : ℝ))
    have hd := (childCharts P T p c).1
    change density P T (p ++ [c]) = _ at hd
    rw [hd, heavyCount_child, List.length_append, List.length_singleton]
    by_cases hc : c = T p
    · have hmul : P.multiplier (density P T p) (T p) c ≤ Real.exp δ := by
        rw [Parameters.multiplier]
        split
        · exact Real.one_le_exp (ratio_pos P).le
        · exact hβ
      rw [ite_eq_left hc, Nat.cast_add, Nat.cast_one]
      refine (mul_le_mul hb hmul hnonneg (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]
      congr 1
      unfold δ
      ring
    · have hmul : P.multiplier (density P T p) (T p) c ≤ Real.exp (-penalty) := by
        rw [Parameters.multiplier]
        split
        · rename_i h
          have he := hparent p ⟨[], List.append_nil _⟩ h
          simp [he]
        · exact hlight
      rw [ite_eq_right hc, Nat.add_zero, Nat.cast_add, Nat.cast_one]
      refine (mul_le_mul hb hmul hnonneg (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      ring

private theorem exp_sixteenth_le : Real.exp (1 / 16) ≤ 16 / 15 := by
  have hinv : (15 / 16 : ℝ) ≤ 1 / Real.exp (1 / 16) := by
    have he := Real.add_one_le_exp (-(1 / 16 : ℝ))
    rw [Real.exp_neg] at he
    rw [one_div]
    linarith only [he]
  have h := (le_div_iff₀ (Real.exp_pos _)).mp hinv
  linarith only [h]

/-- Few heavy steps keep every prefix noncritical and give a small leaf density. -/
theorem fewHeavyEdges (P : Parameters) (T : Selector) (p : Path)
    (hd : p.length = P.depth)
    (hh : (heavyCount T p : ℝ) ≤ (P.depth : ℝ) / (16 * P.C)) :
    (∀ q : Path, (∃ rest, q ++ rest = p) → ¬P.Critical (density P T q)) ∧
    density P T p ≤ Real.exp (1 / 16 - 15 * P.C / 32) := by
  let δ := P.C / (P.depth : ℝ)
  let k := heavyCount T p
  have hC : 0 < P.C := by linarith [P.one_le_C]
  have hprod : (k : ℝ) * (16 * P.C) ≤ P.depth :=
    (le_div_iff₀ (mul_pos (by norm_num) hC)).mp hh
  have hheavy : (k : ℝ) * δ ≤ 1 / 16 := by
    change (k : ℝ) * (P.C / (P.depth : ℝ)) ≤ 1 / 16
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (depth_pos P)).mpr
    linarith only [hprod]
  have hnonCritical (q : Path) (hq : ∃ rest, q ++ rest = p) : ¬P.Critical (density P T q) := by
    obtain ⟨rest, hrest⟩ := hq
    have hk : heavyCount T q ≤ k := by
      change heavyCount T q ≤ heavyCount T p
      rw [← hrest]
      exact heavyCount_prefix T q rest
    have hqexp : (heavyCount T q : ℝ) * δ ≤ 1 / 16 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (ratio_pos P).le).trans hheavy
    have hb := density_exp_bound P T q 0 (by simpa using light_le_one P) (by simp)
    have hqsmall : density P T q ≤ 16 / 15 := by
      simp only [mul_zero, sub_zero] at hb
      exact hb.trans ((Real.exp_le_exp.mpr hqexp).trans exp_sixteenth_le)
    change ¬2 < P.beta * density P T q
    exact not_lt_of_ge ((mul_le_mul (beta_le P) hqsmall (treeBounds P T q).1.le
      (by norm_num)).trans (by norm_num))
  refine ⟨hnonCritical, ?_⟩
  have hlight : P.light ≤ Real.exp (-(δ / 2)) := by
    rw [light_eq]
    simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(δ / 2))
  have hle := density_exp_bound P T p (δ / 2) hlight
    (fun q hq hc => (hnonCritical q hq hc).elim)
  have hk : (k : ℝ) ≤ (P.depth : ℝ) / 16 := by
    have haux := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr P.one_le_C)
    linarith only [hprod, haux]
  have hl : 15 * P.C / 32 ≤ (P.depth - (k : ℝ)) * (δ / 2) := by
    have hl := mul_le_mul_of_nonneg_right
      (show 15 * (P.depth : ℝ) / 16 ≤ (P.depth : ℝ) - (k : ℝ) by linarith only [hk])
      (show 0 ≤ δ / 2 by exact div_nonneg (ratio_pos P).le (by norm_num))
    have hes : 15 * (P.depth : ℝ) / 16 * (δ / 2) = 15 * P.C / 32 := by
      unfold δ
      field_simp [(depth_pos P).ne']
      ring
    rwa [hes] at hl
  refine hle.trans (Real.exp_le_exp.mpr ?_)
  rw [hd]
  change (k : ℝ) * δ - ((P.depth : ℝ) - (k : ℝ)) * (δ / 2) ≤ 1 / 16 - 15 * P.C / 32
  linarith only [hheavy, hl]

theorem smallDensityConstant (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 1 ≤ C ∧ Real.exp (1 / 16 - 15 * C / 32) < ρ / 4 := by
  let C := max 1 ((32 / 15 : ℝ) * (1 / 16 - Real.log (ρ / 4) + 1))
  refine ⟨C, le_max_left _ _, ?_⟩
  have hC : (32 / 15 : ℝ) * (1 / 16 - Real.log (ρ / 4) + 1) ≤ C := le_max_right _ _
  have h := (Real.exp_lt_exp).mpr (show 1 / 16 - 15 * C / 32 < Real.log (ρ / 4) by linarith only [hC])
  rwa [Real.exp_log (by positivity)] at h

end RandomizedProportionalCake.ValueTree
