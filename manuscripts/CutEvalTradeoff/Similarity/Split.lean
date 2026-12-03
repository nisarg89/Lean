import CutEvalTradeoff.Similarity.Repair
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-! Relative-accuracy search and the pure and mixed potential splits. -/

set_option autoImplicit false

noncomputable section

namespace CutEvalTradeoff.Similarity

open FairDivision.Cake Set
open CutEvalTradeoff.Upper
open scoped BigOperators

def gamma (K R : ℝ) : ℝ :=
  Real.log (K + 1) +
    if K = 1 then 0 else Real.log (1 + R) / (1 + max 0 (Real.log (1 / (K - 1))))

/-- A scalar search receives a function value only after requesting its coordinate. -/
inductive ScalarSearch where
  | done (point : ℝ)
  | sample (point : ℝ) (next : ℝ → ScalarSearch)

def ScalarSearch.run (g : ℝ → ℝ) : ScalarSearch → ℝ × List ℝ
  | .done z => (z, [])
  | .sample z next =>
    let result := (next (g z)).run g
    (result.1, z :: result.2)

private def HasSecants (g : ℝ → ℝ) (K V : ℝ) : Prop :=
  ∀ z ∈ Icc 0 V, ∀ w ∈ Icc 0 V, z ≤ w →
    (w - z) / K ≤ g w - g z ∧ g w - g z ≤ K * (w - z)

private theorem left_of_nonnegative {g : ℝ → ℝ} {K V root z : ℝ} (hK : 0 < K)
    (hg : HasSecants g K V) (hr : root ∈ Icc 0 V) (hr0 : g root = 0)
    (hz : z ∈ Icc 0 V) (hy : 0 ≤ g z) : root ≤ z := by
  by_contra! h
  have hpos : 0 < (root - z) / K := by positivity
  have := (hg z hz root hr h.le).1
  linarith

private theorem right_of_nonpositive {g : ℝ → ℝ} {K V root z : ℝ} (hK : 0 < K)
    (hg : HasSecants g K V) (hr : root ∈ Icc 0 V) (hr0 : g root = 0)
    (hz : z ∈ Icc 0 V) (hy : g z ≤ 0) : z ≤ root := by
  by_contra! h
  have hpos : 0 < (z - root) / K := by positivity
  have := (hg root hr z hz h.le).1
  linarith

private theorem root_mem_bracket {g : ℝ → ℝ} {K V root z : ℝ} (hK : 0 < K)
    (hg : HasSecants g K V) (hr : root ∈ Icc 0 V) (hr0 : g root = 0)
    (hz : z ∈ Icc 0 V) :
    root ∈ uIcc (z - K * g z) (z - g z / K) := by
  rcases le_total root z with h | h
  · have ⟨lower, upper⟩ := hg root hr z hz h
    rw [hr0, sub_zero] at lower upper
    have lower' := (div_le_iff₀ hK).1 lower
    have upper' := (div_le_iff₀ hK).2 (by linarith : g z ≤ (z - root) * K)
    exact mem_uIcc_of_le (by linarith) (by linarith)
  · have ⟨lower, upper⟩ := hg z hz root hr h
    rw [hr0, zero_sub] at lower upper
    have lower' := (div_le_iff₀ hK).1 lower
    have upper' := (div_le_iff₀ hK).2 (by linarith : -g z ≤ (root - z) * K)
    exact mem_uIcc_of_ge (by rw [neg_div] at upper'; linarith) (by linarith)

private theorem bracket_direction {K z y w : ℝ} (hK : 1 ≤ K) (hy : y ≠ 0)
    (hw : w ∈ uIcc (z - K * y) (z - y / K)) :
    (w - z) * y < 0 ∧ |y| / K ≤ |w - z| := by
  have hK₀ : 0 < K := by linarith
  have fact : 1 ≤ K * K := by nlinarith
  rcases lt_or_gt_of_ne hy with neg | pos
  · have leftLE : z - y / K ≤ z - K * y := by
      have h := mul_le_mul_of_nonpos_right fact neg.le
      have h := (le_div_iff₀ hK₀).2 (by nlinarith only [h] : K * y * K ≤ y)
      linarith
    rw [uIcc_of_ge leftLE] at hw
    have : 0 < -y / K := div_pos (neg_pos.mpr neg) hK₀
    have direction : 0 < w - z := by rw [neg_div] at this; linarith [hw.1]
    refine ⟨mul_neg_of_pos_of_neg direction neg, ?_⟩
    rw [abs_of_neg neg, abs_of_pos direction, neg_div]
    linarith [hw.1]
  · have leftLE : z - K * y ≤ z - y / K := by
      have h := mul_le_mul_of_nonneg_right fact pos.le
      have h := (div_le_iff₀ hK₀).2 (by nlinarith only [h] : y ≤ K * y * K)
      linarith
    rw [uIcc_of_le leftLE] at hw
    have : 0 < y / K := by positivity
    have direction : w - z < 0 := by linarith [hw.2]
    refine ⟨mul_neg_of_neg_of_pos direction pos, ?_⟩
    rw [abs_of_pos pos, abs_of_neg direction]
    linarith [hw.2]

private abbrev Bracket := ℝ × ℝ

private def Bracket.center (b : Bracket) : ℝ := (b.1 + b.2) / 2
private abbrev Bracket.points (b : Bracket) : Set ℝ := Icc b.1 b.2
private def Bracket.width (b : Bracket) : ℝ := b.2 - b.1

private def Bracket.constrain (b : Bracket) (K z y : ℝ) : Bracket :=
  (max b.1 (min (z - K * y) (z - y / K)),
    min b.2 (max (z - K * y) (z - y / K)))

private theorem constrain_points (b : Bracket) (K z y : ℝ) :
    (b.constrain K z y).points = b.points ∩ uIcc (z - K * y) (z - y / K) := by
  ext x
  simp only [Bracket.constrain, mem_Icc, mem_inter_iff, uIcc, sup_le_iff, le_inf_iff]
  tauto

private theorem constrain_width {b : Bracket} {K z y : ℝ} (hK : 1 ≤ K) :
    (b.constrain K z y).width ≤ (K - 1/K) * |y| := by
  let a := z - K*y
  let c := z - y/K
  have left : min a c ≤ (b.constrain K z y).1 := le_max_right _ _
  have right : (b.constrain K z y).2 ≤ max a c := min_le_right _ _
  have base : max a c - min a c = |a - c| := by
    simpa [abs_sub_comm] using max_sub_min_eq_abs a c
  have gap : a - c = -(K - 1 / K) * y := by
    dsimp [a, c]
    ring
  have nonneg : 0 ≤ K - 1 / K := by
    have pos : 0 < K := by linarith
    have inv : 1 / K ≤ K := by
      apply (div_le_iff₀ pos).2
      nlinarith
    linarith
  rw [gap, abs_mul, abs_neg, abs_of_nonneg nonneg] at base
  change (b.constrain K z y).2 - (b.constrain K z y).1 ≤ _
  linarith

private theorem constrain_width_le (b : Bracket) (K z y : ℝ) :
    (b.constrain K z y).width ≤ b.width :=
  sub_le_sub (min_le_left _ _) (le_max_left _ _)

private def Bracket.step (b : Bracket) (K value : ℝ) : Bracket :=
  let half : Bracket := if 0 ≤ value then (b.1, b.center) else (b.center, b.2)
  half.constrain K b.center value

private def contraction (K : ℝ) : ℝ := min (1/2) ((K^2 - 1)/2)

private theorem center_residual {g : ℝ → ℝ} {V K root : ℝ} {b : Bracket}
    (hK : 0 < K) (hg : HasSecants g K V)
    (hb : b.points ⊆ Icc 0 V) (hr : root ∈ b.points) (hr0 : g root = 0) :
    |g b.center| ≤ K * (b.width / 2) := by
  have ordered := hr.1.trans hr.2
  have midpoint : b.center ∈ b.points := by
    change b.1 ≤ (b.1 + b.2) / 2 ∧ (b.1 + b.2) / 2 ≤ b.2
    constructor <;> linarith
  have dist : |b.center - root| ≤ b.width / 2 := by
    rw [abs_le]
    dsimp [Bracket.width, Bracket.center]
    constructor <;> linarith [hr.1, hr.2]
  rcases le_total root b.center with h | h
  · have upper := (hg root (hb hr) b.center (hb midpoint) h).2
    have lower := (hg root (hb hr) b.center (hb midpoint) h).1
    have : 0 ≤ (b.center - root) / K := div_nonneg (sub_nonneg.mpr h) hK.le
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at dist
    rw [abs_of_nonneg (by linarith : 0 ≤ g b.center)]
    exact (by linarith : g b.center ≤ K * (b.center - root)).trans
      (mul_le_mul_of_nonneg_left dist hK.le)
  · have upper := (hg b.center (hb midpoint) root (hb hr) h).2
    have lower := (hg b.center (hb midpoint) root (hb hr) h).1
    have : 0 ≤ (root - b.center) / K := div_nonneg (sub_nonneg.mpr h) hK.le
    rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] at dist
    rw [abs_of_nonpos (by linarith : g b.center ≤ 0)]
    exact (by linarith : -g b.center ≤ K * (root - b.center)).trans
      (mul_le_mul_of_nonneg_left dist hK.le)

private theorem bracket_step {g : ℝ → ℝ} {V K root : ℝ} {b : Bracket}
    (hK : 1 ≤ K) (hg : HasSecants g K V)
    (hb : b.points ⊆ Icc 0 V) (hr : root ∈ b.points) (hr0 : g root = 0) :
    let z := b.center
    let next := b.step K (g z)
    root ∈ next.points ∧ next.points ⊆ b.points ∧ next.width ≤ contraction K * b.width := by
  dsimp only
  have hK₀ : 0 < K := by linarith
  have ordered := hr.1.trans hr.2
  have midpoint : b.center ∈ b.points := by
    change b.1 ≤ (b.1 + b.2) / 2 ∧ (b.1 + b.2) / 2 ≤ b.2
    constructor <;> linarith
  have bracket := root_mem_bracket hK₀ hg (hb hr) hr0 (hb midpoint)
  have val := center_residual hK₀ hg hb hr hr0
  have product : (K - 1 / K) * (K * (b.width / 2)) =
      ((K^2 - 1) / 2) * b.width := by field_simp
  have distBound : (K - 1/K) * |g b.center| ≤ ((K^2-1)/2) * b.width := by
    rw [← product]
    apply mul_le_mul_of_nonneg_left val
    have : 1 / K ≤ K := (div_le_iff₀ hK₀).2 (by nlinarith)
    linarith
  unfold Bracket.step
  by_cases positive : 0 ≤ g b.center
  · simp only [positive, ite_true]
    have rootLeft := left_of_nonnegative hK₀ hg (hb hr) hr0 (hb midpoint) positive
    refine ⟨?_, ?_, ?_⟩
    · rw [constrain_points]
      exact ⟨⟨hr.1, rootLeft⟩, bracket⟩
    · rw [constrain_points]
      exact fun _ point => ⟨point.1.1, point.1.2.trans midpoint.2⟩
    · have widthNonneg : 0 ≤ b.width := sub_nonneg.mpr ordered
      rw [contraction, min_mul_of_nonneg _ _ widthNonneg, le_min_iff]
      refine ⟨?_, constrain_width hK |>.trans distBound⟩
      refine (constrain_width_le (b.1, b.center) K b.center (g b.center)).trans ?_
      dsimp [Bracket.center, Bracket.width]
      linarith
  · simp only [positive, ite_false]
    have rootRight := right_of_nonpositive hK₀ hg (hb hr) hr0 (hb midpoint) (le_of_not_ge positive)
    refine ⟨?_, ?_, ?_⟩
    · rw [constrain_points]
      exact ⟨⟨rootRight, hr.2⟩, bracket⟩
    · rw [constrain_points]
      exact fun _ point => ⟨midpoint.1.trans point.1.1, point.1.2⟩
    · have widthNonneg : 0 ≤ b.width := sub_nonneg.mpr ordered
      rw [contraction, min_mul_of_nonneg _ _ widthNonneg, le_min_iff]
      refine ⟨?_, constrain_width hK |>.trans distBound⟩
      refine (constrain_width_le (b.center, b.2) K b.center (g b.center)).trans ?_
      dsimp [Bracket.center, Bracket.width]
      linarith

private def searchInBracket (K : ℝ) : ℕ → Bracket → ScalarSearch
  | 0, b => .sample b.center (fun _ => .done b.center)
  | t + 1, b => .sample b.center (fun y => searchInBracket K t (b.step K y))

private theorem searchInBracket_sound {g : ℝ → ℝ} {V K root : ℝ} {b : Bracket} (t : ℕ)
    (hK : 1 ≤ K) (hg : HasSecants g K V)
    (hb : b.points ⊆ Icc 0 V) (hr : root ∈ b.points) (hr0 : g root = 0) :
    let result := (searchInBracket K t b).run g
    result.1 ∈ result.2 ∧
    (∀ z ∈ result.2, z ∈ b.points) ∧
    |g result.1| ≤ K * (contraction K ^ t * b.width / 2) ∧
    result.2.length = t + 1 := by
  induction t generalizing b with
  | zero =>
    refine ⟨by simp [searchInBracket, ScalarSearch.run], ?_, ?_, rfl⟩
    · simp only [searchInBracket, ScalarSearch.run, List.mem_singleton]
      intro z hz
      subst z
      have ordered := hr.1.trans hr.2
      change b.1 ≤ (b.1 + b.2) / 2 ∧ (b.1 + b.2) / 2 ≤ b.2
      constructor <;> linarith
    · simpa [searchInBracket, ScalarSearch.run] using
        center_residual (by linarith : 0 < K) hg hb hr hr0
  | succ t ih =>
    obtain ⟨nextRoot, nextSub, nextWidth⟩ := bracket_step hK hg hb hr hr0
    obtain ⟨last, trials, residual, length⟩ := ih (nextSub.trans hb) nextRoot
    refine ⟨List.mem_cons_of_mem _ last, ?_, ?_, ?_⟩
    · intro z seen
      rcases List.mem_cons.mp seen with rfl | seen
      · have ordered := hr.1.trans hr.2
        change b.1 ≤ (b.1 + b.2) / 2 ∧ (b.1 + b.2) / 2 ≤ b.2
        constructor <;> linarith
      · exact nextSub (trials z seen)
    · refine residual.trans ?_
      have contractionNonneg : 0 ≤ contraction K := by
        refine le_min (by norm_num) ?_
        have : 1 ≤ K ^ 2 := by nlinarith
        linarith
      rw [pow_succ, mul_assoc]
      gcongr
    · change ((searchInBracket K t (b.step K (g b.center))).run g).2.length + 1 = t + 1 + 1
      rw [length]

private theorem log_two_half : (1/2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num : (0 : ℝ) < 2)
  norm_num at h ⊢
  linarith

private def similarityScale (K : ℝ) : ℝ := 1 + max 0 (Real.log (1 / (K - 1)))

private def searchConstant (c exponent : ℝ) : ℝ := 10 + 4 * max 0 (Real.log c) + 2 * exponent

private theorem contraction_log_bounds {K : ℝ} (hK : 1 < K) :
    have σ := contraction K
    let rate := -Real.log σ
    0 < σ ∧ Real.log 2 ≤ rate ∧ similarityScale K ≤ 4 * rate := by
  dsimp only
  let σ := contraction K
  have hσ : 0 < σ := lt_min (by norm_num) (by nlinarith)
  have hi : σ ≤ 1/2 := min_le_left _ _
  have hd : σ ≤ 2 * (K - 1) := by
    by_cases upper : K ≤ 3
    · have product : 0 ≤ (3 - K) * (K - 1) :=
        mul_nonneg (sub_nonneg.mpr upper) (sub_nonneg.mpr hK.le)
      exact (min_le_right _ _).trans (by nlinarith only [product])
    · have large : 3 < K := lt_of_not_ge upper
      linarith
  have two : Real.log 2 ≤ -Real.log σ := by
    have h := Real.log_le_log hσ hi
    have value : Real.log (1/2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    linarith
  have cd : Real.log σ ≤ Real.log (2 * (K - 1)) := Real.log_le_log hσ hd
  rw [Real.log_mul (by norm_num) (by positivity)] at cd
  have inv : Real.log (1 / (K - 1)) = -Real.log (K - 1) := by rw [one_div, Real.log_inv]
  refine ⟨hσ, two, ?_⟩
  change 1 + max 0 (Real.log (1 / (K - 1))) ≤ 4 * (-Real.log σ)
  rw [inv]
  rcases le_total 0 (-Real.log (K - 1)) with h | h
  · rw [max_eq_right h]
    linarith [log_two_half]
  · rw [max_eq_left h]
    linarith [log_two_half]

private theorem exists_search_depth (c exponent K R : ℝ)
    (hc : 0 < c) (he : 0 ≤ exponent) (hK : 1 < K) (hR : 1 ≤ R) :
    ∃ t : ℕ, c * K ^ (exponent + 2) * (K + 1) * R * contraction K ^ t ≤ 1 ∧
      (t : ℝ) + 1 ≤ searchConstant c exponent * gamma K R := by
  obtain ⟨σPos, two, scale⟩ := contraction_log_bounds hK
  let σ := contraction K
  let rate := -Real.log σ
  let A := similarityScale K
  let T := c * K ^ (exponent + 2) * (K + 1) * R
  let work := (max 0 (Real.log T)) / rate
  have ratePositive : 0 < rate := by linarith [log_two_half]
  have hA : 0 < A := by
    dsimp [A, similarityScale]
    positivity
  have hT : 0 < T := by positivity
  have hwork : 0 ≤ work := div_nonneg (le_max_left _ _) ratePositive.le
  let t : ℕ := ⌈work⌉₊
  have enough : Real.log T ≤ (t : ℝ) * rate :=
    (le_max_right _ _).trans ((div_le_iff₀ ratePositive).1 (Nat.le_ceil work))
  refine ⟨t, ?_, ?_⟩
  · change T * σ ^ t ≤ 1
    apply (Real.log_le_log_iff (mul_pos hT (pow_pos σPos t)) zero_lt_one).1
    rw [Real.log_one, Real.log_mul hT.ne' (pow_pos σPos t).ne', Real.log_pow]
    change (Real.log T) ≤ _ at enough
    dsimp only [rate] at enough
    linarith
  · have hceil : (t : ℝ) < work + 1 := Nat.ceil_lt_add_one hwork
    let setup := max 0 (Real.log c) + (exponent + 2) * Real.log K + Real.log (K + 1)
    have setupNonneg : 0 ≤ setup := by
      dsimp [setup]
      have h1 : 0 ≤ Real.log K := Real.log_nonneg hK.le
      have h2 : 0 ≤ Real.log (K + 1) := Real.log_nonneg (by linarith)
      positivity
    have logRNonneg : 0 ≤ Real.log R := Real.log_nonneg hR
    have logBound : max 0 (Real.log T) ≤ setup + Real.log R := by
      unfold T
      have kPow : 0 < K ^ (exponent + 2) := by positivity
      have first : 0 < c * K ^ (exponent + 2) := mul_pos hc kPow
      have kplus : 0 < K + 1 := by positivity
      have rpos : 0 < R := by positivity
      rw [Real.log_mul (mul_pos first kplus).ne' rpos.ne',
        Real.log_mul first.ne' kplus.ne', Real.log_mul hc.ne' kPow.ne',
        Real.log_rpow (by positivity : 0 < K), max_le_iff]
      constructor <;> dsimp [setup] <;> linarith [le_max_right 0 (Real.log c)]
    have reciprocal : 1 / rate ≤ 2 := (div_le_iff₀ ratePositive).2 (by linarith [log_two_half])
    have reciprocalScale : 1 / rate ≤ 4 / A := (div_le_div_iff₀ ratePositive hA).2 (by rw [one_mul]; exact scale)
    have timeBound : work ≤ 2 * setup + 4 * (Real.log (1 + R) / A) := by
      calc
        work ≤ (setup + Real.log R) / rate := div_le_div_of_nonneg_right logBound ratePositive.le
        _ = setup * (1 / rate) + Real.log R * (1 / rate) := by ring
        _ ≤ setup * 2 + Real.log R * (4 / A) :=
          add_le_add (mul_le_mul_of_nonneg_left reciprocal setupNonneg)
            (mul_le_mul_of_nonneg_left reciprocalScale logRNonneg)
        _ ≤ 2 * setup + 4 * (Real.log (1 + R) / A) := by
          have logGrow : Real.log R ≤ Real.log (1 + R) := Real.log_le_log (by positivity) (by linarith)
          have h := mul_le_mul_of_nonneg_right logGrow (show 0 ≤ 4 / A by positivity)
          have reformat : Real.log (1 + R) * (4 / A) = 4 * (Real.log (1 + R) / A) := by ring
          rw [reformat] at h
          linarith
    have logGrow : Real.log K ≤ Real.log (K + 1) := Real.log_le_log (by positivity) (by linarith)
    have half : 1/2 ≤ Real.log (K + 1) :=
      log_two_half.trans (Real.log_le_log (by norm_num) (by linarith))
    have coefficient :
        2 + 2 * setup ≤ searchConstant c exponent * Real.log (K + 1) := by
      dsimp [setup, searchConstant]
      have compare := mul_le_mul_of_nonneg_left logGrow (by positivity : 0 ≤ exponent + 2)
      have hmax := mul_le_mul_of_nonneg_left half
        (show 0 ≤ 4 + 4 * max 0 (Real.log c) by positivity)
      nlinarith only [compare, hmax]
    have tail :
        4 * (Real.log (1 + R) / A) ≤ searchConstant c exponent * (Real.log (1 + R) / A) := by
      apply mul_le_mul_of_nonneg_right
      · unfold searchConstant
        linarith [le_max_left 0 (Real.log c)]
      · exact div_nonneg (Real.log_nonneg (by linarith)) hA.le
    unfold gamma
    rw [ite_eq_right hK.ne']
    change (t : ℝ) + 1 ≤ searchConstant c exponent * (Real.log (K + 1) + Real.log (1 + R) / A)
    rw [mul_add]
    linarith [add_le_add coefficient tail]

theorem exists_root_search (c exponent : ℝ) (hc : 0 < c) (he : 0 ≤ exponent) :
    ∃ C : ℝ, 0 < C ∧
      ∀ V K R z₀ y₀ : ℝ, 1 ≤ K → 1 ≤ R → z₀ ∈ Icc 0 V → y₀ ≠ 0 →
      ∃ search : ScalarSearch, ∀ g : ℝ → ℝ,
        g z₀ = y₀ →
        (∃ r ∈ Icc 0 V, g r = 0) →
        (∀ z ∈ Icc 0 V, ∀ w ∈ Icc 0 V, z ≤ w →
          (w - z) / K ≤ g w - g z ∧ g w - g z ≤ K * (w - z)) →
        let result := search.run g
        let trialRange := Icc 0 V ∩ uIcc (z₀ - K * y₀) (z₀ - y₀ / K)
        result.1 ∈ result.2 ∧
        (∀ z ∈ result.2, z ∈ trialRange ∧ (z - z₀) * y₀ < 0 ∧
          |y₀| / K ≤ |z - z₀|) ∧
        |g result.1| ≤ |y₀| / (c * K ^ exponent * (K + 1) * R) ∧
        (result.2.length : ℝ) ≤ C * gamma K R := by
  refine ⟨searchConstant c exponent, by unfold searchConstant; positivity, ?_⟩
  intro V K R z₀ y₀ hK hR hz₀ hy₀
  let b : Bracket := Bracket.constrain (0, V) K z₀ y₀
  have hb : b.points = Icc 0 V ∩ uIcc (z₀ - K * y₀) (z₀ - y₀ / K) :=
    constrain_points _ _ _ _
  have posK : 0 < K := by linarith
  have targetPositive : 0 < c * K ^ exponent * (K + 1) * R := by positivity
  have hLength (t : ℕ) :
      (t : ℝ) + 1 ≤ searchConstant c exponent * gamma K R →
      K * (contraction K ^ t * b.width / 2) ≤ |y₀| / (c * K ^ exponent * (K + 1) * R) →
      ∀ g : ℝ → ℝ, g z₀ = y₀ → (∃ r ∈ Icc 0 V, g r = 0) → HasSecants g K V →
      let result := (searchInBracket K t b).run g
      result.1 ∈ result.2 ∧
      (∀ z ∈ result.2, z ∈ Icc 0 V ∩ uIcc (z₀ - K * y₀) (z₀ - y₀ / K) ∧
        (z - z₀) * y₀ < 0 ∧ |y₀| / K ≤ |z - z₀|) ∧
      |g result.1| ≤ |y₀| / (c * K ^ exponent * (K + 1) * R) ∧
      (result.2.length : ℝ) ≤ searchConstant c exponent * gamma K R := by
    intro countBound residualBound g hg₀ existsRoot secants
    obtain ⟨r, hr, hRoot⟩ := existsRoot
    have root : r ∈ b.points := by
      rw [hb]
      exact ⟨hr, by simpa [hg₀] using root_mem_bracket posK secants hr hRoot hz₀⟩
    have sub : b.points ⊆ Icc 0 V := by
      rw [hb]
      exact inter_subset_left
    obtain ⟨last, trial, bound, length⟩ := searchInBracket_sound t hK secants sub root hRoot
    refine ⟨last, ?_, bound.trans residualBound, ?_⟩
    · intro z visited
      have known := trial z visited
      rw [hb] at known
      exact ⟨known, bracket_direction hK hy₀ known.2⟩
    · rw [length, Nat.cast_add, Nat.cast_one]
      exact countBound
  by_cases ident : K = 1
  · refine ⟨searchInBracket K 0 b, hLength 0 ?_ ?_⟩
    · have constant : 2 ≤ searchConstant c exponent := by
        unfold searchConstant
        linarith [le_max_left 0 (Real.log c)]
      subst K
      have : gamma 1 R = Real.log 2 := by norm_num [gamma]
      rw [this]
      have := mul_le_mul_of_nonneg_right constant (show 0 ≤ Real.log 2 by linarith [log_two_half])
      norm_num
      linarith [log_two_half]
    · have width : b.width ≤ 0 := by
        have raw : b.width ≤ (K - 1 / K) * |y₀| := constrain_width hK
        simpa [ident] using raw
      have nonneg : 0 ≤ |y₀| / (c * K ^ exponent * (K + 1) * R) := by positivity
      rw [pow_zero, one_mul]
      have nonpos := mul_nonpos_of_nonneg_of_nonpos posK.le (div_nonpos_of_nonpos_of_nonneg width
        (by norm_num : (0 : ℝ) ≤ 2))
      exact nonpos.trans nonneg
  · obtain ⟨t, enough, count⟩ := exists_search_depth c exponent K R hc he (lt_of_le_of_ne hK
      (Ne.symm ident)) hR
    refine ⟨searchInBracket K t b, hLength t count ?_⟩
    have contractionNonneg : 0 ≤ contraction K := by
      refine le_min (by norm_num) ?_
      nlinarith
    have enough' : K ^ 2 * contraction K ^ t ≤ 1 / (c * K ^ exponent * (K + 1) * R) := by
      apply (le_div_iff₀ targetPositive).2
      rw [Real.rpow_add posK, Real.rpow_two] at enough
      linarith only [enough]
    have width : b.width ≤ K * |y₀| :=
      (constrain_width hK).trans (mul_le_mul_of_nonneg_right (by
        have : 0 ≤ 1 / K := by positivity
        linarith) (abs_nonneg _))
    have scale := mul_le_mul_of_nonneg_right enough' (abs_nonneg y₀)
    calc
      K * (contraction K ^ t * b.width / 2) ≤
          K * (contraction K ^ t * (K * |y₀|) / 2) := by gcongr
      _ ≤ K ^ 2 * contraction K ^ t * |y₀| := by
        have nonneg : 0 ≤ K ^ 2 * contraction K ^ t * |y₀| := by positivity
        nlinarith only [nonneg]
      _ ≤ |y₀| / (c * K ^ exponent * (K + 1) * R) := by
        simpa only [one_div_mul_eq_div] using scale

theorem similar_eval_bounds {n : ℕ} {K : ℝ} (hK : 1 ≤ K)
    {good : Finset (Agent n)} {profile : NormalizedProfile n} (hs : KSimilar K good profile)
    {i j : Agent n} (hi : i ∈ good) (hj : j ∈ good) (x y : Point) :
    (cakeProfile profile j).eval x y / K ≤ (cakeProfile profile i).eval x y ∧
    (cakeProfile profile i).eval x y ≤ K * (cakeProfile profile j).eval x y := by
  have Kpos : 0 < K := by linarith
  refine ⟨(div_le_iff₀ Kpos).2 ?_, hs i hi j hj (Icc x y) measurableSet_Icc⟩
  simpa only [CakeMeasure.eval, mul_comm] using (hs j hj i hi (Icc x y) measurableSet_Icc)

def orientedCumulative (kind : Kind) (μ : CakeMeasure) (a b x : Point) : ℝ :=
  match kind with
  | .cake => μ.eval a x
  | .burntCake => μ.eval x b

theorem exists_oriented_cut (kind : Kind) (μ : CakeMeasure) {a b : Point} (hab : a ≤ b)
    {r : ℝ} (hr : r ∈ Icc 0 (μ.eval a b)) :
    ∃ x ∈ Icc a b, orientedCumulative kind μ a b x = r := by
  cases kind with
  | cake => exact μ.exists_eval_eq hab hr.1 hr.2
  | burntCake =>
    obtain ⟨x, bounds, cut⟩ :=
      μ.exists_eval_eq hab (r := μ.eval a b - r) (sub_nonneg.mpr hr.2) (by linarith [hr.1])
    refine ⟨x, bounds, ?_⟩
    change μ.eval x b = r
    linarith [μ.eval_add bounds.1 bounds.2]

private theorem reverse_secants {K A B : ℝ}
    (lower : B / K ≤ A) (upper : A ≤ K * B) (bnonneg : 0 ≤ B) (bnonpos : B ≤ 0) :
    -B / K ≤ -A ∧ -A ≤ K * -B := by
  have Bzero := le_antisymm bnonpos bnonneg
  have Azero : A = 0 := by simp only [Bzero, zero_div, mul_zero] at lower upper; linarith
  simp [Bzero, Azero]

theorem oriented_similar_secants {n : ℕ} (kind : Kind) {K : ℝ} (hK : 1 ≤ K)
    {good : Finset (Agent n)} {profile : NormalizedProfile n} (hs : KSimilar K good profile)
    {i j : Agent n} (hi : i ∈ good) (hj : j ∈ good)
    {a b x y : Point} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hxy : orientedCumulative kind (cakeProfile profile j) a b x ≤
      orientedCumulative kind (cakeProfile profile j) a b y) :
    let Δj := orientedCumulative kind (cakeProfile profile j) a b y -
      orientedCumulative kind (cakeProfile profile j) a b x
    let Δi := orientedCumulative kind (cakeProfile profile i) a b y -
      orientedCumulative kind (cakeProfile profile i) a b x
    Δj / K ≤ Δi ∧ Δi ≤ K * Δj := by
  dsimp only
  cases kind <;> simp only [orientedCumulative] at hxy ⊢
  · rcases le_total x y with h | h
    · have diff (k : Agent n) : (cakeProfile profile k).eval a y -
          (cakeProfile profile k).eval a x = (cakeProfile profile k).eval x y := by
        linarith [(cakeProfile profile k).eval_add hx.1 h]
      rw [diff i, diff j]
      exact similar_eval_bounds hK hs hi hj x y
    · have diff (k : Agent n) : (cakeProfile profile k).eval a y -
          (cakeProfile profile k).eval a x = -(cakeProfile profile k).eval y x := by
        linarith [(cakeProfile profile k).eval_add hy.1 h]
      rw [diff i, diff j]
      obtain ⟨lower, upper⟩ := similar_eval_bounds hK hs hi hj y x
      apply reverse_secants lower upper (by exact ENNReal.toReal_nonneg)
      linarith [diff j]
  · rcases le_total y x with h | h
    · have diff (k : Agent n) : (cakeProfile profile k).eval y b -
          (cakeProfile profile k).eval x b = (cakeProfile profile k).eval y x := by
        linarith [(cakeProfile profile k).eval_add h hx.2]
      rw [diff i, diff j]
      exact similar_eval_bounds hK hs hi hj y x
    · have diff (k : Agent n) : (cakeProfile profile k).eval y b -
          (cakeProfile profile k).eval x b = -(cakeProfile profile k).eval x y := by
        linarith [(cakeProfile profile k).eval_add h hy.2]
      rw [diff i, diff j]
      obtain ⟨lower, upper⟩ := similar_eval_bounds hK hs hi hj x y
      apply reverse_secants lower upper (by exact ENNReal.toReal_nonneg)
      linarith [diff j]

/-- Similar agents' cumulative measures factor through the reference agent's
coordinate, including across intervals that have zero reference measure. -/
theorem exists_coordinate_cumulative {n : ℕ} (kind : Kind) {K : ℝ} (hK : 1 ≤ K)
    {good : Finset (Agent n)} {profile : NormalizedProfile n} (similar : KSimilar K good profile)
    {i j : Agent n} (hi : i ∈ good) (hj : j ∈ good) {a b : Point} (hab : a ≤ b) :
    let V := (cakeProfile profile j).eval a b
    ∃ f : ℝ → ℝ,
      (∀ x ∈ Icc a b, f (orientedCumulative kind (cakeProfile profile j) a b x) =
        orientedCumulative kind (cakeProfile profile i) a b x) ∧
      (∀ z ∈ Icc 0 V, ∀ w ∈ Icc 0 V, z ≤ w →
        (w - z) / K ≤ f w - f z ∧ f w - f z ≤ K * (w - z)) := by
  classical
  let V := (cakeProfile profile j).eval a b
  have exist (r : ℝ) (hr : r ∈ Icc 0 V) :=
    exists_oriented_cut kind (cakeProfile profile j) hab hr
  let select (r : ℝ) : Point := if hr : r ∈ Icc 0 V then Classical.choose (exist r hr) else a
  have select_spec (r : ℝ) (hr : r ∈ Icc 0 V) :
      select r ∈ Icc a b ∧ orientedCumulative kind (cakeProfile profile j) a b (select r) = r := by
    simpa only [select, dite_eq_left hr] using Classical.choose_spec (exist r hr)
  let f (r : ℝ) := orientedCumulative kind (cakeProfile profile i) a b (select r)
  refine ⟨f, ?_, ?_⟩
  · intro x hx
    let r := orientedCumulative kind (cakeProfile profile j) a b x
    have hr : r ∈ Icc 0 V := by
      cases kind <;> dsimp [r, V, orientedCumulative]
      · refine ⟨ENNReal.toReal_nonneg, ?_⟩
        have nonneg : 0 ≤ (cakeProfile profile j).eval x b := ENNReal.toReal_nonneg
        linarith [(cakeProfile profile j).eval_add hx.1 hx.2]
      · refine ⟨ENNReal.toReal_nonneg, ?_⟩
        have nonneg : 0 ≤ (cakeProfile profile j).eval a x := ENNReal.toReal_nonneg
        linarith [(cakeProfile profile j).eval_add hx.1 hx.2]
    have hs := select_spec r hr
    have diff := oriented_similar_secants kind hK similar hi hj hx hs.1 (by rw [hs.2])
    dsimp only at diff
    rw [hs.2] at diff
    dsimp only [f]
    have same : r - orientedCumulative kind (cakeProfile profile j) a b x = 0 := sub_self r
    rw [same, zero_div, mul_zero] at diff
    linarith [diff.1, diff.2]
  · intro z hz w hw order
    have sz := select_spec z hz
    have sw := select_spec w hw
    have both := oriented_similar_secants kind hK similar hi hj sz.1 sw.1 (by
      rwa [sz.2, sw.2])
    dsimp only at both
    rw [sz.2, sw.2] at both
    exact both

/-- The loss bound for a split between the two central sorted deviations. -/
theorem pure_rank_loss {ι : Type} (left right : Finset ι) (d : ι → ℝ)
    (center p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (leftSize : (left.card : ℝ) = p) (rightSize : (right.card : ℝ) = q)
    (leftOrder : ∀ i ∈ left, center ≤ d i) (rightOrder : ∀ i ∈ right, d i ≤ center) :
    (∑ i ∈ left, max 0 (-d i / p)) + (∑ i ∈ right, max 0 (d i / q)) ≤ |center| := by
  by_cases sign : 0 ≤ center
  · have leftZero : (∑ i ∈ left, max 0 (-d i / p)) = 0 := by
      apply Finset.sum_eq_zero
      intro i li
      apply max_eq_left
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sign.trans (leftOrder i li))) hp.le
    rw [leftZero, zero_add, abs_of_nonneg sign]
    calc
      (∑ i ∈ right, max 0 (d i / q)) ≤ ∑ _i ∈ right, center / q := by
        apply Finset.sum_le_sum
        intro i hi
        exact max_le (div_nonneg sign hq.le) (div_le_div_of_nonneg_right (rightOrder i hi) hq.le)
      _ = center := by rw [Finset.sum_const, nsmul_eq_mul, rightSize]; field_simp
  · have sign' : center ≤ 0 := le_of_not_ge sign
    have rightZero : (∑ i ∈ right, max 0 (d i / q)) = 0 := by
      apply Finset.sum_eq_zero
      intro i ri
      apply max_eq_left
      exact div_nonpos_of_nonpos_of_nonneg ((rightOrder i ri).trans sign') hq.le
    rw [rightZero, add_zero, abs_of_nonpos sign']
    calc
      (∑ i ∈ left, max 0 (-d i / p)) ≤ ∑ _i ∈ left, (-center) / p := by
        apply Finset.sum_le_sum
        intro i hi
        exact max_le (div_nonneg (neg_nonneg.mpr sign') hp.le)
          (div_le_div_of_nonneg_right (neg_le_neg (leftOrder i hi)) hp.le)
      _ = -center := by rw [Finset.sum_const, nsmul_eq_mul, leftSize]; field_simp

private theorem middle_suffix_nonneg {ι : Type} (left right : Finset ι) (d : ι → ℝ)
    (zero : (∑ i ∈ left, d i) + (∑ i ∈ right, d i) = 0)
    (ordered : ∀ i ∈ right, ∀ j ∈ left, d i ≤ d j) : 0 ≤ (∑ i ∈ left, d i) := by
  by_contra! negative
  have existsNeg : ∃ j ∈ left, d j < 0 := by
    by_contra! no
    exact (not_lt_of_ge (Finset.sum_nonneg no)) negative
  obtain ⟨j, hj, nj⟩ := existsNeg
  have rightNonpos : (∑ i ∈ right, d i) ≤ 0 :=
    Finset.sum_nonpos (fun i hi => (ordered i hi j hj).trans nj.le)
  linarith

/-- The centered middle block yields the mixed split's gain bound before the
residual from the searched coordinate is charged. -/
theorem mixed_centered_gain {ι : Type} (lower middleRight middleLeft upper : Finset ι)
    (d : ι → ℝ) (p q t : ℝ) (tp : 0 < p - t) (tn : 0 ≤ t) (pq : p ≤ q)
    (lowerSize : (lower.card : ℝ) = q - t) (upperSize : (upper.card : ℝ) = p - t)
    (middleSize : (middleLeft.card : ℝ) + (middleRight.card : ℝ) = t)
    (zero : (∑ i ∈ middleLeft, d i) + (∑ i ∈ middleRight, d i) = 0)
    (lowSign : ∀ i ∈ lower, d i ≤ 0) (upSign : ∀ i ∈ upper, 0 ≤ d i)
    (lowOrder : ∀ i ∈ lower, ∀ j, j ∈ middleLeft ∨ j ∈ middleRight → d i ≤ d j)
    (upOrder : ∀ i ∈ upper, ∀ j, j ∈ middleLeft ∨ j ∈ middleRight → d j ≤ d i)
    (centerOrder : ∀ i ∈ middleRight, ∀ j ∈ middleLeft, d i ≤ d j) :
    let G := ((∑ i ∈ upper, d i) + (∑ i ∈ middleLeft, d i)) / p -
      ((∑ i ∈ lower, d i) + (∑ i ∈ middleRight, d i)) / q
    let H := ((∑ i ∈ upper, |d i|) + (∑ i ∈ middleLeft, |d i|)) / p +
      ((∑ i ∈ lower, |d i|) + (∑ i ∈ middleRight, |d i|)) / q
    (p - t) / q * H ≤ G := by
  let U := ∑ i ∈ upper, d i
  let L := -∑ i ∈ lower, d i
  let Mleft := ∑ i ∈ middleLeft, d i
  let Mright := ∑ i ∈ middleRight, d i
  have ppos : 0 < p := by linarith
  have qpos : 0 < q := ppos.trans_le pq
  have Unonneg : 0 ≤ U := Finset.sum_nonneg upSign
  have Lnonneg : 0 ≤ L := neg_nonneg.mpr (Finset.sum_nonpos lowSign)
  have goodL : 0 ≤ Mleft := middle_suffix_nonneg middleLeft middleRight d zero centerOrder
  have goodR : Mright ≤ 0 := by change Mleft + Mright = 0 at zero; linarith
  have lowMass : (∑ i ∈ lower, |d i|) = L := by
    unfold L
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i hi => abs_of_nonpos (lowSign i hi))
  have upMass : (∑ i ∈ upper, |d i|) = U :=
    Finset.sum_congr rfl (fun i hi => abs_of_nonneg (upSign i hi))
  have midAbs (i : ι) (mid : i ∈ middleLeft ∨ i ∈ middleRight) :
      |d i| ≤ (U+L)/(p-t) := by
    apply (le_div_iff₀ tp).2
    by_cases nonneg : 0 ≤ d i
    · have total : (∑ j ∈ upper, d i) ≤ U := Finset.sum_le_sum fun j hj => upOrder j hj i mid
      rw [Finset.sum_const, nsmul_eq_mul, upperSize] at total
      rw [abs_of_nonneg nonneg]
      linarith
    · have total : (∑ j ∈ lower, d j) ≤ ∑ j ∈ lower, d i :=
        Finset.sum_le_sum fun j hj => lowOrder j hj i mid
      rw [Finset.sum_const, nsmul_eq_mul, lowerSize] at total
      have monotone := mul_le_mul_of_nonneg_left
        (show p - t ≤ q - t by linarith) (show 0 ≤ -d i by linarith)
      rw [abs_of_nonpos (le_of_not_ge nonneg)]
      nlinarith only [total, monotone, Unonneg, show L = -∑ j ∈ lower, d j from rfl]
  have middleMass :
      (∑ i ∈ middleLeft, |d i|) + (∑ i ∈ middleRight, |d i|) ≤ t * ((U + L) / (p - t)) := by
    have b₁ : (∑ i ∈ middleLeft, |d i|) ≤ ∑ _i ∈ middleLeft, (U + L) / (p - t) :=
      Finset.sum_le_sum fun i hi => midAbs i (Or.inl hi)
    have b₂ : (∑ i ∈ middleRight, |d i|) ≤ ∑ _i ∈ middleRight, (U + L) / (p - t) :=
      Finset.sum_le_sum fun i hi => midAbs i (Or.inr hi)
    rw [Finset.sum_const, nsmul_eq_mul] at b₁ b₂
    calc
      _ ≤ ((middleLeft.card : ℝ) + (middleRight.card : ℝ)) * ((U + L) / (p - t)) := by
        rw [add_mul]
        exact add_le_add b₁ b₂
      _ = _ := congrArg (fun card : ℝ => card * ((U + L) / (p - t))) middleSize
  dsimp only
  have Lcan : -L = ∑ i ∈ lower, d i := neg_neg _
  rw [← Lcan]
  change (p-t)/q * (((∑ i ∈ upper, |d i|) + (∑ i ∈ middleLeft, |d i|))/p +
    ((∑ i ∈ lower, |d i|) + (∑ i ∈ middleRight, |d i|))/q) ≤
      (U + Mleft)/p - (-L + Mright)/q
  rw [upMass, lowMass]
  let X := ∑ i ∈ middleLeft, |d i|
  let Y := ∑ i ∈ middleRight, |d i|
  have Xpos : 0 ≤ X := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have Ypos : 0 ≤ Y := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have Gbound : (U+L)/q ≤ (U + Mleft)/p - (-L + Mright)/q := by
    have first := div_le_div_of_nonneg_left Unonneg ppos pq
    have good₁ := div_nonneg goodL ppos.le
    have good₂ := div_nonpos_of_nonpos_of_nonneg goodR qpos.le
    calc
      (U + L) / q = U / q + L / q := add_div _ _ _
      _ ≤ U / p + Mleft / p + (L / q - Mright / q) := by
        linarith only [first, good₁, good₂]
      _ = _ := by ring
  have Hbound : (U+X)/p + (L+Y)/q ≤ (U+L)/(p-t) := by
    have first : (L+Y)/q ≤ (L+Y)/p :=
      div_le_div_of_nonneg_left (add_nonneg Lnonneg Ypos) ppos pq
    calc
      (U+X)/p + (L+Y)/q ≤ (U+X)/p + (L+Y)/p := add_le_add_right first _
      _ = (U + L + (X + Y)) / p := by ring
      _ ≤ (U + L + t * ((U+L)/(p-t))) / p := by
        apply div_le_div_of_nonneg_right _ ppos.le
        linarith only [middleMass]
      _ = (U + L) / (p - t) := by field_simp; ring
  have comp := mul_le_mul_of_nonneg_left Hbound (div_nonneg tp.le qpos.le)
  have cancel : (p-t)/q * ((U+L)/(p-t)) = (U+L)/q := by field_simp
  rw [cancel] at comp
  exact comp.trans Gbound

theorem centered_gain_perturbation {ι : Type} (s : Finset ι) (x y : ι → ℝ) (ratio cost : ℝ)
    (h₀ : 0 ≤ ratio) (h₁ : ratio ≤ 1)
    (centered : ratio * (∑ i ∈ s, |y i|) ≤ ∑ i ∈ s, y i)
    (bound : (∑ i ∈ s, |x i - y i|) ≤ cost) :
    ratio * (∑ i ∈ s, |x i|) - 2 * cost ≤ ∑ i ∈ s, x i := by
  have delta : (∑ i ∈ s, (y i - x i)) ≤ ∑ i ∈ s, |x i - y i| := by
    apply Finset.sum_le_sum
    intro i hi
    rw [abs_sub_comm]
    exact le_abs_self _
  rw [Finset.sum_sub_distrib] at delta
  have decompose : (∑ i ∈ s, |x i|) ≤ (∑ i ∈ s, |y i|) + ∑ i ∈ s, |x i - y i| := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    simpa only [add_sub_cancel] using abs_add_le (y i) (x i - y i)
  have product := mul_le_mul_of_nonneg_left decompose h₀
  have available := mul_le_mul_of_nonneg_left bound h₀
  have nonneg : 0 ≤ cost := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans bound
  have ratioLe := mul_le_mul_of_nonneg_right h₁ nonneg
  linarith

/-- The working tuple sorts by the deviation and then by its index. -/
def orderedValue {n : ℕ} (f : Fin n → ℝ) (j : Fin n) : ℝ :=
  f (Tuple.sort f j)

private theorem rank_filter_card {n : ℕ} (perm : Equiv.Perm (Fin n)) (p : Fin n → Prop)
    [DecidablePred p] :
    (Finset.univ.filter (fun i : Fin n => p (perm i))).card =
    (Finset.univ.filter p).card := by
  refine Finset.card_bij (fun i _ => perm i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i hi j hj equal
    exact perm.injective equal
  · intro i hi
    refine ⟨perm.symm i, ?_, perm.apply_symm_apply _⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, perm.apply_symm_apply] using hi

theorem orderedValue_mono {n : ℕ} {f g : Fin n → ℝ} (pointwise : ∀ i, f i ≤ g i) (j : Fin n) :
    orderedValue f j ≤ orderedValue g j := by
  let bound := orderedValue g j
  have markedG : (j : ℕ) < (Finset.univ.filter fun i => orderedValue g i ≤ bound).card :=
    (Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort g)).2 le_rfl
  have cardG : (Finset.univ.filter (fun i => orderedValue g i ≤ bound)).card =
    (Finset.univ.filter (fun i => g i ≤ bound)).card :=
    rank_filter_card (Tuple.sort g) (fun i => g i ≤ bound)
  have cardF : (Finset.univ.filter (fun i => orderedValue f i ≤ bound)).card =
    (Finset.univ.filter (fun i => f i ≤ bound)).card :=
    rank_filter_card (Tuple.sort f) (fun i => f i ≤ bound)
  have compares : (Finset.univ.filter (fun i => g i ≤ bound)).card ≤
      (Finset.univ.filter (fun i => f i ≤ bound)).card := by
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (pointwise i).trans hi
  rw [cardG] at markedG
  have total := markedG.trans_le compares
  rw [← cardF] at total
  exact (Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort f)).1 total

theorem orderedValue_translate {n : ℕ} (f : Fin n → ℝ) (addend : ℝ) (j : Fin n) :
    orderedValue (fun i => f i + addend) j = orderedValue f j + addend := by
  have tie := (Tuple.eq_sort_iff (f := f)).1 (rfl : Tuple.sort f = Tuple.sort f)
  have same : Tuple.sort f = Tuple.sort (fun i => f i + addend) :=
    (Tuple.eq_sort_iff (f := (fun i => f i + addend))).2
      ⟨fun _ _ h => add_le_add_left (tie.1 h) _, fun _ _ h equal =>
        tie.2 _ _ h (add_right_cancel equal)⟩
  simp only [orderedValue, ← same]

theorem orderedValue_secants {n : ℕ} (f : ℝ → Fin n → ℝ) (j : Fin n) {K V : ℝ}
    (secants : ∀ z ∈ Icc 0 V, ∀ w ∈ Icc 0 V, z ≤ w → ∀ i,
      (w-z)/K ≤ f w i - f z i ∧ f w i - f z i ≤ K * (w-z)) :
    ∀ z ∈ Icc 0 V, ∀ w ∈ Icc 0 V, z ≤ w →
      (w-z)/K ≤ orderedValue (f w) j - orderedValue (f z) j ∧
      orderedValue (f w) j - orderedValue (f z) j ≤ K * (w-z) := by
  intro z hz w hw order
  have lower : orderedValue (fun i => f z i + (w-z)/K) j ≤ orderedValue (f w) j :=
    orderedValue_mono (fun i => by linarith [(secants z hz w hw order i).1]) j
  have upper : orderedValue (f w) j ≤ orderedValue (fun i => f z i + K * (w-z)) j :=
    orderedValue_mono (fun i => by linarith [(secants z hz w hw order i).2]) j
  rw [orderedValue_translate] at lower upper
  constructor <;> linarith

private def prefixCoordinateTarget (kind : Kind) (fa fb z : ℝ) : ℝ :=
  match kind with
  | .cake => fa + z
  | .burntCake => fb - z

private def orientedStart (kind : Kind) (a b : Point) : Point :=
  match kind with
  | .cake => a
  | .burntCake => b

private def orientedEnd (kind : Kind) (a b : Point) : Point :=
  match kind with
  | .cake => b
  | .burntCake => a

def coordinateMark {n : ℕ} (kind : Kind) (agent : Agent n) (a b : Point)
    (fa fb z : ℝ) : IntervalProgram n Point :=
  if z = 0 then .done (orientedStart kind a b)
  else if z = fb - fa then .done (orientedEnd kind a b)
  else (IntervalProgram.cutPrefix agent (prefixCoordinateTarget kind fa fb z)).bind
    fun answer => .done (answer.getD a)

private theorem val_prefix {n : ℕ} (profile : NormalizedProfile n) (i : Agent n) (x : Point) :
    (profile i).value 0 x = (cakeProfile profile i).eval 0 x :=
  (profile i).value_coe_eq_eval (0 : Point) x

private theorem prefixGap {n : ℕ} (profile : NormalizedProfile n) (i : Agent n)
    {a b : Point} (order : a ≤ b) :
    (profile i).value 0 b - (profile i).value 0 a = (cakeProfile profile i).eval a b := by
  have zero : (0 : Point) ≤ a := a.2.1
  rw [val_prefix, val_prefix]
  linarith [(cakeProfile profile i).eval_add zero order]

theorem coordinateMark_spec {n : ℕ} (kind : Kind) (profile : NormalizedProfile n)
    (oracle : RobertsonWebb.Oracle (Agent n)) (truth : oracle.Valid profile)
    (i : Agent n) (a b : Point) (right : a ≤ b) (fa fb z : ℝ)
    (leftKnown : (profile i).value 0 a = fa) (rightKnown : (profile i).value 0 b = fb)
    (coordinate : z ∈ Icc 0 (fb - fa)) (h : DetHistory n)
    (knownA : BoundaryKnown h a) (knownB : BoundaryKnown h b) :
    let result := (coordinateMark kind i a b fa fb z).run oracle h
    PrefixTrace profile h result.2 ∧ result.1 ∈ Icc a b ∧ BoundaryKnown result.2 result.1 ∧
    orientedCumulative kind (cakeProfile profile i) a b result.1 = z ∧
    AddedCuts h result.2 ≤ 1 ∧ AddedEvals h result.2 = 0 := by
  have mass : fb - fa = (cakeProfile profile i).eval a b := by
    rw [← leftKnown, ← rightKnown]
    exact prefixGap profile i right
  by_cases zero : z = 0
  · rw [zero]
    simp only [coordinateMark, ite_true, IntervalProgram.run]
    cases kind
    · exact ⟨PrefixTrace.nil _, ⟨le_rfl, right⟩, knownA, CakeMeasure.eval_self _ _,
        by simp [AddedCuts], by simp [AddedEvals]⟩
    · exact ⟨PrefixTrace.nil _, ⟨right, le_rfl⟩, knownB, CakeMeasure.eval_self _ _,
        by simp [AddedCuts], by simp [AddedEvals]⟩
  by_cases endCoord : z = fb - fa
  · simp only [coordinateMark, ite_eq_right zero, ite_eq_left endCoord, IntervalProgram.run]
    cases kind
    · exact ⟨PrefixTrace.nil _, ⟨right, le_rfl⟩, knownB, mass.symm.trans endCoord.symm,
        by simp [AddedCuts], by simp [AddedEvals]⟩
    · exact ⟨PrefixTrace.nil _, ⟨le_rfl, right⟩, knownA, mass.symm.trans endCoord.symm,
        by simp [AddedCuts], by simp [AddedEvals]⟩
  have zpos := lt_of_le_of_ne coordinate.1 (Ne.symm zero)
  have zend := lt_of_le_of_ne coordinate.2 endCoord
  let amount := prefixCoordinateTarget kind fa fb z
  have targetA : fa < amount := by cases kind <;> dsimp [amount, prefixCoordinateTarget] <;> linarith
  have targetB : amount < fb := by cases kind <;> dsimp [amount, prefixCoordinateTarget] <;> linarith
  have terminal : fb ≤ (profile i).value 0 (1 : Point) := by
    rw [← rightKnown]
    exact (profile i).value_mono (by rfl) b.2.2
  have feasible : ∃ x, RobertsonWebb.IsCut profile i 0 amount x := by
    apply (RobertsonWebb.Query.cut_feasible_iff profile i _ _).2
    have nonneg := (profile i).value_nonneg 0 a
    rw [leftKnown] at nonneg
    exact ⟨nonneg.trans targetA.le, targetB.le.trans terminal⟩
  let cutResult := (IntervalProgram.cutPrefix i amount).run oracle h
  obtain ⟨trace, cuts, evals, x, resultPoint, marked, value⟩ :=
    IntervalProgram.cutPrefix_spec profile oracle truth h i amount feasible
  have xValue : (profile i).value 0 x = amount := value.2
  have lieLeft : a < x := by
    by_contra! reversed
    have v := (profile i).value_mono (by exact le_rfl (a := (0 : ℝ))) (show (x : ℝ) ≤ (a : ℝ) from reversed)
    rw [xValue, leftKnown] at v
    exact targetA.not_ge v
  have lieRight : x < b := by
    by_contra! reversed
    have v := (profile i).value_mono (by exact le_rfl (a := (0 : ℝ))) (show (b : ℝ) ≤ (x : ℝ) from reversed)
    rw [xValue, rightKnown] at v
    exact targetB.not_ge v
  have atZ : orientedCumulative kind (cakeProfile profile i) a b x = z := by
    cases kind
    · have h := prefixGap profile i lieLeft.le
      rw [xValue, leftKnown] at h
      dsimp [amount, prefixCoordinateTarget] at h
      change (cakeProfile profile i).eval a x = z
      linarith
    · have h := prefixGap profile i lieRight.le
      rw [xValue, rightKnown] at h
      dsimp [amount, prefixCoordinateTarget] at h
      change (cakeProfile profile i).eval x b = z
      linarith
  simp only [coordinateMark, ite_eq_right zero, ite_eq_right endCoord, IntervalProgram.run_bind]
  change PrefixTrace profile h cutResult.2 ∧ cutResult.1.getD a ∈ Icc a b ∧
    BoundaryKnown cutResult.2 (cutResult.1.getD a) ∧
    orientedCumulative kind (cakeProfile profile i) a b (cutResult.1.getD a) = z ∧
    AddedCuts h cutResult.2 ≤ 1 ∧ AddedEvals h cutResult.2 = 0
  rw [resultPoint, Option.getD_some]
  exact ⟨trace, ⟨lieLeft.le, lieRight.le⟩, marked, atZ, cuts.le, evals⟩

def orientedValueQuery {n : ℕ} (kind : Kind) (i : Agent n) (x : Point) (fa fb : ℝ) :
    IntervalProgram n ℝ :=
  (IntervalProgram.evalPrefix i x).bind fun value =>
    .done (match kind with
      | .cake => value - fa
      | .burntCake => fb - value)

theorem orientedValueQuery_spec {n : ℕ} (kind : Kind) (profile : NormalizedProfile n)
    (oracle : RobertsonWebb.Oracle (Agent n)) (truth : oracle.Valid profile) (i : Agent n)
    (a b x : Point) (within : x ∈ Icc a b) (fa fb : ℝ)
    (leftKnown : (profile i).value 0 a = fa) (rightKnown : (profile i).value 0 b = fb)
    (h : DetHistory n) (known : BoundaryKnown h x) :
    let result := (orientedValueQuery kind i x fa fb).run oracle h
    PrefixTrace profile h result.2 ∧
    result.1 = orientedCumulative kind (cakeProfile profile i) a b x ∧
    AddedCuts h result.2 = 0 ∧ AddedEvals h result.2 = 1 := by
  obtain ⟨trace, value, cuts, evals⟩ := IntervalProgram.evalPrefix_spec profile oracle truth h i x known
  simp only [orientedValueQuery, IntervalProgram.run_bind, IntervalProgram.run]
  refine ⟨trace, ?_, cuts, evals⟩
  cases kind
  · rw [value, ← leftKnown, prefixGap profile i within.1]
    rfl
  · rw [value, ← rightKnown, prefixGap profile i within.2]
    rfl

def splitIncrement {n : ℕ} (kind : Kind) (profile : NormalizedProfile n)
    (group left : Finset (Agent n)) (a x b : Point) (i : Agent n) : ℝ :=
  let μ := cakeProfile profile i
  let old := μ.eval a b / (group.card : ℝ)
  let new := if i ∈ left then μ.eval a x / (left.card : ℝ)
    else μ.eval x b / ((group.card - left.card : ℕ) : ℝ)
  match kind with
  | .cake => new - old
  | .burntCake => old - new

private def canonicalAgents {n : ℕ} (roster : Finset (Agent n)) :
    Fin roster.card ≃o roster :=
  roster.orderIsoOfFin rfl

private def rankByValue {n : ℕ} (roster : Finset (Agent n)) (score : Agent n → ℝ) :
    Fin roster.card ≃ roster :=
  (Tuple.sort (fun j => score (canonicalAgents roster j))).trans (canonicalAgents roster).toEquiv

private theorem rankByValue_mono {n : ℕ} (roster : Finset (Agent n)) (score : Agent n → ℝ) :
    Monotone (fun i => score (rankByValue roster score i)) :=
  Tuple.monotone_sort (fun j => score (canonicalAgents roster j))

private def rankScore {n : ℕ} (roster : Finset (Agent n)) (score : Agent n → ℝ) (index : ℕ) : ℝ :=
  if hi : index < roster.card then score (rankByValue roster score ⟨index, hi⟩) else 0

private theorem rankScore_eq {n : ℕ} (roster : Finset (Agent n)) (score : Agent n → ℝ)
    (j : Fin roster.card) :
    rankScore roster score j = score (rankByValue roster score j) := by
  simp only [rankScore, dite_eq_left j.isLt]

private def rankBlock {n : ℕ} (roster : Finset (Agent n)) (score : Agent n → ℝ)
    (lo hi : ℕ) (bounded : hi ≤ roster.card) : Finset (Agent n) :=
  let indices : Finset ℕ := Finset.Ico lo hi
  let image : indices ↪ Agent n :=
    ⟨fun j => (rankByValue roster score ⟨j.val, (Finset.mem_Ico.mp j.2).2.trans_le bounded⟩).val,
      fun _ _ h => Subtype.ext (congrArg Fin.val
        ((rankByValue roster score).injective (Subtype.ext h)))⟩
  indices.attach.map image

private theorem mem_rankBlock {n : ℕ} (roster : Finset (Agent n)) (score : Agent n → ℝ)
    (lo hi : ℕ) (bounded : hi ≤ roster.card) (i : Agent n) :
    i ∈ rankBlock roster score lo hi bounded ↔
      ∃ j : Fin roster.card, lo ≤ j.val ∧ j.val < hi ∧ (rankByValue roster score j).val = i := by
  unfold rankBlock
  constructor
  · intro mem
    obtain ⟨⟨j, hj⟩, _, eq⟩ := Finset.mem_map.mp mem
    obtain ⟨low, high⟩ := Finset.mem_Ico.mp hj
    exact ⟨⟨j, high.trans_le bounded⟩, low, high, eq⟩
  · rintro ⟨j, low, high, eq⟩
    exact Finset.mem_map.mpr ⟨⟨j, Finset.mem_Ico.mpr ⟨low, high⟩⟩, Finset.mem_attach _ _, eq⟩

private theorem rankBlock_subset {n : ℕ} (roster : Finset (Agent n)) (score : Agent n → ℝ)
    (lo hi : ℕ) (bounded : hi ≤ roster.card) : rankBlock roster score lo hi bounded ⊆ roster := by
  intro i mem
  obtain ⟨j, _, _, rfl⟩ := (mem_rankBlock roster score lo hi bounded i).mp mem
  exact (rankByValue roster score j).property

private theorem rankBlock_card {n : ℕ} (roster : Finset (Agent n)) (score : Agent n → ℝ)
    (lo hi : ℕ) (bounded : hi ≤ roster.card) :
    (rankBlock roster score lo hi bounded).card = hi - lo := by
  simp [rankBlock, Nat.card_Ico]

private theorem rankBlock_union {n : ℕ} (roster : Finset (Agent n)) (score : Agent n → ℝ)
    (lo mid hi : ℕ) (loMid : lo ≤ mid) (midHi : mid ≤ hi) (bounded : hi ≤ roster.card) :
    rankBlock roster score lo mid (midHi.trans bounded) ∪ rankBlock roster score mid hi bounded =
      rankBlock roster score lo hi bounded := by
  ext i
  simp only [Finset.mem_union, mem_rankBlock]
  constructor
  · rintro (⟨j, low, high, eq⟩ | ⟨j, low, high, eq⟩)
    · exact ⟨j, low, high.trans_le midHi, eq⟩
    · exact ⟨j, loMid.trans low, high, eq⟩
  · rintro ⟨j, low, high, eq⟩
    by_cases before : j.val < mid
    · exact Or.inl ⟨j, low, before, eq⟩
    · exact Or.inr ⟨j, le_of_not_gt before, high, eq⟩

private theorem rankBlock_disjoint {n : ℕ} (roster : Finset (Agent n)) (score : Agent n → ℝ)
    {lo mid hi : ℕ} (midHi : mid ≤ hi) (bounded : hi ≤ roster.card) :
    Disjoint (rankBlock roster score lo mid (midHi.trans bounded))
      (rankBlock roster score mid hi bounded) := by
  rw [Finset.disjoint_left]
  intro i first second
  obtain ⟨a, _, ha, ea⟩ := (mem_rankBlock roster score lo mid _ i).mp first
  obtain ⟨b, hb, _, eb⟩ := (mem_rankBlock roster score mid hi _ i).mp second
  have eq := (rankByValue roster score).injective (Subtype.ext (ea.trans eb.symm))
  subst b
  omega

private theorem rankBlock_full {n : ℕ} (roster : Finset (Agent n)) (score : Agent n → ℝ) :
    rankBlock roster score 0 roster.card le_rfl = roster := by
  apply Finset.Subset.antisymm (rankBlock_subset _ _ _ _ _)
  intro i mem
  obtain ⟨j, eq⟩ := (rankByValue roster score).surjective ⟨i, mem⟩
  exact (mem_rankBlock roster score _ _ _ i).mpr ⟨j, Nat.zero_le _, j.isLt,
    congrArg Subtype.val eq⟩

private theorem rankBlock_order {n : ℕ} (roster : Finset (Agent n)) (score : Agent n → ℝ)
    {lo mid hi : ℕ} (midHi : mid ≤ hi) (bounded : hi ≤ roster.card)
    {a b : Agent n}
    (left : a ∈ rankBlock roster score lo mid (midHi.trans bounded))
    (right : b ∈ rankBlock roster score mid hi bounded) :
    score a ≤ score b := by
  obtain ⟨j, _, ji, rfl⟩ := (mem_rankBlock roster score lo mid _ a).mp left
  obtain ⟨k, ki, _, rfl⟩ := (mem_rankBlock roster score mid hi _ b).mp right
  exact rankByValue_mono roster score (show j ≤ k from (ji.trans_le ki).le)

private theorem rankBlock_sum {n : ℕ} (roster : Finset (Agent n)) (score : Agent n → ℝ)
    (lo hi : ℕ) (bounded : hi ≤ roster.card) :
    (∑ i ∈ rankBlock roster score lo hi bounded, score i) =
      ∑ j ∈ Finset.Ico lo hi, rankScore roster score j := by
  unfold rankBlock
  rw [Finset.sum_map]
  calc
    _ = ∑ j ∈ (Finset.Ico lo hi).attach, rankScore roster score j.val := by
      apply Finset.sum_congr rfl
      intro j _
      exact (rankScore_eq roster score ⟨j, (Finset.mem_Ico.mp j.2).2.trans_le bounded⟩).symm
    _ = _ := Finset.sum_attach _ _

private def rankedCenter {n : ℕ} (roster : Finset (Agent n)) (score : Agent n → ℝ)
    (lo hi : ℕ) : ℝ :=
  (∑ j ∈ Finset.Ico lo hi, rankScore roster score j) / ((hi - lo : ℕ) : ℝ)

private theorem rankedCenter_secants {n : ℕ} (roster : Finset (Agent n))
    (f : ℝ → Agent n → ℝ) {lo hi : ℕ} (nonempty : lo < hi) (bounded : hi ≤ roster.card)
    {K V : ℝ}
    (slope : ∀ z ∈ Icc 0 V, ∀ w ∈ Icc 0 V, z ≤ w → ∀ i ∈ roster,
      (w - z) / K ≤ f w i - f z i ∧ f w i - f z i ≤ K * (w - z)) :
    ∀ z ∈ Icc 0 V, ∀ w ∈ Icc 0 V, z ≤ w →
      (w - z) / K ≤ rankedCenter roster (f w) lo hi - rankedCenter roster (f z) lo hi ∧
      rankedCenter roster (f w) lo hi - rankedCenter roster (f z) lo hi ≤ K * (w - z) := by
  intro z hz w hw hzw
  have pointwise (j : ℕ) (mem : j ∈ Finset.Ico lo hi) :
      (w-z)/K ≤ rankScore roster (f w) j - rankScore roster (f z) j ∧
      rankScore roster (f w) j - rankScore roster (f z) j ≤ K * (w-z) := by
    have index := (Finset.mem_Ico.mp mem).2.trans_le bounded
    let k : Fin roster.card := ⟨j, index⟩
    have r := orderedValue_secants (fun z j => f z (canonicalAgents roster j)) k
      (fun z hz w hw order i => slope z hz w hw order _ (canonicalAgents roster i).property)
      z hz w hw hzw
    simpa only [rankScore, dite_eq_left index, orderedValue, rankByValue, Equiv.trans_apply,
      OrderIso.coe_toEquiv] using r
  let width : ℝ := ((hi - lo : ℕ) : ℝ)
  have pos : 0 < width := by
    dsimp [width]
    exact_mod_cast Nat.sub_pos_of_lt nonempty
  have lower : (∑ _j ∈ Finset.Ico lo hi, (w-z)/K) ≤
      ∑ j ∈ Finset.Ico lo hi, (rankScore roster (f w) j - rankScore roster (f z) j) :=
    Finset.sum_le_sum fun j member => (pointwise j member).1
  have upper : (∑ j ∈ Finset.Ico lo hi, (rankScore roster (f w) j - rankScore roster (f z) j)) ≤
      ∑ _j ∈ Finset.Ico lo hi, K * (w-z) :=
    Finset.sum_le_sum fun j member => (pointwise j member).2
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico] at lower upper
  unfold rankedCenter
  rw [← sub_div, ← Finset.sum_sub_distrib]
  exact ⟨(le_div_iff₀ pos).2 (by simpa only [mul_comm] using lower),
    (div_le_iff₀ pos).2 (by simpa only [mul_comm] using upper)⟩

private theorem rankedCenter_sign {n : ℕ} (roster : Finset (Agent n))
    (f : Agent n → ℝ) {lo hi : ℕ} (nonempty : lo < hi) (bounded : hi ≤ roster.card) :
    ((∀ i ∈ roster, f i < 0) → rankedCenter roster f lo hi < 0) ∧
    ((∀ i ∈ roster, 0 < f i) → 0 < rankedCenter roster f lo hi) := by
  let width : ℝ := ((hi - lo : ℕ) : ℝ)
  have pos : 0 < width := by
    dsimp [width]
    exact_mod_cast Nat.sub_pos_of_lt nonempty
  have members : (Finset.Ico lo hi).Nonempty := ⟨lo, Finset.mem_Ico.mpr ⟨le_rfl, nonempty⟩⟩
  refine ⟨?_, ?_⟩
  · intro h
    apply div_neg_of_neg_of_pos _ pos
    apply Finset.sum_neg
    · intro j mem
      have jlt := (Finset.mem_Ico.mp mem).2.trans_le bounded
      rw [rankScore, dite_eq_left jlt]
      exact h _ (rankByValue roster f ⟨j, jlt⟩).property
    · exact members
  · intro h
    apply div_pos _ pos
    apply Finset.sum_pos
    · intro j mem
      have jlt := (Finset.mem_Ico.mp mem).2.trans_le bounded
      rw [rankScore, dite_eq_left jlt]
      exact h _ (rankByValue roster f ⟨j, jlt⟩).property
    · exact members

private theorem intermediate_root_of_secants (g : ℝ → ℝ) {K V : ℝ}
    (Kpos : 0 < K) (Vpos : 0 ≤ V) (left : g 0 ≤ 0) (right : 0 ≤ g V)
    (slope : ∀ z ∈ Icc 0 V, ∀ w ∈ Icc 0 V, z ≤ w →
      (w - z) / K ≤ g w - g z ∧ g w - g z ≤ K * (w - z)) :
    ∃ x ∈ Icc 0 V, g x = 0 := by
  have lipschitz : LipschitzOnWith K.toNNReal g (Icc 0 V) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    simp only [Real.dist_eq, Real.coe_toNNReal _ Kpos.le]
    rcases le_total z w with h | h
    · obtain ⟨lo, hi⟩ := slope z hz w hw h
      have nonneg : 0 ≤ (w-z)/K := div_nonneg (sub_nonneg.mpr h) Kpos.le
      rw [abs_of_nonpos (by linarith : g z - g w ≤ 0), abs_of_nonpos (sub_nonpos.mpr h)]
      linarith
    · obtain ⟨lo, hi⟩ := slope w hw z hz h
      have nonneg : 0 ≤ (z-w)/K := div_nonneg (sub_nonneg.mpr h) Kpos.le
      rw [abs_of_nonneg (by linarith : 0 ≤ g z - g w), abs_of_nonneg (sub_nonneg.mpr h)]
      exact hi
  exact intermediate_value_Icc Vpos lipschitz.continuousOn ⟨left, right⟩

private def forcedLeft {n : ℕ} (roster good : Finset (Agent n)) (score : Agent n → ℝ) :
    Finset (Agent n) :=
  (roster \ good).filter fun i => 0 ≤ score i

private def routingCutoff {n : ℕ} (roster good : Finset (Agent n)) (score : Agent n → ℝ) : ℕ :=
  good.card - (roster.card / 2 - (forcedLeft roster good score).card)

private def rankedLeft {n : ℕ} (roster good : Finset (Agent n)) (score : Agent n → ℝ) :
    Finset (Agent n) :=
  forcedLeft roster good score ∪
    rankBlock good score (routingCutoff roster good score) good.card le_rfl

private theorem routedLeft_spec {n : ℕ} (roster good : Finset (Agent n)) (score : Agent n → ℝ)
    (contained : good ⊆ roster) (few : roster.card - good.card ≤ roster.card / 2) :
    let L := rankedLeft roster good score
    L ⊆ roster ∧ L.card = roster.card / 2 ∧
      (∀ i ∈ roster, i ∉ good → (i ∈ L ↔ 0 ≤ score i)) ∧
      L ∩ good = rankBlock good score (routingCutoff roster good score) good.card le_rfl := by
  classical
  let F := forcedLeft roster good score
  let S := rankBlock good score (routingCutoff roster good score) good.card le_rfl
  have forced : F ⊆ roster \ good := Finset.filter_subset _ _
  have similar : S ⊆ good := rankBlock_subset _ _ _ _ _
  have disjoint : Disjoint F S := by
    rw [Finset.disjoint_left]
    intro i hf hs
    exact (Finset.mem_sdiff.mp (forced hf)).2 (similar hs)
  have bound : F.card ≤ roster.card - good.card :=
    (Finset.card_le_card forced).trans_eq (Finset.card_sdiff_of_subset contained)
  have rosterCounts := Finset.card_le_card contained
  have cardS : S.card = roster.card / 2 - F.card := by
    change (rankBlock good score (routingCutoff roster good score) good.card le_rfl).card = _
    rw [rankBlock_card]
    unfold routingCutoff
    dsimp only [F] at bound ⊢
    omega
  change F ∪ S ⊆ roster ∧ (F ∪ S).card = roster.card / 2 ∧
    (∀ i ∈ roster, i ∉ good → (i ∈ F ∪ S ↔ 0 ≤ score i)) ∧ (F ∪ S) ∩ good = S
  refine ⟨Finset.union_subset (forced.trans Finset.sdiff_subset) (similar.trans contained), ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint disjoint, cardS]
    omega
  · intro i inRoster outside
    have h : i ∉ S := fun hi => outside (similar hi)
    simp [F, forcedLeft, inRoster, outside, h]
  · ext i
    constructor
    · intro mem
      obtain ⟨union, within⟩ := Finset.mem_inter.mp mem
      obtain hf | hs := Finset.mem_union.mp union
      · exact ((Finset.mem_sdiff.mp (forced hf)).2 within).elim
      · exact hs
    · intro mem
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ mem, similar mem⟩

private theorem routingCutoff_between {n : ℕ} (roster good : Finset (Agent n))
    (score : Agent n → ℝ) (contained : good ⊆ roster)
    (few : roster.card - good.card ≤ roster.card / 2) :
    let t := roster.card - good.card
    let q := roster.card - roster.card / 2
    q - t ≤ routingCutoff roster good score ∧ routingCutoff roster good score ≤ q := by
  have force : (forcedLeft roster good score).card ≤ roster.card - good.card :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_sdiff_of_subset contained)
  have contained' := Finset.card_le_card contained
  dsimp only [routingCutoff]
  omega

def ScalarSearch.intervalProgram {n : ℕ} (sample : ℝ → IntervalProgram n ℝ) :
    ScalarSearch → IntervalProgram n ℝ
  | .done z => .done z
  | .sample z next => (sample z).bind fun value => (next value).intervalProgram sample

theorem ScalarSearch.intervalProgram_spec {n : ℕ} (profile : NormalizedProfile n)
    (oracle : RobertsonWebb.Oracle (Agent n)) (g : ℝ → ℝ)
    (search : ScalarSearch) (sample : ℝ → IntervalProgram n ℝ) (cuts evals : ℕ)
    (good : DetHistory n → Prop)
    (preserve : ∀ h h', PrefixTrace profile h h' → good h → good h')
    (sound : ∀ z ∈ (search.run g).2, ∀ h, good h →
      let result := (sample z).run oracle h
      PrefixTrace profile h result.2 ∧ result.1 = g z ∧
      AddedCuts h result.2 ≤ cuts ∧ AddedEvals h result.2 ≤ evals)
    (h : DetHistory n) (start : good h) :
    let output := (search.intervalProgram sample).run oracle h
    PrefixTrace profile h output.2 ∧ output.1 = (search.run g).1 ∧
      AddedCuts h output.2 ≤ cuts * (search.run g).2.length ∧
      AddedEvals h output.2 ≤ evals * (search.run g).2.length := by
  induction search generalizing h with
  | done z =>
    exact ⟨PrefixTrace.nil h, rfl, by simp [AddedCuts, ScalarSearch.run, intervalProgram, IntervalProgram.run],
      by simp [AddedEvals, ScalarSearch.run, intervalProgram, IntervalProgram.run]⟩
  | sample z next ih =>
    let seen := (sample z).run oracle h
    obtain ⟨queryTrace, eq, queryCuts, queryEvals⟩ :=
      sound z (List.mem_cons_self ..) h start
    have tailSound (w : ℝ) (member : w ∈ ((next (g z)).run g).2) :
        ∀ h', good h' →
          let result := (sample w).run oracle h'
          PrefixTrace profile h' result.2 ∧ result.1 = g w ∧
            AddedCuts h' result.2 ≤ cuts ∧ AddedEvals h' result.2 ≤ evals :=
      sound w (List.mem_cons_of_mem _ member)
    obtain ⟨traceTail, same, cutTail, evalTail⟩ :=
      ih (g z) tailSound seen.2 (preserve h seen.2 queryTrace start)
    simp only [intervalProgram, IntervalProgram.run_bind, eq, ScalarSearch.run, List.length_cons,
      Nat.mul_succ]
    refine ⟨queryTrace.trans traceTail, same, ?_, ?_⟩
    · rw [PrefixTrace.addedCuts_trans queryTrace traceTail]
      simpa only [Nat.add_comm] using Nat.add_le_add queryCuts cutTail
    · rw [PrefixTrace.addedEvals_trans queryTrace traceTail]
      simpa only [Nat.add_comm] using Nat.add_le_add queryEvals evalTail

def scoresAt {n : ℕ} (kind : Kind) (roster : Finset (Agent n)) (x : Point)
    (fa fb target : Agent n → ℝ) : IntervalProgram n (Agent n → ℝ) :=
  IntervalProgram.queryAgents
    (fun i => (orientedValueQuery kind i x (fa i) (fb i)).bind fun v => .done (v - target i))
    roster.toList (fun _ => 0)

theorem scoresAt_spec {n : ℕ} (kind : Kind) (profile : NormalizedProfile n)
    (oracle : RobertsonWebb.Oracle (Agent n)) (truth : oracle.Valid profile)
    (roster : Finset (Agent n)) (a b x : Point) (fa fb target : Agent n → ℝ)
    (inside : x ∈ Icc a b)
    (knownValues : ∀ i ∈ roster, (profile i).value 0 a = fa i ∧ (profile i).value 0 b = fb i)
    (h : DetHistory n) (known : BoundaryKnown h x) :
    let output := (scoresAt kind roster x fa fb target).run oracle h
    PrefixTrace profile h output.2 ∧
      (∀ i ∈ roster, output.1 i = orientedCumulative kind (cakeProfile profile i) a b x - target i) ∧
      AddedCuts h output.2 = 0 ∧ AddedEvals h output.2 ≤ roster.card := by
  let query (i : Agent n) := (orientedValueQuery kind i x (fa i) (fb i)).bind
    fun v => .done (v - target i)
  let check (i : Agent n) (v : ℝ) (_ : DetHistory n) :=
    v = orientedCumulative kind (cakeProfile profile i) a b x - target i
  have hQuery (i : Agent n) (member : i ∈ roster.toList) (entry : DetHistory n)
      (marked : BoundaryKnown entry x) :
      let result := (query i).run oracle entry
      PrefixTrace profile entry result.2 ∧ check i result.1 result.2 ∧
        AddedCuts entry result.2 ≤ 0 ∧ AddedEvals entry result.2 ≤ 1 := by
    obtain ⟨knownA, knownB⟩ := knownValues i (Finset.mem_toList.mp member)
    obtain ⟨trace, answer, cutCount, evalCount⟩ := orientedValueQuery_spec kind profile oracle truth i
      a b x inside (fa i) (fb i) knownA knownB entry marked
    simp only [query, IntervalProgram.run_bind, IntervalProgram.run]
    refine ⟨trace, ?_, cutCount.le, evalCount.le⟩
    unfold check
    rw [answer]
  obtain ⟨trace, answer, _, cuts, evals⟩ := IntervalProgram.queryAgents_spec oracle query check 0 1
    roster.toList (fun entry => BoundaryKnown entry x)
    (fun _ _ t hx => t.preservesKnown hx) (fun _ _ _ _ _ hv => hv) hQuery (fun _ => 0) h known
  refine ⟨trace, fun i hi => answer i (Finset.mem_toList.mpr hi), ?_, ?_⟩
  · simpa only [scoresAt, query, Nat.mul_zero, Nat.le_zero] using cuts
  · simpa only [scoresAt, query, Nat.mul_one, Finset.length_toList] using evals

def takeSampleMark {n : ℕ} (kind : Kind) (a b : Point) (fa fb z : Agent n → ℝ)
    (sample : Finset (Agent n)) : IntervalProgram n (Agent n → Point) :=
  IntervalProgram.queryAgents
    (fun i => coordinateMark kind i a b (fa i) (fb i) (z i))
    sample.toList (fun _ => a)

theorem takeSampleMark_spec {n : ℕ} (kind : Kind) (profile : NormalizedProfile n)
    (oracle : RobertsonWebb.Oracle (Agent n)) (truth : oracle.Valid profile)
    (sample : Finset (Agent n)) (a b : Point) (ordered : a ≤ b) (fa fb z : Agent n → ℝ)
    (coordinates : ∀ i ∈ sample, z i ∈ Icc 0 (fb i - fa i))
    (knownValues : ∀ i ∈ sample, (profile i).value 0 a = fa i ∧ (profile i).value 0 b = fb i)
    (h : DetHistory n) (knownA : BoundaryKnown h a) (knownB : BoundaryKnown h b) :
    let output := (takeSampleMark kind a b fa fb z sample).run oracle h
    PrefixTrace profile h output.2 ∧
      (∀ i ∈ sample, output.1 i ∈ Icc a b ∧ BoundaryKnown output.2 (output.1 i) ∧
        orientedCumulative kind (cakeProfile profile i) a b (output.1 i) = z i) ∧
      AddedCuts h output.2 ≤ sample.card ∧ AddedEvals h output.2 = 0 := by
  let query (i : Agent n) := coordinateMark kind i a b (fa i) (fb i) (z i)
  let check (i : Agent n) (x : Point) (entry : DetHistory n) :=
    x ∈ Icc a b ∧ BoundaryKnown entry x ∧ orientedCumulative kind (cakeProfile profile i) a b x = z i
  let start (entry : DetHistory n) := BoundaryKnown entry a ∧ BoundaryKnown entry b
  have hQuery (i : Agent n) (member : i ∈ sample.toList) (entry : DetHistory n)
      (marked : start entry) :
      let result := (query i).run oracle entry
      PrefixTrace profile entry result.2 ∧ check i result.1 result.2 ∧
        AddedCuts entry result.2 ≤ 1 ∧ AddedEvals entry result.2 ≤ 0 := by
    have member' := Finset.mem_toList.mp member
    obtain ⟨va, vb⟩ := knownValues i member'
    obtain ⟨trace, within, atMark, answer, cuts, evals⟩ := coordinateMark_spec kind profile oracle truth
      i a b ordered (fa i) (fb i) (z i) va vb (coordinates i member') entry marked.1 marked.2
    exact ⟨trace, ⟨within, atMark, answer⟩, cuts, evals.le⟩
  obtain ⟨trace, answer, _, cuts, evals⟩ := IntervalProgram.queryAgents_spec oracle query check 1 0
    sample.toList start (fun _ _ t hx => ⟨t.preservesKnown hx.1, t.preservesKnown hx.2⟩)
    (fun _ _ _ _ t hx => ⟨hx.1, t.preservesKnown hx.2.1, hx.2.2⟩)
    hQuery (fun _ => a) h ⟨knownA, knownB⟩
  refine ⟨trace, fun i hi => answer i (Finset.mem_toList.mpr hi), ?_, ?_⟩
  · simpa only [takeSampleMark, query, Nat.mul_one, Finset.length_toList] using cuts
  · simpa only [takeSampleMark, query, Nat.mul_zero, Nat.le_zero] using evals

private def standardTarget (kind : Kind) (p q k : ℕ) (mass : ℝ) : ℝ :=
  match kind with
  | .cake => ((p : ℝ) / k) * mass
  | .burntCake => ((q : ℝ) / k) * mass

private def physicalScore (kind : Kind) (p q k : ℕ) (μ : CakeMeasure)
    (a x b : Point) : ℝ :=
  orientedCumulative kind μ a b x - standardTarget kind p q k (μ.eval a b)

theorem splitIncrement_score {n : ℕ} (kind : Kind) (profile : NormalizedProfile n)
    (group left : Finset (Agent n)) (p q : ℕ)
    (leftSize : left.card = p) (hp : 0 < p) (hq : 0 < q) (size : group.card = p + q)
    (a x b : Point) (within : x ∈ Icc a b) (i : Agent n) :
    let d := physicalScore kind p q group.card (cakeProfile profile i) a x b
    splitIncrement kind profile group left a x b i = if i ∈ left then d / p else -d / q := by
  let μ := cakeProfile profile i
  have p0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have q0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have k0 : (p : ℝ) + q ≠ 0 := by positivity
  have sum := μ.eval_add within.1 within.2
  have rightSize : group.card - left.card = q := by omega
  dsimp only
  unfold splitIncrement physicalScore
  rw [rightSize, leftSize, size, Nat.cast_add]
  by_cases chosen : i ∈ left <;> cases kind <;>
    simp only [chosen, ite_true, ite_false, orientedCumulative, standardTarget, Nat.cast_add]
  · field_simp
  · rw [← sum]
    field_simp
    ring
  · rw [← sum]
    field_simp
    ring
  · field_simp
    ring

/-- Every sampled agent on the relevant side contributes a fixed portion of
the residual scale, regardless of its final assigned side. -/
theorem sampled_increment_bound {ι : Type} [DecidableEq ι] (good side : Finset ι) (subset : side ⊆ good)
    (left : Finset ι) (score : ι → ℝ) (p q k K D s : ℝ)
    (pPos : 0 < p) (qPos : 0 < q) (kPos : 0 < k) (KPos : 0 < K) (Dpos : 0 ≤ D)
    (pk : p ≤ k) (qk : q ≤ k) (sampleHalf : s / 2 ≤ (side.card : ℝ))
    (enough : ∀ i ∈ side, D / K^2 ≤ |score i|) :
    s * D / (2 * K^2 * k) ≤
      ∑ i ∈ good, |if i ∈ left then score i / p else -score i / q| := by
  classical
  let u := D / K^2
  have uNonneg : 0 ≤ u := by positivity
  have individual (i : ι) (mem : i ∈ side) :
      u / k ≤ |if i ∈ left then score i / p else -score i / q| := by
    by_cases chosen : i ∈ left
    · rw [ite_eq_left chosen, abs_div, abs_of_pos pPos]
      exact (div_le_div_of_nonneg_left uNonneg pPos pk).trans
        (div_le_div_of_nonneg_right (enough i mem) pPos.le)
    · rw [ite_eq_right chosen, abs_div, abs_neg, abs_of_pos qPos]
      exact (div_le_div_of_nonneg_left uNonneg qPos qk).trans
        (div_le_div_of_nonneg_right (enough i mem) qPos.le)
  have many : (∑ _i ∈ side, u / k) ≤
      ∑ i ∈ side, |if i ∈ left then score i / p else -score i / q| :=
    Finset.sum_le_sum fun i hi => individual i hi
  have more : (∑ i ∈ side, |if i ∈ left then score i / p else -score i / q|) ≤
      ∑ i ∈ good, |if i ∈ left then score i / p else -score i / q| :=
    Finset.sum_le_sum_of_subset_of_nonneg subset fun i _ _ => abs_nonneg _
  rw [Finset.sum_const, nsmul_eq_mul] at many
  calc
    _ = (s/2) * (u/k) := by dsimp [u]; ring
    _ ≤ (side.card : ℝ) * (u/k) := mul_le_mul_of_nonneg_right sampleHalf (by positivity)
    _ ≤ _ := many.trans more

private def assignedScore {ι : Type} [DecidableEq ι] (left : Finset ι)
    (d : ι → ℝ) (p q : ℝ) (i : ι) : ℝ :=
  if i ∈ left then d i / p else -d i / q

private theorem sum_partition {ι : Type} [DecidableEq ι] (good L R : Finset ι)
    (cover : L ∪ R = good) (disjoint : Disjoint L R) (f : ι → ℝ) :
    (∑ i ∈ good, f i) = (∑ i ∈ L, f i) + ∑ i ∈ R, f i := by
  rw [← cover, Finset.sum_union disjoint]

private theorem sum_assigned_loss {ι : Type} [DecidableEq ι] (good L R : Finset ι)
    (cover : L ∪ R = good) (disjoint : Disjoint L R) (d : ι → ℝ) (p q : ℝ) :
    (∑ i ∈ good, max 0 (-assignedScore L d p q i)) =
      (∑ i ∈ L, max 0 (-d i / p)) + ∑ i ∈ R, max 0 (d i / q) := by
  rw [sum_partition good L R cover disjoint]
  congr 1
  · apply Finset.sum_congr rfl
    intro i member
    simp [assignedScore, member, neg_div]
  · apply Finset.sum_congr rfl
    intro i member
    have h : i ∉ L := fun mem => Finset.disjoint_left.mp disjoint mem member
    simp [assignedScore, h, neg_div]

private theorem sum_eq_abs_sub_twice_loss {ι : Type} (roster : Finset ι) (d : ι → ℝ) :
    (∑ i ∈ roster, d i) =
      (∑ i ∈ roster, |d i|) - 2 * ∑ i ∈ roster, max 0 (-d i) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases nonneg : 0 ≤ d i
  · simp [abs_of_nonneg nonneg, max_eq_left (neg_nonpos.mpr nonneg)]
  · have h : d i ≤ 0 := le_of_not_ge nonneg
    simp [abs_of_nonpos h, max_eq_right (neg_nonneg.mpr h)]
    ring

private theorem score_pure_gain {ι : Type} [DecidableEq ι] (good left right : Finset ι)
    (cover : left ∪ right = good) (disjoint : Disjoint left right) (d : ι → ℝ)
    (g p q K : ℝ) (pPos : 0 < p) (qPos : 0 < q) (Kpos : 0 < K)
    (leftSize : (left.card : ℝ) = p) (rightSize : (right.card : ℝ) = q)
    (low : ∀ i ∈ right, d i ≤ g) (high : ∀ i ∈ left, g ≤ d i)
    (residual : 8 * (K + 1) * |g| ≤ ∑ i ∈ good, |assignedScore left d p q i|) :
    K / (K + 1) * (∑ i ∈ good, |assignedScore left d p q i|) ≤
      ∑ i ∈ good, assignedScore left d p q i := by
  let H := ∑ i ∈ good, |assignedScore left d p q i|
  let B := ∑ i ∈ good, max 0 (-assignedScore left d p q i)
  have loss : B ≤ |g| := by
    unfold B
    rw [sum_assigned_loss good left right cover disjoint]
    exact pure_rank_loss left right d g p q pPos qPos leftSize rightSize high low
  have gain : (∑ i ∈ good, assignedScore left d p q i) = H - 2 * B :=
    sum_eq_abs_sub_twice_loss good _
  have Kplus : 0 < K + 1 := by positivity
  have bump : 2 * B ≤ H / (K + 1) := by
    apply (le_div_iff₀ Kplus).2
    have first := mul_le_mul_of_nonneg_right loss Kplus.le
    nlinarith only [first, residual, show 0 ≤ (K + 1) * |g| by positivity]
  rw [gain]
  calc
    _ = H - H / (K + 1) := by field_simp; ring
    _ ≤ _ := by linarith

private theorem sum_assigned_score {ι : Type} [DecidableEq ι] {good L R : Finset ι}
    (cover : L ∪ R = good) (disjoint : Disjoint L R) (d : ι → ℝ) (p q : ℝ) :
    (∑ i ∈ good, assignedScore L d p q i) =
      (∑ i ∈ L, d i) / p - (∑ i ∈ R, d i) / q := by
  rw [sum_partition good L R cover disjoint, Finset.sum_div, Finset.sum_div, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i member
    simp [assignedScore, member, neg_div]
  · apply Finset.sum_congr rfl
    intro i member
    have h : i ∉ L := fun mem => Finset.disjoint_left.mp disjoint mem member
    simp [assignedScore, h, neg_div]

private theorem sum_assigned_abs {ι : Type} [DecidableEq ι] {good L R : Finset ι}
    (cover : L ∪ R = good) (disjoint : Disjoint L R) (d : ι → ℝ) {p q : ℝ}
    (pPos : 0 < p) (qPos : 0 < q) :
    (∑ i ∈ good, |assignedScore L d p q i|) =
      (∑ i ∈ L, |d i|) / p + (∑ i ∈ R, |d i|) / q := by
  rw [sum_partition good L R cover disjoint, Finset.sum_div, Finset.sum_div]
  congr 1
  · apply Finset.sum_congr rfl
    intro i member
    simp [assignedScore, member, abs_div, abs_of_pos pPos]
  · apply Finset.sum_congr rfl
    intro i member
    have h : i ∉ L := fun mem => Finset.disjoint_left.mp disjoint mem member
    simp [assignedScore, h, abs_div, abs_of_pos qPos]

private theorem centered_outer_signs {ι : Type} [DecidableEq ι]
    (lower midR midL upper : Finset ι) (score : ι → ℝ)
    (midExists : (midL ∪ midR).Nonempty) (midDisjoint : Disjoint midL midR)
    (zero : (∑ i ∈ midL, score i) + (∑ i ∈ midR, score i) = 0)
    (low : ∀ i ∈ lower, ∀ j ∈ midL ∪ midR, score i ≤ score j)
    (high : ∀ i ∈ upper, ∀ j ∈ midL ∪ midR, score j ≤ score i) :
    (∀ i ∈ lower, score i ≤ 0) ∧ (∀ i ∈ upper, 0 ≤ score i) := by
  have total : (∑ i ∈ midL ∪ midR, score i) = 0 := by
    rwa [Finset.sum_union midDisjoint]
  have existsLow : ∃ i ∈ midL ∪ midR, score i ≤ 0 := by
    by_contra! h
    have positive := Finset.sum_pos h midExists
    linarith
  have existsHigh : ∃ i ∈ midL ∪ midR, 0 ≤ score i := by
    by_contra! h
    have negative := Finset.sum_neg h midExists
    linarith
  obtain ⟨i, hi, hLow⟩ := existsLow
  obtain ⟨j, hj, hHigh⟩ := existsHigh
  exact ⟨fun l hm => (low l hm i hi).trans hLow, fun u hm => hHigh.trans (high u hm j hj)⟩

private theorem score_mixed_gain {ι : Type} [DecidableEq ι]
    (good lower midR midL upper : Finset ι) (score : ι → ℝ)
    (part : (upper ∪ midL) ∪ (lower ∪ midR) = good)
    (sep : Disjoint (upper ∪ midL) (lower ∪ midR))
    (leftDisj : Disjoint upper midL) (rightDisj : Disjoint lower midR)
    (midDisj : Disjoint midL midR)
    (g p q t K : ℝ) (K1 : 1 ≤ K) (pPos : 0 < p) (pLeQ : p ≤ q)
    (withinOne : q - p ≤ 1) (many : 1 ≤ t)
    (few : t ≤ p / (2 * (K + 1)))
    (lowSize : (lower.card : ℝ) = q - t) (upSize : (upper.card : ℝ) = p - t)
    (midSize : (midL.card : ℝ) + (midR.card : ℝ) = t)
    (leftSize : ((upper ∪ midL).card : ℝ) ≤ p)
    (rightSize : ((lower ∪ midR).card : ℝ) ≤ q)
    (centerZero : (∑ i ∈ midL, (score i - g)) + (∑ i ∈ midR, (score i - g)) = 0)
    (low : ∀ i ∈ lower, ∀ j ∈ midL ∪ midR, score i ≤ score j)
    (high : ∀ i ∈ upper, ∀ j ∈ midL ∪ midR, score j ≤ score i)
    (order : ∀ i ∈ midR, ∀ j ∈ midL, score i ≤ score j)
    (residual : 8 * (K + 1) * |g| ≤ ∑ i ∈ good, |assignedScore (upper ∪ midL) score p q i|) :
    (K - 1) / (K + 1) * (∑ i ∈ good, |assignedScore (upper ∪ midL) score p q i|) ≤
      ∑ i ∈ good, assignedScore (upper ∪ midL) score p q i := by
  let L := upper ∪ midL
  let R := lower ∪ midR
  let centered (i : ι) := score i - g
  let ratio := (p - t) / q
  have Kplus : 0 < K + 1 := by linarith
  have qPos : 0 < q := pPos.trans_le pLeQ
  have few' := (le_div_iff₀ (show 0 < 2 * (K + 1) by positivity)).1 few
  have massProd : 0 ≤ t * (K - 1) := mul_nonneg (by linarith) (by linarith)
  have pt : 0 < p - t := by nlinarith only [few', many, K1, massProd]
  have αpos : 0 ≤ ratio := div_nonneg pt.le qPos.le
  have αone : ratio ≤ 1 := (div_le_one qPos).2 (by linarith)
  have nonempty : (midL ∪ midR).Nonempty := by
    by_contra! empty
    have sum := Finset.card_union_of_disjoint midDisj
    rw [empty, Finset.card_empty] at sum
    have n1 : midL.card = 0 := by omega
    have n2 : midR.card = 0 := by omega
    rw [n1, n2, Nat.cast_zero] at midSize
    linarith
  have down : ∀ i ∈ lower, ∀ j ∈ midL ∪ midR, centered i ≤ centered j :=
    fun i hi j hj => sub_le_sub_right (low i hi j hj) _
  have up : ∀ i ∈ upper, ∀ j ∈ midL ∪ midR, centered j ≤ centered i :=
    fun i hi j hj => sub_le_sub_right (high i hi j hj) _
  obtain ⟨lowSign, upSign⟩ := centered_outer_signs lower midR midL upper centered nonempty
    midDisj centerZero down up
  have bound := mixed_centered_gain lower midR midL upper centered p q t pt (by linarith)
    pLeQ lowSize upSize midSize centerZero lowSign upSign
    (fun i hi j hm => down i hi j (Finset.mem_union.mpr hm))
    (fun i hi j hm => up i hi j (Finset.mem_union.mpr hm))
    (fun i hi j hj => sub_le_sub_right (order i hi j hj) _)
  have weighted : ratio * (∑ i ∈ good, |assignedScore L centered p q i|) ≤
      ∑ i ∈ good, assignedScore L centered p q i := by
    rw [sum_assigned_abs part sep centered pPos qPos, sum_assigned_score part sep centered p q]
    rw [Finset.sum_union leftDisj, Finset.sum_union leftDisj,
      Finset.sum_union rightDisj, Finset.sum_union rightDisj]
    exact bound
  have distance : (∑ i ∈ good, |assignedScore L score p q i - assignedScore L centered p q i|) ≤
      2 * |g| := by
    rw [sum_partition good L R part sep]
    have leftTerm : (∑ i ∈ L, |assignedScore L score p q i - assignedScore L centered p q i|) =
        (L.card : ℝ) * (|g| / p) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro i hi
      simp [assignedScore, hi, centered, sub_div, abs_div, abs_of_pos pPos]
    have rightTerm : (∑ i ∈ R, |assignedScore L score p q i - assignedScore L centered p q i|) =
        (R.card : ℝ) * (|g| / q) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro i hi
      have none : i ∉ L := fun hc => Finset.disjoint_left.mp sep hc hi
      rw [assignedScore, assignedScore, ite_eq_right none, ite_eq_right none]
      have eq : -score i / q - -(centered i) / q = -g / q := by unfold centered; ring
      rw [eq, abs_div, abs_neg, abs_of_pos qPos]
    rw [leftTerm, rightTerm]
    have hL := mul_le_mul_of_nonneg_right leftSize (show 0 ≤ |g|/p by positivity)
    have hR := mul_le_mul_of_nonneg_right rightSize (show 0 ≤ |g|/q by positivity)
    have cancelL : p * (|g|/p) = |g| := by field_simp
    have cancelR : q * (|g|/q) = |g| := by field_simp
    rw [cancelL] at hL
    rw [cancelR] at hR
    exact (add_le_add hL hR).trans_eq (by ring)
  let H := ∑ i ∈ good, |assignedScore L score p q i|
  have perturbation :
      ratio * H - 4 * |g| ≤ ∑ i ∈ good, assignedScore L score p q i := by
    have := centered_gain_perturbation good _ _ ratio (2 * |g|) αpos αone weighted distance
    linarith only [this]
  have atLeast : K / (K + 1) ≤ ratio := by
    have qpt : q - p + t ≤ 2 * t := by linarith
    have margin := mul_le_mul_of_nonneg_right qpt Kplus.le
    have qBound : (q - p + t) * (K + 1) ≤ q := by nlinarith only [few', margin, pLeQ]
    exact (div_le_div_iff₀ Kplus qPos).2 (by linarith only [qBound])
  have massNonneg : 0 ≤ H := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have preferable := mul_le_mul_of_nonneg_right atLeast massNonneg
  have charge : 4 * |g| ≤ H / (K + 1) := by
    apply (le_div_iff₀ Kplus).2
    change 8 * (K + 1) * |g| ≤ H at residual
    nlinarith only [residual, show 0 ≤ (K + 1) * |g| by positivity]
  have diff : (K - 1) / (K + 1) * H = K / (K + 1) * H - H / (K + 1) := by ring
  rw [diff]
  exact (by linarith only [preferable, charge] : _ ≤ ratio * H - 4 * |g|).trans perturbation

private def pureCenterBand (q : ℕ) : ℕ × ℕ := (q - 1, q + 1)

private def centerBand (q t : ℕ) : ℕ × ℕ :=
  if t = 0 then pureCenterBand q else (q - t, q)

private def referenceOrder (kind : Kind) (x : Point) : ℝ :=
  match kind with
  | .cake => x.val
  | .burntCake => -x.val

private def medianAgent {n : ℕ} (kind : Kind) (sample : Finset (Agent n))
    (nonempty : sample.Nonempty) (mark : Agent n → Point) : Agent n :=
  let mid : Fin sample.card := ⟨(sample.card - 1)/2, by
    have := Finset.card_pos.mpr nonempty
    omega⟩
  rankByValue sample (fun i => referenceOrder kind (mark i)) mid

private theorem medianAgent_mem {n : ℕ} (kind : Kind) (sample : Finset (Agent n))
    (nonempty : sample.Nonempty) (mark : Agent n → Point) :
    medianAgent kind sample nonempty mark ∈ sample :=
  (rankByValue _ _ _).property

private def selectedSample {n : ℕ} (good : Finset (Agent n)) (s : ℕ) (size : s ≤ good.card) :
    Finset (Agent n) := rankBlock good (fun _ => 0) 0 s size

private theorem selectedSample_card {n : ℕ} (good : Finset (Agent n)) (s : ℕ)
    (size : s ≤ good.card) : (selectedSample good s size).card = s := by
  simp [selectedSample, rankBlock_card]

private theorem selectedSample_subset {n : ℕ} (good : Finset (Agent n)) (s : ℕ)
    (size : s ≤ good.card) : selectedSample good s size ⊆ good :=
  rankBlock_subset _ _ _ _ _

private abbrev existsRelativeSearch : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ V K R z₀ y₀ : ℝ, 1 ≤ K → 1 ≤ R → z₀ ∈ Icc 0 V → y₀ ≠ 0 →
    ∃ search : ScalarSearch, ∀ g : ℝ → ℝ,
      g z₀ = y₀ →
      (∃ r ∈ Icc 0 V, g r = 0) →
      (∀ z ∈ Icc 0 V, ∀ w ∈ Icc 0 V, z ≤ w →
        (w - z) / K ≤ g w - g z ∧ g w - g z ≤ K * (w - z)) →
      let result := search.run g
      let trialRange := Icc 0 V ∩ uIcc (z₀ - K * y₀) (z₀ - y₀ / K)
      result.1 ∈ result.2 ∧
      (∀ z ∈ result.2, z ∈ trialRange ∧ (z - z₀) * y₀ < 0 ∧
        |y₀| / K ≤ |z - z₀|) ∧
      |g result.1| ≤ |y₀| / (16 * K ^ (2 : ℝ) * (K + 1) * R) ∧
      (result.2.length : ℝ) ≤ C * gamma K R

private theorem relativeSearchExists : existsRelativeSearch :=
  exists_root_search 16 2 (by norm_num) (by norm_num)

private def relativeSearch (V K R z₀ y₀ : ℝ) (hK : 1 ≤ K) (hR : 1 ≤ R)
    (start : z₀ ∈ Icc 0 V) (residual : y₀ ≠ 0) : ScalarSearch :=
  Classical.choose ((Classical.choose_spec relativeSearchExists).2 V K R z₀ y₀ hK hR start residual)

private theorem relativeSearch_spec (V K R z₀ y₀ : ℝ) (hK : 1 ≤ K) (hR : 1 ≤ R)
    (start : z₀ ∈ Icc 0 V) (residual : y₀ ≠ 0) (g : ℝ → ℝ)
    (initial : g z₀ = y₀) (root : ∃ r ∈ Icc 0 V, g r = 0)
    (slope : ∀ z ∈ Icc 0 V, ∀ w ∈ Icc 0 V, z ≤ w →
      (w - z) / K ≤ g w - g z ∧ g w - g z ≤ K * (w - z)) :
    let result := (relativeSearch V K R z₀ y₀ hK hR start residual).run g
    let trialRange := Icc 0 V ∩ uIcc (z₀ - K * y₀) (z₀ - y₀ / K)
    result.1 ∈ result.2 ∧
    (∀ z ∈ result.2, z ∈ trialRange ∧ (z - z₀) * y₀ < 0 ∧
      |y₀| / K ≤ |z - z₀|) ∧
    |g result.1| ≤ |y₀| / (16 * K ^ (2 : ℝ) * (K + 1) * R) ∧
    (result.2.length : ℝ) ≤ Classical.choose relativeSearchExists * gamma K R :=
  Classical.choose_spec ((Classical.choose_spec relativeSearchExists).2
    V K R z₀ y₀ hK hR start residual) g initial root slope

private def finishSplit {n : ℕ} (kind : Kind) (group good : Finset (Agent n)) (x : Point)
    (fa fb target : Agent n → ℝ) : IntervalProgram n (Point × Finset (Agent n)) :=
  (scoresAt kind group x fa fb target).bind fun score =>
    .done (x, rankedLeft group good score)

private def sampleCenter {n : ℕ} (kind : Kind) (a b : Point)
    (fa fb target : Agent n → ℝ) (good : Finset (Agent n)) (reference : Agent n)
    (band : ℕ × ℕ) (z : ℝ) : IntervalProgram n ℝ :=
  (coordinateMark kind reference a b (fa reference) (fb reference) z).bind fun x =>
    (scoresAt kind good x fa fb target).bind fun score =>
      .done (rankedCenter good score band.1 band.2)

private def splitTree {n : ℕ} (kind : Kind) (group good : Finset (Agent n))
    (a b : Point) (fa fb : Agent n → ℝ) (s : ℕ) (spos : 0 < s) (size : s ≤ good.card) (K : ℝ) :
    IntervalProgram n (Point × Finset (Agent n)) := by
  let k := group.card
  let p := k / 2
  let q := k - p
  let band := centerBand q (k - good.card)
  let S := selectedSample good s size
  let target (i : Agent n) := standardTarget kind p q k (fb i - fa i)
  let R : ℝ := (k : ℝ) / s
  have nonempty : S.Nonempty := Finset.card_pos.mp (by
    change 0 < (selectedSample good s size).card
    rwa [selectedSample_card])
  exact (takeSampleMark kind a b fa fb target S).bind fun mark =>
    let h := medianAgent kind S nonempty mark
    let x₀ := mark h
    let z₀ := target h
    let V := fb h - fa h
    (scoresAt kind good x₀ fa fb target).bind fun observed =>
      let y₀ := rankedCenter good observed band.1 band.2
      if H : 1 ≤ K ∧ 1 ≤ R ∧ z₀ ∈ Icc 0 V ∧ y₀ ≠ 0 then
        let search := relativeSearch V K R z₀ y₀ H.1 H.2.1 H.2.2.1 H.2.2.2
        (search.intervalProgram (sampleCenter kind a b fa fb target good h band)).bind fun z =>
          (coordinateMark kind h a b (fa h) (fb h) z).bind fun x =>
            finishSplit kind group good x fa fb target
      else finishSplit kind group good x₀ fa fb target

private theorem rankByValue_congr {n : ℕ} (roster : Finset (Agent n))
    {f g : Agent n → ℝ} (agree : ∀ i ∈ roster, f i = g i) :
    rankByValue roster f = rankByValue roster g := by
  have eq : (fun j => f (canonicalAgents roster j)) = (fun j => g (canonicalAgents roster j)) :=
    funext fun j => agree _ (canonicalAgents roster j).property
  unfold rankByValue
  rw [eq]

private theorem rankedCenter_congr {n : ℕ} (roster : Finset (Agent n))
    {f g : Agent n → ℝ} (agree : ∀ i ∈ roster, f i = g i) (lo hi : ℕ) :
    rankedCenter roster f lo hi = rankedCenter roster g lo hi := by
  unfold rankedCenter
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold rankScore
  by_cases bound : j < roster.card
  · rw [dite_eq_left bound, dite_eq_left bound, rankByValue_congr roster agree]
    exact agree _ (rankByValue roster g ⟨j, bound⟩).property
  · simp [bound]

private theorem rankBlock_congr {n : ℕ} (roster : Finset (Agent n))
    {f g : Agent n → ℝ} (agree : ∀ i ∈ roster, f i = g i)
    (lo hi : ℕ) (bound : hi ≤ roster.card) :
    rankBlock roster f lo hi bound = rankBlock roster g lo hi bound := by
  ext i
  simp only [mem_rankBlock, rankByValue_congr roster agree]

private theorem rankedLeft_congr {n : ℕ} (group good : Finset (Agent n))
    (subset : good ⊆ group) {f g : Agent n → ℝ} (agree : ∀ i ∈ group, f i = g i) :
    rankedLeft group good f = rankedLeft group good g := by
  have sets : forcedLeft group good f = forcedLeft group good g := by
    ext i
    simp only [forcedLeft, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun ⟨h, pos⟩ => ⟨h, by rwa [← agree i h.1]⟩, fun ⟨h, pos⟩ =>
      ⟨h, by rwa [agree i h.1]⟩⟩
  have same : routingCutoff group good f = routingCutoff group good g := by
    simp [routingCutoff, sets]
  unfold rankedLeft
  rw [sets, same, rankBlock_congr good (fun i hi => agree i (subset hi))]

private theorem sampleCenter_spec {n : ℕ} (kind : Kind) (profile : NormalizedProfile n)
    (oracle : RobertsonWebb.Oracle (Agent n)) (truth : oracle.Valid profile)
    (a b : Point) (ordered : a ≤ b) (fa fb target : Agent n → ℝ) (good : Finset (Agent n))
    (reference : Agent n) (refGood : reference ∈ good) (band : ℕ × ℕ) (z : ℝ)
    (values : ∀ i ∈ good, (profile i).value 0 a = fa i ∧ (profile i).value 0 b = fb i)
    (coords : z ∈ Icc 0 (fb reference - fa reference)) (f : Agent n → ℝ)
    (ordinateMatch : ∀ x ∈ Icc a b,
      orientedCumulative kind (cakeProfile profile reference) a b x = z →
      ∀ i ∈ good, orientedCumulative kind (cakeProfile profile i) a b x - target i = f i)
    (h : DetHistory n) (knownA : BoundaryKnown h a) (knownB : BoundaryKnown h b) :
    let output := (sampleCenter kind a b fa fb target good reference band z).run oracle h
    PrefixTrace profile h output.2 ∧ output.1 = rankedCenter good f band.1 band.2 ∧
      AddedCuts h output.2 ≤ 1 ∧ AddedEvals h output.2 ≤ good.card := by
  let marked := (coordinateMark kind reference a b (fa reference) (fb reference) z).run oracle h
  obtain ⟨mTrace, inside, known, markVal, mCuts, mEvals⟩ := coordinateMark_spec kind profile oracle
    truth reference a b ordered (fa reference) (fb reference) z (values reference refGood).1
    (values reference refGood).2 coords h knownA knownB
  let scores := (scoresAt kind good marked.1 fa fb target).run oracle marked.2
  obtain ⟨sTrace, observed, sCuts, sEvals⟩ := scoresAt_spec kind profile oracle truth good a b
    marked.1 fa fb target inside values marked.2 known
  simp only [sampleCenter, IntervalProgram.run_bind, IntervalProgram.run]
  change PrefixTrace profile h scores.2 ∧
    rankedCenter good scores.1 band.1 band.2 = rankedCenter good f band.1 band.2 ∧
    AddedCuts h scores.2 ≤ 1 ∧ AddedEvals h scores.2 ≤ good.card
  refine ⟨mTrace.trans sTrace, ?_, ?_, ?_⟩
  · exact rankedCenter_congr good (fun i hi =>
      (observed i hi).trans (ordinateMatch marked.1 inside markVal i hi)) _ _
  · rw [PrefixTrace.addedCuts_trans mTrace sTrace, sCuts, add_zero]
    exact mCuts
  · rw [PrefixTrace.addedEvals_trans mTrace sTrace, mEvals, zero_add]
    exact sEvals

private theorem finishSplit_spec {n : ℕ} (kind : Kind) (profile : NormalizedProfile n)
    (oracle : RobertsonWebb.Oracle (Agent n)) (truth : oracle.Valid profile)
    (group good : Finset (Agent n)) (insideRoster : good ⊆ group)
    (a b x : Point) (inside : x ∈ Icc a b) (fa fb target : Agent n → ℝ)
    (values : ∀ i ∈ group, (profile i).value 0 a = fa i ∧ (profile i).value 0 b = fb i)
    (h : DetHistory n) (known : BoundaryKnown h x) :
    let output := (finishSplit kind group good x fa fb target).run oracle h
    PrefixTrace profile h output.2 ∧ output.1.1 = x ∧ BoundaryKnown output.2 x ∧
      output.1.2 = rankedLeft group good (fun i =>
        orientedCumulative kind (cakeProfile profile i) a b x - target i) ∧
      AddedCuts h output.2 = 0 ∧ AddedEvals h output.2 ≤ group.card := by
  obtain ⟨trace, score, cuts, evals⟩ := scoresAt_spec kind profile oracle truth group a b x fa fb
    target inside values h known
  simp only [finishSplit, IntervalProgram.run_bind, IntervalProgram.run]
  exact ⟨trace, trivial, trace.preservesKnown known, rankedLeft_congr group good insideRoster score,
    cuts, evals⟩

private theorem rankScore_mono {n : ℕ} (roster : Finset (Agent n)) (score : Agent n → ℝ)
    {a b : ℕ} (ordered : a ≤ b) (bound : b < roster.card) :
    rankScore roster score a ≤ rankScore roster score b := by
  rw [rankScore, rankScore, dite_eq_left (ordered.trans_lt bound), dite_eq_left bound]
  exact rankByValue_mono roster score (show (⟨a, ordered.trans_lt bound⟩ : Fin roster.card) ≤
    ⟨b, bound⟩ from ordered)

private theorem rankBlock_compare_index {n : ℕ} (roster : Finset (Agent n))
    (score : Agent n → ℝ) (lo hi : ℕ) (bounded : hi ≤ roster.card) {i : Agent n}
    (member : i ∈ rankBlock roster score lo hi bounded) :
    rankScore roster score lo ≤ score i ∧ score i ≤ rankScore roster score (hi - 1) := by
  obtain ⟨j, low, high, rfl⟩ := (mem_rankBlock roster score lo hi bounded i).mp member
  rw [← rankScore_eq roster score j]
  exact ⟨rankScore_mono roster score low j.isLt,
    rankScore_mono roster score (by omega) (by omega)⟩

private theorem plainCenter_band {n : ℕ} (roster : Finset (Agent n)) (score : Agent n → ℝ)
    (q : ℕ) (qPos : 0 < q) :
    rankedCenter roster score (q - 1) (q + 1) =
      (rankScore roster score (q-1) + rankScore roster score q) / 2 := by
  unfold rankedCenter
  have shape : Finset.Ico (q - 1) (q + 1) = {q-1, q} := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [shape, Finset.sum_insert (by simp; omega), Finset.sum_singleton,
    show q + 1 - (q - 1) = 2 by omega]
  norm_num

private theorem pure_routing_score {n : ℕ} (group : Finset (Agent n)) (score : Agent n → ℝ)
    (K : ℝ) (Kpos : 0 < K) (groupLarge : 2 ≤ group.card)
    (p q : ℕ) (pEq : p = group.card / 2) (qEq : q = group.card - p)
    (residual : 8 * (K + 1) * |rankedCenter group score (q - 1) (q + 1)| ≤
      ∑ i ∈ group, |assignedScore (rankedLeft group group score) score p q i|) :
    K / (K + 1) * (∑ i ∈ group, |assignedScore (rankedLeft group group score) score p q i|) ≤
      ∑ i ∈ group, assignedScore (rankedLeft group group score) score p q i := by
  let g := rankedCenter group score (q-1) (q+1)
  have pPos : 0 < p := by omega
  have qPos : 0 < q := by omega
  have qlt : q < group.card := by omega
  let L := rankBlock group score q group.card le_rfl
  let R := rankBlock group score 0 q qlt.le
  have left : rankedLeft group group score = L := by
    have clear : forcedLeft group group score = ∅ := by simp [forcedLeft]
    have cut : routingCutoff group group score = q := by
      unfold routingCutoff
      rw [clear, Finset.card_empty, Nat.sub_zero]
      omega
    simp [rankedLeft, clear, cut, L]
  have cover : L ∪ R = group := by
    rw [Finset.union_comm]
    exact (rankBlock_union group score 0 q group.card (Nat.zero_le _) qlt.le le_rfl).trans
      (rankBlock_full group score)
  have separate : Disjoint L R := (rankBlock_disjoint group score qlt.le le_rfl).symm
  have leftSize : (L.card : ℝ) = p := by
    dsimp [L]
    rw [rankBlock_card, show group.card - q = p by omega]
  have rightSize : (R.card : ℝ) = q := by
    dsimp [R]
    rw [rankBlock_card, Nat.sub_zero]
  have sorted := rankScore_mono group score (show q - 1 ≤ q by omega) qlt
  have leftScores (i : Agent n) (member : i ∈ L) : g ≤ score i := by
    have min := (rankBlock_compare_index group score q group.card le_rfl member).1
    unfold g
    rw [plainCenter_band group score q qPos]
    linarith
  have rightScores (i : Agent n) (member : i ∈ R) : score i ≤ g := by
    have max := (rankBlock_compare_index group score 0 q qlt.le member).2
    unfold g
    rw [plainCenter_band group score q qPos]
    linarith
  rw [left] at residual ⊢
  exact score_pure_gain group L R cover separate score g p q K
    (by exact_mod_cast pPos) (by exact_mod_cast qPos) Kpos leftSize rightSize
    rightScores leftScores residual

private theorem oriented_monotoneByReference (kind : Kind) (μ : CakeMeasure) {a b x y : Point}
    (insideX : x ∈ Icc a b) (insideY : y ∈ Icc a b)
    (ordered : referenceOrder kind x ≤ referenceOrder kind y) :
    orientedCumulative kind μ a b x ≤ orientedCumulative kind μ a b y := by
  cases kind
  · exact μ.monotone_eval_right a (show x ≤ y from ordered)
  · have yx : y ≤ x := by
      change -(x : ℝ) ≤ -(y : ℝ) at ordered
      exact (show (y : ℝ) ≤ (x : ℝ) from neg_le_neg_iff.mp ordered)
    have add := μ.eval_add yx insideX.2
    have positive : 0 ≤ μ.eval y x := ENNReal.toReal_nonneg
    change μ.eval x b ≤ μ.eval y b
    linarith

private theorem scalar_score_family {n : ℕ} (kind : Kind) (profile : NormalizedProfile n)
    (good : Finset (Agent n)) (K : ℝ) (K1 : 1 ≤ K) (similar : KSimilar K good profile)
    (a b : Point) (ordered : a ≤ b) (reference : Agent n) (refGood : reference ∈ good)
    (target : Agent n → ℝ) :
    let V := (cakeProfile profile reference).eval a b
    ∃ f : ℝ → Agent n → ℝ,
      (∀ x ∈ Icc a b, ∀ i ∈ good,
        f (orientedCumulative kind (cakeProfile profile reference) a b x) i =
          orientedCumulative kind (cakeProfile profile i) a b x - target i) ∧
      (∀ z ∈ Icc 0 V, ∀ w ∈ Icc 0 V, z ≤ w → ∀ i ∈ good,
        (w - z) / K ≤ f w i - f z i ∧ f w i - f z i ≤ K * (w - z)) := by
  classical
  let V := (cakeProfile profile reference).eval a b
  have each (i : Agent n) (member : i ∈ good) :=
    exists_coordinate_cumulative kind K1 similar member refGood ordered
  let F (i : Agent n) : ℝ → ℝ :=
    if member : i ∈ good then Classical.choose (each i member) else fun _ => 0
  let f (z : ℝ) (i : Agent n) := F i z - target i
  refine ⟨f, ?_, ?_⟩
  · intro x hx i member
    simp only [f, F, dite_eq_left member]
    rw [(Classical.choose_spec (each i member)).1 x hx]
  · intro z hz w hw order i member
    simp only [f, F, dite_eq_left member]
    have bound := (Classical.choose_spec (each i member)).2 z hz w hw order
    constructor <;> linarith [bound.1, bound.2]

private theorem sampled_center_scale {n : ℕ} (kind : Kind) (profile : NormalizedProfile n)
    (sample good : Finset (Agent n)) (sampleNonempty : sample.Nonempty)
    (sampleInside : sample ⊆ good) (a b : Point) (target : Agent n → ℝ) (K : ℝ) (Kpos : 0 < K)
    (marks : Agent n → Point)
    (marked : ∀ i ∈ sample, marks i ∈ Icc a b ∧
      orientedCumulative kind (cakeProfile profile i) a b (marks i) = target i)
    (f : ℝ → Agent n → ℝ)
    (ordinateMatch : ∀ x ∈ Icc a b, ∀ i ∈ good,
      f (orientedCumulative kind (cakeProfile profile (medianAgent kind sample sampleNonempty marks))
          a b x) i = orientedCumulative kind (cakeProfile profile i) a b x - target i)
    (z₀ z D : ℝ) (_Dpos : 0 < D)
    (refCoordinate : z₀ = target (medianAgent kind sample sampleNonempty marks))
    (distance : D / K ≤ |z-z₀|)
    (slopesUp : z₀ ≤ z → ∀ i ∈ good, (z-z₀)/K ≤ f z i - f z₀ i)
    (slopesDown : z ≤ z₀ → ∀ i ∈ good, (z₀-z)/K ≤ f z₀ i - f z i) :
    ∃ side ⊆ sample, (sample.card : ℝ) / 2 ≤ side.card ∧
      ∀ i ∈ side, D / K^2 ≤ |f z i| := by
  let score := fun i => referenceOrder kind (marks i)
  let s := sample.card
  let m := (s - 1) / 2
  have spos : 0 < s := Finset.card_pos.mpr sampleNonempty
  have mlt : m < s := by dsimp [m]; omega
  let representative := medianAgent kind sample sampleNonempty marks
  have atSample : representative ∈ sample := medianAgent_mem kind sample sampleNonempty marks
  have physical := (marked representative atSample).1
  have observed :=
    (marked representative atSample).2
  have initial (i : Agent n) (member : i ∈ good) :
      f z₀ i = orientedCumulative kind (cakeProfile profile i) a b (marks representative) - target i := by
    rw [refCoordinate, ← observed]
    exact ordinateMatch _ physical i member
  have lead : rankScore sample score m = score representative :=
    rankScore_eq sample score ⟨m, mlt⟩
  have squared : D / K^2 = (D/K)/K := by ring
  rw [squared]
  rcases le_total z₀ z with up | down
  · let side := rankBlock sample score 0 (m+1) (Nat.succ_le_of_lt mlt)
    have hass := rankBlock_subset sample score 0 (m+1) (Nat.succ_le_of_lt mlt)
    refine ⟨side, hass, ?_, ?_⟩
    · have count : side.card = m+1 := by
        dsimp [side]
        rw [rankBlock_card, Nat.sub_zero]
      have atLeast : s ≤ 2 * (m + 1) := by dsimp [m]; omega
      rw [count]
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      exact_mod_cast (show s ≤ (m + 1) * 2 by omega)
    · intro i member
      have inSample := hass member
      have scoreOrder := (rankBlock_compare_index sample score 0 (m+1) (Nat.succ_le_of_lt mlt) member).2
      rw [Nat.add_sub_cancel, lead] at scoreOrder
      have grows := oriented_monotoneByReference kind (cakeProfile profile i)
        (marked i inSample).1 physical scoreOrder
      rw [(marked i inSample).2, ← sub_nonneg, ← initial i (sampleInside inSample)] at grows
      have step := slopesUp up i (sampleInside inSample)
      rw [abs_of_nonneg (sub_nonneg.mpr up)] at distance
      have weak := div_le_div_of_nonneg_right distance Kpos.le
      have nonneg : 0 ≤ f z i := by linarith [div_nonneg (sub_nonneg.mpr up) Kpos.le]
      rw [abs_of_nonneg nonneg]
      linarith
  · let side := rankBlock sample score m s le_rfl
    have hass := rankBlock_subset sample score m s le_rfl
    refine ⟨side, hass, ?_, ?_⟩
    · have count : side.card = s - m := rankBlock_card _ _ _ _ _
      rw [count]
      have atLeast : s ≤ 2 * (s - m) := by dsimp [m]; omega
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      exact_mod_cast (show s ≤ (s - m) * 2 by omega)
    · intro i member
      have inSample := hass member
      have scoreOrder := (rankBlock_compare_index sample score m s le_rfl member).1
      rw [lead] at scoreOrder
      have grows := oriented_monotoneByReference kind (cakeProfile profile i)
        physical (marked i inSample).1 scoreOrder
      rw [(marked i inSample).2, ← sub_nonpos, ← initial i (sampleInside inSample)] at grows
      have step := slopesDown down i (sampleInside inSample)
      rw [abs_of_nonpos (sub_nonpos.mpr down), neg_sub] at distance
      have weak := div_le_div_of_nonneg_right distance Kpos.le
      have nonpos : f z i ≤ 0 := by linarith [div_nonneg (sub_nonneg.mpr down) Kpos.le]
      rw [abs_of_nonpos nonpos]
      linarith

private theorem order_blocks {n : ℕ} (agents : Finset (Agent n)) (score : Agent n → ℝ)
    {l₀ l₁ r₀ r₁ : ℕ} (between : l₁ ≤ r₀) (lb : l₁ ≤ agents.card) (rb : r₁ ≤ agents.card)
    {i j : Agent n} (left : i ∈ rankBlock agents score l₀ l₁ lb)
    (right : j ∈ rankBlock agents score r₀ r₁ rb) : score i ≤ score j := by
  obtain ⟨a, _, low, rfl⟩ := (mem_rankBlock agents score l₀ l₁ lb i).mp left
  obtain ⟨b, high, _, rfl⟩ := (mem_rankBlock agents score r₀ r₁ rb j).mp right
  exact rankByValue_mono agents score (show a ≤ b from (low.trans_le (between.trans high)).le)

private theorem mixed_routing_score {n : ℕ} (group good : Finset (Agent n)) (score : Agent n → ℝ)
    (K : ℝ) (K1 : 1 ≤ K) (sub : good ⊆ group)
    (groupLarge : 2 ≤ group.card) (p q t : ℕ)
    (pEq : p = group.card / 2) (qEq : q = group.card - p)
    (tEq : t = group.card - good.card) (positive : 0 < t)
    (few : (t : ℝ) ≤ (p : ℝ) / (2 * (K + 1)))
    (residual : 8 * (K + 1) * |rankedCenter good score (q - t) q| ≤
      ∑ i ∈ good, |assignedScore (rankedLeft group good score) score p q i|) :
    (K-1)/(K+1) * (∑ i ∈ good, |assignedScore (rankedLeft group good score) score p q i|) ≤
      ∑ i ∈ good, assignedScore (rankedLeft group good score) score p q i := by
  let g := rankedCenter good score (q-t) q
  have inGroup := Finset.card_le_card sub
  have pPos : 0 < p := by omega
  have pq : p ≤ q := by omega
  have Kp : 0 < 2 * (K + 1) := by positivity
  have enough := (le_div_iff₀ Kp).1 few
  have mulNonneg : 0 ≤ (t : ℝ) * (K - 1) := by positivity
  have hv : (t : ℝ) < p := by
    have tpos : 1 ≤ (t : ℝ) := by exact_mod_cast positive
    nlinarith only [enough, mulNonneg, tpos]
  have tp : t < p := by exact_mod_cast hv
  have mbound : q ≤ good.card := by omega
  let cut := routingCutoff group good score
  obtain ⟨lowerNat, upperNat⟩ := routingCutoff_between group good score sub
    (by omega : group.card - good.card ≤ group.card / 2)
  have lowerBound : q - t ≤ cut := by simpa only [qEq, pEq, tEq, cut] using lowerNat
  have upperBound : cut ≤ q := by simpa only [qEq, pEq, cut] using upperNat
  have left1 : q - t ≤ good.card := (Nat.sub_le _ _).trans mbound
  have left2 : cut ≤ good.card := upperBound.trans mbound
  let lower := rankBlock good score 0 (q-t) left1
  let midR := rankBlock good score (q-t) cut left2
  let midL := rankBlock good score cut q mbound
  let upper := rankBlock good score q good.card le_rfl
  let totalL := rankBlock good score cut good.card le_rfl
  let totalR := rankBlock good score 0 cut left2
  have leftJoin : upper ∪ midL = totalL := by
    rw [Finset.union_comm]
    exact rankBlock_union good score cut q good.card upperBound mbound le_rfl
  have rightJoin : lower ∪ midR = totalR :=
    rankBlock_union good score 0 (q-t) cut (Nat.zero_le _) lowerBound left2
  have together : totalL ∪ totalR = good := by
    rw [Finset.union_comm]
    exact (rankBlock_union good score 0 cut good.card (Nat.zero_le _) left2 le_rfl).trans
      (rankBlock_full good score)
  have sep : Disjoint totalL totalR := (rankBlock_disjoint good score left2 le_rfl).symm
  have lowSize : (lower.card : ℝ) = (q : ℝ) - t := by
    dsimp [lower]
    rw [rankBlock_card, Nat.sub_zero, Nat.cast_sub (tp.le.trans pq)]
  have upSize : (upper.card : ℝ) = (p : ℝ) - t := by
    dsimp [upper]
    rw [rankBlock_card, show good.card - q = p-t by omega, Nat.cast_sub tp.le]
  have midSize : (midL.card : ℝ) + (midR.card : ℝ) = t := by
    dsimp [midL, midR]
    rw [rankBlock_card, rankBlock_card]
    exact_mod_cast (show q - cut + (cut - (q-t)) = t by omega)
  have leftSize : ((upper ∪ midL).card : ℝ) ≤ p := by
    rw [leftJoin]
    dsimp [totalL]
    rw [rankBlock_card]
    exact_mod_cast (show good.card - cut ≤ p by omega)
  have rightSize : ((lower ∪ midR).card : ℝ) ≤ q := by
    rw [rightJoin]
    dsimp [totalR]
    rw [rankBlock_card, Nat.sub_zero]
    exact_mod_cast upperBound
  have midSep : Disjoint midL midR := (rankBlock_disjoint good score upperBound mbound).symm
  have midJoin : midL ∪ midR = rankBlock good score (q-t) q mbound := by
    rw [Finset.union_comm]
    exact rankBlock_union good score (q-t) cut q lowerBound upperBound mbound
  have zero : (∑ i ∈ midL, (score i - g)) + (∑ i ∈ midR, (score i - g)) = 0 := by
    rw [← Finset.sum_union midSep, midJoin, Finset.sum_sub_distrib, rankBlock_sum,
      Finset.sum_const, nsmul_eq_mul, rankBlock_card]
    unfold g rankedCenter
    rw [show q - (q-t) = t by omega]
    have nonzero : (t : ℝ) ≠ 0 := by exact_mod_cast positive.ne'
    field_simp
    ring
  have membership : rankedLeft group good score ∩ good = totalL := by
    exact (routedLeft_spec group good score sub
      (by omega : group.card - good.card ≤ group.card / 2)).2.2.2
  have agree (i : Agent n) (within : i ∈ good) :
      assignedScore (rankedLeft group good score) score (p : ℝ) q i =
        assignedScore totalL score p q i := by
    have eq : i ∈ rankedLeft group good score ↔ i ∈ totalL := by
      rw [← membership, Finset.mem_inter, and_iff_left within]
    simp only [assignedScore, eq]
  have sumEq :
      (∑ i ∈ good, assignedScore (rankedLeft group good score) score (p : ℝ) q i) =
        ∑ i ∈ good, assignedScore totalL score (p : ℝ) q i :=
    Finset.sum_congr rfl agree
  have absEq :
      (∑ i ∈ good, |assignedScore (rankedLeft group good score) score (p : ℝ) q i|) =
        ∑ i ∈ good, |assignedScore totalL score (p : ℝ) q i| :=
    Finset.sum_congr rfl fun i hi => congrArg abs (agree i hi)
  rw [absEq] at residual
  rw [absEq, sumEq]
  have route := score_mixed_gain good lower midR midL upper score
    (by rwa [leftJoin, rightJoin]) (by rwa [leftJoin, rightJoin])
    ((rankBlock_disjoint good score mbound le_rfl).symm)
    (rankBlock_disjoint good score lowerBound left2) midSep
    g (p : ℝ) q t K K1 (by exact_mod_cast pPos) (by exact_mod_cast pq)
    (by
      have cmp : (q : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast (show q ≤ p + 1 by omega)
      linarith) (by exact_mod_cast positive)
    few lowSize upSize midSize leftSize rightSize zero
    (fun i hi j hj => order_blocks good score le_rfl left1 mbound hi
      (show j ∈ rankBlock good score (q-t) q mbound from midJoin ▸ hj))
    (fun i hi j hj => order_blocks good score le_rfl mbound le_rfl
      (show j ∈ rankBlock good score (q-t) q mbound from midJoin ▸ hj) hi)
    (fun i hi j hj => order_blocks good score le_rfl left2 mbound hi hj)
    (by simpa only [leftJoin] using residual)
  simpa only [leftJoin] using route

private theorem split_target_admissible {n : ℕ} (kind : Kind) (profile : NormalizedProfile n)
    (group : Finset (Agent n)) (large : 2 ≤ group.card) (a b : Point) (ordered : a ≤ b)
    (fa fb : Agent n → ℝ) (i : Agent n)
    (faCorrect : (profile i).value 0 a = fa i) (fbCorrect : (profile i).value 0 b = fb i) :
    let p := group.card / 2
    let q := group.card - p
    standardTarget kind p q group.card (fb i - fa i) ∈ Icc 0 (fb i - fa i) := by
  let p := group.card / 2
  let q := group.card - p
  have groupPos : 0 < (group.card : ℝ) := by exact_mod_cast (show 0 < group.card by omega)
  have strictP : 0 < p ∧ p < group.card := by dsimp [p]; omega
  have strictQ : 0 < q ∧ q < group.card := by dsimp [q, p]; omega
  have base : 0 ≤ fb i - fa i := by
    rw [← fbCorrect, ← faCorrect, prefixGap profile i ordered]
    exact ENNReal.toReal_nonneg
  have halfP : 0 ≤ (p : ℝ) / group.card ∧ (p : ℝ) / group.card ≤ 1 := by
    refine ⟨by positivity, (div_le_one groupPos).2 ?_⟩
    exact_mod_cast strictP.2.le
  have halfQ : 0 ≤ (q : ℝ) / group.card ∧ (q : ℝ) / group.card ≤ 1 := by
    refine ⟨by positivity, (div_le_one groupPos).2 ?_⟩
    exact_mod_cast strictQ.2.le
  cases kind
  · refine ⟨mul_nonneg halfP.1 base, ?_⟩
    simpa only [one_mul, standardTarget, p, q] using mul_le_mul_of_nonneg_right halfP.2 base
  · refine ⟨mul_nonneg halfQ.1 base, ?_⟩
    simpa only [one_mul, standardTarget, p, q] using mul_le_mul_of_nonneg_right halfQ.2 base

private theorem target_interior {n : ℕ} (kind : Kind) (profile : NormalizedProfile n)
    (group : Finset (Agent n)) (large : 2 ≤ group.card) (a b : Point) (ordered : a ≤ b)
    (fa fb : Agent n → ℝ) (i : Agent n)
    (faCorrect : (profile i).value 0 a = fa i) (fbCorrect : (profile i).value 0 b = fb i)
    (positive : 0 < (cakeProfile profile i).eval a b) :
    let p := group.card / 2
    let q := group.card - p
    standardTarget kind p q group.card (fb i - fa i) ∈ Ioo 0 (fb i - fa i) := by
  let p := group.card / 2
  let q := group.card - p
  have groupPos : 0 < (group.card : ℝ) := by exact_mod_cast (show 0 < group.card by omega)
  have strictP : 0 < p ∧ p < group.card := by dsimp [p]; omega
  have strictQ : 0 < q ∧ q < group.card := by dsimp [q, p]; omega
  have base : 0 < fb i - fa i := by
    rwa [← fbCorrect, ← faCorrect, prefixGap profile i ordered]
  have halfP : 0 < (p : ℝ) / group.card ∧ (p : ℝ) / group.card < 1 := by
    refine ⟨div_pos (by exact_mod_cast strictP.1) groupPos, (div_lt_one groupPos).2 ?_⟩
    exact_mod_cast strictP.2
  have halfQ : 0 < (q : ℝ) / group.card ∧ (q : ℝ) / group.card < 1 := by
    refine ⟨div_pos (by exact_mod_cast strictQ.1) groupPos, (div_lt_one groupPos).2 ?_⟩
    exact_mod_cast strictQ.2
  cases kind
  · refine ⟨mul_pos halfP.1 base, ?_⟩
    simpa only [one_mul, standardTarget, p, q] using mul_lt_mul_of_pos_right halfP.2 base
  · refine ⟨mul_pos halfQ.1 base, ?_⟩
    simpa only [one_mul, standardTarget, p, q] using mul_lt_mul_of_pos_right halfQ.2 base

private theorem oriented_ends (kind : Kind) (μ : CakeMeasure) (a b : Point) :
    orientedCumulative kind μ a b (orientedStart kind a b) = 0 ∧
    orientedCumulative kind μ a b (orientedEnd kind a b) = μ.eval a b := by
  cases kind <;> simp [orientedCumulative, orientedStart, orientedEnd, CakeMeasure.eval_self]

private theorem gamma_at_least_half {K R : ℝ} (K1 : 1 ≤ K) (R1 : 1 ≤ R) :
    (1/2 : ℝ) ≤ gamma K R := by
  have term := Real.log_le_log (show (0 : ℝ) < 2 by norm_num) (show 2 ≤ K + 1 by linarith)
  have logHalf := log_two_half
  have hlog : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
  unfold gamma
  split
  · linarith
  · have nonneg :
        0 ≤ Real.log (1 + R) / (1 + max 0 (Real.log (1 / (K - 1)))) := by positivity
    linarith

private theorem centerBand_valid {n : ℕ} (group good : Finset (Agent n))
    (sub : good ⊆ group) (large : 2 ≤ group.card) (p q t : ℕ)
    (pEq : p = group.card / 2) (qEq : q = group.card - p)
    (tEq : t = group.card - good.card) (few : t ≤ p) :
    (centerBand q t).1 < (centerBand q t).2 ∧ (centerBand q t).2 ≤ good.card := by
  have h := Finset.card_le_card sub
  unfold centerBand
  by_cases hz : t = 0
  · simp only [ite_eq_left hz, pureCenterBand]
    omega
  · simp only [ite_eq_right hz]
    omega

private theorem split_from_ranked_scores {n : ℕ} (kind : Kind) (profile : NormalizedProfile n)
    (group good : Finset (Agent n)) (subset : good ⊆ group) (large : 2 ≤ group.card)
    (a b x : Point) (inside : x ∈ Icc a b)
    (score : Agent n → ℝ) (p q t : ℕ) (pEq : p = group.card / 2)
    (qEq : q = group.card - p) (tEq : t = group.card - good.card)
    (matchesScore : ∀ i ∈ group,
      score i = physicalScore kind p q group.card (cakeProfile profile i) a x b)
    (K : ℝ) (K1 : 1 ≤ K) (few : (t : ℝ) ≤ (p : ℝ) / (2 * (K + 1)))
    (residual : 8 * (K + 1) * |rankedCenter good score (centerBand q t).1 (centerBand q t).2| ≤
      ∑ i ∈ good, |assignedScore (rankedLeft group good score) score p q i|) :
    let left := rankedLeft group good score
    left ⊆ group ∧ left.card = group.card / 2 ∧
    (∀ i ∈ group, i ∉ good → 0 ≤ splitIncrement kind profile group left a x b i) ∧
    (let inc := splitIncrement kind profile group left a x b
     let ratio := if good = group then K / (K + 1) else (K - 1) / (K + 1)
     ratio * (∑ i ∈ good, |inc i|) ≤ ∑ i ∈ good, inc i) := by
  let L := rankedLeft group good score
  have pPos : 0 < p := by omega
  have qPos : 0 < q := by omega
  have p0 : 0 < (p : ℝ) := by exact_mod_cast pPos
  have q0 : 0 < (q : ℝ) := by exact_mod_cast qPos
  have KPos : 0 < K := by linarith
  have tp : t ≤ p := by
    have h := (le_div_iff₀ (show 0 < 2 * (K + 1) by positivity)).1 few
    have mp : 0 ≤ (t : ℝ) * (K - 1) := mul_nonneg (by positivity) (by linarith)
    exact_mod_cast (show (t : ℝ) ≤ p by nlinarith only [h, mp, show 0 ≤ (t : ℝ) by positivity])
  have rosterSize := Finset.card_le_card subset
  obtain ⟨contains, size, arbitrary, _⟩ := routedLeft_spec group good score subset (by omega)
  have agrees (i : Agent n) (hi : i ∈ group) :
      splitIncrement kind profile group L a x b i = assignedScore L score (p : ℝ) q i := by
    rw [splitIncrement_score kind profile group L p q (size.trans pEq.symm) pPos qPos
      (by omega) a x b inside i]
    rw [← matchesScore i hi]
    rfl
  refine ⟨contains, size, ?_, ?_⟩
  · intro i hi outside
    rw [agrees i hi, assignedScore]
    by_cases h : i ∈ L
    · rw [ite_eq_left h]
      exact div_nonneg ((arbitrary i hi outside).1 h) p0.le
    · rw [ite_eq_right h]
      have negative : score i ≤ 0 := by
        by_contra! positive
        exact h ((arbitrary i hi outside).2 positive.le)
      exact div_nonneg (neg_nonneg.mpr negative) q0.le
  · dsimp only
    have sum : ∑ i ∈ good, splitIncrement kind profile group L a x b i =
        ∑ i ∈ good, assignedScore L score (p : ℝ) q i :=
      Finset.sum_congr rfl fun i hi => agrees i (subset hi)
    have absSum : ∑ i ∈ good, |splitIncrement kind profile group L a x b i| =
        ∑ i ∈ good, |assignedScore L score (p : ℝ) q i| :=
      Finset.sum_congr rfl fun i hi => congrArg abs (agrees i (subset hi))
    rw [sum, absSum]
    by_cases equal : good = group
    · subst good
      rw [ite_eq_left rfl]
      have zero : t = 0 := by omega
      simp only [centerBand, zero, ite_true, pureCenterBand] at residual
      exact pure_routing_score group score K KPos large p q pEq qEq residual
    · rw [ite_eq_right equal]
      have cardLt : good.card < group.card := by
        exact lt_of_le_of_ne rosterSize (fun eq => equal
          (Finset.eq_of_subset_of_card_le subset (by omega)))
      have pos : 0 < t := by omega
      simp only [centerBand, ite_eq_right pos.ne'] at residual
      exact mixed_routing_score group good score K K1 subset large p q t pEq qEq tEq pos few residual

set_option maxHeartbeats 1300000 in
private theorem splitTree_spec {n : ℕ} (kind : Kind) (profile : NormalizedProfile n)
    (oracle : RobertsonWebb.Oracle (Agent n)) (truth : oracle.Valid profile)
    (group good : Finset (Agent n)) (sub : good ⊆ group) (large : 2 ≤ group.card)
    (K : ℝ) (K1 : 1 ≤ K) (similar : KSimilar K good profile)
    (a b : Point) (ordered : a ≤ b) (fa fb : Agent n → ℝ)
    (same : ∀ i ∈ group, (profile i).value 0 a = fa i ∧ (profile i).value 0 b = fb i)
    (posMass : ∀ i ∈ good, 0 < (cakeProfile profile i).eval a b)
    (s : ℕ) (spos : 0 < s) (sBound : s ≤ good.card)
    (few : ((group.card - good.card : ℕ) : ℝ) ≤
      ((group.card / 2 : ℕ) : ℝ) / (2 * (K + 1)))
    (entry : DetHistory n) (knownA : BoundaryKnown entry a) (knownB : BoundaryKnown entry b) :
    let k := group.card
    let rate := (k : ℝ) / s
    let result := (splitTree kind group good a b fa fb s spos sBound K).run oracle entry
    let x := result.1.1
    let left := result.1.2
    PrefixTrace profile entry result.2 ∧ x ∈ Icc a b ∧ BoundaryKnown result.2 x ∧
      left ⊆ group ∧ left.card = k / 2 ∧
      (∀ i ∈ group, i ∉ good → 0 ≤ splitIncrement kind profile group left a x b i) ∧
      (let inc := splitIncrement kind profile group left a x b
       let ratio := if good = group then K / (K + 1) else (K - 1) / (K + 1)
       ratio * (∑ i ∈ good, |inc i|) ≤ ∑ i ∈ good, inc i) ∧
      (AddedCuts entry result.2 : ℝ) ≤ (Classical.choose relativeSearchExists + 2) * (s + gamma K rate) ∧
      (AddedEvals entry result.2 : ℝ) ≤
        (Classical.choose relativeSearchExists + 4) * k * gamma K rate := by
  let k := group.card
  let p := k / 2
  let q := k - p
  let t := k - good.card
  let band := centerBand q t
  let rate : ℝ := (k : ℝ) / s
  let C := Classical.choose relativeSearchExists
  let S := selectedSample good s sBound
  let target (i : Agent n) := standardTarget kind p q k (fb i - fa i)
  let actualScores (x : Point) (i : Agent n) :=
    orientedCumulative kind (cakeProfile profile i) a b x - target i
  have cardS : S.card = s := selectedSample_card good s sBound
  have sampleIn : S ⊆ good := selectedSample_subset good s sBound
  have sampleNe : S.Nonempty := Finset.card_pos.mp (by rwa [cardS])
  have cardGood : good.card ≤ k := Finset.card_le_card sub
  have gc : (good.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast cardGood
  have sReal : 0 < (s : ℝ) := by exact_mod_cast spos
  have kReal : 0 < (k : ℝ) := lt_of_lt_of_le sReal (by exact_mod_cast sBound.trans cardGood)
  have pNat : 0 < p := by dsimp [p, k]; omega
  have qNat : 0 < q := by dsimp [q, p, k]; omega
  have pReal : 0 < (p : ℝ) := by exact_mod_cast pNat
  have qReal : 0 < (q : ℝ) := by exact_mod_cast qNat
  have pk : (p : ℝ) ≤ k := by exact_mod_cast (Nat.div_le_self k 2)
  have qk : (q : ℝ) ≤ k := by exact_mod_cast (Nat.sub_le k p)
  have Kpos : 0 < K := by linarith
  have rate1 : 1 ≤ rate :=
    (one_le_div sReal).2 (by exact_mod_cast sBound.trans cardGood)
  have Cpos : 0 < C := (Classical.choose_spec relativeSearchExists).1
  have gammaHalf : (1/2 : ℝ) ≤ gamma K rate := gamma_at_least_half K1 rate1
  have tp : t ≤ p := by
    have bound := (le_div_iff₀ (show 0 < 2 * (K + 1) by positivity)).1 few
    have prod : 0 ≤ (t : ℝ) * (K - 1) := mul_nonneg (by positivity) (by linarith)
    have rt : (t : ℝ) ≤ (p : ℝ) := by
      change (t : ℝ) * (2 * (K + 1)) ≤ (p : ℝ) at bound
      nlinarith only [bound, prod, show 0 ≤ (t : ℝ) by positivity]
    exact_mod_cast rt
  have bandFits : band.1 < band.2 ∧ band.2 ≤ good.card :=
    centerBand_valid group good sub large p q t rfl rfl rfl tp
  have trueGap (i : Agent n) (member : i ∈ group) :
      fb i - fa i = (cakeProfile profile i).eval a b := by
    rw [← (same i member).1, ← (same i member).2]
    exact prefixGap profile i ordered
  have shareFits (i : Agent n) (member : i ∈ group) :
      target i ∈ Icc 0 (fb i - fa i) :=
    split_target_admissible kind profile group large a b ordered fa fb i
      (same i member).1 (same i member).2
  have scoreEq (x : Point) (i : Agent n) (member : i ∈ group) :
      actualScores x i = physicalScore kind p q k (cakeProfile profile i) a x b := by
    unfold actualScores target physicalScore
    rw [trueGap i member]
  let sampled := (takeSampleMark kind a b fa fb target S).run oracle entry
  obtain ⟨sTrace, sampleData, sCuts, sEvals⟩ :=
    takeSampleMark_spec kind profile oracle truth S a b ordered fa fb target
      (fun i hi => shareFits i (sub (sampleIn hi)))
      (fun i hi => same i (sub (sampleIn hi))) entry knownA knownB
  let h := medianAgent kind S sampleNe sampled.1
  have inSample : h ∈ S := medianAgent_mem kind S sampleNe sampled.1
  have hGood := sampleIn inSample
  let x₀ := sampled.1 h
  let z₀ := target h
  let V := fb h - fa h
  have Vactual := trueGap h (sub hGood)
  obtain ⟨x₀Inside, x₀Known, coord₀⟩ := sampleData h inSample
  have z₀Inside : z₀ ∈ Icc 0 V := shareFits h (sub hGood)
  let observed := (scoresAt kind good x₀ fa fb target).run oracle sampled.2
  obtain ⟨obsTrace, obsAnswer, obsCuts, obsEvals⟩ :=
    scoresAt_spec kind profile oracle truth good a b x₀ fa fb target x₀Inside
      (fun i hi => same i (sub hi)) sampled.2 x₀Known
  have startA := (sTrace.trans obsTrace).preservesKnown knownA
  have startB := (sTrace.trans obsTrace).preservesKnown knownB
  have beforeTrace : PrefixTrace profile entry observed.2 := sTrace.trans obsTrace
  have beforeCuts : AddedCuts entry observed.2 ≤ s := by
    rw [PrefixTrace.addedCuts_trans sTrace obsTrace, obsCuts, add_zero]
    simpa only [cardS] using sCuts
  have beforeEvals : AddedEvals entry observed.2 ≤ good.card := by
    rw [PrefixTrace.addedEvals_trans sTrace obsTrace, sEvals, zero_add]
    exact obsEvals
  let y₀ := rankedCenter good observed.1 band.1 band.2
  obtain ⟨f, represented, fSlope⟩ := scalar_score_family kind profile good K K1 similar a b
    ordered h hGood target
  let g (z : ℝ) := rankedCenter good (f z) band.1 band.2
  have gStart : g z₀ = y₀ := by
    apply rankedCenter_congr
    intro i hi
    have atZ : orientedCumulative kind (cakeProfile profile h) a b x₀ = z₀ := coord₀
    rw [obsAnswer i hi, ← atZ]
    exact represented x₀ x₀Inside i hi
  have fSlope' : ∀ z ∈ Icc 0 V, ∀ w ∈ Icc 0 V, z ≤ w → ∀ i ∈ good,
      (w - z)/K ≤ f w i - f z i ∧ f w i - f z i ≤ K * (w - z) := by
    rwa [show V = (cakeProfile profile h).eval a b from Vactual]
  have gSlope : ∀ z ∈ Icc 0 V, ∀ w ∈ Icc 0 V, z ≤ w →
      (w - z)/K ≤ g w - g z ∧ g w - g z ≤ K * (w - z) :=
    rankedCenter_secants good f bandFits.1 bandFits.2 fSlope'
  have root : ∃ r ∈ Icc 0 V, g r = 0 := by
    apply intermediate_root_of_secants g Kpos (z₀Inside.1.trans z₀Inside.2) _ _ gSlope
    · apply le_of_lt
      apply (rankedCenter_sign good (f 0) bandFits.1 bandFits.2).1
      intro i hi
      have start : orientedStart kind a b ∈ Icc a b := by
        cases kind
        · exact ⟨le_rfl, ordered⟩
        · exact ⟨ordered, le_rfl⟩
      have value := represented _ start i hi
      rw [(oriented_ends kind _ a b).1, (oriented_ends kind _ a b).1] at value
      have strict := target_interior kind profile group large a b ordered fa fb i
        (same i (sub hi)).1 (same i (sub hi)).2 (posMass i hi)
      have s₀ : 0 < target i := strict.1
      linarith only [value, s₀]
    · apply le_of_lt
      apply (rankedCenter_sign good (f V) bandFits.1 bandFits.2).2
      intro i hi
      have finish : orientedEnd kind a b ∈ Icc a b := by
        cases kind
        · exact ⟨ordered, le_rfl⟩
        · exact ⟨le_rfl, ordered⟩
      have value := represented _ finish i hi
      rw [(oriented_ends kind _ a b).2, (oriented_ends kind _ a b).2, ← Vactual] at value
      have strict := target_interior kind profile group large a b ordered fa fb i
        (same i (sub hi)).1 (same i (sub hi)).2 (posMass i hi)
      have s₁ : target i < fb i - fa i := strict.2
      rw [trueGap i (sub hi)] at s₁
      linarith only [value, s₁]
  have finalize (x : Point) (inside : x ∈ Icc a b) (before : DetHistory n)
      (known : BoundaryKnown before x) (past : PrefixTrace profile entry before)
      (pastCuts : (AddedCuts entry before : ℝ) ≤ (C+2)*(s + gamma K rate))
      (pastEvals : (AddedEvals entry before : ℝ) + k ≤ (C+4)*k*gamma K rate)
      (quality : 8 * (K+1) * |rankedCenter good (actualScores x) band.1 band.2| ≤
        ∑ i ∈ good, |assignedScore (rankedLeft group good (actualScores x)) (actualScores x) p q i|) :
      let result := (finishSplit kind group good x fa fb target).run oracle before
      let x := result.1.1
      let left := result.1.2
      PrefixTrace profile entry result.2 ∧ x ∈ Icc a b ∧ BoundaryKnown result.2 x ∧
        left ⊆ group ∧ left.card = k / 2 ∧
        (∀ i ∈ group, i ∉ good → 0 ≤ splitIncrement kind profile group left a x b i) ∧
        (let inc := splitIncrement kind profile group left a x b
         let ratio := if good = group then K / (K + 1) else (K - 1) / (K + 1)
         ratio * (∑ i ∈ good, |inc i|) ≤ ∑ i ∈ good, inc i) ∧
        (AddedCuts entry result.2 : ℝ) ≤ (C + 2) * (s + gamma K rate) ∧
        (AddedEvals entry result.2 : ℝ) ≤ (C + 4) * k * gamma K rate := by
    obtain ⟨trace, atPoint, atKnown, selected, fc, fe⟩ :=
      finishSplit_spec kind profile oracle truth group good sub a b x inside fa fb target same before known
    dsimp only
    rw [atPoint, selected]
    obtain ⟨leftSet, leftCount, noHarm, gains⟩ := split_from_ranked_scores kind profile group good
      sub large a b x inside (actualScores x) p q t rfl rfl rfl (fun i hi => scoreEq x i hi) K K1 few quality
    refine ⟨past.trans trace, inside, atKnown, leftSet, leftCount, noHarm, gains, ?_, ?_⟩
    · rw [PrefixTrace.addedCuts_trans past trace, fc, add_zero]
      exact pastCuts
    · rw [PrefixTrace.addedEvals_trans past trace, Nat.cast_add]
      have real : (AddedEvals before ((finishSplit kind group good x fa fb target).run oracle before).2 : ℝ)
          ≤ k := by exact_mod_cast fe
      linarith only [real, pastEvals]
  have coordinatesCorrect (z : ℝ) (x : Point) (hx : x ∈ Icc a b)
      (eq : orientedCumulative kind (cakeProfile profile h) a b x = z) :
      ∀ i ∈ good, actualScores x i = f z i := by
    intro i hi
    rw [← eq]
    exact (represented x hx i hi).symm
  have numericQuality (z : ℝ) (inside : z ∈ Icc 0 V) (x : Point) (within : x ∈ Icc a b)
      (coord : orientedCumulative kind (cakeProfile profile h) a b x = z)
      (nonzero : y₀ ≠ 0) (distance : |y₀| / K ≤ |z-z₀|)
      (residual : |g z| ≤ |y₀| / (16 * K ^ (2 : ℝ) * (K + 1) * rate)) :
      8*(K+1)*|rankedCenter good (actualScores x) band.1 band.2| ≤
        ∑ i ∈ good, |assignedScore (rankedLeft group good (actualScores x)) (actualScores x) p q i| := by
    have gCorrect := rankedCenter_congr good (coordinatesCorrect z x within coord) band.1 band.2
    rw [gCorrect]
    obtain ⟨side, sideSub, half, scoring⟩ := sampled_center_scale kind profile S good sampleNe
      sampleIn a b target K Kpos sampled.1
      (fun i hi => ⟨(sampleData i hi).1, (sampleData i hi).2.2⟩) f represented z₀ z |y₀|
      (abs_pos.mpr nonzero) rfl distance
      (fun order i hi => (fSlope' z₀ z₀Inside z inside order i hi).1)
      (fun order i hi => (fSlope' z inside z₀ z₀Inside order i hi).1)
    have sideWithin := sideSub.trans sampleIn
    have quant := sampled_increment_bound good side sideWithin
      (rankedLeft group good (actualScores x)) (actualScores x) p q k K |y₀| s
      pReal qReal kReal Kpos (abs_nonneg _) pk qk (by rwa [← cardS]) (fun i hi => by
        rw [coordinatesCorrect z x within coord i (sideWithin hi)]
        exact scoring i hi)
    have scale : 8*(K+1) * (|y₀| / (16 * K ^ (2 : ℝ) * (K + 1) * rate)) =
        (s : ℝ) * |y₀| / (2 * K ^ (2 : ℕ) * k) := by
      rw [Real.rpow_two]
      unfold rate
      field_simp
      ring
    have scaled := mul_le_mul_of_nonneg_left residual (show 0 ≤ 8*(K+1) by positivity)
    exact (scaled.trans_eq scale).trans quant
  -- Replay the query tree against the factual scalar function.
  have assembled :
      (splitTree kind group good a b fa fb s spos sBound K).run oracle entry =
        (IntervalProgram.run oracle
          (if H : 1 ≤ K ∧ 1 ≤ rate ∧ z₀ ∈ Icc 0 V ∧ y₀ ≠ 0 then
            let search := relativeSearch V K rate z₀ y₀ H.1 H.2.1 H.2.2.1 H.2.2.2
            (search.intervalProgram (sampleCenter kind a b fa fb target good h band)).bind fun z =>
              (coordinateMark kind h a b (fa h) (fb h) z).bind fun x =>
                finishSplit kind group good x fa fb target
          else finishSplit kind group good x₀ fa fb target) observed.2) := by
    simp only [splitTree, IntervalProgram.run_bind]
    rfl
  rw [assembled]
  by_cases zero : y₀ = 0
  · have decoded :
        ¬ (1 ≤ K ∧ 1 ≤ rate ∧ z₀ ∈ Icc 0 V ∧ y₀ ≠ 0) := by simp [zero]
    simp only [dite_eq_right decoded]
    have cc : (AddedCuts entry observed.2 : ℝ) ≤ s := by exact_mod_cast beforeCuts
    have ee : (AddedEvals entry observed.2 : ℝ) ≤ k :=
      (by exact_mod_cast beforeEvals : (_ : ℝ) ≤ _).trans gc
    have scoreZero : rankedCenter good (actualScores x₀) band.1 band.2 = 0 := by
      rw [rankedCenter_congr good (coordinatesCorrect z₀ x₀ x₀Inside coord₀)]
      exact gStart.trans zero
    apply finalize x₀ x₀Inside observed.2 (obsTrace.preservesKnown x₀Known) beforeTrace
    · nlinarith only [cc, Cpos, gammaHalf, show 0 ≤ C * (s + gamma K rate) by positivity,
        show 0 ≤ (s : ℝ) by positivity]
    · have comp := mul_le_mul_of_nonneg_right gammaHalf (show 0 ≤ (C+4)*(k : ℝ) by positivity)
      nlinarith only [ee, comp, show 0 ≤ C * (k : ℝ) by positivity]
    · rw [scoreZero, abs_zero, mul_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · have decoded : 1 ≤ K ∧ 1 ≤ rate ∧ z₀ ∈ Icc 0 V ∧ y₀ ≠ 0 :=
      ⟨K1, rate1, z₀Inside, zero⟩
    simp only [dite_eq_left decoded, IntervalProgram.run_bind]
    let search := relativeSearch V K rate z₀ y₀ K1 rate1 z₀Inside zero
    obtain ⟨lastSeen, allTrials, close, searchBudget⟩ :=
      relativeSearch_spec V K rate z₀ y₀ K1 rate1 z₀Inside zero g gStart root gSlope
    let output := search.run g
    let searched := (search.intervalProgram (sampleCenter kind a b fa fb target good h band)).run
      oracle observed.2
    have sampleCorrect (z : ℝ) (member : z ∈ output.2) (before : DetHistory n)
        (known : BoundaryKnown before a ∧ BoundaryKnown before b) :
        let result := (sampleCenter kind a b fa fb target good h band z).run oracle before
        PrefixTrace profile before result.2 ∧ result.1 = g z ∧
          AddedCuts before result.2 ≤ 1 ∧ AddedEvals before result.2 ≤ good.card :=
      sampleCenter_spec kind profile oracle truth a b ordered fa fb target good h hGood band z
        (fun i hi => same i (sub hi)) (allTrials z member).1.1 (f z)
        (fun x inside eq => coordinatesCorrect z x inside eq) before known.1 known.2
    obtain ⟨trace, returns, cuts, evals⟩ := search.intervalProgram_spec profile oracle g
      (sampleCenter kind a b fa fb target good h band) 1 good.card
      (fun before => BoundaryKnown before a ∧ BoundaryKnown before b)
      (fun _ _ t hx => ⟨t.preservesKnown hx.1, t.preservesKnown hx.2⟩)
      sampleCorrect observed.2 ⟨startA, startB⟩
    have chosenInside : output.1 ∈ Icc 0 V := (allTrials _ lastSeen).1.1
    have chosenDistance : |y₀|/K ≤ |output.1-z₀| := (allTrials _ lastSeen).2.2
    let marked := (coordinateMark kind h a b (fa h) (fb h) output.1).run oracle searched.2
    obtain ⟨markTrace, markInside, markKnown, coord, markCuts, markEvals⟩ :=
      coordinateMark_spec kind profile oracle truth h a b ordered (fa h) (fb h) output.1
        (same h (sub hGood)).1 (same h (sub hGood)).2 chosenInside searched.2
        (trace.preservesKnown startA) (trace.preservesKnown startB)
    have spanTrace := beforeTrace.trans (trace.trans markTrace)
    have spanCuts : AddedCuts entry marked.2 ≤ s + output.2.length + 1 := by
      rw [PrefixTrace.addedCuts_trans beforeTrace (trace.trans markTrace),
        PrefixTrace.addedCuts_trans trace markTrace]
      have middleCost : AddedCuts observed.2 searched.2 ≤ output.2.length := by
        simpa only [Nat.one_mul] using cuts
      simpa only [Nat.add_assoc] using add_le_add beforeCuts (add_le_add middleCost markCuts)
    have spanEvals : AddedEvals entry marked.2 ≤ good.card + good.card * output.2.length := by
      rw [PrefixTrace.addedEvals_trans beforeTrace (trace.trans markTrace),
        PrefixTrace.addedEvals_trans trace markTrace, markEvals, add_zero]
      exact add_le_add beforeEvals evals
    have finalC : (AddedCuts entry marked.2 : ℝ) ≤ (C+2)*(s + gamma K rate) := by
      have real : (AddedCuts entry marked.2 : ℝ) ≤ (s : ℝ) + output.2.length + 1 := by
        exact_mod_cast spanCuts
      change (output.2.length : ℝ) ≤ C * gamma K rate at searchBudget
      nlinarith only [real, searchBudget, gammaHalf, show 0 ≤ C*(s : ℝ) by positivity,
        show 0 ≤ (s : ℝ) by positivity]
    have finalE : (AddedEvals entry marked.2 : ℝ) + k ≤ (C+4)*k*gamma K rate := by
      have real : (AddedEvals entry marked.2 : ℝ) ≤
          (good.card : ℝ) + (good.card : ℝ)*output.2.length := by exact_mod_cast spanEvals
      have comp := mul_le_mul_of_nonneg_right gc (show 0 ≤ (output.2.length : ℝ) by positivity)
      have searches := mul_le_mul_of_nonneg_left searchBudget (show 0 ≤ (k : ℝ) by positivity)
      have base := mul_le_mul_of_nonneg_right gammaHalf (show 0 ≤ (4:ℝ)*(k:ℝ) by positivity)
      nlinarith only [real, gc, comp, searches, base]
    rw [returns]
    exact finalize marked.1 markInside marked.2 markKnown spanTrace finalC finalE
      (numericQuality output.1 chosenInside marked.1 markInside coord zero chosenDistance close)

/-- A split of a positive-mass similar node as a composable Robertson–Webb query tree. -/
theorem exists_similarity_split_uniform_tree (kind : Kind) :
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
      ∀ (n : ℕ) (group good : Finset (Agent n)) (s : ℕ) (K : ℝ)
        (a b : Point) (fa fb : Agent n → ℝ),
      1 ≤ K → good ⊆ group → a ≤ b →
      2 ≤ group.card → 1 ≤ s → s ≤ good.card →
      ((group.card - good.card : ℕ) : ℝ) ≤ ((group.card / 2 : ℕ) : ℝ) / (2 * (K + 1)) →
      ∃ tree : IntervalProgram n (Point × Finset (Agent n)), ∀ (entry : DetHistory n),
        marked entry a → marked entry b → ∀ profile,
        KSimilar K good profile →
        (∀ i ∈ good, 0 < (cakeProfile profile i).eval a b) →
        (∀ i ∈ group, (cakeProfile profile i).eval 0 a = fa i ∧
          (cakeProfile profile i).eval 0 b = fb i) →
        ∀ oracle : RobertsonWebb.Oracle (Agent n), oracle.Valid profile →
          let result := tree.run oracle entry
          let x := result.1.1
          let left := result.1.2
          PrefixTrace profile entry result.2 ∧ x ∈ Icc a b ∧ marked result.2 x ∧
            left ⊆ group ∧ left.card = group.card / 2 ∧
            (∀ i ∈ group, i ∉ good → 0 ≤ splitIncrement kind profile group left a x b i) ∧
            (let inc := splitIncrement kind profile group left a x b
             let ratio := if good = group then K / (K + 1) else (K - 1) / (K + 1)
             ratio * (∑ i ∈ good, |inc i|) ≤ ∑ i ∈ good, inc i) ∧
            (AddedCuts entry result.2 : ℝ) ≤ C * (s + gamma K ((group.card : ℝ) / s)) ∧
            (AddedEvals entry result.2 : ℝ) ≤ E * group.card * gamma K ((group.card : ℝ) / s) := by
  let C := Classical.choose relativeSearchExists
  have hC : 0 < C := (Classical.choose_spec relativeSearchExists).1
  refine ⟨C+2, C+4, by positivity, by positivity, ?_⟩
  intro n group good s K a b fa fb K1 sub ordered large spos sBound few
  let tree := splitTree kind group good a b fa fb s (by omega) sBound K
  refine ⟨tree, ?_⟩
  intro entry knownA knownB profile similar positive known oracle faithful
  have source (i : Agent n) (member : i ∈ group) :
      (profile i).value 0 a = fa i ∧ (profile i).value 0 b = fb i := by
    rw [val_prefix, val_prefix]
    exact known i member
  obtain ⟨trace, inside, atMark, contains, half, goodArbitrary, goodSimilar, cuts, evals⟩ :=
    splitTree_spec kind profile oracle faithful group good sub large K K1 similar a b ordered fa fb
      source positive s (by omega) sBound few entry
      ((IntervalProgram.boundaryKnown_iff _ _).mpr knownA)
      ((IntervalProgram.boundaryKnown_iff _ _).mpr knownB)
  exact ⟨trace, inside, (IntervalProgram.boundaryKnown_iff _ _).mp atMark,
    contains, half, goodArbitrary, goodSimilar, cuts, evals⟩

theorem exists_similarity_split_tree (kind : Kind) :
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
      ∀ (n : ℕ) (group good : Finset (Agent n)) (s : ℕ) (K : ℝ)
        (a b : Point) (entry : DetHistory n) (fa fb : Agent n → ℝ),
      1 ≤ K → good ⊆ group → a ≤ b → marked entry a → marked entry b →
      2 ≤ group.card → 1 ≤ s → s ≤ good.card →
      ((group.card - good.card : ℕ) : ℝ) ≤ ((group.card / 2 : ℕ) : ℝ) / (2 * (K + 1)) →
      ∃ tree : IntervalProgram n (Point × Finset (Agent n)), ∀ profile,
        KSimilar K good profile →
        (∀ i ∈ good, 0 < (cakeProfile profile i).eval a b) →
        (∀ i ∈ group, (cakeProfile profile i).eval 0 a = fa i ∧
          (cakeProfile profile i).eval 0 b = fb i) →
        ∀ oracle : RobertsonWebb.Oracle (Agent n), oracle.Valid profile →
          let result := tree.run oracle entry
          let x := result.1.1
          let left := result.1.2
          PrefixTrace profile entry result.2 ∧ x ∈ Icc a b ∧ marked result.2 x ∧
            left ⊆ group ∧ left.card = group.card / 2 ∧
            (∀ i ∈ group, i ∉ good → 0 ≤ splitIncrement kind profile group left a x b i) ∧
            (let inc := splitIncrement kind profile group left a x b
             let ratio := if good = group then K / (K + 1) else (K - 1) / (K + 1)
             ratio * (∑ i ∈ good, |inc i|) ≤ ∑ i ∈ good, inc i) ∧
            (AddedCuts entry result.2 : ℝ) ≤ C * (s + gamma K ((group.card : ℝ) / s)) ∧
            (AddedEvals entry result.2 : ℝ) ≤ E * group.card * gamma K ((group.card : ℝ) / s) := by
  obtain ⟨C, E, hC, hE, trees⟩ := exists_similarity_split_uniform_tree kind
  refine ⟨C, E, hC, hE, ?_⟩
  intro n group good s K a b entry fa fb K1 sub ordered knownA knownB large spos sBound few
  obtain ⟨tree, spec⟩ := trees n group good s K a b fa fb K1 sub ordered large spos sBound few
  exact ⟨tree, spec entry knownA knownB⟩

/-- The numerical split uses only the observed endpoint values and the query
answers. The positive common mass is a promise on admissible profiles. -/
theorem exists_similarity_split (kind : Kind) :
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
      ∀ (n : ℕ) (group good : Finset (Agent n)) (s : ℕ) (K : ℝ)
        (a b : Point) (entry : DetHistory n) (fa fb : Agent n → ℝ),
      1 ≤ K → good ⊆ group → a ≤ b → marked entry a → marked entry b →
      2 ≤ group.card → 1 ≤ s → s ≤ good.card →
      ((group.card - good.card : ℕ) : ℝ) ≤
        ((group.card / 2 : ℕ) : ℝ) / (2 * (K + 1)) →
      ∃ p : Continuation n (Point × Finset (Agent n)), ∀ profile,
        KSimilar K good profile →
        (∀ i ∈ good, 0 < (cakeProfile profile i).eval a b) →
        (∀ i ∈ group, (cakeProfile profile i).eval 0 a = fa i ∧
          (cakeProfile profile i).eval 0 b = fb i) →
        ∀ policy, policy.Legal (cakeProfile profile) →
          continuationLegalPrefix p profile policy entry ∧
          ∃ (h : DetHistory n) (x : Point) (left : Finset (Agent n)),
            continuationReturns p profile policy entry h (x, left) ∧
            x ∈ Icc a b ∧ marked h x ∧ left ⊆ group ∧ left.card = group.card / 2 ∧
            (∀ i ∈ group, i ∉ good → 0 ≤ splitIncrement kind profile group left a x b i) ∧
            (let inc := splitIncrement kind profile group left a x b
             let ratio := if good = group then K / (K + 1) else (K - 1) / (K + 1)
             ratio * (∑ i ∈ good, |inc i|) ≤ ∑ i ∈ good, inc i) ∧
            (addedCuts entry h : ℝ) ≤ C * (s + gamma K ((group.card : ℝ) / s)) ∧
            (addedEvals entry h : ℝ) ≤ E * group.card * gamma K ((group.card : ℝ) / s) := by
  obtain ⟨C, E, hC, hE, trees⟩ := exists_similarity_split_tree kind
  refine ⟨C, E, hC, hE, ?_⟩
  intro n group good s K a b entry fa fb K1 sub ordered knownA knownB large spos sBound few
  obtain ⟨tree, spec⟩ := trees n group good s K a b entry fa fb K1 sub ordered knownA knownB
    large spos sBound few
  refine ⟨tree.compile entry, ?_⟩
  intro profile similar positive values policy valid
  let oracle := detOracle profile policy
  let result := tree.run oracle entry
  obtain ⟨trace, inside, atMark, contains, half, goodArbitrary, goodSimilar, cuts, evals⟩ :=
    spec profile similar positive values oracle (detOracle_valid profile policy valid)
  obtain ⟨t, reached, returned⟩ := IntervalProgram.compile_return tree oracle entry
  have sameRun (u : ℕ) :
      continuationRun (tree.compile entry) profile policy entry u =
        IntervalProgram.runFrom (tree.compile entry) oracle entry u := by
    induction u with
    | zero => rfl
    | succ u ih => rw [continuationRun, IntervalProgram.runFrom, ih]
  have legal : continuationLegalPrefix (tree.compile entry) profile policy entry := by
    intro u h reachable
    rw [sameRun] at reachable
    cases issued : tree.compile entry h with
    | inr => trivial
    | inl q =>
      have request := IntervalProgram.compile_prefix tree entry profile oracle trace reachable issued
      cases q with
      | eval => exact ⟨request.1, (IntervalProgram.boundaryKnown_iff _ _).mp request.2⟩
      | cut => exact request
  have splitResult : continuationReturns (tree.compile entry) profile policy entry result.2 result.1 :=
    ⟨⟨t, by rwa [sameRun]⟩, returned⟩
  refine ⟨legal, result.2, result.1.1, result.1.2, splitResult, inside, atMark,
    contains, half, goodArbitrary, goodSimilar, ?_, ?_⟩
  · unfold addedCuts
    rw [IntervalProgram.cutCount_eq_addedCuts result.2, IntervalProgram.cutCount_eq_addedCuts entry]
    simpa only [AddedCuts, List.filter_nil, List.length_nil, Nat.sub_zero] using cuts
  · unfold addedEvals
    rw [IntervalProgram.evalCount_eq_addedEvals result.2, IntervalProgram.evalCount_eq_addedEvals entry]
    simpa only [AddedEvals, List.filter_nil, List.length_nil, Nat.sub_zero] using evals


end CutEvalTradeoff.Similarity
