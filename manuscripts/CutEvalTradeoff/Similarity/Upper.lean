import CutEvalTradeoff.Similarity.Split
import FairDivision.Cake.Algorithms.LocalEvenPaz
import Mathlib.Data.Nat.Log
import FairDivision.Cake.Algorithms.RankSplit

/-! Similar measures with known exceptional agents and the two asymptotic regimes. -/

set_option autoImplicit false

noncomputable section

namespace CutEvalTradeoff.Similarity

open FairDivision.Cake Upper MeasureTheory Set
open scoped BigOperators

inductive BalancedSteps : ℕ → Type where
  | leaf (size : ℕ) : BalancedSteps size
  | split (size : ℕ) (enough : 2 ≤ size) (left : BalancedSteps (size / 2))
      (right : BalancedSteps (size - size / 2)) : BalancedSteps size

namespace BalancedSteps

def depth : {size : ℕ} → BalancedSteps size → ℕ
  | _, .leaf _ => 0
  | _, .split _ _ left right => max left.depth right.depth + 1

def splitCount : {size : ℕ} → BalancedSteps size → ℕ
  | _, .leaf _ => 0
  | _, .split _ _ left right => left.splitCount + right.splitCount + 1

def activeCount : {size : ℕ} → BalancedSteps size → ℕ
  | _, .leaf _ => 0
  | _, .split size _ left right => size + left.activeCount + right.activeCount

def logarithmicCount : {size : ℕ} → BalancedSteps size → ℝ
  | _, .leaf _ => 0
  | _, .split size _ left right => Real.log (size + 1) + left.logarithmicCount + right.logarithmicCount

theorem splitCount_le {size : ℕ} (tree : BalancedSteps size) :
    tree.splitCount ≤ size - 1 := by
  induction tree with
  | leaf size => simp [splitCount]
  | split size enough left right hl hr =>
    simp only [splitCount]
    omega

theorem activeCount_le {size : ℕ} (tree : BalancedSteps size) :
    tree.activeCount ≤ size * tree.depth := by
  induction tree with
  | leaf size => simp [activeCount, depth]
  | split size enough left right hl hr =>
    let peak := max left.depth right.depth
    have ll : left.activeCount ≤ (size / 2) * peak :=
      hl.trans (Nat.mul_le_mul_left _ (le_max_left _ _))
    have rr : right.activeCount ≤ (size - size / 2) * peak :=
      hr.trans (Nat.mul_le_mul_left _ (le_max_right _ _))
    change size + left.activeCount + right.activeCount ≤ size * (peak + 1)
    calc
      _ ≤ size + ((size / 2) * peak + (size - size / 2) * peak) := by omega
      _ = _ := by
        rw [← Nat.add_mul, show size / 2 + (size - size/2) = size by omega, Nat.mul_succ]
        omega

theorem depth_le_of_pow {size : ℕ} (tree : BalancedSteps size) (d : ℕ)
    (maxSize : size ≤ 2^d) : tree.depth ≤ d := by
  induction d generalizing size with
  | zero =>
    cases tree with
    | leaf => simp [depth]
    | split k enough _ _ => norm_num at maxSize; omega
  | succ d ih =>
    cases tree with
    | leaf => simp [depth]
    | split k enough left right =>
      obtain ⟨_, _, boundL, boundR⟩ := FairDivision.Cake.Fallback.halfRosterFits enough maxSize
      have hl := ih left boundL
      have hr := ih right boundR
      simp only [depth]
      omega

theorem depth_le_clog {size : ℕ} (tree : BalancedSteps size) :
    tree.depth ≤ Nat.clog 2 size :=
  tree.depth_le_of_pow _ (Nat.le_pow_clog (by norm_num) _)

private theorem child_coordinate_log (size : ℕ) :
    let k := (size : ℝ)
    Real.log (k+1) - Real.log 2 ≤ Real.log ((size / 2 : ℕ) + 1) ∧
    Real.log (k+1) - Real.log 2 ≤ Real.log ((size - size/2 : ℕ) + 1) := by
  have a : (size : ℝ) + 1 ≤ 2 * ((size / 2 : ℕ) + (1 : ℝ)) := by
    exact_mod_cast (show size + 1 ≤ 2 * (size / 2 + 1) by omega)
  have b : (size : ℝ) + 1 ≤ 2 * ((size - size/2 : ℕ) + (1 : ℝ)) := by
    exact_mod_cast (show size + 1 ≤ 2 * (size - size/2 + 1) by omega)
  constructor
  · have bound := Real.log_le_log (by positivity) a
    rw [Real.log_mul (by norm_num) (by positivity)] at bound
    linarith
  · have bound := Real.log_le_log (by positivity) b
    rw [Real.log_mul (by norm_num) (by positivity)] at bound
    linarith

/-- The sum of the logarithms of the split group sizes is linear in the root
size, with a reserve that telescopes at a balanced split. -/
theorem logarithmicCount_le {size : ℕ} (tree : BalancedSteps size) (nonempty : 0 < size) :
    tree.logarithmicCount ≤ 3 * Real.log 2 * ((size : ℝ) - 1) -
      Real.log ((size : ℝ) + 1) + Real.log 2 := by
  have positive := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  induction tree with
  | leaf s =>
    have step := Real.log_le_log (show (0 : ℝ) < (s : ℝ) + 1 by positivity)
      (show (s : ℝ) + 1 ≤ 2 * (s : ℝ) by
        exact_mod_cast (show s+1≤2*s by omega))
    rw [Real.log_mul (by norm_num) (by positivity)] at step
    have bound := Real.log_le_sub_one_of_pos (show 0 < (s : ℝ) by positivity)
    have half := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num : (0 : ℝ) < 2)
    norm_num at half
    have coef : 1 ≤ 3 * Real.log 2 := by linarith
    have range := mul_le_mul_of_nonneg_right coef
      (sub_nonneg.mpr (show 1 ≤ (s : ℝ) by exact_mod_cast nonempty))
    simp only [logarithmicCount]
    linarith
  | split s enough left right hl hr =>
    let p := s/2
    let q := s-p
    have hp : 0 < p := by dsimp [p]; omega
    have hq : 0 < q := by dsimp [q,p]; omega
    have add : (p : ℝ) + (q : ℝ) = s := by exact_mod_cast (show p+q=s by dsimp [p,q]; omega)
    have first := hl hp
    have second := hr hq
    have leHalf := child_coordinate_log s
    simp only [logarithmicCount]
    change left.logarithmicCount ≤ 3*Real.log 2*((p:ℝ)-1)-Real.log ((p:ℝ)+1)+Real.log 2 at first
    change right.logarithmicCount ≤ 3*Real.log 2*((q:ℝ)-1)-Real.log ((q:ℝ)+1)+Real.log 2 at second
    have terms := congrArg (fun x : ℝ => 3 * Real.log 2 * x) add
    linarith only [first, second, leHalf.1, leHalf.2, terms]

def activeSum (f : ℕ → ℝ) : {size : ℕ} → BalancedSteps size → ℝ
  | _, .leaf _ => 0
  | _, .split size _ left right => f size + left.activeSum f + right.activeSum f

theorem activeSum_bound_count {size : ℕ} (tree : BalancedSteps size) (f : ℕ → ℝ) (a b : ℝ)
    (bound : ∀ k, 2 ≤ k → f k ≤ a + b * (k : ℝ)) :
    tree.activeSum f ≤ a * tree.splitCount + b * tree.activeCount := by
  induction tree with
  | leaf => simp [activeSum, splitCount, activeCount]
  | split k hk left right hl hr =>
    simp only [activeSum, splitCount, activeCount, Nat.cast_add, Nat.cast_one]
    linarith only [bound k hk, hl, hr]

theorem activeSum_bound_log {size : ℕ} (tree : BalancedSteps size) (f : ℕ → ℝ) (a b : ℝ)
    (bound : ∀ k, 2 ≤ k → f k ≤ a + b * Real.log ((k : ℝ) + 1)) :
    tree.activeSum f ≤ a * tree.splitCount + b * tree.logarithmicCount := by
  induction tree with
  | leaf => simp [activeSum, splitCount, logarithmicCount]
  | split k hk left right hl hr =>
    simp only [activeSum, splitCount, logarithmicCount, Nat.cast_add, Nat.cast_one]
    linarith only [bound k hk, hl, hr]

theorem activeSum_linear_log {size : ℕ} (tree : BalancedSteps size) (f : ℕ → ℝ) (a b : ℝ)
    (nonempty : 0 < size) (aNonneg : 0 ≤ a) (bNonneg : 0 ≤ b)
    (bound : ∀ k, 2 ≤ k → f k ≤ a + b * Real.log ((k : ℝ) + 1)) :
    tree.activeSum f ≤ (a + b * (3 * Real.log 2)) * size := by
  have hCount : (tree.splitCount : ℝ) ≤ size := by
    exact_mod_cast tree.splitCount_le.trans (Nat.sub_le _ _)
  have hLog := tree.logarithmicCount_le nonempty
  have hLog' : tree.logarithmicCount ≤ 3 * Real.log 2 * size := by
    have positive : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h : 0 ≤ Real.log ((size : ℝ) + 1) := Real.log_nonneg (by linarith [show (0:ℝ) ≤ size by positivity])
    linarith
  have main := tree.activeSum_bound_log f a b bound
  have scaled := add_le_add (mul_le_mul_of_nonneg_left hCount aNonneg)
    (mul_le_mul_of_nonneg_left hLog' bNonneg)
  exact (main.trans scaled).trans_eq (by ring)

end BalancedSteps
def recursionDepth (n : ℕ) : ℝ := Nat.log 2 n + 1
def stoppedMass (K : ℝ) (n b : ℕ) : ℝ := min (n : ℝ) (5 * (K + 1) * b)

private theorem half_le_log_of_two_le (n : ℕ) (hn : 2 ≤ n) : (1/2 : ℝ) ≤ Real.log n := by
  have h := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num : (0 : ℝ) < 2)
  have first : (1/2 : ℝ) ≤ Real.log 2 := by
    norm_num at h ⊢
    linarith
  exact first.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

theorem recursionDepth_le {n : ℕ} (hn : 2 ≤ n) : recursionDepth n ≤ 4 * Real.log n := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have power : (2 : ℝ) ^ Nat.log 2 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have h := Real.log_le_log (by positivity) power
  rw [Real.log_pow] at h
  have half := half_le_log_of_two_le 2 le_rfl
  have logSize := mul_le_mul_of_nonneg_left half (show 0 ≤ (Nat.log 2 n : ℝ) by positivity)
  have logMin := half_le_log_of_two_le n hn
  unfold recursionDepth
  linarith

private theorem log_recursionDepth_le {n : ℕ} (hn : 2 ≤ n) :
    Real.log (1 + recursionDepth n) ≤ Real.log 6 + Real.log (Real.log n) := by
  have depth := recursionDepth_le hn
  have half := half_le_log_of_two_le n hn
  have positive : 0 < 1 + recursionDepth n := by unfold recursionDepth; positivity
  have grow := Real.log_le_log positive (show 1 + recursionDepth n ≤ 6 * Real.log n by linarith)
  rw [Real.log_mul (by norm_num) (by linarith : Real.log n ≠ 0)] at grow
  exact grow

private theorem gamma_nonneg {K R : ℝ} (hK : 1 ≤ K) (hR : 0 ≤ R) : 0 ≤ gamma K R := by
  have a : 0 ≤ Real.log (K + 1) := Real.log_nonneg (by linarith)
  have b : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
  have d : 0 < 1 + max 0 (Real.log (1 / (K - 1))) := by positivity
  unfold gamma
  split <;> positivity

private theorem gamma_fixed_upper {n : ℕ} (hn : 2 ≤ n) {K : ℝ} (hK : 1 ≤ K) :
    gamma K (recursionDepth n) ≤
      (Real.log (K + 1) + Real.log 6 + 1) * max 1 (Real.log (Real.log n)) := by
  have depthNonneg : 0 ≤ recursionDepth n := by unfold recursionDepth; positivity
  have lnNonneg := Real.log_nonneg (show 1 ≤ 1 + recursionDepth n by linarith)
  have init : gamma K (recursionDepth n) ≤
      Real.log (K + 1) + Real.log (1 + recursionDepth n) := by
    unfold gamma
    split
    · linarith
    · apply add_le_add_right
      apply (div_le_iff₀ (show 0 < 1 + max 0 (Real.log (1 / (K - 1))) by positivity)).2
      nlinarith only [mul_nonneg lnNonneg (show 0 ≤ max 0 (Real.log (1 / (K - 1))) by positivity)]
  exact init.trans (by
    have cNonneg : 0 ≤ Real.log (K + 1) + Real.log 6 := by
      have : 0 ≤ Real.log (K + 1) := Real.log_nonneg (by linarith)
      have : 0 ≤ Real.log (6 : ℝ) := Real.log_nonneg (by norm_num)
      linarith
    have product := mul_le_mul_of_nonneg_left (le_max_left 1 (Real.log (Real.log n))) cNonneg
    linarith [log_recursionDepth_le hn, le_max_right 1 (Real.log (Real.log n))])

private theorem log_stoppedMass_le {n b : ℕ} (hn : 2 ≤ n) {K : ℝ} (hK : 1 ≤ K) :
    Real.log (2 + stoppedMass K n b) ≤ 2 * Real.log n := by
  have n2 : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have Mpos : 0 ≤ stoppedMass K n b := by unfold stoppedMass; positivity
  have Mle : stoppedMass K n b ≤ n := min_le_left _ _
  have sq : 2 + stoppedMass K n b ≤ (n : ℝ) ^ 2 := by nlinarith
  exact (Real.log_le_log (by positivity) sq).trans_eq (by rw [Real.log_pow]; norm_num)

theorem fixed_similarity_budget {K B : ℝ} (hK : 1 ≤ K) (hB : 0 ≤ B) :
    ∃ cut eval : ℝ, 0 < cut ∧ 0 < eval ∧
      ∀ n b : ℕ, 2 ≤ n → (b : ℝ) ≤ B * n / Real.log n →
      let L := recursionDepth n
      let M := stoppedMass K n b
      n * Real.log (K + 1) + L * M ≤ cut * n ∧
      n * L * gamma K L + L * M * Real.log (2 + M) ≤ eval * nLogNLogLogN n := by
  have logK : 0 < Real.log (K + 1) := Real.log_pos (by linarith)
  have log6 : 0 < Real.log (6 : ℝ) := Real.log_pos (by norm_num)
  let D := 20 * (K + 1) * B
  let G := Real.log (K + 1) + Real.log 6 + 1
  refine ⟨Real.log (K + 1) + D, 4 * G + 2 * D, by positivity, by positivity, ?_⟩
  intro n b hn hb
  let L := recursionDepth n
  let M := stoppedMass K n b
  have ln : 0 < Real.log n := by linarith [half_le_log_of_two_le n hn]
  have nonnegL : 0 ≤ L := by unfold L recursionDepth; positivity
  have nonnegM : 0 ≤ M := by unfold M stoppedMass; positivity
  have hDepth : L ≤ 4 * Real.log n := recursionDepth_le hn
  have hCut : L * M ≤ D * n := by
    have leak : M * Real.log n ≤ 5 * (K + 1) * (B * (n : ℝ)) := by
      have stopLe : M ≤ 5 * (K + 1) * b := min_le_right _ _
      have direct := mul_le_mul_of_nonneg_right stopLe ln.le
      have limit := mul_le_mul_of_nonneg_left ((le_div_iff₀ ln).1 hb)
        (show 0 ≤ 5 * (K + 1) by positivity)
      linarith only [direct, limit]
    have charge := mul_le_mul_of_nonneg_right hDepth nonnegM
    unfold D
    linarith only [charge, leak]
  dsimp only
  refine ⟨by linarith only [hCut], ?_⟩
  let F := max 1 (Real.log (Real.log n))
  have Fone : 1 ≤ F := le_max_left _ _
  have nlnNonneg : 0 ≤ nLogN n := by unfold nLogN; positivity
  have evalGamma : (n : ℝ) * L * gamma K L ≤ 4 * G * nLogNLogLogN n := by
    calc
      (n : ℝ) * L * gamma K L ≤ ((n : ℝ) * (4 * Real.log n)) * (G * F) := by
        gcongr
        · exact gamma_nonneg hK nonnegL
        · exact gamma_fixed_upper hn hK
      _ = _ := by unfold G F nLogNLogLogN nLogN; ring
  have fallback : L * M * Real.log (2 + M) ≤ (2 * D) * nLogNLogLogN n := by
    have hLog := log_stoppedMass_le hn (b := b) hK
    have hi : 0 ≤ Real.log (2 + M) := Real.log_nonneg (by linarith)
    calc
      L * M * Real.log (2 + M) ≤ (D * (n : ℝ)) * (2 * Real.log n) := by
        gcongr
      _ = 2 * D * nLogN n := by unfold nLogN; ring
      _ ≤ 2 * D * nLogNLogLogN n := by
        unfold nLogNLogLogN
        have gain : nLogN n ≤ nLogN n * F := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left Fone nlnNonneg
        exact mul_le_mul_of_nonneg_left gain (by positivity)
  linarith only [evalGamma, fallback]

private theorem close_similarity_log_bounds {c K : ℝ} (hc : 0 < c) (hK : 1 ≤ K)
    {n : ℕ} (hn : 2 ≤ n) (close : K ≤ 1 + Real.log n ^ (-c)) :
    Real.log (K + 1) ≤ Real.log (2 + Real.log 2 ^ (-c)) ∧
    gamma K (recursionDepth n) ≤ Real.log (2 + Real.log 2 ^ (-c)) + Real.log 6 + 1/c := by
  have logTwo : 0 < Real.log (2 : ℝ) := by linarith [half_le_log_of_two_le 2 le_rfl]
  have logn : 0 < Real.log n := by linarith [half_le_log_of_two_le n hn]
  have logGrowth : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have rGrowth := Real.rpow_le_rpow_of_nonpos logTwo logGrowth (neg_nonpos.mpr hc.le)
  have first : Real.log (K + 1) ≤ Real.log (2 + Real.log 2 ^ (-c)) :=
    Real.log_le_log (by positivity) (by linarith)
  refine ⟨first, ?_⟩
  have log6 : 0 ≤ Real.log (6 : ℝ) := Real.log_nonneg (by norm_num)
  unfold gamma
  by_cases identity : K = 1
  · rw [ite_eq_left identity]
    linarith [show 0 ≤ 1/c by positivity]
  · rw [ite_eq_right identity]
    let A := 1 + max 0 (Real.log (1 / (K - 1)))
    have one : 1 ≤ A := by dsimp [A]; linarith [le_max_left 0 (Real.log (1 / (K - 1)))]
    have hA : 0 < A := by linarith
    have logLow := Real.log_le_log (show 0 < K - 1 by
      have : 1 < K := lt_of_le_of_ne hK (Ne.symm identity); linarith)
      (show K - 1 ≤ Real.log n ^ (-c) by linarith)
    rw [Real.log_rpow logn] at logLow
    have ratio : c * Real.log (Real.log n) ≤ A := by
      have swap := le_max_right 0 (Real.log (1 / (K - 1)))
      rw [one_div, Real.log_inv] at swap
      unfold A
      rw [one_div, Real.log_inv]
      linarith
    have second : Real.log (1 + recursionDepth n) / A ≤ Real.log 6 + 1/c := by
      apply (div_le_iff₀ hA).2
      have tail : Real.log (Real.log n) ≤ A / c :=
        (le_div_iff₀ hc).2 (by linarith only [ratio])
      have step := mul_le_mul_of_nonneg_right one log6
      have val := log_recursionDepth_le hn
      have distrib : (Real.log 6 + 1/c) * A = A * Real.log 6 + A / c := by ring
      rw [distrib]
      linarith only [step, tail, val]
    exact (add_le_add first second).trans_eq (by ring)

theorem close_similarity_budget {c : ℝ} (hc : 0 < c) :
    ∃ cut eval : ℝ, 0 < cut ∧ 0 < eval ∧
      ∀ n : ℕ, 2 ≤ n → ∀ K : ℝ, 1 ≤ K → K ≤ 1 + Real.log n ^ (-c) →
        (n : ℝ) * Real.log (K + 1) ≤ cut * n ∧
        (n : ℝ) * recursionDepth n * gamma K (recursionDepth n) ≤ eval * nLogN n := by
  let cut := Real.log (2 + Real.log 2 ^ (-c))
  let G := cut + Real.log 6 + 1/c
  have : 0 < Real.log (2 : ℝ) := by linarith [half_le_log_of_two_le 2 le_rfl]
  have cutPos : 0 < cut := by
    apply Real.log_pos
    have : 0 < Real.log 2 ^ (-c) := by positivity
    linarith
  have log6 : 0 < Real.log (6 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨cut, 4 * G, cutPos, by unfold G; positivity, ?_⟩
  intro n hn K hK close
  obtain ⟨first, second⟩ := close_similarity_log_bounds hc hK hn close
  refine ⟨by nlinarith only [mul_le_mul_of_nonneg_left first (show 0 ≤ (n : ℝ) by positivity)], ?_⟩
  calc
    (n : ℝ) * recursionDepth n * gamma K (recursionDepth n) ≤
        ((n : ℝ) * (4 * Real.log n)) * G := by
      gcongr
      · exact gamma_nonneg hK (by unfold recursionDepth; positivity)
      · exact recursionDepth_le hn
    _ = 4 * G * nLogN n := by unfold nLogN; ring

def MixedSimilarityBudget : Prop :=
  ∀ kind : Kind, ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
    ∀ (n : ℕ) (good : Finset (Agent n)) (K : ℝ), 2 ≤ n → 1 ≤ K →
      let L := recursionDepth n
      let M := stoppedMass K n (n - good.card)
      DetUpper (KSimilar K good) kind 0 false
        (C * (n * Real.log (K + 1) + L * M))
        (E * (n * L * gamma K L + L * M * Real.log (2 + M)))

theorem similar_tradeoff_of_mixed (mixed : MixedSimilarityBudget) : SimilarTradeoff := by
  intro kind
  obtain ⟨C, E, hC, hE, protocols⟩ := mixed kind
  classical
  let family (n : ℕ) (K : ℝ) (good : Finset (Agent n)) : DetProtocol n :=
    if allowed : 2 ≤ n ∧ 1 ≤ K then
      Classical.choose (protocols n good K allowed.1 allowed.2)
    else fun _ => .inr ⟨0, Fin.elim0⟩
  have spec (n : ℕ) (K : ℝ) (good : Finset (Agent n)) (hn : 2 ≤ n) (hK : 1 ≤ K) :
      let p := family n K good
      let L := recursionDepth n
      let M := stoppedMass K n (n - good.card)
      DetPrefix p (KSimilar K good) ∧
      DetSolves p (KSimilar K good) kind 0 (fun h D =>
        (false = true → D.Connected) ∧ EndpointsFromCuts (RobertsonWebb.History.HasCut h) D) ∧
      DetBudget p (KSimilar K good) (C * (n * Real.log (K + 1) + L * M))
        (E * (n * L * gamma K L + L * M * Real.log (2 + M))) := by
    simpa only [family, dite_eq_left (And.intro hn hK)] using
      Classical.choose_spec (protocols n good K hn hK)
  refine ⟨family, ?_, ?_, ?_⟩
  · intro n hn K hK good
    obtain ⟨prefixQueries, solves, _⟩ := spec n K good hn hK
    refine ⟨prefixQueries, ?_⟩
    intro profile admitted policy legal
    obtain ⟨feasibility, h, D, returned, complete, proportional, _, endpoints⟩ :=
      solves profile admitted policy legal
    exact ⟨feasibility, h, D, returned, complete, proportional, endpoints⟩
  · intro K B hK hB
    obtain ⟨C', E', hC', hE', costs⟩ := fixed_similarity_budget hK hB
    refine ⟨C * C', E * E', mul_pos hC hC', mul_pos hE hE', ?_⟩
    intro n hn good hb profile admitted policy legal h live
    obtain ⟨cc, ec⟩ := (spec n K good hn hK).2.2 profile admitted policy legal h live
    obtain ⟨cc', ec'⟩ := costs n (n - good.card) hn hb
    exact ⟨cc.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left cc' hC.le),
      ec.trans (by rw [mul_assoc E E']; exact mul_le_mul_of_nonneg_left ec' hE.le)⟩
  · intro c hc
    obtain ⟨C', E', hC', hE', costs⟩ := close_similarity_budget hc
    refine ⟨C * C', E * E', mul_pos hC hC', mul_pos hE hE', ?_⟩
    intro n hn K hK close profile admitted policy legal h live
    obtain ⟨cc, ec⟩ := (spec n K Finset.univ hn hK).2.2 profile admitted policy legal h live
    have none : stoppedMass K n (n - (Finset.univ : Finset (Agent n)).card) = 0 := by
      have : 0 ≤ (n : ℝ) := by positivity
      simp [stoppedMass]
    rw [none, mul_zero, add_zero] at cc
    rw [none, mul_zero, zero_mul, add_zero] at ec
    obtain ⟨cc', ec'⟩ := costs n hn K hK close
    exact ⟨cc.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left cc' hC.le),
      ec.trans (by rw [mul_assoc E E']; exact mul_le_mul_of_nonneg_left ec' hE.le)⟩

private def signedChange (kind : Kind) (before after : ℝ) : ℝ :=
  match kind with
  | .cake => after - before
  | .burntCake => before - after

private theorem signedChange_add (kind : Kind) (a b c : ℝ) :
    signedChange kind a b + signedChange kind b c = signedChange kind a c := by
  cases kind <;> simp only [signedChange] <;> ring

private theorem signedChange_nonneg (kind : Kind) (a b : ℝ) :
    0 ≤ signedChange kind a b ↔ Fallback.Meets kind a b := by
  cases kind <;> simp [signedChange, Fallback.Meets]

private def intervalPotential {n : ℕ} (profile : NormalizedProfile n)
    (group : Finset (Agent n)) (I : Interval) (i : Agent n) : ℝ :=
  (cakeProfile profile i).eval I.1 I.2.1 / (group.card : ℝ)

private def divisionChange {n : ℕ} (kind : Kind) (profile : NormalizedProfile n)
    (group : Finset (Agent n)) (I : Interval) (D : Division n) (i : Agent n) : ℝ :=
  signedChange kind (intervalPotential profile group I i)
    ((cakeProfile profile i).measure.real (D.piece i))

private def ratio (K : ℝ) : ℝ := (K - 1) / (K + 1)

private theorem ratio_nonneg {K : ℝ} (hK : 1 ≤ K) : 0 ≤ ratio K :=
  div_nonneg (sub_nonneg.mpr hK) (by linarith)

private theorem ratio_le_one {K : ℝ} (hK : 1 ≤ K) : ratio K ≤ 1 :=
  (div_le_iff₀ (by linarith : 0 < K + 1)).mpr (by linarith)

private def Gain {n : ℕ} (K : ℝ) (good : Finset (Agent n)) (change : Agent n → ℝ) : Prop :=
  ratio K * (∑ i ∈ good, |change i|) ≤ ∑ i ∈ good, change i

private theorem gain_of_nonneg {n : ℕ} {K : ℝ} (hK : 1 ≤ K)
    {good : Finset (Agent n)} {change : Agent n → ℝ}
    (nonneg : ∀ i ∈ good, 0 ≤ change i) : Gain K good change := by
  have same : (∑ i ∈ good, |change i|) = ∑ i ∈ good, change i :=
    Finset.sum_congr rfl fun i hi => abs_of_nonneg (nonneg i hi)
  unfold Gain
  rw [same]
  exact mul_le_of_le_one_left (Finset.sum_nonneg nonneg) (ratio_le_one hK)

private theorem gain_congr {n : ℕ} {K : ℝ} {good : Finset (Agent n)}
    {a b : Agent n → ℝ} (eq : ∀ i ∈ good, a i = b i) (gain : Gain K good a) :
    Gain K good b := by
  unfold Gain at *
  rw [← Finset.sum_congr rfl (fun i hi => congrArg abs (eq i hi)), ← Finset.sum_congr rfl eq]
  exact gain

private theorem gain_add {n : ℕ} {K : ℝ} (hK : 1 ≤ K) {good : Finset (Agent n)}
    {a b : Agent n → ℝ} (ha : Gain K good a) (hb : Gain K good b) :
    Gain K good (fun i => a i + b i) := by
  have sumAbs : (∑ i ∈ good, |a i + b i|) ≤ (∑ i ∈ good, |a i|) + ∑ i ∈ good, |b i| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => abs_add_le _ _
  unfold Gain at *
  rw [Finset.sum_add_distrib]
  calc
    _ ≤ ratio K * ((∑ i ∈ good, |a i|) + ∑ i ∈ good, |b i|) :=
      mul_le_mul_of_nonneg_left sumAbs (ratio_nonneg hK)
    _ ≤ _ := by rw [mul_add]; exact add_le_add ha hb

private theorem gain_union {n : ℕ} {K : ℝ} {left right : Finset (Agent n)}
    (sep : Disjoint left right) {a b : Agent n → ℝ}
    (ha : Gain K left a) (hb : Gain K right b) :
    Gain K (left ∪ right) (fun i => if i ∈ left then a i else b i) := by
  let choose (i : Agent n) := if i ∈ left then a i else b i
  have hl : Gain K left choose := gain_congr (fun i hi => by simp [choose, hi]) ha
  have hr : Gain K right choose := gain_congr
    (fun i hi => by simp [choose, Finset.disjoint_right.mp sep hi]) hb
  change Gain K (left ∪ right) choose
  unfold Gain at *
  rw [Finset.sum_union sep, Finset.sum_union sep, mul_add]
  exact add_le_add hl hr

private theorem gain_funding {n : ℕ} {K : ℝ} (hK : 1 ≤ K)
    {good : Finset (Agent n)} {change : Agent n → ℝ}
    (gain : Gain K good change) :
    K * (∑ i ∈ good, max 0 (-change i)) ≤ ∑ i ∈ good, max 0 (change i) := by
  apply (repair_condition_iff hK).mpr
  have absParts (x : ℝ) : max 0 x + max 0 (-x) = |x| := by
    rcases le_total 0 x with h | h
    · rw [max_eq_right h, max_eq_left (by linarith : -x ≤ 0), abs_of_nonneg h, add_zero]
    · rw [max_eq_left h, max_eq_right (by linarith : 0 ≤ -x), abs_of_nonpos h, zero_add]
  have signedParts (x : ℝ) : max 0 x - max 0 (-x) = x := by
    rcases le_total 0 x with h | h
    · rw [max_eq_right h, max_eq_left (by linarith : -x ≤ 0), sub_zero]
    · rw [max_eq_left h, max_eq_right (by linarith : 0 ≤ -x), zero_sub, neg_neg]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp_rw [absParts, signedParts]
  exact gain

private theorem gain_split {n : ℕ} {K : ℝ} (hK : 1 ≤ K)
    {group good : Finset (Agent n)} {change : Agent n → ℝ}
    (quality : (if good = group then K / (K + 1) else ratio K) *
      (∑ i ∈ good, |change i|) ≤ ∑ i ∈ good, change i) : Gain K good change := by
  classical
  by_cases equal : good = group
  · rw [if_pos equal] at quality
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by linarith : K - 1 ≤ K) (by linarith : 0 ≤ K + 1))
      (Finset.sum_nonneg fun i _ => abs_nonneg (change i))).trans quality
  · simpa [Gain, equal] using quality

private theorem intervalPotential_eq {n : ℕ} (profile : NormalizedProfile n) (group : Finset (Agent n))
    (I : Interval) (i : Agent n) :
    intervalPotential profile group I i =
      (cakeProfile profile i).measure.real I.points / (group.card : ℝ) := by
  rw [intervalPotential, Fallback.spanMass_eq_eval]

private theorem divisionChange_nonneg {n : ℕ} (kind : Kind) (profile : NormalizedProfile n)
    (roster : Finset (Agent n)) (I : Interval) (D : Division n)
    (shares : LocalShares kind profile roster I D) (i : Agent n) (hi : i ∈ roster) :
    0 ≤ divisionChange kind profile roster I D i := by
  unfold divisionChange
  rw [signedChange_nonneg, intervalPotential_eq]
  exact shares i hi

private theorem split_change_left {n : ℕ} (kind : Kind) (profile : NormalizedProfile n)
    (group left : Finset (Agent n)) (I : Interval) (x : Point) (i : Agent n) (hi : i ∈ left) :
    splitIncrement kind profile group left I.1 x I.2.1 i =
      signedChange kind (intervalPotential profile group I i)
        (intervalPotential profile left (Fallback.splitInterval I x).1 i) := by
  simp only [splitIncrement, intervalPotential, ite_eq_left hi, Fallback.splitInterval]
  rfl

private theorem split_change_right {n : ℕ} (kind : Kind) (profile : NormalizedProfile n)
    (group left : Finset (Agent n)) (I : Interval) (x : Point) (i : Agent n) (hi : i ∉ left)
    (sub : left ⊆ group) :
    splitIncrement kind profile group left I.1 x I.2.1 i =
      signedChange kind (intervalPotential profile group I i)
        (intervalPotential profile (group \ left) (Fallback.splitInterval I x).2 i) := by
  simp only [splitIncrement, intervalPotential, ite_eq_right hi, Finset.card_sdiff_of_subset sub, Fallback.splitInterval]
  rfl

private theorem gamma_mono_arg {K a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    gamma K a ≤ gamma K b := by
  unfold gamma
  split_ifs with equal
  · exact le_rfl
  · apply add_le_add_right
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Real.log_le_log (by linarith) (by linarith)

private theorem gamma_le_logs {K R : ℝ} (hR : 0 ≤ R) :
    gamma K R ≤ Real.log (K + 1) + Real.log (1 + R) := by
  unfold gamma
  have hlog : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
  split_ifs with eq
  · linarith
  · apply add_le_add_right
    exact div_le_self hlog (by linarith [le_max_left 0 (Real.log (1 / (K - 1)))])

private theorem gamma_double_le {K L : ℝ} (hK : 1 ≤ K) (hL : 0 ≤ L) :
    gamma K (2 * L) ≤ 2 * gamma K L := by
  unfold gamma
  have base : Real.log 2 ≤ Real.log (K + 1) := Real.log_le_log (by norm_num) (by linarith)
  have ltwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have lhalf : 0 ≤ Real.log (1 + L) := Real.log_nonneg (by linarith)
  have grow := Real.log_le_log (x := 1 + 2 * L) (y := 2 * (1 + L)) (by linarith) (by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at grow
  split_ifs with eq
  · linarith
  · let d := 1 + max 0 (Real.log (1 / (K - 1)))
    have hd : 1 ≤ d := by dsimp [d]; linarith [le_max_left 0 (Real.log (1 / (K - 1)))]
    change Real.log (K + 1) + Real.log (1 + 2 * L) / d ≤
      2 * (Real.log (K + 1) + Real.log (1 + L) / d)
    have hdiv := div_le_div_of_nonneg_right grow (by linarith : 0 ≤ d)
    rw [add_div] at hdiv
    have maxHalf := div_le_self ltwo hd
    have halfNonneg : 0 ≤ Real.log (1 + L) / d := div_nonneg lhalf (by linarith)
    linarith

private theorem non_sparse_bound {k g : ℕ} {K : ℝ} (hK : 1 ≤ K) (large : 2 ≤ k)
    (dense : ¬ ((k - g : ℕ) : ℝ) ≤ ((k / 2 : ℕ) : ℝ) / (2 * (K + 1))) :
    (k : ℝ) ≤ 5 * (K + 1) * (k - g : ℕ) := by
  have h : ((k / 2 : ℕ) : ℝ) < (2 * (K + 1)) * (k - g : ℕ) := by
    have hp : 0 < 2 * (K + 1) := by linarith
    have h := (div_lt_iff₀ hp).mp (lt_of_not_ge dense)
    rwa [mul_comm] at h
  have boundN : k ≤ 2 * (k / 2) + 1 := by omega
  have bound : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast boundN
  have hp : 1 ≤ (k - g : ℕ) := by
    by_contra! contra
    have zero : k - g = 0 := by omega
    rw [zero, Nat.cast_zero, mul_zero] at h
    exact (show 0 ≤ ((k / 2 : ℕ) : ℝ) by positivity).not_gt h
  have p : (1 : ℝ) ≤ (k - g : ℕ) := by exact_mod_cast hp
  have rep := mul_le_mul_of_nonneg_left p (show 0 ≤ K+1 by linarith)
  nlinarith

private theorem sparse_sample {k g : ℕ} {K L : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    (large : 2 ≤ k) (subset : g ≤ k)
    (sparse : ((k - g : ℕ) : ℝ) ≤ ((k / 2 : ℕ) : ℝ) / (2 * (K + 1))) :
    let s := min g ⌈(k : ℝ) / L⌉₊
    1 ≤ s ∧ s ≤ g ∧ (s : ℝ) ≤ 1 + (k : ℝ) / L ∧ (k : ℝ) / s ≤ 2 * L := by
  have hLpos : 0 < L := by linarith
  have hk : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have baseN : 2 * (k / 2) ≤ k := by omega
  have base : 2 * ((k / 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast baseN
  have z : 0 ≤ ((k / 2 : ℕ) : ℝ) := by positivity
  have threshold : ((k / 2 : ℕ) : ℝ) / (2 * (K + 1)) ≤ (k : ℝ) / 2 := by
    have a : ((k / 2 : ℕ) : ℝ) / (2 * (K + 1)) ≤ ((k / 2 : ℕ) : ℝ) :=
      div_le_self z (by linarith)
    linarith
  have gLarge : (k : ℝ) / 2 ≤ g := by
    have := sparse.trans threshold
    rw [Nat.cast_sub subset] at this
    linarith
  have gc : 1 ≤ g := by
    by_contra! wrong
    have hz : g = 0 := by omega
    simp [hz] at gLarge
    linarith
  have ceilLower := Nat.le_ceil ((k : ℝ) / L)
  have cc : 1 ≤ ⌈(k : ℝ) / L⌉₊ := by
    by_contra! wrong
    have hz : ⌈(k : ℝ) / L⌉₊ = 0 := by omega
    rw [hz, Nat.cast_zero] at ceilLower
    exact (div_pos hk hLpos).not_ge ceilLower
  let s := min g ⌈(k : ℝ) / L⌉₊
  have hs : 1 ≤ s := le_min gc cc
  refine ⟨hs, min_le_left _ _, ?_, ?_⟩
  · have hceil := Nat.ceil_lt_add_one (div_nonneg hk.le hLpos.le)
    have lower : (s : ℝ) ≤ (⌈(k : ℝ) / L⌉₊ : ℕ) := by
      exact_mod_cast min_le_right g ⌈(k : ℝ) / L⌉₊
    linarith
  · have sreal : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    apply (div_le_iff₀ sreal).mpr
    have cLarge := (div_le_iff₀ hLpos).mp ceilLower
    change (k : ℝ) ≤ 2 * L * min g ⌈(k : ℝ) / L⌉₊
    by_cases h : g ≤ ⌈(k : ℝ) / L⌉₊
    · rw [min_eq_left h]
      have h' := mul_le_mul_of_nonneg_right hL (show (0 : ℝ) ≤ g by positivity)
      nlinarith
    · rw [min_eq_right (le_of_not_ge h)]
      nlinarith only [cLarge, mul_nonneg hLpos.le (show (0 : ℝ) ≤ (⌈(k : ℝ) / L⌉₊ : ℕ) by positivity)]

private theorem localDivision_enlarge {n : ℕ} {left roster : Finset (Agent n)} {I : Interval}
    {D : Division n} (sub : left ⊆ roster) (correct : LocalDivision left I D) :
    LocalDivision roster I D := ⟨correct.1,
      fun j => ⟨sub (correct.2.1 j).1, (correct.2.1 j).2⟩, correct.2.2⟩

private theorem zero_good_completion {n : ℕ} (kind : Kind)
    (group good : Finset (Agent n)) (goodNe : good.Nonempty) (sub : good ⊆ group)
    (I : Interval) (d : ℕ) (fit : group.card ≤ 2^d) :
    ∃ tree : IntervalProgram n (Division n), ∀ (profile : NormalizedProfile n)
      (oracle : RobertsonWebb.Oracle (Agent n)) (valid : oracle.Valid profile) (h : DetHistory n),
      I.1 ≤ I.2.1 → BoundaryKnown h I.1 → BoundaryKnown h I.2.1 →
      (∀ i ∈ good, (cakeProfile profile i).eval I.1 I.2.1 = 0) →
      let result := tree.run oracle h
      PrefixTrace profile h result.2 ∧ LocalDivision group I result.1 ∧
      RepresentedBounds result.2 result.1 ∧ result.1.1 ≤ group.card ∧
      LocalShares kind profile group I result.1 ∧
      AddedCuts h result.2 ≤ (group.card - good.card) * d ∧
      AddedEvals h result.2 ≤ 4 * (group.card - good.card) * d := by
  classical
  let i₀ := goodNe.choose
  have iMem : i₀ ∈ good := goodNe.choose_spec
  have single_in : ({i₀} : Finset (Agent n)) ⊆ group :=
    Finset.singleton_subset_iff.mpr (sub iMem)
  have single_count : 1 ≤ group.card := Finset.card_pos.mpr ⟨i₀, sub iMem⟩
  let bad := group \ good
  have badCount : bad.card = group.card - good.card := Finset.card_sdiff_of_subset sub
  have constant (hKind : kind = .burntCake ∨ bad = ∅) :
      ∃ tree : IntervalProgram n (Division n), ∀ (profile : NormalizedProfile n)
        (oracle : RobertsonWebb.Oracle (Agent n)) (_ : oracle.Valid profile) (h : DetHistory n),
        I.1 ≤ I.2.1 → BoundaryKnown h I.1 → BoundaryKnown h I.2.1 →
        (∀ i ∈ good, (cakeProfile profile i).eval I.1 I.2.1 = 0) →
        let result := tree.run oracle h
        PrefixTrace profile h result.2 ∧ LocalDivision group I result.1 ∧
        RepresentedBounds result.2 result.1 ∧ result.1.1 ≤ group.card ∧
        LocalShares kind profile group I result.1 ∧
        AddedCuts h result.2 ≤ (group.card - good.card) * d ∧
        AddedEvals h result.2 ≤ 4 * (group.card - good.card) * d := by
    refine ⟨.done (FairDivision.Cake.LocalDivision.singleton i₀ I), ?_⟩
    intro profile oracle valid h ordered left right zero
    simp only [IntervalProgram.run]
    have single := FairDivision.Cake.LocalDivision.singleton_spec i₀ I
    refine ⟨PrefixTrace.nil _, localDivision_enlarge single_in single, ?_, single_count, ?_, ?_, ?_⟩
    · intro j
      exact ⟨ordered, left, right⟩
    · intro i hi
      have erase (v : Agent n) (hv : v ∈ good) :
          (profile v).toCakeMeasure.measure.real I.points = 0 := by
        rw [Fallback.spanMass_eq_eval]
        exact zero v hv
      cases kind with
      | cake =>
        have empty := hKind.resolve_left (by intro e; cases e)
        have inGood : i ∈ good := by
          by_contra outside
          have inBad : i ∈ bad := Finset.mem_sdiff.mpr ⟨hi, outside⟩
          rw [empty] at inBad
          exact Finset.notMem_empty i inBad
        rw [erase i inGood, zero_div]
        exact measureReal_nonneg
      | burntCake =>
        by_cases isChosen : i₀ = i
        · subst i
          simp [FairDivision.Cake.LocalDivision.singleton_piece, Fallback.Meets, erase i₀ iMem]
        · simp only [FairDivision.Cake.LocalDivision.singleton_piece, isChosen, ite_false,
            measureReal_empty, Fallback.Meets]
          positivity
    · simp [AddedCuts]
    · simp [AddedEvals]
  cases kind with
  | burntCake => exact constant (Or.inl rfl)
  | cake =>
    by_cases empty : bad = ∅
    · exact constant (Or.inr empty)
    · have badNe : bad.Nonempty := Finset.nonempty_iff_ne_empty.mpr empty
      have badSub : bad ⊆ group := Finset.sdiff_subset
      obtain ⟨tree, spec⟩ := exists_local_completion .cake bad I badNe
      refine ⟨tree, ?_⟩
      intro profile oracle valid h ordered left right zero
      obtain ⟨trace, division, bounds, entries, shares, cuts, evals⟩ :=
        spec profile oracle valid h ordered left right
      have cardBad := Finset.card_le_card badSub
      have depth : Nat.clog 2 bad.card ≤ d :=
        Nat.clog_le_iff_le_pow (by norm_num) |>.mpr (cardBad.trans fit)
      refine ⟨trace, localDivision_enlarge badSub division, bounds, entries.trans cardBad, ?_, ?_, ?_⟩
      · intro i hi
        by_cases inGood : i ∈ good
        · have noMass : (profile i).toCakeMeasure.eval I.1 I.2.1 = 0 := zero i inGood
          rw [Fallback.spanMass_eq_eval, noMass, zero_div]
          exact measureReal_nonneg
        · have member : i ∈ bad := Finset.mem_sdiff.mpr ⟨hi, inGood⟩
          have p : 0 < (bad.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr badNe
          have h : (bad.card : ℝ) ≤ group.card := by exact_mod_cast cardBad
          have mass : 0 ≤ (cakeProfile profile i).measure.real I.points := measureReal_nonneg
          exact (div_le_div_of_nonneg_left mass p h).trans (shares i member)
      · rw [← badCount]
        exact cuts.trans (Nat.mul_le_mul_left _ depth)
      · rw [← badCount]
        exact evals.trans (Nat.mul_le_mul_left _ depth)

private theorem partitioned_changes {n : ℕ} (kind : Kind) {K : ℝ} (hK : 1 ≤ K)
    (profile : NormalizedProfile n) (rootGood group left : Finset (Agent n))
    (sub : left ⊆ group) (I : Interval) (x : Point) (D E : Division n)
    (divD : LocalDivision left (Fallback.splitInterval I x).1 D)
    (divE : LocalDivision (group \ left) (Fallback.splitInterval I x).2 E)
    (stepOut : ∀ i ∈ group, i ∉ group ∩ rootGood →
      0 ≤ splitIncrement kind profile group left I.1 x I.2.1 i)
    (stepGain : Gain K (group ∩ rootGood) (splitIncrement kind profile group left I.1 x I.2.1))
    (leftOut : ∀ i ∈ left, i ∉ rootGood →
      0 ≤ divisionChange kind profile left (Fallback.splitInterval I x).1 D i)
    (leftGain : Gain K (left ∩ rootGood)
      (divisionChange kind profile left (Fallback.splitInterval I x).1 D))
    (rightOut : ∀ i ∈ group \ left, i ∉ rootGood →
      0 ≤ divisionChange kind profile (group \ left) (Fallback.splitInterval I x).2 E i)
    (rightGain : Gain K ((group \ left) ∩ rootGood)
      (divisionChange kind profile (group \ left) (Fallback.splitInterval I x).2 E)) :
    (∀ i ∈ group, i ∉ rootGood →
      0 ≤ divisionChange kind profile group I (Concatenation.append D E) i) ∧
    Gain K (group ∩ rootGood) (divisionChange kind profile group I (Concatenation.append D E)) := by
  classical
  let children (i : Agent n) := if i ∈ left then
    divisionChange kind profile left (Fallback.splitInterval I x).1 D i else
    divisionChange kind profile (group \ left) (Fallback.splitInterval I x).2 E i
  have sums (i : Agent n) (hi : i ∈ group) :
      splitIncrement kind profile group left I.1 x I.2.1 i + children i =
        divisionChange kind profile group I (Concatenation.append D E) i := by
    by_cases goesLeft : i ∈ left
    · simp only [children, ite_eq_left goesLeft, split_change_left kind profile group left I x i goesLeft]
      unfold divisionChange
      rw [LocalDivision.append_piece_left divE (fun h => (Finset.mem_sdiff.mp h).2 goesLeft),
        signedChange_add]
    · simp only [children, ite_eq_right goesLeft, split_change_right kind profile group left I x i goesLeft sub]
      unfold divisionChange
      rw [LocalDivision.append_piece_right divD goesLeft, signedChange_add]
  constructor
  · intro i hi outside
    rw [← sums i hi]
    apply add_nonneg (stepOut i hi fun h => outside (Finset.mem_inter.mp h).2)
    by_cases goesLeft : i ∈ left
    · simpa only [children, if_pos goesLeft] using leftOut i goesLeft outside
    · simpa only [children, if_neg goesLeft] using
        rightOut i (Finset.mem_sdiff.mpr ⟨hi, goesLeft⟩) outside
  · have setEq : left ∩ rootGood ∪ (group \ left) ∩ rootGood = group ∩ rootGood := by
      ext i
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro (⟨h, g⟩ | ⟨⟨h, _⟩, g⟩)
        · exact ⟨sub h, g⟩
        · exact ⟨h, g⟩
      · rintro ⟨h, g⟩
        by_cases a : i ∈ left
        · exact Or.inl ⟨a, g⟩
        · exact Or.inr ⟨⟨h,a⟩,g⟩
    have disj : Disjoint (left ∩ rootGood) ((group \ left) ∩ rootGood) :=
      Finset.disjoint_left.mpr fun i hl hr => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hr).1).2
        (Finset.mem_inter.mp hl).1
    have joined := gain_union disj leftGain rightGain
    rw [setEq] at joined
    have childQuality : Gain K (group ∩ rootGood) children := by
      apply gain_congr (a := fun i => if i ∈ left ∩ rootGood then
        divisionChange kind profile left (Fallback.splitInterval I x).1 D i else
        divisionChange kind profile (group \ left) (Fallback.splitInterval I x).2 E i) _ joined
      intro i hi
      by_cases hl : i ∈ left
      · simp [children, hl, (Finset.mem_inter.mp hi).2]
      · simp [children, hl]
    exact gain_congr (fun i hi => sums i (Finset.mem_inter.mp hi).1) (gain_add hK stepGain childQuality)

private def cacheAt {n : ℕ} (group : Finset (Agent n)) (x : Point) :
    IntervalProgram n (Agent n → ℝ) :=
  IntervalProgram.queryAgents (fun i => IntervalProgram.evalPrefix i x)
    (group.sort (· ≤ ·)) (fun _ => 0)

private theorem cacheAt_spec {n : ℕ} (group : Finset (Agent n)) (x : Point)
    (profile : NormalizedProfile n) (oracle : RobertsonWebb.Oracle (Agent n))
    (legal : oracle.Valid profile) (h : DetHistory n) (known : BoundaryKnown h x) :
    let result := (cacheAt group x).run oracle h
    PrefixTrace profile h result.2 ∧
    (∀ i ∈ group, (cakeProfile profile i).eval 0 x = result.1 i) ∧
    AddedCuts h result.2 = 0 ∧ AddedEvals h result.2 ≤ group.card := by
  let Q := fun (i : Agent n) => IntervalProgram.evalPrefix i x
  let check (i : Agent n) (v : ℝ) (_ : DetHistory n) := (cakeProfile profile i).eval 0 x = v
  let agents := group.sort (· ≤ ·)
  obtain ⟨trace, cache, _, cuts, evals⟩ := IntervalProgram.queryAgents_spec oracle Q check 0 1
    agents (fun t => BoundaryKnown t x) (fun _ _ t k => t.preservesKnown k)
    (fun _ _ _ _ _ k => k)
    (fun i _ t k => by
      obtain ⟨trace, value, cuts, evals⟩ := IntervalProgram.evalPrefix_spec profile oracle legal t i x k
      change _ = (profile i).value ((0 : Point) : ℝ) x at value
      rw [(profile i).value_coe_eq_eval (0 : Point) x] at value
      exact ⟨trace, value.symm, cuts.le, evals.le⟩)
    (fun _ => 0) h known
  have len : agents.length = group.card := Finset.length_sort _
  exact ⟨trace, fun i hi => cache i (by simpa [agents] using hi),
    Nat.eq_zero_of_le_zero (by simpa [cacheAt, Q, agents] using cuts),
    by
      rw [len, mul_one] at evals
      exact evals⟩

private theorem half_le_gamma {K L : ℝ} (hK : 1 ≤ K) (hL : 0 ≤ L) :
    1/2 ≤ gamma K L := by
  have h : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    linarith
  have base := h.trans (Real.log_le_log (by norm_num) (show (2:ℝ) ≤ K + 1 by linarith))
  unfold gamma
  split_ifs with eq
  · linarith
  · have hLog := Real.log_nonneg (show (1:ℝ) ≤ 1 + L by linarith)
    have hDiv : 0 ≤ Real.log (1 + L) / (1 + max 0 (Real.log (1 / (K - 1)))) :=
      div_nonneg hLog (by positivity)
    linarith

private theorem eval_from_cache {n : ℕ} (profile : NormalizedProfile n) (i : Agent n)
    {a b : Point} (ordered : a ≤ b) {fa fb : ℝ}
    (left : (cakeProfile profile i).eval 0 a = fa)
    (right : (cakeProfile profile i).eval 0 b = fb) :
    (cakeProfile profile i).eval a b = fb - fa := by
  have h := (cakeProfile profile i).eval_add (show (0 : Point) ≤ a from a.2.1) ordered
  rw [left, right] at h
  linarith

private def gateCharges (K L : ℝ) (k : ℕ) : ℝ :=
  1 + (k : ℝ) / L + Real.log (K + 1) + Real.log ((k : ℝ) + 1)

private structure MixedOutput {n : ℕ} (kind : Kind) (K L C E : ℝ)
    (rootGood group : Finset (Agent n)) (I : Interval) (profile : NormalizedProfile n)
    (h : DetHistory n) (D : Division n) (g : DetHistory n) where
  trace : PrefixTrace profile h g
  part : LocalDivision group I D
  bounds : RepresentedBounds g D
  entries : D.1 ≤ group.card
  outliers : ∀ i ∈ group, i ∉ rootGood → 0 ≤ divisionChange kind profile group I D i
  goodGain : Gain K (group ∩ rootGood) (divisionChange kind profile group I D)
  steps : BalancedSteps group.card
  stopped : ℕ
  stopped_le : stopped ≤ group.card
  stopped_share : (stopped : ℝ) ≤ 5 * (K + 1) * ((group \ rootGood).card : ℝ)
  cuts : (AddedCuts h g : ℝ) ≤ C * steps.activeSum (gateCharges K L) + L * stopped
  evals : (AddedEvals h g : ℝ) ≤ (2 * E + 2) * steps.activeCount * gamma K L + 4 * L * stopped

private def MixedRuns {n : ℕ} (kind : Kind) (K L C E : ℝ)
    (rootGood group : Finset (Agent n)) (I : Interval) (fa fb : Agent n → ℝ)
    (tree : IntervalProgram n (Division n)) : Prop :=
  ∀ (profile : NormalizedProfile n), KSimilar K rootGood profile →
    (∀ i ∈ group, (cakeProfile profile i).eval 0 I.1 = fa i ∧
     (cakeProfile profile i).eval 0 I.2.1 = fb i) →
    ∀ (oracle : RobertsonWebb.Oracle (Agent n)), oracle.Valid profile →
    ∀ (h : DetHistory n), BoundaryKnown h I.1 → BoundaryKnown h I.2.1 →
    let result := tree.run oracle h
    Nonempty (MixedOutput kind K L C E rootGood group I profile h result.1 result.2)

private def MixedOutput.of_leaf {n : ℕ} (kind : Kind) {K L C E : ℝ}
    (hK : 1 ≤ K) (rootGood group : Finset (Agent n)) (I : Interval)
    (profile : NormalizedProfile n) (h g : DetHistory n) (D : Division n)
    (trace : PrefixTrace profile h g) (part : LocalDivision group I D)
    (bounds : RepresentedBounds g D) (entries : D.1 ≤ group.card)
    (shares : LocalShares kind profile group I D)
    (stopped : ℕ) (count : stopped ≤ group.card)
    (share : (stopped : ℝ) ≤ 5 * (K + 1) * ((group \ rootGood).card : ℝ))
    (cuts : (AddedCuts h g : ℝ) ≤ L * stopped)
    (evals : (AddedEvals h g : ℝ) ≤ 4 * L * stopped) :
    MixedOutput kind K L C E rootGood group I profile h D g := by
  have safe := divisionChange_nonneg kind profile group I D shares
  refine ⟨trace, part, bounds, entries, (fun i hi _ => safe i hi),
    gain_of_nonneg hK (fun i hi => safe i (Finset.mem_inter.mp hi).1),
    .leaf group.card, stopped, count, share, ?_, ?_⟩
  · simpa [BalancedSteps.activeSum] using cuts
  · simpa [BalancedSteps.activeCount] using evals

private def BalancedSteps.reindex {a b : ℕ} (h : a = b) (t : BalancedSteps a) : BalancedSteps b :=
  h ▸ t

@[simp] private theorem BalancedSteps.reindex_activeSum {a b : ℕ} (h : a = b)
    (t : BalancedSteps a) (f : ℕ → ℝ) :
    (t.reindex h).activeSum f = t.activeSum f := by subst b; rfl

@[simp] private theorem BalancedSteps.reindex_activeCount {a b : ℕ} (h : a = b)
    (t : BalancedSteps a) :
    (t.reindex h).activeCount = t.activeCount := by subst b; rfl

private def MixedOutput.join {n : ℕ} (kind : Kind) {K L C E : ℝ} (hK : 1 ≤ K)
    (rootGood group left : Finset (Agent n)) (sub : left ⊆ group) (large : 2 ≤ group.card)
    (half : left.card = group.card / 2) (I : Interval) (x : Point) (inside : x ∈ Icc I.1 I.2.1)
    (profile : NormalizedProfile n) (h₀ h₁ h₂ h₃ : DetHistory n) (D₁ D₂ : Division n)
    (trace : PrefixTrace profile h₀ h₁)
    (localCuts : (AddedCuts h₀ h₁ : ℝ) ≤ C * gateCharges K L group.card)
    (localEvals : (AddedEvals h₀ h₁ : ℝ) ≤ (2 * E + 2) * group.card * gamma K L)
    (safe : ∀ i ∈ group, i ∉ group ∩ rootGood → 0 ≤ splitIncrement kind profile group left I.1 x I.2.1 i)
    (gain : Gain K (group ∩ rootGood) (splitIncrement kind profile group left I.1 x I.2.1))
    (runL : MixedOutput kind K L C E rootGood left (Fallback.splitInterval I x).1 profile h₁ D₁ h₂)
    (runR : MixedOutput kind K L C E rootGood (group \ left) (Fallback.splitInterval I x).2 profile h₂ D₂ h₃) :
    MixedOutput kind K L C E rootGood group I profile h₀ (Concatenation.append D₁ D₂) h₃ := by
  classical
  let right := group \ left
  have disjoint : Disjoint left right := Finset.disjoint_sdiff
  have union : left ∪ right = group := Finset.union_sdiff_of_subset sub
  have cardR : right.card = group.card - group.card / 2 := by
    rw [show right = group \ left from rfl, Finset.card_sdiff_of_subset sub, half]
  have sumCnt : left.card + right.card = group.card := by omega
  have excUnion : (left \ rootGood) ∪ (right \ rootGood) = group \ rootGood := by
    rw [← Finset.union_sdiff_distrib, union]
  have excSep : Disjoint (left \ rootGood) (right \ rootGood) :=
    disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
  have exc := Finset.card_union_of_disjoint excSep
  rw [excUnion] at exc
  obtain ⟨spanSep, spanCover, _, _⟩ := Fallback.splitInterval_spec I x inside
  have div := FairDivision.Cake.LocalDivision.append runL.part runR.part disjoint spanSep spanCover
  obtain ⟨outliers, improved⟩ := partitioned_changes kind hK profile rootGood group left sub I x
    D₁ D₂ runL.part runR.part safe gain runL.outliers runL.goodGain runR.outliers runR.goodGain
  have countL := runL.entries
  have countR : D₂.1 ≤ right.card := runR.entries
  let steps := BalancedSteps.split group.card large (runL.steps.reindex half) (runR.steps.reindex cardR)
  refine ⟨(trace.trans runL.trace).trans runR.trace, union ▸ div,
    (runL.bounds.preserve runR.trace).append runR.bounds, ?_,
    outliers, improved, steps, runL.stopped + runR.stopped, ?_, ?_, ?_, ?_⟩
  · change D₁.1 + D₂.1 ≤ group.card
    omega
  · have p := runL.stopped_le
    have q : runR.stopped ≤ right.card := runR.stopped_le
    omega
  · push_cast
    have excReal : ((group \ rootGood).card : ℝ) =
        ((left \ rootGood).card : ℝ) + ((right \ rootGood).card : ℝ) := by exact_mod_cast exc
    rw [excReal, mul_add]
    exact add_le_add runL.stopped_share runR.stopped_share
  · rw [PrefixTrace.addedCuts_trans (trace.trans runL.trace) runR.trace,
      PrefixTrace.addedCuts_trans trace runL.trace]
    push_cast
    simp only [steps, BalancedSteps.activeSum, BalancedSteps.reindex_activeSum]
    linear_combination localCuts + runL.cuts + runR.cuts
  · rw [PrefixTrace.addedEvals_trans (trace.trans runL.trace) runR.trace,
      PrefixTrace.addedEvals_trans trace runL.trace]
    push_cast
    simp only [steps, BalancedSteps.activeCount, BalancedSteps.reindex_activeCount, Nat.cast_add]
    linear_combination localEvals + runL.evals + runR.evals

private theorem sdiff_local_good {n : ℕ} (group rootGood : Finset (Agent n)) :
    group \ (group ∩ rootGood) = group \ rootGood := by
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  tauto

private theorem mixed_terminal {n : ℕ} (kind : Kind) {K L C E : ℝ} (hK : 1 ≤ K)
    (rootGood group : Finset (Agent n)) (I : Interval) (ordered : I.1 ≤ I.2.1)
    (fa fb : Agent n → ℝ) (nonempty : group.Nonempty)
    (stopped : ℕ) (count : stopped ≤ group.card)
    (funds : (stopped : ℝ) ≤ 5 * (K + 1) * ((group \ rootGood).card : ℝ))
    (charge : ((group.card * Nat.clog 2 group.card : ℕ) : ℝ) ≤ L * stopped) :
    ∃ tree : IntervalProgram n (Division n), MixedRuns kind K L C E rootGood group I fa fb tree := by
  obtain ⟨tree, specification⟩ := exists_local_completion kind group I nonempty
  refine ⟨tree, ?_⟩
  intro profile _ _ oracle legal h left right
  obtain ⟨trace, part, marks, entries, shares, cuts, evals⟩ :=
    specification profile oracle legal h ordered left right
  have cc : (AddedCuts h (tree.run oracle h).2 : ℝ) ≤
      ((group.card * Nat.clog 2 group.card : ℕ) : ℝ) := by exact_mod_cast cuts
  have ee : (AddedEvals h (tree.run oracle h).2 : ℝ) ≤
      4 * ((group.card * Nat.clog 2 group.card : ℕ) : ℝ) := by
    have evals' : AddedEvals h (tree.run oracle h).2 ≤ 4 * (group.card * Nat.clog 2 group.card) := by
      simpa only [mul_assoc] using evals
    exact_mod_cast evals'
  exact ⟨MixedOutput.of_leaf kind hK rootGood group I profile h _ _ trace part marks
    entries shares stopped count funds (cc.trans charge) (by linarith)⟩

set_option maxHeartbeats 1000000 in
private theorem exists_mixed_run (kind : Kind) :
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
      ∀ (n : ℕ) (rootGood : Finset (Agent n)) (K L : ℝ), 1 ≤ K → 1 ≤ L →
      ∀ (d : ℕ) (group : Finset (Agent n)) (I : Interval) (fa fb : Agent n → ℝ),
        (d : ℝ) ≤ L → group.Nonempty → group.card ≤ 2^d → I.1 ≤ I.2.1 →
        ∃ tree : IntervalProgram n (Division n), MixedRuns kind K L C E rootGood group I fa fb tree := by
  classical
  obtain ⟨C, E, posC, posE, splitSpec⟩ := exists_similarity_split_uniform_tree kind
  refine ⟨C, E, posC, posE, ?_⟩
  intro n rootGood K L hK hL d
  induction d with
  | zero =>
    intro group I fa fb dBound nonempty fits ordered
    have card : group.card = 1 := by
      have pos := Finset.card_pos.mpr nonempty
      norm_num at fits
      omega
    exact mixed_terminal kind hK rootGood group I ordered fa fb nonempty 0 (Nat.zero_le _)
      (by simp only [Nat.cast_zero]; positivity) (by simp [card])
  | succ d recurse =>
    intro group I fa fb dBound nonempty fits ordered
    by_cases large : 2 ≤ group.card
    · let good := group ∩ rootGood
      have subGood : good ⊆ group := Finset.inter_subset_left
      have countGood := Finset.card_le_card subGood
      have hExc : (group \ rootGood).card = group.card - good.card := by
        rw [← sdiff_local_good, Finset.card_sdiff_of_subset subGood]
      by_cases sparse : ((group.card - good.card : ℕ) : ℝ) ≤
          ((group.card / 2 : ℕ) : ℝ) / (2 * (K + 1))
      · let s := min good.card ⌈(group.card : ℝ) / L⌉₊
        obtain ⟨spos, sBound, sCeil, sRatio⟩ := sparse_sample hK hL large countGood sparse
        change 1 ≤ s at spos
        change s ≤ good.card at sBound
        change (s : ℝ) ≤ 1 + (group.card : ℝ) / L at sCeil
        change (group.card : ℝ) / s ≤ 2 * L at sRatio
        have goodNe : good.Nonempty := Finset.card_pos.mp (spos.trans sBound)
        by_cases positive : ∃ i ∈ good, fa i < fb i
        · obtain ⟨splitTree, splitCorrect⟩ :=
            splitSpec n group good s K I.1 I.2.1 fa fb hK subGood ordered large spos sBound sparse
          let takeChild (child : Finset (Agent n)) (span : Interval) (a b : Agent n → ℝ) :
              IntervalProgram n (Division n) :=
            if ok : child.Nonempty ∧ child.card ≤ 2^d ∧ span.1 ≤ span.2.1 then
              Classical.choose (recurse child span a b (by push_cast at dBound; linarith) ok.1 ok.2.1 ok.2.2)
            else .done ⟨0, Fin.elim0⟩
          have childCorrect (child : Finset (Agent n)) (span : Interval) (a b : Agent n → ℝ)
              (ok : child.Nonempty ∧ child.card ≤ 2^d ∧ span.1 ≤ span.2.1) :
              MixedRuns kind K L C E rootGood child span a b (takeChild child span a b) := by
            simpa only [takeChild, dite_eq_left ok] using
              Classical.choose_spec
                (recurse child span a b (by push_cast at dBound; linarith) ok.1 ok.2.1 ok.2.2)
          let tree := splitTree.bind fun result =>
            (cacheAt group result.1).bind fun fx =>
              let spans := Fallback.splitInterval I result.1
              (takeChild result.2 spans.1 fa fx).bind fun d₁ =>
                (takeChild (group \ result.2) spans.2 fx fb).bind fun d₂ =>
                  .done (Concatenation.append d₁ d₂)
          refine ⟨tree, ?_⟩
          intro profile similar values oracle valid h markL markR
          have localSimilar : KSimilar K good profile :=
            fun i hi j hj u measurable => similar i (Finset.mem_inter.mp hi).2
              j (Finset.mem_inter.mp hj).2 u measurable
          obtain ⟨i₀, hi₀, hp⟩ := positive
          have positiveMass : ∀ i ∈ good, 0 < (cakeProfile profile i).eval I.1 I.2.1 := by
            have one : 0 < (cakeProfile profile i₀).eval I.1 I.2.1 := by
              rw [eval_from_cache profile i₀ ordered (values i₀ (subGood hi₀)).1
                (values i₀ (subGood hi₀)).2]
              linarith
            intro i hi
            have a := (similar_eval_bounds hK localSimilar hi hi₀ I.1 I.2.1).1
            exact (div_pos one (by linarith)).trans_le a
          let A := splitTree.run oracle h
          let x := A.1.1
          let left := A.1.2
          let right := group \ left
          let span := Fallback.splitInterval I x
          obtain ⟨traceA, inside, hx, sub, cardL, safe, improve, cutsA, evalsA⟩ :=
            splitCorrect h ((IntervalProgram.boundaryKnown_iff _ _).mp markL)
              ((IntervalProgram.boundaryKnown_iff _ _).mp markR) profile localSimilar positiveMass
              values oracle valid
          change PrefixTrace profile h A.2 at traceA
          change x ∈ Icc I.1 I.2.1 at inside
          change marked A.2 x at hx
          change left ⊆ group at sub
          change left.card = group.card / 2 at cardL
          have xKnown : BoundaryKnown A.2 x := (IntervalProgram.boundaryKnown_iff _ _).mpr hx
          have cardR : right.card = group.card - group.card / 2 := by
            rw [show right = group \ left from rfl, Finset.card_sdiff_of_subset sub, cardL]
          obtain ⟨posL, posR, fitsL, fitsR⟩ := Fallback.halfRosterFits large fits
          have okL : left.Nonempty ∧ left.card ≤ 2^d ∧ span.1.1 ≤ span.1.2.1 := by
            rw [← Finset.card_pos, cardL]
            exact ⟨posL, fitsL, inside.1⟩
          have okR : right.Nonempty ∧ right.card ≤ 2^d ∧ span.2.1 ≤ span.2.2.1 := by
            rw [← Finset.card_pos, cardR]
            exact ⟨posR, fitsR, inside.2⟩
          let B := (cacheAt group x).run oracle A.2
          obtain ⟨traceB, cacheB, cutsB, evalsB⟩ := cacheAt_spec group x profile oracle valid A.2 xKnown
          let P := (takeChild left span.1 fa B.1).run oracle B.2
          obtain ⟨outL⟩ := childCorrect left span.1 fa B.1 okL profile similar
            (fun i hi => ⟨(values i (sub hi)).1, cacheB i (sub hi)⟩)
            oracle valid B.2 ((traceA.trans traceB).preservesKnown markL) (traceB.preservesKnown xKnown)
          let Q := (takeChild right span.2 B.1 fb).run oracle P.2
          obtain ⟨outR⟩ := childCorrect right span.2 B.1 fb okR profile similar
            (fun i hi => ⟨cacheB i (Finset.sdiff_subset hi), (values i (Finset.sdiff_subset hi)).2⟩)
            oracle valid P.2 (outL.trace.preservesKnown (traceB.preservesKnown xKnown))
            (((traceA.trans traceB).trans outL.trace).preservesKnown markR)
          have ratioNonneg : 0 ≤ (group.card : ℝ) / s := by positivity
          have sR : (1 : ℝ) ≤ s := by exact_mod_cast spos
          have smallRatio : (group.card : ℝ) / s ≤ group.card :=
            div_le_self (by positivity) sR
          have localCut : (AddedCuts h B.2 : ℝ) ≤ C * gateCharges K L group.card := by
            rw [PrefixTrace.addedCuts_trans traceA traceB, cutsB, add_zero]
            apply cutsA.trans
            apply mul_le_mul_of_nonneg_left _ posC.le
            have logBound := (gamma_mono_arg ratioNonneg smallRatio).trans
              (gamma_le_logs (K := K) (R := group.card) (by positivity))
            unfold gateCharges
            rw [add_comm 1 (group.card : ℝ)] at logBound
            linarith only [sCeil, logBound]
          have localEval : (AddedEvals h B.2 : ℝ) ≤ (2 * E + 2) * group.card * gamma K L := by
            rw [PrefixTrace.addedEvals_trans traceA traceB, Nat.cast_add]
            have gammaBound := (gamma_mono_arg ratioNonneg sRatio).trans
              (gamma_double_le hK (by linarith))
            have second : (AddedEvals A.2 B.2 : ℝ) ≤ group.card := by exact_mod_cast evalsB
            have scale : 0 ≤ E * (group.card : ℝ) := by positivity
            have first := evalsA.trans (mul_le_mul_of_nonneg_left gammaBound scale)
            have gammaHalf := half_le_gamma hK (by linarith : 0 ≤ L)
            have rest := mul_le_mul_of_nonneg_left gammaHalf (show (0 : ℝ) ≤ group.card by positivity)
            linarith only [first, second, rest]
          have better : Gain K good (splitIncrement kind profile group left I.1 x I.2.1) :=
            gain_split hK improve
          have final := MixedOutput.join kind hK rootGood group left sub large cardL I x inside
            profile h B.2 P.2 Q.2 P.1 Q.1 (traceA.trans traceB) localCut localEval safe better outL outR
          dsimp only
          rw [show tree.run oracle h = (Concatenation.append P.1 Q.1, Q.2) by
            simp only [tree, IntervalProgram.run_bind, IntervalProgram.run, A, B, P, Q, x, left, right, span]]
          exact ⟨final⟩
        · obtain ⟨tree, correct⟩ := zero_good_completion kind group good goodNe subGood I (d+1) fits
          refine ⟨tree, ?_⟩
          intro profile similar values oracle valid h markL markR
          have zero : ∀ i ∈ good, (cakeProfile profile i).eval I.1 I.2.1 = 0 := by
            intro i hi
            have nonpos := not_lt.mp (fun e => positive ⟨i, hi, e⟩)
            have e := eval_from_cache profile i ordered (values i (subGood hi)).1
              (values i (subGood hi)).2
            exact le_antisymm (e ▸ sub_nonpos.mpr nonpos) measureReal_nonneg
          obtain ⟨trace, part, marks, cnt, shares, cuts, evals⟩ :=
            correct profile oracle valid h ordered markL markR zero
          let stopped := group.card - good.card
          have hStop : (stopped : ℝ) ≤ 5 * (K + 1) * ((group \ rootGood).card : ℝ) := by
            change _ ≤ _
            rw [hExc]
            have big : 1 ≤ 5 * (K + 1) := by linarith
            nlinarith only [mul_le_mul_of_nonneg_right big (show (0 : ℝ) ≤ stopped by positivity)]
          have cutsR : (AddedCuts h (tree.run oracle h).2 : ℝ) ≤ (stopped : ℝ) * ((d+1 : ℕ) : ℝ) := by
            exact_mod_cast cuts
          have evalsR : (AddedEvals h (tree.run oracle h).2 : ℝ) ≤ 4 * (stopped : ℝ) * ((d+1 : ℕ) : ℝ) := by
            exact_mod_cast evals
          have grow := mul_le_mul_of_nonneg_left dBound (show (0 : ℝ) ≤ stopped by positivity)
          exact ⟨MixedOutput.of_leaf kind hK rootGood group I profile h _ _ trace part marks cnt shares
            stopped (Nat.sub_le _ _) hStop (by linarith) (by linarith)⟩
      · have cost : (group.card : ℝ) ≤ 5 * (K + 1) * ((group \ rootGood).card : ℝ) := by
          rw [hExc]
          exact non_sparse_bound hK large sparse
        have depth : Nat.clog 2 group.card ≤ d + 1 :=
          (Nat.clog_le_iff_le_pow (by norm_num)).mpr fits
        have dCastN : (Nat.clog 2 group.card : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast depth
        have dCast := dCastN.trans dBound
        have spend : ((group.card * Nat.clog 2 group.card : ℕ) : ℝ) ≤ L * group.card := by
          rw [Nat.cast_mul, mul_comm L]
          exact mul_le_mul_of_nonneg_left dCast (by positivity)
        exact mixed_terminal kind hK rootGood group I ordered fa fb nonempty group.card le_rfl cost spend
    · have card : group.card = 1 := by
        have pos := Finset.card_pos.mpr nonempty
        omega
      exact mixed_terminal kind hK rootGood group I ordered fa fb nonempty 0 (Nat.zero_le _)
        (by simp only [Nat.cast_zero]; positivity) (by simp [card])

private def readDivisionEntry {n : ℕ} (D : Division n) (i : Agent n) :
    IntervalProgram n ℝ :=
  if hi : i.val < D.1 then
    readInterval (D.2 ⟨i.val, hi⟩).1 (D.2 ⟨i.val, hi⟩).2
  else .done 0

private def readDivision {n : ℕ} (kind : Kind) (D : Division n) (card : D.1 ≤ n) :
    IntervalProgram n (Agent n → ℝ) :=
  (IntervalProgram.queryAgents (readDivisionEntry D) (List.finRange n) (fun _ => 0)).bind fun values =>
    .done fun i =>
      signedChange kind (1 / (n : ℝ))
        (∑ j : Fin D.1, if (D.2 j).1 = i then values (Fin.castLE card j) else 0)

private theorem readDivision_spec {n : ℕ} (kind : Kind) (D : Division n) (card : D.1 ≤ n)
    (complete : D.Complete) (profile : NormalizedProfile n)
    (oracle : RobertsonWebb.Oracle (Agent n)) (legal : oracle.Valid profile)
    (h : DetHistory n) (known : RepresentedBounds h D) :
    let result := (readDivision kind D card).run oracle h
    PrefixTrace profile h result.2 ∧ (∀ i, result.1 i = signedDeviation kind profile D i) ∧
    AddedCuts h result.2 = 0 ∧ AddedEvals h result.2 ≤ 2 * n := by
  classical
  let take := readDivisionEntry D
  let read := (IntervalProgram.queryAgents take (List.finRange n) (fun _ => 0)).run oracle h
  let check (i : Agent n) (v : ℝ) (_ : DetHistory n) :=
    ∀ hi : i.val < D.1, v = (cakeProfile profile (D.2 ⟨i.val,hi⟩).1).measure.real (D.2 ⟨i.val,hi⟩).2.points
  have takeSpec (i : Agent n) (_ : i ∈ List.finRange n) (t : DetHistory n)
      (ready : RepresentedBounds t D) :
      let result := (take i).run oracle t
      PrefixTrace profile t result.2 ∧ check i result.1 result.2 ∧
      AddedCuts t result.2 ≤ 0 ∧ AddedEvals t result.2 ≤ 2 := by
    by_cases j : i.val < D.1
    · simp only [take, readDivisionEntry, dite_eq_left j]
      let entry := D.2 (⟨i.val, j⟩ : Fin D.1)
      obtain ⟨ordered, left, right⟩ := ready ⟨i.val,j⟩
      obtain ⟨trace, value, cuts, evals⟩ :=
        readInterval_spec entry.1 entry.2 profile oracle legal t ordered left right
      refine ⟨trace, ?_, cuts.le, evals.le⟩
      intro hi
      rw [value, Fallback.spanMass_eq_eval]
      exact (profile entry.1).value_coe_eq_eval entry.2.1 entry.2.2.1
    · simp only [take, readDivisionEntry, dite_eq_right j, IntervalProgram.run]
      exact ⟨PrefixTrace.nil _, fun h => (j h).elim, by simp [AddedCuts], by simp [AddedEvals]⟩
  obtain ⟨trace, values, _, cuts, evals⟩ := IntervalProgram.queryAgents_spec oracle
    take check 0 2 (List.finRange n) (fun t => RepresentedBounds t D)
    (fun _ _ t known => known.preserve t) (fun _ _ _ _ _ k => k) takeSpec (fun _ => 0) h known
  dsimp only
  rw [readDivision, IntervalProgram.run_bind]
  simp only [IntervalProgram.run]
  refine ⟨trace, ?_, Nat.eq_zero_of_le_zero (by simpa [take] using cuts), ?_⟩
  · intro i
    have masses :
        (∑ j : Fin D.1, if (D.2 j).1 = i then read.1 (Fin.castLE card j) else 0) =
          (cakeProfile profile i).measure.real (D.piece i) := by
      rw [PieceMass.piece_mass_eq_entry_sum D complete]
      apply Finset.sum_congr rfl
      intro j _
      have hValue := values (Fin.castLE card j) (List.mem_finRange _)
      have hEqual : read.1 (Fin.castLE card j) =
          (cakeProfile profile (D.2 j).1).measure.real (D.2 j).2.points := hValue j.isLt
      split_ifs with own
      · rw [hEqual, own]
      · rfl
    change signedChange kind (1 / (n : ℝ))
      (∑ j : Fin D.1, if (D.2 j).1 = i then read.1 (Fin.castLE card j) else 0) = _
    rw [masses]
    cases kind <;> rfl
  · simpa [take, Nat.mul_comm] using evals

private theorem activeSum_gate {size : ℕ} (tree : BalancedSteps size) (K L : ℝ) :
    tree.activeSum (gateCharges K L) =
      tree.activeSum (fun k => 1 + Real.log (K + 1) + Real.log ((k : ℝ) + 1)) +
      (tree.activeCount : ℝ) / L := by
  induction tree with
  | leaf => simp [BalancedSteps.activeSum, BalancedSteps.activeCount]
  | split size enough left right hl hr =>
    simp only [BalancedSteps.activeSum, BalancedSteps.activeCount, hl, hr, gateCharges, Nat.cast_add, add_div]
    ring

private theorem active_budget {n : ℕ} (hn : 2 ≤ n) (K L : ℝ) (hK : 1 ≤ K)
    (hL : (Nat.clog 2 n : ℝ) ≤ L) (positive : 1 ≤ L) (tree : BalancedSteps n) :
    tree.activeSum (gateCharges K L) ≤ 11 * n * Real.log (K + 1) ∧
    (tree.activeCount : ℝ) ≤ n * L := by
  have hCount : (tree.activeCount : ℝ) ≤ (n : ℝ) * (Nat.clog 2 n : ℝ) := by
    exact_mod_cast tree.activeCount_le.trans (Nat.mul_le_mul_left _ tree.depth_le_clog)
  have active := hCount.trans (mul_le_mul_of_nonneg_left hL (by positivity))
  have posL : 0 < L := by linarith
  have linear : (tree.activeCount : ℝ) / L ≤ n := (div_le_iff₀ posL).mpr active
  have logLow : (1/2 : ℝ) ≤ Real.log (K+1) := by
    have aux := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num : (0 : ℝ) < 2)
    have h : (1/2 : ℝ) ≤ Real.log 2 := by norm_num at aux ⊢; linarith
    exact h.trans (Real.log_le_log (by norm_num) (by linarith))
  have logTwo : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (x := 2) (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have bound := tree.activeSum_linear_log
    (fun k => 1 + Real.log (K+1) + Real.log ((k : ℝ) + 1))
    (1 + Real.log (K + 1)) 1 (by omega) (by linarith) (by norm_num)
    (fun k _ => by rw [one_mul])
  refine ⟨?_, active⟩
  rw [activeSum_gate]
  have available : 2 + Real.log (K+1) + 3 * Real.log 2 ≤ 11 * Real.log (K+1) := by linarith
  have amount := mul_le_mul_of_nonneg_right available (show (0 : ℝ) ≤ n by positivity)
  linarith only [amount, linear, bound]

private def wholeSpan : Interval := (0, 1, true, true)

private theorem wholeSpan_complete {n : ℕ} {D : Division n}
    (localDivision : LocalDivision (Finset.univ : Finset (Agent n)) wholeSpan D) : D.Complete := by
  intro x
  exact localDivision.2.2 x (show (0 : Point) ≤ x ∧ x ≤ 1 from ⟨x.2.1, x.2.2⟩)

private theorem wholeSpan_change {n : ℕ} (kind : Kind) (profile : NormalizedProfile n)
    (D : Division n) (i : Agent n) :
    divisionChange kind profile Finset.univ wholeSpan D i = signedDeviation kind profile D i := by
  have total : (cakeProfile profile i).eval 0 1 = 1 := by
    exact ((profile i).value_coe_eq_eval (0 : Point) (1 : Point)).symm.trans (profile i).value_cake
  cases kind <;> simp [divisionChange, intervalPotential, wholeSpan, signedChange, signedDeviation, total]

set_option maxHeartbeats 1000000 in
theorem similar_mixed_budget : MixedSimilarityBudget := by
  classical
  intro kind
  obtain ⟨C, E, posC, posE, localRuns⟩ := exists_mixed_run kind
  obtain ⟨Cᵣ, Eᵣ, posCᵣ, posEᵣ, repairs⟩ := exists_repair_uniform_tree kind
  let C₀ := 11 * C + 2 * Cᵣ + 1
  let E₀ := (2 * E + 2) + 4 * (1 + Eᵣ) + 8
  refine ⟨C₀, E₀, by dsimp [C₀]; positivity, by dsimp [E₀]; positivity, ?_⟩
  intro n good K hn hK
  dsimp only
  let L := recursionDepth n
  let M := stoppedMass K n (n - good.card)
  have posL : 1 ≤ L := by
    unfold L recursionDepth
    linarith [show 0 ≤ (Nat.log 2 n : ℝ) by positivity]
  let d := Nat.clog 2 n
  have dMaxN : d ≤ Nat.log 2 n + 1 :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have dMax : (d : ℝ) ≤ L := by
    unfold L recursionDepth
    exact_mod_cast dMaxN
  let group : Finset (Agent n) := Finset.univ
  have allCount : group.card = n := by simp [group]
  have allNe : group.Nonempty := Finset.card_pos.mp (by rw [allCount]; omega)
  have allFit : group.card ≤ 2 ^ d := by rw [allCount]; exact Nat.le_pow_clog (by norm_num) _
  obtain ⟨provisional, provisionalSpec⟩ := localRuns n good K L hK posL d group wholeSpan
    (fun _ => 0) (fun _ => 1) dMax allNe allFit (show (0 : Point) ≤ 1 from (0 : Point).2.2)
  let repair (D : Division n) (a : Agent n → ℝ) : IntervalProgram n (Division n) :=
    if ready : D.Complete ∧ (∀ i ∉ good, 0 ≤ a i) ∧
        K * (∑ i ∈ good, max 0 (-a i)) ≤ ∑ i ∈ good, max 0 (a i) then
      Classical.choose (repairs n good D a K hn hK ready.1 ready.2.1 ready.2.2)
    else .done D
  let finish (D : Division n) : IntervalProgram n (Division n) :=
    if enough : D.1 ≤ n then (readDivision kind D enough).bind (repair D) else .done D
  let main := provisional.bind finish
  apply IntervalProgram.detUpper_of_spec main (KSimilar K good) kind 0 false
    (C₀ * (n * Real.log (K + 1) + L * M))
    (E₀ * (n * L * gamma K L + L * M * Real.log (2 + M)))
  intro profile similar policy policyLegal
  let oracle := detOracle profile policy
  have legal : oracle.Valid profile := detOracle_valid profile policy policyLegal
  let A := provisional.run oracle []
  have endpoints (i : Agent n) (_ : i ∈ group) :
      (cakeProfile profile i).eval 0 wholeSpan.1 = 0 ∧
      (cakeProfile profile i).eval 0 wholeSpan.2.1 = 1 := by
    change (cakeProfile profile i).eval 0 0 = 0 ∧ (cakeProfile profile i).eval 0 1 = 1
    constructor
    · simp [CakeMeasure.eval, Measure.real]
    · exact ((profile i).value_coe_eq_eval (0 : Point) (1 : Point)).symm.trans (profile i).value_cake
  obtain ⟨provision⟩ := provisionalSpec profile similar endpoints oracle legal []
    (Or.inl rfl) (Or.inr (Or.inl rfl))
  have necessary : A.1.1 ≤ n := provision.entries.trans_eq allCount
  have complete := wholeSpan_complete provision.part
  let B := (readDivision kind A.1 necessary).run oracle A.2
  obtain ⟨traceB, values, cutsB, evalsB⟩ :=
    readDivision_spec kind A.1 necessary complete profile oracle legal A.2 provision.bounds
  have nonnegative (i : Agent n) (outside : i ∉ good) : 0 ≤ B.1 i := by
    rw [values i, ← wholeSpan_change kind profile A.1 i]
    exact provision.outliers i (Finset.mem_univ i) outside
  have initialGain : Gain K good (divisionChange kind profile group wholeSpan A.1) := by
    simpa only [group, Finset.univ_inter] using provision.goodGain
  have readyGain : Gain K good B.1 :=
    gain_congr (fun i _ => (wholeSpan_change kind profile A.1 i).trans (values i).symm) initialGain
  have funding := gain_funding hK readyGain
  have ready : A.1.Complete ∧ (∀ i ∉ good, 0 ≤ B.1 i) ∧
      K * (∑ i ∈ good, max 0 (-B.1 i)) ≤ ∑ i ∈ good, max 0 (B.1 i) :=
    ⟨complete, nonnegative, funding⟩
  let R := (repair A.1 B.1).run oracle B.2
  have repairEq : repair A.1 B.1 =
      Classical.choose (repairs n good A.1 B.1 K hn hK complete nonnegative funding) := by
    simp only [repair, dite_eq_left ready]
  have validStart (j : Fin A.1.1) (_ : (A.1.2 j).1 ∈ good) :
      (A.1.2 j).2.1 ≤ (A.1.2 j).2.2.1 ∧ marked B.2 (A.1.2 j).2.1 ∧ marked B.2 (A.1.2 j).2.2.1 := by
    obtain ⟨ord, x, y⟩ := (provision.bounds.preserve traceB) j
    exact ⟨ord, (IntervalProgram.boundaryKnown_iff _ _).mp x, (IntervalProgram.boundaryKnown_iff _ _).mp y⟩
  obtain ⟨traceR, fullR, proportional, _, knownGood, previousEntries, cutR, evalR⟩ :=
    (Classical.choose_spec (repairs n good A.1 B.1 K hn hK complete nonnegative funding))
      B.2 validStart profile similar values oracle legal
  rw [← repairEq] at traceR fullR proportional knownGood previousEntries cutR evalR
  have knownFinal (j : Fin R.1.1) : BoundaryKnown R.2 (R.1.2 j).2.1 ∧ BoundaryKnown R.2 (R.1.2 j).2.2.1 := by
    by_cases owner : (R.1.2 j).1 ∈ good
    · obtain ⟨hl, hr⟩ := knownGood j owner
      exact ⟨(IntervalProgram.boundaryKnown_iff _ _).mpr hl, (IntervalProgram.boundaryKnown_iff _ _).mpr hr⟩
    · obtain ⟨k, eq⟩ := previousEntries j owner
      change R.1.2 j = A.1.2 k at eq
      rw [eq]
      exact (provision.bounds.preserve (traceB.trans traceR) k).2
  have trace := (provision.trace.trans traceB).trans traceR
  have goodCount : (good.card : ℝ) ≤ n := by
    have h : good.card ≤ n := by simpa using Finset.card_le_univ good
    exact_mod_cast h
  have filterCount : ((Finset.univ.filter fun j : Fin A.1.1 => (A.1.2 j).1 ∈ good).card : ℝ) ≤ n := by
    exact_mod_cast ((Finset.card_le_univ _).trans (by simpa using necessary))
  have repCuts : (AddedCuts B.2 R.2 : ℝ) ≤ Cᵣ * n :=
    cutR.trans (mul_le_mul_of_nonneg_left goodCount posCᵣ.le)
  have repEvals : (AddedEvals B.2 R.2 : ℝ) ≤ 2 * Eᵣ * n := by
    have sum := add_le_add goodCount filterCount
    have bound := evalR.trans (mul_le_mul_of_nonneg_left sum posEᵣ.le)
    exact bound.trans_eq (by ring)
  have stop : (provision.stopped : ℝ) ≤ M := by
    apply le_min
    · exact_mod_cast provision.stopped_le.trans_eq allCount
    · have count : (group \ good).card = n - good.card := by
        change (Finset.univ \ good).card = _
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
        simp
      have h := provision.stopped_share
      rw [count] at h
      exact h
  have Mnonneg : 0 ≤ M := le_trans (by positivity : 0 ≤ (provision.stopped : ℝ)) stop
  have lgHalf : (1/2 : ℝ) ≤ Real.log (K + 1) := by
    have aux := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num : (0 : ℝ) < 2)
    have h : (1/2 : ℝ) ≤ Real.log 2 := by norm_num at aux ⊢; linarith
    exact h.trans (Real.log_le_log (by norm_num) (by linarith))
  have lgStopHalf : (1/2 : ℝ) ≤ Real.log (2 + M) :=
    (show (1/2 : ℝ) ≤ Real.log 2 by
      have aux := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num : (0 : ℝ) < 2)
      norm_num at aux ⊢
      linarith).trans (Real.log_le_log (by norm_num) (by linarith))
  let steps := provision.steps.reindex allCount
  obtain ⟨liveCuts, liveEvals⟩ := active_budget hn K L hK dMax posL steps
  rw [BalancedSteps.reindex_activeSum] at liveCuts
  rw [BalancedSteps.reindex_activeCount] at liveEvals
  have lng : 0 ≤ (n : ℝ) * Real.log (K+1) := by positivity
  have lmg : 0 ≤ L * M := by positivity
  have gammaHalf := half_le_gamma hK (by linarith : 0 ≤ L)
  have gammaNonneg : 0 ≤ gamma K L := by linarith
  have nlg : 0 ≤ (n : ℝ) * L * gamma K L := by positivity
  have lmglog : 0 ≤ L * M * Real.log (2 + M) := by positivity
  have beforeRepairCuts : (AddedCuts [] A.2 : ℝ) ≤
      11 * C * n * Real.log (K+1) + L * M := by
    have bound := add_le_add (mul_le_mul_of_nonneg_left liveCuts posC.le)
      (mul_le_mul_of_nonneg_left stop (by linarith : 0 ≤ L))
    exact (provision.cuts.trans bound).trans_eq (by ring)
  have beforeRepairEval : (AddedEvals [] A.2 : ℝ) ≤
      (2*E+2) * n * L * gamma K L + 4 * L * M := by
    have bound := add_le_add
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left liveEvals (by positivity : 0 ≤ 2*E+2)) gammaNonneg)
      (mul_le_mul_of_nonneg_left stop (by positivity : 0 ≤ 4*L))
    exact (provision.evals.trans bound).trans_eq (by ring)
  have cuts : (AddedCuts [] R.2 : ℝ) ≤ C₀ * ((n : ℝ) * Real.log (K+1) + L * M) := by
    rw [PrefixTrace.addedCuts_trans (provision.trace.trans traceB) traceR,
      PrefixTrace.addedCuts_trans provision.trace traceB, cutsB, add_zero, Nat.cast_add]
    have base := mul_le_mul_of_nonneg_left lgHalf (show (0 : ℝ) ≤ 2 * Cᵣ * n by positivity)
    have spare₀ : 0 ≤ (n : ℝ) * Real.log (K+1) := lng
    have spare₁ : 0 ≤ (11*C+2*Cᵣ) * (L*M) := by positivity
    dsimp [C₀]
    linarith only [repCuts, beforeRepairCuts, base, spare₀, spare₁]
  have evals : (AddedEvals [] R.2 : ℝ) ≤ E₀ *
      ((n : ℝ) * L * gamma K L + L * M * Real.log (2+M)) := by
    rw [PrefixTrace.addedEvals_trans (provision.trace.trans traceB) traceR,
      PrefixTrace.addedEvals_trans provision.trace traceB]
    push_cast
    have query : (AddedEvals A.2 B.2 : ℝ) ≤ 2 * n := by exact_mod_cast evalsB
    have lo : (1/2 : ℝ) ≤ L * gamma K L := by
      nlinarith only [gammaHalf, mul_le_mul_of_nonneg_right posL gammaNonneg]
    have step := mul_le_mul_of_nonneg_left lo (show (0 : ℝ) ≤ 4 * (1 + Eᵣ) * n by positivity)
    have fallback := mul_le_mul_of_nonneg_left lgStopHalf (show (0 : ℝ) ≤ 8 * L * M by positivity)
    have spare₀ : 0 ≤ 8 * ((n : ℝ) * L * gamma K L) := by positivity
    have spare₁ : 0 ≤ ((2*E+2) + 4*(1+Eᵣ)) * (L*M*Real.log (2+M)) := by positivity
    dsimp [E₀]
    linarith only [repEvals, beforeRepairEval, query, step, fallback, spare₀, spare₁]
  dsimp only
  rw [show main.run oracle [] = R by
    simp only [main, finish, IntervalProgram.run_bind, A, B, R, dite_eq_left necessary]]
  exact ⟨trace, fullR, proportional, (fun h => Bool.noConfusion h), knownFinal, cuts, evals⟩

/-- Theorem 3 of the manuscript. -/
theorem similar_tradeoff : SimilarTradeoff := similar_tradeoff_of_mixed similar_mixed_budget

end CutEvalTradeoff.Similarity
