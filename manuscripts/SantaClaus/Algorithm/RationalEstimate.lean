import SantaClaus.Algorithm.InitialEstimate

/-! Exact rational evaluation of the conditional estimator. Each pass
synchronously extends every subtree by one level, keeping terminal rows fixed.
The root is handled separately by the terminal masses. -/
noncomputable section
namespace SantaClaus.Estimate
open ExchangeTree

variable {ι : Type} {s : ExchangeInput}

theorem fst_prod (S : Finset ι) (v : ι → DualNumber ℚ) :
    (∏ i ∈ S, v i).fst = ∏ i ∈ S, (v i).fst := by
  exact map_prod (TrivSqZeroExt.fstHom ℚ ℚ ℚ) v S

theorem snd_prod [DecidableEq ι] (S : Finset ι) (v : ι → DualNumber ℚ) :
    (∏ i ∈ S, v i).snd =
      ∑ i ∈ S, (v i).snd * ∏ j ∈ S, if i = j then 1 else (v j).fst := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, TrivSqZeroExt.snd_mul, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, fst_prod, ih, Finset.sum_insert ha]
    have he : (∏ j ∈ S, if a = j then (1 : ℚ) else (v j).fst) =
        ∏ j ∈ S, (v j).fst := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [ite_eq_right (show a ≠ j from fun h => ha (h ▸ hj))]
    rw [add_comm, Finset.prod_insert ha, ite_eq_left rfl, one_mul, he, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.prod_insert ha, ite_eq_right (show i ≠ a from fun h => ha (h ▸ hi))]
    ring

def toReal : DualNumber ℚ →* DualNumber ℝ where
  toFun x := ((x.fst : ℝ), (x.snd : ℝ))
  map_one' := by
    apply TrivSqZeroExt.ext <;> simp
  map_mul' := by
    intro x y
    apply TrivSqZeroExt.ext
    · change ((x.fst * y.fst : ℚ) : ℝ) = (x.fst : ℝ) * y.fst
      exact Rat.cast_mul _ _
    · change ((x.fst * y.snd + x.snd * y.fst : ℚ) : ℝ) =
        (x.fst : ℝ) * y.snd + (x.snd : ℝ) * y.fst
      simp

theorem toReal_fst (v : DualNumber ℚ) : (v.fst : ℝ) = (toReal v).fst := by
  rfl

theorem toReal_snd (v : DualNumber ℚ) : (v.snd : ℝ) = (toReal v).snd := by
  rfl

theorem toReal_keep (p : ℚ) (v : DualNumber ℚ) :
    toReal (keepMoment p v) = keepMoment (p : ℝ) (toReal v) := by
  apply TrivSqZeroExt.ext
  · change ((1 + p * (v.fst - 1) : ℚ) : ℝ) = 1 + (p : ℝ) * ((v.fst : ℝ) - 1)
    simp
  · change ((p * v.snd : ℚ) : ℝ) = (p : ℝ) * v.snd
    simp

theorem toReal_node (v w : ℚ) :
    toReal (nodeMoment v w) = nodeMoment (v : ℝ) (w : ℝ) := by
  apply TrivSqZeroExt.ext
  · change ((1 + v / 16 : ℚ) : ℝ) = 1 + (v : ℝ) / 16
    simp
  · change ((w * (1 + v / 16) : ℚ) : ℝ) = (w : ℝ) * (1 + (v : ℝ) / 16)
    simp

abbrev Coins (s : ExchangeInput) := History s → Agent s → ℚ

structure Row (s : ExchangeInput) where
  value : ℚ
  load : Good s → DualNumber ℚ

def join (b : Row s) (p : Agent s → ℚ) (c : Agent s → Row s) : Row s :=
  ⟨b.value + ∑ i, p i * (c i).value,
    fun g => b.load g * ∏ i, keepMoment (p i) ((c i).load g)⟩

def total (x : Agent s → ℚ) (c : Agent s → Row s) : ℚ :=
  (∑ i, (c i).value * x i) +
    ((∑ g, if s.M g ≠ none then (∏ i, keepMoment (x i) ((c i).load g)).fst else 0) +
      32 * ∑ g, (∏ i, keepMoment (x i) ((c i).load g)).snd) /
      2 ^ (congestionSC s.I.n s.h / 16)

variable (T : History s → ExchangeTree.Flow s) (A : Parts s) (p : Coins s)

def localCost (u : History s) : ℚ :=
  let G := lossSC s.I.n s.h
  ownMass T u * (2 ^ ((G+15)/16) *
    ((∏ i, (1 - G * (p u i * childValue T A u i) / 2)) *
     (∏ g, (1 - G * (charge T A u g / 4) / 2))))

def seed (u : History s) : Row s :=
  if u = [] then ⟨0,fun _ => 0⟩ else
    ⟨localCost T A p u,fun g => nodeMoment (d T A u g) (charge T A u g / 4)⟩

def rows : ℕ → History s → Row s
  | 0, u => seed T A p u
  | k+1, u => if u ≠ [] ∧ u.length < s.h then
      join (seed T A p u) (p u) (fun i => rows k (i :: u)) else seed T A p u

def score (x : Agent s → ℚ) (q : Coins s) : ℚ :=
  total x (fun i => rows T A q (s.h-1) [i])

def realCoins (q : Coins s) : CoinPlan s := fun u i => (q u i : ℝ)

theorem localCost_real (u : History s) :
    (localCost T A p u : ℝ) = localValue T A (realCoins p) u := by
  unfold localValue valueMark
  rw [Fintype.prod_sum_type]
  simp [localCost, coinValue, realCoins]

theorem rows_real (k : ℕ) (u : History s) (hu : u ≠ [])
    (r : ℕ) (hr : u.length + r = s.h) (hk : r ≤ k) :
    ((rows T A p k u).value : ℝ) = valueTree T A (realCoins p) u r ∧
    ∀ g, toReal ((rows T A p k u).load g) = loadTree T A (realCoins p) g u r := by
  induction r generalizing k u with
  | zero =>
    have he : rows T A p k u = seed T A p u := by
      cases k <;> simp [rows, show ¬ u.length < s.h by omega]
    rw [he, seed, ite_eq_right hu]
    constructor
    · exact localCost_real T A p u
    · intro g
      simp only [loadTree, toReal_node, Rat.cast_div, Rat.cast_ofNat]
  | succ r ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hc (i : Agent s) := ih k (i :: u) (by simp)
        (by simp only [List.length_cons]; omega) (by omega)
      rw [rows, ite_eq_left ⟨hu, by omega⟩, seed, ite_eq_right hu]
      constructor
      · simp only [join, valueTree, Rat.cast_add, Rat.cast_sum, Rat.cast_mul,
          localCost_real, fun i => (hc i).1, realCoins]
      · intro g
        simp only [join, loadTree, map_mul, map_prod, toReal_node, Rat.cast_div,
          Rat.cast_ofNat, toReal_keep, fun i => (hc i).2 g, realCoins]

theorem score_real (x : Agent s → ℚ) (q : Coins s) :
    (score T A x q : ℝ) = selectionMark T A (fun i => (x i : ℝ)) (realCoins q) := by
  have hi (i : Agent s) := rows_real T A q (s.h-1) [i] (by simp) (s.h-1)
    (by simp only [List.length_cons, List.length_nil]; have := s.depth.1; omega) le_rfl
  unfold selectionMark initialMark treeMark monitored score total firstValue firstMoment
  rw [Finset.sum_filter]
  simp only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_ofNat, apply_ite Rat.cast, Rat.cast_zero, toReal_fst, toReal_snd,
    map_prod, toReal_keep, fun i => (hi i).1, fun i g => (hi i).2 g]

end SantaClaus.Estimate
