import FairDivision.Cake.Geometry.RankFibers
import FairDivision.Cake.Geometry.Concatenation

/-! # Cached queries for measures restricted to disjoint physical slots -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.ConcatenatedQueries

open MeasureTheory Set
open scoped BigOperators Function
open Concatenation (covered DisjointSlots)
open FairDivision.Cake.DivisionGeometry (endpoints)

abbrev Data := Σ m : ℕ, (Fin m → Agent 2 × Interval) × (Agent 2 → Fin m → ℝ)

def slots (T : Data) : Division 2 := ⟨T.1,T.2.1⟩

def Cached (profile : Profile 2) (T : Data) : Prop :=
  ∀ i j, T.2.2 i j = (profile i).eval (T.2.1 j).2.1 (T.2.1 j).2.2.1

def restricted (profile : Profile 2) (D : Division 2) : Profile 2 := fun i =>
  ⟨(profile i).measure.restrict (covered D), inferInstance, inferInstance⟩

def evalReply (profile : Profile 2) (q : EvalQuery 2) : ℝ := (profile q.1).eval q.2.1 q.2.2

def truthful (profile : Profile 2) (q : Query 2) (r : ℝ ⊕ Point) : Prop :=
  match q, r with
  | .inl q, .inl r => q.2.1 ≤ q.2.2 ∧ r = evalReply profile q
  | .inr q, .inr r => q.Feasible profile ∧ q.Answers profile r
  | _, _ => False

def feasible (profile : Profile 2) (q : Query 2) : Prop :=
  match q with
  | .inl q => q.2.1 ≤ q.2.2
  | .inr q => q.Feasible profile

section Prefix

private abbrev left (T : Data) (j : Fin T.1) := (T.2.1 j).2.1
private abbrev right (T : Data) (j : Fin T.1) := (T.2.1 j).2.2.1
private abbrev mass (T : Data) (i : Agent 2) (j : Fin T.1) := T.2.2 i j

private abbrev interior (T : Data) (x : Point) (j : Fin T.1) : Prop :=
  left T j < x ∧ x < right T j

private def find {m : ℕ} (p : Fin m → Prop) : Option (Fin m) := by
  classical
  exact (List.finRange m).find? (fun j => decide (p j))

private theorem find_some {m : ℕ} {p : Fin m → Prop} {j : Fin m}
    (h : find p = some j) : p j := by
  classical
  have hv := List.find?_some (p := fun k => decide (p k)) h
  exact of_decide_eq_true hv

private theorem find_none {m : ℕ} {p : Fin m → Prop} (h : find p = none) (j : Fin m) : ¬p j := by
  classical
  intro hj
  have hf := (List.find?_eq_none.1 h) j (List.mem_finRange j)
  simp [hj] at hf

private def containing (T : Data) (x : Point) : Option (Fin T.1) := find (interior T x)

/-- A physical evaluation gives the possible partial slot at the end of a prefix. -/
def prefixQuery (T : Data) (i : Agent 2) (x : Point) : EvalQuery 2 :=
  (containing T x).elim (i,x,x) (fun j => (i,left T j,x))

private def fullPrefix (T : Data) (i : Agent 2) (x : Point) : ℝ :=
  ∑ j : Fin T.1, if right T j ≤ x then mass T i j else 0

/-- Prefix mass from the cache and the single new evaluation. -/
def prefixValue (T : Data) (i : Agent 2) (x : Point) (r : ℝ) : ℝ := fullPrefix T i x + r

private theorem containing_unique {T : Data} (hT : DisjointSlots (slots T)) {x : Point}
    {j k : Fin T.1} (hj : interior T x j) (hk : interior T x k) : j = k := by
  rcases lt_trichotomy j k with hlt | he | hgt
  · exact (not_lt_of_ge (((hT j).2 k hlt).1.trans hk.1.le) hj.2).elim
  · exact he
  · exact (not_lt_of_ge (((hT k).2 j hgt).1.trans hj.1.le) hk.2).elim

private theorem containing_eq {T : Data} (hT : DisjointSlots (slots T)) {x : Point}
    {j : Fin T.1} (hj : interior T x j) : containing T x = some j := by
  cases h : containing T x with
  | none => exact ((find_none h j) hj).elim
  | some k => rw [containing_unique hT (find_some h) hj]

theorem prefixQuery_order (T : Data) (i : Agent 2) (x : Point) :
    (prefixQuery T i x).2.1 ≤ (prefixQuery T i x).2.2 := by
  unfold prefixQuery
  cases h : containing T x with
  | none => exact le_rfl
  | some j => exact (find_some h : interior T x j).1.le

private theorem interval_ae_closed (μ : CakeMeasure) (I : Interval) :
    I.points =ᵐ[μ.measure] Icc I.1 I.2.1 := by
  rcases I with ⟨a,b,l,r⟩
  cases l <;> cases r
  · exact Ioo_ae_eq_Icc
  · exact Ioc_ae_eq_Icc
  · exact Ico_ae_eq_Icc
  · rfl

private theorem measurableSet_interval (I : Interval) : MeasurableSet I.points := by
  rcases I with ⟨a,b,l,r⟩
  cases l <;> cases r
  · exact measurableSet_Ioo
  · exact measurableSet_Ioc
  · exact measurableSet_Ico
  · exact measurableSet_Icc

private theorem restricted_prefix_sum (profile : Profile 2) {T : Data}
    (hT : DisjointSlots (slots T)) (i : Agent 2) (x : Point) :
    (restricted profile (slots T) i).eval 0 x =
      ∑ j : Fin T.1, (profile i).eval (left T j) (min x (right T j)) := by
  let μ := profile i
  let f (j : Fin T.1) := Icc (0 : Point) x ∩ (T.2.1 j).2.points
  have hpair : Pairwise (Disjoint on f) := fun j k hne =>
    (Concatenation.pairwiseDisjoint_slots hT hne).mono inter_subset_right inter_subset_right
  have hset (j : Fin T.1) : MeasurableSet (f j) :=
    measurableSet_Icc.inter (measurableSet_interval _)
  change (μ.measure.restrict (covered (slots T))).real (Icc 0 x) = _
  rw [measureReal_restrict_apply measurableSet_Icc, covered, inter_iUnion]
  change μ.measure.real (⋃ j, f j) = _
  rw [measureReal_iUnion_fintype hpair hset]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hclose : f j =ᵐ[μ.measure] Icc (0 : Point) x ∩ Icc (left T j) (right T j) :=
    Filter.EventuallyEqSet.inter (Filter.EventuallyEq.rfl) (interval_ae_closed μ (T.2.1 j).2)
  have hinterval : Icc (0 : Point) x ∩ Icc (left T j) (right T j) =
      Icc (left T j) (min x (right T j)) := by
    ext z
    simp only [mem_inter_iff, mem_Icc, le_min_iff]
    exact ⟨fun h => ⟨h.2.1,h.1.2,h.2.2⟩, fun h => ⟨⟨bot_le,h.2.1⟩,h.1,h.2.2⟩⟩
  exact measureReal_congr (hinterval ▸ hclose)

private theorem prefix_term (profile : Profile 2) {T : Data} (hcache : Cached profile T)
    (i : Agent 2) (x : Point) (j : Fin T.1) :
    (profile i).eval (left T j) (min x (right T j)) =
      (if right T j ≤ x then mass T i j else 0) +
        (if interior T x j then (profile i).eval (left T j) x else 0) := by
  by_cases hR : right T j ≤ x
  · have hn : ¬ interior T x j := fun h => h.2.not_ge hR
    rw [min_eq_right hR, ite_eq_left hR, ite_eq_right hn, add_zero]
    exact (hcache i j).symm
  · have hlt := lt_of_not_ge hR
    rw [min_eq_left hlt.le, ite_eq_right hR, zero_add]
    by_cases hL : left T j < x
    · rw [ite_eq_left (show interior T x j from ⟨hL,hlt⟩)]
    · rw [ite_eq_right (fun h : interior T x j => hL h.1)]
      rcases lt_or_eq_of_le (le_of_not_gt hL) with hx | hx
      · simp [CakeMeasure.eval, Icc_eq_empty hx.not_ge]
      · rw [hx, CakeMeasure.eval_self]

/-- The cache and a single partial query compute the exact restricted prefix. -/
theorem prefixValue_spec (profile : Profile 2) {T : Data}
    (hT : DisjointSlots (slots T)) (hcache : Cached profile T) (i : Agent 2) (x : Point) :
    prefixValue T i x (evalReply profile (prefixQuery T i x)) =
      (restricted profile (slots T) i).eval 0 x := by
  rw [restricted_prefix_sum profile hT, prefixValue]
  simp_rw [prefix_term profile hcache]
  rw [Finset.sum_add_distrib]
  congr 1
  unfold prefixQuery
  cases h : containing T x with
  | none =>
    change evalReply profile (i,x,x) = _
    simp only [evalReply, CakeMeasure.eval_self]
    symm
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right (find_none h j)
  | some j =>
    change evalReply profile (i,left T j,x) = _
    have hj : interior T x j := find_some h
    rw [Finset.sum_eq_single j]
    · simp [evalReply, hj]
    · intro k _ hne
      exact ite_eq_right (fun hk => hne (containing_unique hT hk hj))
    · exact (False.elim <| · (Finset.mem_univ j))

end Prefix

section Cut

private def prefixSum (T : Data) (i : Agent 2) (k : ℕ) : ℝ :=
  ∑ j : Fin T.1, if j.val < k then mass T i j else 0

private theorem prefixSum_zero (T : Data) (i : Agent 2) : prefixSum T i 0 = 0 := by
  simp [prefixSum]

private theorem prefixSum_succ (T : Data) (i : Agent 2) (j : Fin T.1) :
    prefixSum T i (j.val + 1) = prefixSum T i j.val + mass T i j := by
  unfold prefixSum
  let f (k : Fin T.1) := if k = j then mass T i j else 0
  have hf : (∑ k, f k) = mass T i j := by simp [f]
  rw [← hf, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases he : k = j
  · subst k
    simp [f]
  · have hne : k.val ≠ j.val := fun e => he (Fin.ext e)
    have hh : k.val < j.val + 1 ↔ k.val < j.val := by omega
    simp [f, he, hh]

private theorem restricted_at_top (profile : Profile 2) {T : Data}
    (hT : DisjointSlots (slots T)) (hcache : Cached profile T) (i : Agent 2) :
    (restricted profile (slots T) i).eval 0 1 = prefixSum T i T.1 := by
  rw [restricted_prefix_sum profile hT]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [min_eq_right (show right T j ≤ 1 from le_top), ite_eq_left j.isLt]
  exact (hcache i j).symm

private theorem restricted_at_right (profile : Profile 2) {T : Data}
    (hT : DisjointSlots (slots T)) (hcache : Cached profile T) (i : Agent 2) (j : Fin T.1) :
    (restricted profile (slots T) i).eval 0 (right T j) = prefixSum T i (j.val+1) := by
  rw [restricted_prefix_sum profile hT]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy k j with hlt | rfl | hgt
  · have hr : right T k ≤ right T j := ((hT k).2 j hlt).1.trans (hT j).1.le
    rw [min_eq_right hr, ite_eq_left (show k.val < j.val+1 from Nat.lt_succ_of_lt hlt)]
    exact (hcache i k).symm
  · rw [min_self, ite_eq_left (Nat.lt_succ_self _)]
    exact (hcache i k).symm
  · have hr : right T j ≤ left T k := ((hT j).2 k hgt).1
    have hlt : right T j < right T k := hr.trans_lt (hT k).1
    rw [min_eq_left hlt.le, ite_eq_right (Nat.not_lt.mpr (Nat.succ_le_of_lt hgt))]
    rcases eq_or_lt_of_le hr with he | he
    · rw [he,CakeMeasure.eval_self]
    · simp [CakeMeasure.eval, Icc_eq_empty he.not_ge]

private theorem restricted_interior (profile : Profile 2) {T : Data}
    (hT : DisjointSlots (slots T)) (hcache : Cached profile T) (i : Agent 2)
    {j : Fin T.1} {x : Point} (hj : interior T x j) :
    (restricted profile (slots T) i).eval 0 x =
      prefixSum T i j.val + (profile i).eval (left T j) x := by
  rw [← prefixValue_spec profile hT hcache, prefixValue, prefixQuery, containing_eq hT hj]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hh : right T k ≤ x ↔ k < j := by
    constructor
    · intro h
      by_contra! hkj
      rcases eq_or_lt_of_le hkj with he | hk
      · subst k
        exact hj.2.not_ge h
      · exact hj.2.not_ge ((((hT j).2 k hk).1.trans_lt (hT k).1).le.trans h)
    · intro hk
      exact (((hT k).2 j hk).1.trans_lt hj.1).le
  by_cases hk : k < j
  · rw [ite_eq_left (hh.2 hk), ite_eq_left (show k.val < j.val from hk)]
  · rw [ite_eq_right (mt hh.1 hk), ite_eq_right (show ¬k.val < j.val from hk)]

private def brackets (T : Data) (i : Agent 2) (t : ℝ) (j : Fin T.1) : Prop :=
  prefixSum T i j.val < t ∧ t ≤ prefixSum T i (j.val+1)

private theorem brackets_exist (T : Data) (i : Agent 2) {t : ℝ}
    (hpos : 0 < t) (hle : t ≤ prefixSum T i T.1) : ∃ j, brackets T i t j := by
  classical
  let P := fun k : ℕ => t ≤ prefixSum T i k
  have hex : ∃ k, P k := ⟨T.1,hle⟩
  let k := Nat.find hex
  have hk : P k := Nat.find_spec hex
  have hkm : k ≤ T.1 := Nat.find_min' hex hle
  have hkn : k ≠ 0 := by
    intro he
    have h : t ≤ prefixSum T i k := hk
    rw [he, prefixSum_zero] at h
    exact hpos.not_ge h
  let j : Fin T.1 := ⟨k-1, by omega⟩
  have hj : j.val < k := by change k-1 < k; omega
  have hsucc : j.val+1 = k := by change k-1+1 = k; omega
  refine ⟨j, lt_of_not_ge (Nat.find_min hex hj), ?_⟩
  rw [hsucc]
  exact hk

private def cutTarget (T : Data) (q : CutQuery 2) (v : ℝ) : ℝ :=
  prefixValue T q.1 q.2.1 v + q.2.2

private def cutSlot (T : Data) (q : CutQuery 2) (v : ℝ) : Option (Fin T.1) :=
  find (brackets T q.1 (cutTarget T q v))

private def cutPlan (T : Data) (q : CutQuery 2) (v : ℝ) : Query 2 × Point :=
  if q.2.2 = 0 then (.inr q,q.2.1) else
    (cutSlot T q v).elim (.inl (q.1,0,0),q.2.1) (fun j =>
      let t := cutTarget T q v
      if t = prefixSum T q.1 (j.val+1) then (.inl (q.1,0,0),right T j)
      else (.inr (q.1,left T j,t-prefixSum T q.1 j.val),right T j))

private theorem case_at_cumulative (ν : CakeMeasure) {x y : Point} {r : ℝ} (hr : 0 < r)
    (he : ν.eval 0 y = ν.eval 0 x + r) : x ≤ y ∧ ν.eval x y = r := by
  have hxy : x ≤ y := by
    by_contra! hh
    have hx := ν.monotone_eval_right 0 hh.le
    linarith
  have h := ν.eval_add (show (0 : Point) ≤ x from bot_le) hxy
  exact ⟨hxy,by linarith⟩

private theorem endpoint_right_mem (T : Data) (j : Fin T.1) : right T j ∈ endpoints (slots T) := by
  apply Finset.mem_biUnion.2
  exact ⟨j,Finset.mem_univ _,by simp [slots]⟩

private theorem eval_restricted_zero {T : Data} (profile : Profile 2) {i : Agent 2}
    {x y : Point} (h : (profile i).eval x y = 0) : (restricted profile (slots T) i).eval x y = 0 := by
  have hle : (restricted profile (slots T) i).eval x y ≤ (profile i).eval x y := by
    rw [CakeMeasure.eval, CakeMeasure.eval]
    change ((profile i).measure.restrict (covered (slots T))).real (Icc x y) ≤ _
    rw [measureReal_restrict_apply measurableSet_Icc]
    exact measureReal_mono inter_subset_left
  exact le_antisymm (hle.trans_eq h) measureReal_nonneg

end Cut

/-- The left-side prefix evaluation for either kind of virtual query. -/
def first (z : Data × Query 2) : EvalQuery 2 :=
  match z.2 with
  | .inl q => prefixQuery z.1 q.1 q.2.1
  | .inr q => prefixQuery z.1 q.1 q.2.1

/-- The right prefix evaluation or the actual cut identified by the cache. -/
def second (z : Data × Query 2 × ℝ) : Query 2 :=
  match z.2.1 with
  | .inl q => .inl (prefixQuery z.1 q.1 q.2.2)
  | .inr q => (cutPlan z.1 q z.2.2).1

def evalValue (z : Data × EvalQuery 2 × ℝ × (ℝ ⊕ Point)) : ℝ :=
  let (T,q,a,b) := z
  prefixValue T q.1 q.2.2 (b.elim id (fun _ => 0)) - prefixValue T q.1 q.2.1 a

def cutValue (z : Data × CutQuery 2 × ℝ × (ℝ ⊕ Point)) : Point :=
  let (T,q,a,b) := z
  b.elim (fun _ => (cutPlan T q a).2) id

private theorem cutPlan_spec (profile : Profile 2) {T : Data}
    (hT : DisjointSlots (slots T)) (hcache : Cached profile T) (q : CutQuery 2)
    (hq : q.Feasible (restricted profile (slots T))) :
    let v := evalReply profile (prefixQuery T q.1 q.2.1)
    let p := cutPlan T q v
    feasible profile p.1 ∧ ∀ r, truthful profile p.1 r →
      q.Answers (restricted profile (slots T)) (cutValue (T,q,v,r)) ∧
        match p.1 with
        | .inl _ => cutValue (T,q,v,r) ∈ endpoints (slots T)
        | .inr _ => r = .inr (cutValue (T,q,v,r)) := by
  let i := q.1
  let x := q.2.1
  let ν := restricted profile (slots T) i
  let v := evalReply profile (prefixQuery T i x)
  change feasible profile (cutPlan T q v).1 ∧ ∀ r,
    truthful profile (cutPlan T q v).1 r →
      q.Answers (restricted profile (slots T)) (cutValue (T,q,v,r)) ∧
        (match (cutPlan T q v).1 with
        | .inl _ => cutValue (T,q,v,r) ∈ endpoints (slots T)
        | .inr _ => r = .inr (cutValue (T,q,v,r)))
  by_cases hz : q.2.2 = 0
  · have hp : cutPlan T q v = (.inr q, x) := by simp [cutPlan,hz,x]
    simp only [hp, feasible]
    constructor
    · rw [CutQuery.Feasible,hz]
      exact ⟨le_rfl,measureReal_nonneg⟩
    · intro r hr
      cases r with
      | inl a => exact (show False from hr).elim
      | inr y =>
        have ha : q.Answers profile y := hr.2
        have hv : (profile i).eval x y = 0 := ha.2.trans hz
        exact ⟨⟨ha.1, (eval_restricted_zero profile hv).trans hz.symm⟩,rfl⟩
  · have hpos : 0 < q.2.2 := lt_of_le_of_ne hq.1 (Ne.symm hz)
    let t := cutTarget T q v
    have ht : t = ν.eval 0 x + q.2.2 :=
      congrArg (· + q.2.2) (prefixValue_spec profile hT hcache i x)
    have htp : 0 < t := by rw [ht]; exact add_pos_of_nonneg_of_pos measureReal_nonneg hpos
    have htle : t ≤ prefixSum T i T.1 := by
      rw [← restricted_at_top profile hT hcache, ht]
      change ν.eval 0 x + q.2.2 ≤ ν.eval 0 1
      rw [← ν.eval_add (show (0 : Point) ≤ x from bot_le) (show x ≤ 1 from le_top)]
      exact add_le_add_right hq.2 _
    obtain ⟨w,hw⟩ := brackets_exist T i htp htle
    cases hs : cutSlot T q v with
    | none => exact ((find_none hs w) hw).elim
    | some j =>
      have hj : brackets T i t j := find_some hs
      have hp : cutPlan T q v = if t = prefixSum T i (j.val+1) then
          (.inl (i,0,0),right T j) else
          (.inr (i,left T j,t-prefixSum T i j.val),right T j) := by
        simp only [cutPlan, ite_eq_right hz, hs]
        rfl
      by_cases he : t = prefixSum T i (j.val+1)
      · rw [ite_eq_left he] at hp
        simp only [hp, feasible]
        refine ⟨le_rfl, ?_⟩
        intro r hr
        cases r with
        | inr y => exact (show False from hr).elim
        | inl a =>
          have hy : ν.eval 0 (right T j) = ν.eval 0 x + q.2.2 :=
            (restricted_at_right profile hT hcache i j).trans (he.symm.trans ht)
          change q.Answers (restricted profile (slots T)) (cutPlan T q v).2 ∧
            (cutPlan T q v).2 ∈ endpoints (slots T)
          rw [hp]
          exact ⟨case_at_cumulative ν hpos hy,endpoint_right_mem T j⟩
      · rw [ite_eq_right he] at hp
        let r₀ := t-prefixSum T i j.val
        have hrpos : 0 < r₀ := sub_pos.mpr hj.1
        have hrlt : r₀ < (profile i).eval (left T j) (right T j) := by
          have hjlt := lt_of_le_of_ne hj.2 he
          have hc : mass T i j = (profile i).eval (left T j) (right T j) := hcache i j
          rw [prefixSum_succ, hc] at hjlt
          dsimp [r₀]
          linarith
        simp only [hp, feasible]
        refine ⟨⟨hrpos.le, hrlt.le.trans ((profile i).monotone_eval_right _ le_top)⟩, ?_⟩
        intro r hr
        cases r with
        | inl a => exact (show False from hr).elim
        | inr y =>
          have hy : CutQuery.Answers (i,left T j,r₀) profile y := hr.2
          have hyint := RankFibers.strictPrefixCut_local profile i hrpos hrlt hy
          have hyp := restricted_interior profile hT hcache i hyint
          have hyv : ν.eval 0 y = ν.eval 0 x + q.2.2 := by
            rw [← ht]
            rw [hyp, hy.2]
            simp [r₀]
          exact ⟨case_at_cumulative ν hpos hyv,rfl⟩

theorem query_spec (profile : Profile 2) (T : Data) (q : Query 2)
    (hT : DisjointSlots (slots T)) (hcache : Cached profile T)
    (hq : feasible (restricted profile (slots T)) q) :
    let a := first (T,q)
    let v := evalReply profile a
    let b := second (T,q,v)
    a.2.1 ≤ a.2.2 ∧ feasible profile b ∧
      ∀ r, truthful profile b r →
        match q with
        | .inl q => (∃ e, b = .inl e) ∧
            evalValue (T,q,v,r) = evalReply (restricted profile (slots T)) q
        | .inr q =>
            let x := cutValue (T,q,v,r)
            q.Answers (restricted profile (slots T)) x ∧
              (match b with | .inl _ => x ∈ endpoints (slots T) | .inr _ => r = .inr x) := by
  cases q with
  | inl q =>
    refine ⟨prefixQuery_order _ _ _, prefixQuery_order _ _ _, ?_⟩
    intro r hr
    cases r with
    | inr y => exact (show False from hr).elim
    | inl r =>
      let ν := restricted profile (slots T) q.1
      have hv : r = evalReply profile (prefixQuery T q.1 q.2.2) := hr.2
      refine ⟨⟨_,rfl⟩, ?_⟩
      change prefixValue T q.1 q.2.2 r -
        prefixValue T q.1 q.2.1 (evalReply profile (prefixQuery T q.1 q.2.1)) = ν.eval q.2.1 q.2.2
      rw [hv, prefixValue_spec profile hT hcache, prefixValue_spec profile hT hcache]
      have h := ν.eval_add (show (0 : Point) ≤ q.2.1 from bot_le) hq
      change ν.eval 0 q.2.2 - ν.eval 0 q.2.1 = _
      linarith
  | inr q =>
    exact ⟨prefixQuery_order _ _ _,cutPlan_spec profile hT hcache q hq⟩

section Measurability

private abbrev Table (m : ℕ) := (Fin m → Agent 2 × Interval) × (Agent 2 → Fin m → ℝ)

private theorem measurable_by_length {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : Data × X → Y) (h : ∀ m, Measurable (fun z : Table m × X => f (⟨m,z.1⟩,z.2))) :
    Measurable f := by
  have hs : Measurable (fun z : X × Data => f (z.2,z.1)) := by
    apply Replay.measurable_prod_sigma
    intro m
    exact (h m).comp measurable_swap
  exact hs.comp measurable_swap

private theorem measurable_find_cases {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : ℕ} (test : X → Fin m → Prop) (ht : ∀ j, MeasurableSet {x | test x j})
    (no : X → Y) (yes : Fin m → X → Y) (hn : Measurable no) (hy : ∀ j, Measurable (yes j)) :
    Measurable (fun x => (find (test x)).elim (no x) (fun j => yes j x)) := by
  classical
  let M (l : List (Fin m)) := fun x =>
    (l.find? (fun j => decide (test x j))).elim (no x) (fun j => yes j x)
  change Measurable (M (List.finRange m))
  suffices h : ∀ l, Measurable (M l) by exact h _
  intro l
  induction l with
  | nil => exact hn
  | cons j l ih =>
    have h : M (j::l) = fun x => if test x j then yes j x else M l x := by
      funext x
      by_cases hx : test x j <;> simp [M,hx,Option.elim]
    rw [h]
    exact Measurable.ite (ht j) (hy j) ih

private theorem measurable_left {m : ℕ} (j : Fin m) :
    Measurable (fun a : Table m => left ⟨m,a⟩ j) :=
  (((measurable_pi_apply j).comp measurable_fst).snd).fst

private theorem measurable_right {m : ℕ} (j : Fin m) :
    Measurable (fun a : Table m => right ⟨m,a⟩ j) :=
  (((measurable_pi_apply j).comp measurable_fst).snd).snd.fst

private theorem measurable_mass {m : ℕ} (j : Fin m) :
    Measurable (fun z : Table m × Agent 2 => mass ⟨m,z.1⟩ z.2 j) := by
  apply measurable_from_prod_countable_left
  intro i
  exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)

private theorem measurable_prefixQuery :
    Measurable (fun z : Data × Agent 2 × Point => prefixQuery z.1 z.2.1 z.2.2) := by
  apply measurable_by_length
  intro m
  let X := Table m × Agent 2 × Point
  simp only [prefixQuery, containing]
  refine measurable_find_cases (Y := EvalQuery 2)
    (fun (z : X) j => interior ⟨m,z.1⟩ z.2.2 j) ?_
    (fun z => (z.2.1,z.2.2,z.2.2)) (fun j z => (z.2.1,left ⟨m,z.1⟩ j,z.2.2)) ?_ ?_
  · intro j
    have hl : Measurable (fun z : X => left ⟨m,z.1⟩ j) := (measurable_left j).comp measurable_fst
    have hr : Measurable (fun z : X => right ⟨m,z.1⟩ j) := (measurable_right j).comp measurable_fst
    have hx : Measurable (fun z : X => z.2.2) := measurable_snd.snd
    have hL : MeasurableSet {z : X | left ⟨m,z.1⟩ j < z.2.2} := measurableSet_lt hl hx
    have hR : MeasurableSet {z : X | z.2.2 < right ⟨m,z.1⟩ j} := measurableSet_lt hx hr
    exact hL.inter hR
  · exact measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_snd.snd)
  · intro j
    exact measurable_snd.fst.prodMk (((measurable_left j).comp measurable_fst).prodMk
      measurable_snd.snd)

private theorem measurable_fullPrefix :
    Measurable (fun z : Data × Agent 2 × Point => fullPrefix z.1 z.2.1 z.2.2) := by
  apply measurable_by_length
  intro m
  change Measurable (fun z : Table m × Agent 2 × Point => ∑ j : Fin m,
    if right ⟨m,z.1⟩ j ≤ z.2.2 then mass ⟨m,z.1⟩ z.2.1 j else 0)
  apply Finset.measurable_sum
  intro j _
  apply Measurable.ite (measurableSet_le ((measurable_right j).comp measurable_fst) measurable_snd.snd)
  · exact (measurable_mass j).comp (measurable_fst.prodMk measurable_snd.fst)
  · exact measurable_const

private theorem measurable_prefixValue :
    Measurable (fun z : Data × Agent 2 × Point × ℝ => prefixValue z.1 z.2.1 z.2.2.1 z.2.2.2) :=
  (measurable_fullPrefix.comp (measurable_fst.prodMk
    (measurable_snd.fst.prodMk measurable_snd.snd.fst))).add measurable_snd.snd.snd

private theorem measurable_prefixSum (m k : ℕ) :
    Measurable (fun z : Table m × Agent 2 => prefixSum ⟨m,z.1⟩ z.2 k) := by
  change Measurable (fun z : Table m × Agent 2 => ∑ j : Fin m,
    if j.val < k then mass ⟨m,z.1⟩ z.2 j else 0)
  apply Finset.measurable_sum
  intro j _
  by_cases hj : j.val < k
  · simpa only [ite_eq_left hj] using measurable_mass j
  · simp [hj]

private theorem measurable_sigmaMk {ι : Type*} {F : ι → Type*}
    [m : ∀ j, MeasurableSpace (F j)] (j : ι) : Measurable (@Sigma.mk ι F j) :=
  Measurable.of_le_map (iInf_le (fun k => (m k).map (Sigma.mk k)) j)

private theorem measurable_cutPlan :
    Measurable (fun z : Data × CutQuery 2 × ℝ => cutPlan z.1 z.2.1 z.2.2) := by
  apply measurable_by_length
  intro m
  let X := Table m × CutQuery 2 × ℝ
  have hq : Measurable (fun z : X => z.2.1) := measurable_snd.fst
  have hi := hq.fst
  have hx := hq.snd.fst
  have hr := hq.snd.snd
  have ht : Measurable (fun z : X => cutTarget ⟨m,z.1⟩ z.2.1 z.2.2) := by
    have hd : Measurable (fun z : X => (⟨m,z.1⟩ : Data)) := by
      have hs := @measurable_sigmaMk ℕ Table (fun _ => inferInstance) m
      exact hs.comp measurable_fst
    exact (measurable_prefixValue.comp (hd.prodMk (hi.prodMk (hx.prodMk measurable_snd.snd)))).add hr
  let S (k : ℕ) := fun z : X => prefixSum (⟨m,z.1⟩ : Data) z.2.1.1 k
  have hmS (k : ℕ) : Measurable (S k) := (measurable_prefixSum m k).comp
    (measurable_fst.prodMk hi)
  have hzEval : Measurable (fun z : X => (Sum.inl (z.2.1.1,0,0) : Query 2)) :=
    measurable_inl.comp (hi.prodMk measurable_const)
  apply Measurable.ite (measurableSet_eq_fun hr measurable_const)
  · exact (measurable_inr.comp hq).prodMk hx
  · simp only [cutSlot]
    refine measurable_find_cases (Y := Query 2 × Point)
      (fun (z : X) j => brackets ⟨m,z.1⟩ z.2.1.1 (cutTarget ⟨m,z.1⟩ z.2.1 z.2.2) j) ?_
      (fun z => (.inl (z.2.1.1,0,0),z.2.1.2.1))
      (fun j z => if cutTarget ⟨m,z.1⟩ z.2.1 z.2.2 = S (j.val+1) z then
        (.inl (z.2.1.1,0,0),right ⟨m,z.1⟩ j) else
        (.inr (z.2.1.1,left ⟨m,z.1⟩ j,cutTarget ⟨m,z.1⟩ z.2.1 z.2.2 - S j.val z),right ⟨m,z.1⟩ j))
      ?_ ?_
    · intro j
      exact (measurableSet_lt (hmS j.val) ht).inter (measurableSet_le ht (hmS (j.val+1)))
    · exact hzEval.prodMk hx
    · intro j
      have hR := (measurable_right j).comp (measurable_fst : Measurable (Prod.fst : X → Table m))
      have hL := (measurable_left j).comp (measurable_fst : Measurable (Prod.fst : X → Table m))
      apply Measurable.ite (measurableSet_eq_fun ht (hmS (j.val+1)))
      · exact hzEval.prodMk hR
      · exact (measurable_inr.comp (hi.prodMk (hL.prodMk (ht.sub (hmS j.val))))).prodMk hR

theorem measurable_first : Measurable first := by
  apply Replay.measurable_prod_sum
  · exact measurable_prefixQuery.comp
      (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))
  · exact measurable_prefixQuery.comp
      (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))

theorem measurable_second : Measurable second := by
  let ask (z : (Data × ℝ) × Query 2) := second (z.1.1,z.2,z.1.2)
  suffices h : Measurable ask by
    exact h.comp ((measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst)
  apply Replay.measurable_prod_sum
  · exact measurable_inl.comp (measurable_prefixQuery.comp
      (measurable_fst.fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd)))
  · exact measurable_cutPlan.fst.comp
      (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))

theorem measurable_evalValue : Measurable evalValue := by
  have hEnd : Measurable (Sum.elim id (fun _ : Point => (0 : ℝ))) :=
    measurable_id.sumElim measurable_const
  apply Measurable.sub
  · exact measurable_prefixValue.comp (measurable_fst.prodMk (measurable_snd.fst.fst.prodMk
      (measurable_snd.fst.snd.snd.prodMk (hEnd.comp measurable_snd.snd.snd))))
  · exact measurable_prefixValue.comp (measurable_fst.prodMk (measurable_snd.fst.fst.prodMk
      (measurable_snd.fst.snd.fst.prodMk measurable_snd.snd.fst)))

theorem measurable_cutValue : Measurable cutValue := by
  let answer (z : (Data × CutQuery 2 × ℝ) × (ℝ ⊕ Point)) := cutValue (z.1.1,z.1.2.1,z.1.2.2,z.2)
  suffices h : Measurable answer by
    exact h.comp ((measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)).prodMk
      measurable_snd.snd.snd)
  apply Replay.measurable_prod_sum
  · exact measurable_cutPlan.snd.comp measurable_fst
  · exact measurable_snd

/-- A restricted query costs two physical requests, with actual cut replies preserved. -/
theorem emulates :
    ∃ a : Data × Query 2 → EvalQuery 2, ∃ b : Data × Query 2 × ℝ → Query 2,
      ∃ f : Data × EvalQuery 2 × ℝ × (ℝ ⊕ Point) → ℝ,
      ∃ g : Data × CutQuery 2 × ℝ × (ℝ ⊕ Point) → Point,
      Measurable a ∧ Measurable b ∧ Measurable f ∧ Measurable g ∧
      ∀ (profile : Profile 2) T q, DisjointSlots (slots T) → Cached profile T →
        feasible (restricted profile (slots T)) q →
        let qa := a (T,q)
        let v := evalReply profile qa
        let qb := b (T,q,v)
        qa.2.1 ≤ qa.2.2 ∧ feasible profile qb ∧
          ∀ r, truthful profile qb r →
            match q with
            | .inl q => (∃ e, qb = .inl e) ∧
                f (T,q,v,r) = evalReply (restricted profile (slots T)) q
            | .inr q =>
                let y := g (T,q,v,r)
                q.Answers (restricted profile (slots T)) y ∧
                  (match qb with | .inl _ => y ∈ endpoints (slots T) | .inr _ => r = .inr y) := by
  refine ⟨first,second,evalValue,cutValue,measurable_first,measurable_second,
    measurable_evalValue,measurable_cutValue,?_⟩
  intro profile T q hT hcache hq
  cases q <;> exact query_spec profile T _ hT hcache hq

end Measurability

end FairDivision.Cake.ConcatenatedQueries
