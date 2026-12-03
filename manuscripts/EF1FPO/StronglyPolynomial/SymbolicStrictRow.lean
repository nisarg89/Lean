import EF1FPO.StronglyPolynomial.StrictMasses
import EF1FPO.StronglyPolynomial.StrictRowCausality

/-! The mathematical reply to a fixed short query is determined by the
ordered Boolean vector for exactly the native cutoff roots. -/

set_option autoImplicit false
namespace EF1FPO.StrictEvaluator

open V5DecisionSystem (Primitive decisionSystem)
open V5DecisionAlgorithm (budget_active budget_iff level_ge system_ge)
open scoped BigOperators

private theorem prefix_ge {I : Instance} (i : I.Agent) (g : I.Good)
    (c : Primitive I → ℚ) (x : I.Agent → ℚ) (sentinel z : ℚ) (j : ℕ) (hj : j≤I.n) :
    z ≤ levelPrefix i g c x sentinel j ↔ z ≤ sentinel ∨
      ∃ a : I.Agent, a.val<j ∧ (0<I.v i g ∧ a≠i ∧ 0<I.v a g) ∧ z ≤ x a+c (.gain i a g) := by
  induction j with
  | zero => simp [levelPrefix]
  | succ j ih =>
    have h : j<I.n := hj
    let a : I.Agent := ⟨j,h⟩
    simp only [levelPrefix,dite_eq_left h]
    change z ≤ (if 0<I.v i g ∧ a≠i ∧ 0<I.v a g then
        max (levelPrefix i g c x sentinel j) (x a+c (.gain i a g))
      else levelPrefix i g c x sentinel j) ↔ _
    rw [show (z ≤ (if 0<I.v i g ∧ a≠i ∧ 0<I.v a g then
        max (levelPrefix i g c x sentinel j) (x a+c (.gain i a g))
      else levelPrefix i g c x sentinel j)) ↔
      z ≤ levelPrefix i g c x sentinel j ∨
        ((0<I.v i g ∧ a≠i ∧ 0<I.v a g) ∧ z ≤ x a+c (.gain i a g)) from
        by by_cases e : 0<I.v i g ∧ a≠i ∧ 0<I.v a g <;> simp [e,le_max_iff]]
    rw [ih h.le]
    constructor
    · rintro ((hs|⟨b,hb,e,hz⟩)|⟨e,hz⟩)
      · exact Or.inl hs
      · exact Or.inr ⟨b,by omega,e,hz⟩
      · exact Or.inr ⟨a,Nat.lt_succ_self _,e,hz⟩
    · rintro (hs|⟨b,hb,e,hz⟩)
      · exact Or.inl (Or.inl hs)
      · by_cases ht : b.val<j
        · exact Or.inl (Or.inr ⟨b,ht,e,hz⟩)
        · have eq : b = a := Fin.ext (by change b.val = j; omega)
          subst b
          exact Or.inr ⟨e,hz⟩

private theorem level_at_ge {I : Instance} (i : I.Agent) (g : I.Good)
    (c : Primitive I → ℚ) (x : I.Agent → ℚ) (sentinel z : ℚ) (hiz : sentinel < z)
    (hg : 0<I.v i g) :
    z ≤ levelAt i c x sentinel g.val ↔ (z : WithBot ℚ) ≤ V5DecisionAlgorithm.level c x i g := by
  rw [level_ge]
  rw [show levelAt i c x sentinel g.val = levelPrefix i g c x sentinel I.n by simp [levelAt,g.isLt],
    prefix_ge i g c x sentinel z I.n le_rfl]
  simp [not_le_of_gt hiz,V5DecisionAlgorithm.rivals,hg]

private theorem low_mass {I : Instance} (i : I.Agent) (g : I.Good)
    (c : Primitive I → ℚ) (x : I.Agent → ℚ) (sentinel : ℚ) :
    (∑ j ∈ Finset.univ.filter
          (fun j : I.Good => levelAt i c x sentinel j.val ≤ levelAt i c x sentinel g.val), I.v i j)
        = massAt i c x sentinel g.val := by
  rw [Finset.sum_filter]
  let w : ℕ → ℚ := fun j =>
    if levelAt i c x sentinel j ≤ levelAt i c x sentinel g.val then weightAt i j else 0
  have left : (∑ a : I.Good, if levelAt i c x sentinel a.val ≤ levelAt i c x sentinel g.val
      then I.v i a else 0) = ∑ a : I.Good, w a.val := by
    apply Finset.sum_congr rfl
    intro j _
    simp [w,weightAt,j.isLt]
  rw [left,Fin.sum_univ_eq_sum_range]
  rfl

private theorem no_active_below {I : Instance} (d : V5DecisionAlgorithm.Input I) (f : V5Localize.Factors I)
    (q : ℚ) (c : Primitive I → ℚ) (x : I.Agent → ℚ) (i : I.Agent) (sentinel z : ℚ)
    (hd : d.Matches f) (hq : 0≤d.rho i*q) (hiz : sentinel<z) :
    (∀ S, (V5Localize.clauses f (q : ℝ)).active i S →
      ∃ g ∈ S, (z : WithBot ℚ) ≤ V5DecisionAlgorithm.level c x i g) ↔
      ¬ 1 < d.rho i*q*(∑ g ∈ Finset.univ.filter
        (fun g : I.Good => levelAt i c x sentinel g.val < z), I.v i g) := by
  classical
  let low := Finset.univ.filter (fun g : I.Good => levelAt i c x sentinel g.val < z)
  have mem (g : I.Good) : g∈low ↔ levelAt i c x sentinel g.val<z := by simp [low]
  change _ ↔ ¬ 1 < d.rho i*q*(∑ g ∈ low, I.v i g)
  constructor
  · intro all budget
    let T := low.filter (fun g => 0<I.v i g)
    have sub : T ⊆ low := Finset.filter_subset _ _
    have sum : (∑ g ∈ T, I.v i g) = ∑ g ∈ low, I.v i g := by
      apply Finset.sum_subset sub
      intro g hg hn
      exact le_antisymm (le_of_not_gt (fun h => hn (Finset.mem_filter.mpr ⟨hg,h⟩))) (I.nonneg i g)
    have budget' : V5DecisionAlgorithm.budget d q i T := (budget_iff d q i T).mpr (sum.symm ▸ budget)
    have nonempty : T.Nonempty := by
      by_contra hn
      have eq := Finset.not_nonempty_iff_eq_empty.mp hn
      norm_num [eq,budget_iff] at budget'
    have positive : T ⊆ (V5DecisionAlgorithm.goods I i).toFinset := by
      intro g hg
      simpa [V5DecisionAlgorithm.goods] using (Finset.mem_filter.mp hg).2
    obtain ⟨g,hg,high⟩ := all T ((budget_active hd q i T).mpr ⟨positive,nonempty,budget'⟩)
    exact (not_lt_of_ge ((level_at_ge i g c x sentinel z hiz (Finset.mem_filter.mp hg).2).mpr high)) (mem g |>.mp (sub hg))
  · intro budget S active
    obtain ⟨positive,_,pass⟩ := (budget_active hd q i S).mp active
    by_contra no
    have sub : S ⊆ low := by
      intro g hg
      apply (mem g).mpr
      apply lt_of_not_ge
      intro high
      have v : 0<I.v i g := by simpa [V5DecisionAlgorithm.goods] using positive hg
      exact no ⟨g,hg,(level_at_ge i g c x sentinel z hiz v).mp high⟩
    have sum := Finset.sum_le_sum_of_subset_of_nonneg sub (fun g _ _ => I.nonneg i g)
    exact budget ((budget_iff d q i S).mp pass |>.trans_le (mul_le_mul_of_nonneg_left sum hq))

theorem symbolic_reply_eq {I : Instance} (d : V5DecisionAlgorithm.Input I) (f : V5Localize.Factors I)
    (q q' : ℚ) (c : Primitive I → ℚ) (x : I.Agent → ℚ) (i : I.Agent) (sentinel : ℚ)
    (hd : d.Matches f) (hl : 0<q) (hr : 0<q') (floor : sentinel ≤ c .floor)
    (answers : (rootsAt d c x i sentinel).map (fun r => decide (r<q)) =
      (rootsAt d c x i sentinel).map (fun r => decide (r<q'))) :
    (decisionSystem f (q : ℝ)).eval c x i = (decisionSystem f (q' : ℝ)).eval c x i := by
  classical
  have rho : 0 < d.rho i := Rat.cast_pos.mp (by rw [hd.1 i]; exact f.rho_pos i)
  have check (z : ℚ) : z ≤ (decisionSystem f (q : ℝ)).eval c x i ↔
      z ≤ (decisionSystem f (q' : ℝ)).eval c x i := by
    rw [system_ge hd q c x i z,system_ge hd q' c x i z]
    by_cases hz : z≤c .floor
    · simp [hz]
    have hiz : sentinel<z := floor.trans_lt (lt_of_not_ge hz)
    simp only [hz,false_or]
    apply and_congr_right
    intro _
    rw [no_active_below d f q c x i sentinel z hd (mul_pos rho hl).le hiz,
      no_active_below d f q' c x i sentinel z hd (mul_pos rho hr).le hiz]
    let low := Finset.univ.filter (fun g : I.Good => levelAt i c x sentinel g.val < z)
    have mem (g : I.Good) : g∈low ↔ levelAt i c x sentinel g.val<z := by simp [low]
    change (¬ 1 < d.rho i*q*(∑ g ∈ low, I.v i g)) ↔ ¬ 1 < d.rho i*q'*(∑ g ∈ low, I.v i g)
    by_cases hn : low.Nonempty
    · obtain ⟨g,hg,hmax⟩ := Finset.exists_max_image low
        (fun g : I.Good => levelAt i c x sentinel g.val) hn
      have lows : low = Finset.univ.filter
          (fun j : I.Good => levelAt i c x sentinel j.val ≤ levelAt i c x sentinel g.val) := by
        ext j
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨fun hj => hmax j hj,fun hj => (mem j).mpr (hj.trans_lt ((mem g).mp hg))⟩
      rw [lows,low_mass]
      let total := massAt i c x sentinel g.val
      change (¬ 1 < d.rho i*q*total) ↔ ¬ 1 < d.rho i*q'*total
      by_cases hp : 0<total
      · let r := V5Parametric.positiveSumRoot (d.rho i) total
        have member : r ∈ rootsAt d c x i sentinel := by
          apply List.mem_filterMap.mpr
          exact ⟨g.val,List.mem_range.mpr g.isLt,by simp [hp,r,total]⟩
        have verdict := ThresholdEvents.map_pointwise answers r member
        have equivalent : (r < q) ↔ (r < q') := decide_eq_decide.mp verdict
        exact not_congr ((V5Parametric.strictPositiveSum (d.rho i) total q rho hp).2.symm.trans
          (equivalent.trans (V5Parametric.strictPositiveSum (d.rho i) total q' rho hp).2))
      · have a := mul_nonpos_of_nonneg_of_nonpos (mul_pos rho hl).le (not_lt.mp hp)
        have b := mul_nonpos_of_nonneg_of_nonpos (mul_pos rho hr).le (not_lt.mp hp)
        exact iff_of_true (by linarith) (by linarith)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  exact le_antisymm ((check _).mp le_rfl) ((check _).mpr le_rfl)

end EF1FPO.StrictEvaluator
