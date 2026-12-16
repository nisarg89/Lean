import SantaClaus.Algorithm.RootRounding
import SantaClaus.Algorithm.RootUnused

/-! The positive support has a unique predecessor at each visited good.
Only an unmatched active agent can start an initial path. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable {s : ExchangeInput} {T : History s → ExchangeTree.Flow s} {x : RootEdge s → ℚ}

def viaGood (x : RootEdge s → ℚ) (g : Good s) := x (.inr (.inr (.inl g)))

def rootStep (x : RootEdge s → ℚ) (i j : Agent s) : Prop :=
  ∃ g, rootVisitWeight x i g = 1 ∧ s.M g = some j

def rootActive (x : RootEdge s → ℚ) (i : Agent s) : Prop :=
  1 ≤ x (.inl i) + ownerIn x i

theorem RoundedRoot.nonneg (r : RoundedRoot T x) (e : RootEdge s) : 0 ≤ x e := by
  rcases r.binary e with he|he <;> simp [he]

theorem RoundedRoot.good_eq (r : RoundedRoot T x) (g : Good s) :
    ∑ i, rootVisitWeight x i g = viaGood x g := by
  have hb := r.balance (rootGood s g)
  rw [root_balance_good] at hb
  change (∑ i, rootVisitWeight x i g) - viaGood x g = ((0 : ℤ) : ℚ) at hb
  exact sub_eq_zero.mp (by simpa using hb)

theorem RoundedRoot.agent_eq (r : RoundedRoot T x) (i : Agent s) :
    (∑ g, rootVisitWeight x i g) + x (rootExit s i) = x (.inl i) + ownerIn x i := by
  have hb := r.balance (rootAgent s i)
  rw [root_balance_agent] at hb
  simp only [rootAgent, rootDemand, Int.cast_zero] at hb
  linarith

theorem RoundedRoot.visited (r : RoundedRoot T x) {i : Agent s} {g : Good s}
    (h : rootVisitWeight x i g = 1) : viaGood x g = 1 ∧
      ∀ j, rootVisitWeight x j g = 1 → j = i := by
  have hs := r.good_eq g
  have hh : viaGood x g ≤ 1 := by
    have he : viaGood x g = 0 ∨ viaGood x g = 1 := r.binary _
    rcases he with he|he <;> simp [he]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), h] at hs
  have hn (j : Agent s) (_ : j ∈ Finset.univ.erase i) : 0 ≤ rootVisitWeight x j g := r.nonneg _
  have hp := Finset.sum_nonneg hn
  refine ⟨by linarith, fun j hj => ?_⟩
  by_contra hne
  have hl := Finset.single_le_sum hn (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
  linarith

theorem RoundedRoot.start (r : RoundedRoot T x) (h : Feasible T) {i : Agent s}
    (hi : x (.inl i) = 1) : i ∈ s.R ∧ rootActive x i := by
  refine ⟨?_,?_⟩
  · by_contra hn
    have he := r.keep (.inl i) (unused_start h i hn)
    exact zero_ne_one (he.symm.trans hi)
  · rw [rootActive, hi]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun g _ => ?_)
    split
    · exact r.nonneg _
    · exact le_rfl

theorem RoundedRoot.used (r : RoundedRoot T x) (h : Feasible T) {g : Good s}
    (hg : viaGood x g = 1) : ∃ i, s.M g = some i ∧ rootActive x i := by
  cases hm : s.M g with
  | none =>
    have he : viaGood x g = 0 := r.keep _ (unused_free h g hm)
    exact (zero_ne_one (he.symm.trans hg)).elim
  | some i =>
    refine ⟨i,rfl,?_⟩
    have ho : ownerIn x i = viaGood x g := by
      unfold ownerIn
      rw [Finset.sum_eq_single_of_mem g (Finset.mem_univ g), ite_eq_left hm]
      · rfl
      · exact fun k _ hk => ite_eq_right (fun hmk => hk (s.single i k g hmk hm))
    rw [rootActive, ho, hg]
    exact le_add_of_nonneg_left (r.nonneg _)

theorem RoundedRoot.advance (r : RoundedRoot T x) (h : Feasible T) (i : Agent s)
    (hi : rootActive x i) (ht : x (rootExit s i) ≠ 1) :
    ∃ g j, rootVisitWeight x i g = 1 ∧ 1 / loss s ≤ s.I.v i g ∧ s.M g = some j ∧
      rootActive x j := by
  have hv : ∃ g, rootVisitWeight x i g = 1 := by
    by_contra! hn
    have hz : (∑ g, rootVisitWeight x i g) = 0 :=
      Finset.sum_eq_zero fun g _ => (r.binary _).resolve_right (hn g)
    have hb := r.agent_eq i
    rw [hz, (r.binary _).resolve_right ht] at hb
    unfold rootActive at hi
    linarith
  obtain ⟨g,hg⟩ := hv
  obtain ⟨j,hm,hj⟩ := r.used h (r.visited hg).1
  refine ⟨g,j,hg,?_,hm,hj⟩
  by_contra! hs
  have hh : rootVisitWeight x i g = 0 :=
    r.keep (.inr (.inl (i,g))) (unused_small h i g hs)
  exact zero_ne_one (hh.symm.trans hg)

theorem RoundedRoot.prev (r : RoundedRoot T x) {i j k : Agent s}
    (hi : rootStep x i k) (hj : rootStep x j k) : i = j := by
  obtain ⟨g,hg,hm⟩ := hi
  obtain ⟨v,hv,hn⟩ := hj
  obtain rfl := s.single k g v hm hn
  exact (r.visited hv).2 i hg

end SantaClaus
