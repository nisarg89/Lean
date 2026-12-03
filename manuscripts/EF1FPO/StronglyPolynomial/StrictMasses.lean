import EF1FPO.StronglyPolynomial.StrictEvaluator

/-! The strict cutoff levels and mass tests depend only on the fixed short
trial coordinates, short costs, and original additive valuations. -/

set_option autoImplicit false
namespace EF1FPO.StrictEvaluator

open V5DecisionSystem (Primitive)
open V5RivalLevelsRAM (Mem)
open scoped BigOperators

def levelPrefix {I : Instance} (i : I.Agent) (g : I.Good) (c : Primitive I → ℚ) (x : I.Agent → ℚ)
    (sentinel : ℚ) : ℕ → ℚ
  | 0 => sentinel
  | j+1 =>
    let v := levelPrefix i g c x sentinel j
    if hj : j<I.n then
      let a : I.Agent := ⟨j,hj⟩
      if 0 < I.v i g ∧ a ≠ i ∧ 0 < I.v a g then max v (x a+c (.gain i a g)) else v
    else v

def levelAt {I : Instance} (i : I.Agent) (c : Primitive I → ℚ) (x : I.Agent → ℚ) (sentinel : ℚ)
    (g : ℕ) : ℚ :=
  if h : g<I.m then levelPrefix i ⟨g,h⟩ c x sentinel I.n else sentinel

def weightAt {I : Instance} (i : I.Agent) (j : ℕ) : ℚ :=
  if h : j<I.m then I.v i ⟨j,h⟩ else 0

def massAt {I : Instance} (i : I.Agent) (c : Primitive I → ℚ) (x : I.Agent → ℚ) (sentinel : ℚ)
    (g : ℕ) : ℚ :=
  ∑ j ∈ Finset.range I.m, if levelAt i c x sentinel j ≤ levelAt i c x sentinel g then weightAt i j else 0

def rootsAt {I : Instance} (d : V5DecisionAlgorithm.Input I) (c : Primitive I → ℚ) (x : I.Agent → ℚ)
    (i : I.Agent) (sentinel : ℚ) : List ℚ :=
  ThresholdEvents.roots (d.rho i) (massAt i c x sentinel) I.m

private def numeric (q : ℚ) : V5RivalLevelsRAM.Key := toLex (q,0)

private theorem numeric_le {u v : ℚ} : numeric u ≤ numeric v ↔ u ≤ v := by
  simpa [numeric,Prod.Lex.toLex_le_toLex] using (show u < v ∨ u = v ↔ u ≤ v from le_iff_lt_or_eq.symm)

private theorem prefix_ready {I : Instance} {d : V5DecisionAlgorithm.Input I} {q : ℚ}
    {c : Primitive I → ℚ} {x : I.Agent → ℚ} {i : I.Agent} {m : Mem} {sentinel : ℚ}
    (p : V5DecisionRowsRAM.Packet d q c x i m) (wired : m.data 60 = sentinel)
    (g : I.Good) (j : ℕ) (hj : j≤I.n) :
    V5RivalLevelsRAM.bestPrefix false m g.val j = numeric (levelPrefix i g c x sentinel j) := by
  induction j with
  | zero => simp [V5RivalLevelsRAM.bestPrefix,V5RivalLevelsRAM.floor,numeric,levelPrefix,wired]
  | succ j ih =>
    have h : j<I.n := hj
    let a : I.Agent := ⟨j,h⟩
    have flg := p.retained g a
    have leaf : V5RivalLevelsRAM.leaf false m (g.val*I.n+j) = numeric (x a+c (.gain i a g)) := p.leaf g a
    have mon : Monotone numeric := fun _ _ h => numeric_le.mpr h
    simp only [V5RivalLevelsRAM.bestPrefix,p.rivals,levelPrefix,dite_eq_left h]
    change (if V5RivalLevelsRAM.flag m (g.val*I.n+j) then
        max (V5RivalLevelsRAM.bestPrefix false m g.val j) (V5RivalLevelsRAM.leaf false m (g.val*I.n+j))
      else V5RivalLevelsRAM.bestPrefix false m g.val j) =
      numeric (if 0<I.v i g ∧ a ≠ i ∧ 0<I.v a g then max (levelPrefix i g c x sentinel j) (x a+c (.gain i a g))
        else levelPrefix i g c x sentinel j)
    rw [ih h.le,leaf]
    by_cases e : 0<I.v i g ∧ a ≠ i ∧ 0<I.v a g
    · have fp : V5RivalLevelsRAM.flag m (g.val*I.n+j) := flg.mpr e
      simp only [ite_eq_left fp,ite_eq_left e]
      exact (mon.map_max).symm
    · have fp : ¬ V5RivalLevelsRAM.flag m (g.val*I.n+j) := fun h => e (flg.mp h)
      simp only [ite_eq_right fp,ite_eq_right e]

theorem levels_ready {I : Instance} (d : V5DecisionAlgorithm.Input I) (q : ℚ)
    (c : Primitive I → ℚ) (x : I.Agent → ℚ) (i : I.Agent) (sentinel : ℚ) (m v : Mem)
    (packet : V5DecisionRowsRAM.Packet d q c x i m) (wired : m.data 60 = sentinel)
    (ready : V5RivalLevelsRAM.Ready false m v) (g : ℕ) (hg : g<I.m) :
    V5CutoffRAM.key 2 v g = numeric (levelAt i c x sentinel g) := by
  have i52 : v.index 52 = m.index 52 := ready.frame.2 52 (.inr (by decide))
  have i54 : v.index 54 = m.index 54 := ready.frame.2 54 (.inr (by decide))
  obtain ⟨u,w⟩ := ready.levels g (by rwa [packet.goods])
  have best := prefix_ready packet wired ⟨g,hg⟩ I.n le_rfl
  rw [packet.rivals,best] at u w
  change v.data (V5RivalLevelsRAM.valueCell m g) = levelPrefix i ⟨g,hg⟩ c x sentinel I.n at u
  change v.data (V5RivalLevelsRAM.markCell m g) = 0 at w
  unfold V5CutoffRAM.key V5CutoffRAM.ReadKey V5CutoffRAM.cell
  rw [i52,i54]
  change toLex (v.data (V5RivalLevelsRAM.valueCell m g),v.data (V5RivalLevelsRAM.markCell m g)) = _
  rw [u,w]
  simp [numeric,levelAt,hg]

theorem masses_ready {I : Instance} (d : V5DecisionAlgorithm.Input I) (q : ℚ)
    (c : Primitive I → ℚ) (x : I.Agent → ℚ) (i : I.Agent) (sentinel : ℚ) (m v : Mem)
    (packet : V5DecisionRowsRAM.Packet d q c x i m) (wired : m.data 60 = sentinel)
    (ready : V5RivalLevelsRAM.Ready false m v) (g : ℕ) (hg : g<I.m) :
    masses v g = massAt i c x sentinel g := by
  have i50 := (ready.frame.2 50 (.inr (by decide))).trans packet.goods
  have i56 : v.index 56 = m.index 56 := ready.frame.2 56 (.inr (by decide))
  have hKey (j : ℕ) (hj : j<I.m) := levels_ready d q c x i sentinel m v packet wired ready j hj
  unfold masses massAt V5CutoffRAM.total
  rw [i50]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j<I.m := Finset.mem_range.mp hj
  have weight : V5CutoffRAM.weight 2 v j = weightAt i j := by
    change v.data (v.index 56+2*j) = _
    rw [i56]
    have stay := ready.frame.1 _ (packet.layout.weights j (by rwa [packet.goods]))
    change v.data (m.index 56+2*j) = m.data (m.index 56+2*j) at stay
    rw [stay]
    exact (packet.weight ⟨j,h⟩).trans (by simp [weightAt,h])
  rw [hKey j h,hKey g hg,weight]
  simp only [numeric_le]

theorem roots_ready {I : Instance} (d : V5DecisionAlgorithm.Input I) (q : ℚ)
    (c : Primitive I → ℚ) (x : I.Agent → ℚ) (i : I.Agent) (sentinel : ℚ) (m v : Mem)
    (packet : V5DecisionRowsRAM.Packet d q c x i m) (wired : m.data 60 = sentinel)
    (ready : V5RivalLevelsRAM.Ready false m v) :
    ThresholdEvents.roots (d.rho i) (masses v) I.m = rootsAt d c x i sentinel := by
  unfold rootsAt ThresholdEvents.roots
  apply List.filterMap_congr
  intro j hj
  rw [masses_ready d q c x i sentinel m v packet wired ready j (List.mem_range.mp hj)]

end EF1FPO.StrictEvaluator
