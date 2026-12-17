import SantaClaus.Algorithm.Submodular.ExchangeSpec
import Algorithms.SC.Oracle.SearchSpec
import SantaClaus.Algorithm.ExchangeProgram

/-! Fixed structural and implicit cuts. Structural rows use no additive utility budget. -/
noncomputable section
open scoped Classical
namespace SantaClaus.Submodular

abbrev FlowHistory (s : SMExchangeInput) := ExchangeTree.History s.projection
abbrev FlowNode (s : SMExchangeInput) := ExchangeTree.Layout.Node s.projection

structure SMFlow (s : SMExchangeInput) where
  flow : FlowHistory s → ExchangeTree.Flow s.projection
  budget : FlowHistory s → Good s → ℚ

def firstFlow {s : SMExchangeInput} (t : SMFlow s) (u : FlowHistory s) (g : Good s) : ℚ :=
  ∑ i, (t.flow u).first i g

def localStructure {s : SMExchangeInput} (u : FlowHistory s)
    (f : ExchangeTree.Flow s.projection) : Prop :=
  0 ≤ f.mass ∧
  (∀ i g, 0 ≤ f.first i g ∧ (¬ExchangeTree.legal u i g → f.first i g = 0)) ∧
  (∀ i g, 0 ≤ f.more i g ∧ (s.projection.I.v i g < s.delta → f.more i g = 0)) ∧
  (∀ i, 0 ≤ f.empty i ∧ (¬(u = [] ∧ i ∈ s.projection.R) → f.empty i = 0)) ∧
  (∀ i, 0 ≤ f.stop i) ∧
  (∀ i, f.stop i + (∑ g, f.more i g) = f.empty i + f.arrival i) ∧
  (u = [] → (∀ i, f.starts i ≤ 1) ∧
    (∑ i, f.starts i) = (s.nu : ℚ) ∧ (∑ i, f.stop i) = (s.nu : ℚ)) ∧
  (u.length = s.projection.h → ∀ i, f.stop i = 0)

structure Explicit {s : SMExchangeInput} (t : SMFlow s) : Prop where
  root : (t.flow []).mass = 1
  localFlow : ∀ u, u.length ≤ s.projection.h → localStructure u (t.flow u)
  child : ∀ u, u.length < s.projection.h → ∀ i, (t.flow (i :: u)).mass = (t.flow u).stop i
  goods : ∀ u, u.length ≤ s.projection.h → ∀ g,
    ExchangeTree.subtree (fun v => (t.flow v).load g) u (s.projection.h - u.length) ≤ (t.flow u).mass
  total : ∀ u, u.length ≤ s.projection.h →
    ExchangeTree.subtree (fun v => if v = [] then 0 else (t.flow v).mass) u
      (s.projection.h - u.length) ≤ (s.projection.I.n : ℚ) * (t.flow u).mass
  budget_le : ∀ u, u.length ≤ s.projection.h → ∀ g,
    0 ≤ t.budget u g ∧ t.budget u g ≤ s.delta * firstFlow t u g
  budget_sum : ∀ u, u.length ≤ s.projection.h → (∑ g, t.budget u g) ≤ (t.flow u).mass
  root_budget : ∀ g, t.budget [] g = 0

theorem Explicit.load_nonneg {s : SMExchangeInput} {t : SMFlow s} (h : Explicit t)
    (u : FlowHistory s) (hu : u.length ≤ s.projection.h) (g : Good s) :
    0 ≤ (t.flow u).load g := by
  obtain ⟨_, first, more, _⟩ := h.localFlow u hu
  exact Finset.sum_nonneg fun i _ => add_nonneg (first i g).1 (more i g).1

theorem Explicit.load_le {s : SMExchangeInput} {t : SMFlow s} (h : Explicit t)
    (u : FlowHistory s) (hu : u.length ≤ s.projection.h) (g : Good s) :
    (t.flow u).load g ≤ (t.flow u).mass :=
  (ExchangeTree.subtree_lower (fun v => (t.flow v).load g) (fun v hv => h.load_nonneg v hv g)
    u (s.projection.h - u.length) (by omega)).trans (h.goods u hu g)

theorem Explicit.stop_le {s : SMExchangeInput} {t : SMFlow s} (h : Explicit t)
    (u : FlowHistory s) (hu : u.length ≤ s.projection.h) (i : Agent s) :
    (t.flow u).stop i ≤ (t.flow u).mass := by
  obtain ⟨mass, first, more, empty, _, balance, source, _⟩ := h.localFlow u hu
  have stop_le : (t.flow u).stop i ≤ (t.flow u).empty i + (t.flow u).arrival i := by
    rw [← balance]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun g _ => (more i g).1)
  by_cases matched : ∃ g, s.projection.M g = some i
  · obtain ⟨g, hg⟩ := matched
    have not_uncovered : i ∉ s.projection.R := fun hi => s.projection.unmatched i hi g hg
    have arrival : (t.flow u).arrival i = (t.flow u).load g := by
      rw [ExchangeTree.Flow.arrival, Finset.sum_eq_single_of_mem g (Finset.mem_univ _),
        ite_eq_left hg]
      exact fun k _ hk => ite_eq_right fun hmatch => hk (s.projection.single i k g hmatch hg)
    rw [(empty i).2 (fun a => not_uncovered a.2), zero_add, arrival] at stop_le
    exact stop_le.trans (h.load_le u hu g)
  · have arrival : (t.flow u).arrival i = 0 :=
      Finset.sum_eq_zero fun g _ => ite_eq_right fun hg => matched ⟨g, hg⟩
    rw [arrival, add_zero] at stop_le
    by_cases root : u = []
    · subst u
      rw [h.root]
      exact stop_le.trans ((le_add_of_nonneg_right (Finset.sum_nonneg fun g _ =>
        (first i g).1)).trans ((source rfl).1 i))
    · rw [(empty i).2 (fun a => root a.1)] at stop_le
      exact stop_le.trans mass

theorem Explicit.mass_le_one {s : SMExchangeInput} {t : SMFlow s} (h : Explicit t)
    (u : FlowHistory s) (hu : u.length ≤ s.projection.h) :
    (t.flow u).mass ≤ 1 := by
  induction u with
  | nil => rw [h.root]
  | cons i u ih =>
    have inner : u.length < s.projection.h := by simp only [List.length_cons] at hu; omega
    rw [h.child u inner i]
    exact (h.stop_le u inner.le i).trans (ih inner.le)

theorem Explicit.budget_le_mass {s : SMExchangeInput} {t : SMFlow s} (h : Explicit t)
    (u : FlowHistory s) (hu : u.length ≤ s.projection.h) (g : Good s) :
    t.budget u g ≤ (t.flow u).mass :=
  (Finset.single_le_sum (fun g _ => (h.budget_le u hu g).1) (Finset.mem_univ g)).trans
    (h.budget_sum u hu)

def up (m : ℕ) (z : ℚ) : ℚ :=
  (⌈64 * (m : ℚ) * z⌉ : ℤ) / (64 * (m : ℚ))

theorem up_bounds {m : ℕ} (hm : 0 < m) (z : ℚ) :
    z ≤ up m z ∧ up m z < z + 1 / (64 * (m : ℚ)) := by
  have h : 0 < 64 * (m : ℚ) := by positivity
  unfold up
  refine ⟨(le_div_iff₀ h).mpr ?_, (div_lt_iff₀ h).mpr ?_⟩
  · rw [mul_comm]
    exact Int.le_ceil _
  · refine (Int.ceil_lt_add_one _).trans_eq ?_
    field_simp

theorem up_unit_interval {m : ℕ} (hm : 0 < m) {z : ℚ} (hz : 0 ≤ z) (h₁ : z ≤ 1) :
    0 ≤ up m z ∧ up m z ≤ 1 := by
  refine ⟨hz.trans (up_bounds hm z).1, ?_⟩
  have hden : 0 < 64 * (m : ℚ) := by positivity
  have bound : ⌈64 * (m : ℚ) * z⌉ ≤ (64 : ℤ) * (m : ℤ) := by
    apply Int.ceil_le.mpr
    push_cast
    exact mul_le_of_le_one_right hden.le h₁
  unfold up
  apply (div_le_iff₀ hden).mpr
  rw [one_mul]
  exact_mod_cast bound

structure CutId (s : SMExchangeInput) where
  node : FlowNode s
  agent : Agent s
  label : node.val.head? = some agent
  setOfGoods : Finset (Good s)
  marginalGoods : Finset (Good s)
  set_small : setOfGoods ⊆ s.small agent
  marginal_small : marginalGoods ⊆ s.small agent

def Cut {s : SMExchangeInput} (t : SMFlow s) (k : CutId s) : Prop :=
  let f := s.valuation k.agent
  let u := k.node.val
  let m := s.projection.I.m
  (t.flow u).mass / 2 ≤ (t.flow u).mass * up m (f k.setOfGoods) +
      (∑ g ∈ k.marginalGoods, firstFlow t u g * up m (f.marginal k.setOfGoods g)) +
      ∑ g ∈ s.small k.agent \ k.marginalGoods, t.budget u g

def Feasible {s : SMExchangeInput} (t : SMFlow s) : Prop :=
  Explicit t ∧ ∀ k : CutId s, Cut t k

end SantaClaus.Submodular
