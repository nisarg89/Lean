import Algorithms.SC.LayerReach
import SantaClaus.Applications.Subdivision

/-! Dense pair indices and a disjoint interval of internal labels per arc.
Absent pairs and zero-price arcs reserve no internal vertices. -/
noncomputable section
namespace SantaClaus.LayerGraph
open scoped Classical

variable (g : LayerGraph)

def pairs := g.vertices*g.vertices
def src (i : ℕ) := i / g.vertices
def dst (i : ℕ) := i % g.vertices
def present (i : ℕ) := g.edge (g.src i) (g.dst i)

def count := ∑ i ∈ Finset.range g.pairs, if g.present i then 1 else 0

variable (fee : ℕ → ℕ)
def block (i : ℕ) := if g.present i then (g.count+1) * fee (g.dst i) else 0
def prior (i : ℕ) := ∑ k ∈ Finset.range i, g.block fee k
def total := g.vertices + ∑ i : Fin g.pairs, g.block fee i
def internal (i k : ℕ) := g.vertices + (g.prior fee i + k)
def tailLabel (i k : ℕ) := if k = 0 then g.src i else g.internal fee i (k-1)
def headLabel (i k : ℕ) := if k = g.block fee i then g.dst i else g.internal fee i k

def unitEdge (x y : ℕ) : Prop :=
  ∃ i < g.pairs, g.present i ∧ ∃ k < g.block fee i + 1,
    g.tailLabel fee i k = x ∧ g.headLabel fee i k = y

def unitTerminal (x : ℕ) : Prop := x < g.vertices ∧ g.terminal x

variable {V : Type} (G : PricedDAG V) (e : V ≃ Fin g.vertices)

def pairIndex : V × V ≃ Fin g.pairs :=
  (Equiv.prodCongr e e).trans finProdFinEquiv

theorem endpoints (x y : V) :
    g.src (g.pairIndex e (x,y)) = (e x).val ∧
    g.dst (g.pairIndex e (x,y)) = (e y).val := by
  have h := finProdFinEquiv.symm_apply_apply (e x, e y)
  exact ⟨congrArg (fun z => z.1.val) h, congrArg (fun z => z.2.val) h⟩

variable {g G e}
variable (he : ∀ x y, g.edge (e x) (e y) ↔ G.edge x y)
include he

-- uses: endpoints
theorem arcIndices : ∀ a : V × V, G.edge a.1 a.2 ↔ g.present (g.pairIndex e a) := by
  rintro ⟨x,y⟩
  rw [present, (g.endpoints e x y).1, (g.endpoints e x y).2]
  exact (he x y).symm

-- uses: arcIndices
theorem count_exact : g.count = Nat.card G.Arc := by
  have c : G.Arc ≃ {i : Fin g.pairs // g.present i} :=
    (g.pairIndex e).subtypeEquiv (arcIndices he)
  rw [Nat.card_congr c, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    count, ← Fin.sum_univ_eq_sum_range]

variable {fee} (hc : ∀ a : G.Arc,
  G.cost a = (g.count+1) * fee (e a.val.2))

include hc
-- uses: endpoints arcIndices
theorem segment_size (a : G.Arc) : G.cost a = g.block fee (g.pairIndex e a.val) := by
  have hp := (arcIndices he a.val).mp a.property
  rw [block, ite_eq_left hp, hc a, (g.endpoints e a.val.1 a.val.2).2]

-- uses: segment_size arcIndices
theorem labels_exist :
    ∃ label : G.Vertex ≃ Fin (g.total fee),
      (∀ v : V, (label (.inl v)).val = (e v).val) ∧
      ∀ (a : G.Arc) (k : Fin (G.cost a)),
        (label (.inr ⟨a,k⟩)).val = g.internal fee (g.pairIndex e a.val) k := by
  let len : Fin g.pairs → ℕ := fun i => g.block fee i
  have size (a : G.Arc) : G.cost a = len (g.pairIndex e a.val) :=
    segment_size he hc a
  let move : (Σ a : G.Arc, Fin (G.cost a)) → (Σ i : Fin g.pairs, Fin (len i)) :=
    fun z => ⟨g.pairIndex e z.1.val, Fin.cast (size z.1) z.2⟩
  have bij : Function.Bijective move := by
    constructor
    · rintro ⟨a,i⟩ ⟨b,j⟩ h
      have hab : g.pairIndex e a.val = g.pairIndex e b.val := congrArg Sigma.fst h
      have ab : a = b := Subtype.ext ((g.pairIndex e).injective hab)
      subst b
      have hij : i.val = j.val := congrArg (fun z => z.2.val) h
      rw [Fin.ext hij]
    · rintro ⟨i,k⟩
      obtain ⟨z,rfl⟩ := (g.pairIndex e).surjective i
      have hp : g.present (g.pairIndex e z) := by
        by_contra hn
        have hk := Nat.zero_lt_of_lt k.isLt
        rw [show len (g.pairIndex e z) = 0 from ite_eq_right hn] at hk
        exact (Nat.not_lt_zero _ hk)
      let a : G.Arc := ⟨z,(arcIndices he z).mpr hp⟩
      refine ⟨⟨a, Fin.cast (size a).symm k⟩,?_⟩
      rfl
  let indexes := (Equiv.ofBijective move bij).trans (finSigmaFinEquiv (n := len))
  let label : G.Vertex ≃ Fin (g.total fee) := (Equiv.sumCongr e indexes).trans finSumFinEquiv
  refine ⟨label,fun _ => rfl,?_⟩
  intro a k
  change g.vertices + (finSigmaFinEquiv (n := len) (move ⟨a,k⟩)).val = _
  rw [finSigmaFinEquiv_apply,internal,prior,← Fin.sum_univ_eq_sum_range]
  rfl

end SantaClaus.LayerGraph
