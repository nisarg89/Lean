import SantaClaus.Algorithm.CycleReaders
import SantaClaus.Algorithm.RootOrder

/-! Polynomial access to the root network by ordered edge number. -/
noncomputable section
namespace SantaClaus.RoundCode
open ExchangeTree ExchangeTree.Writer ExchangeTree.RouteWords
open Complexity
open scoped Classical

variable {α β : Type} {e : α → Word} {t : β → Word} {d : α → ExchangeInput}
    {T : Tree} {L : Routes} {D : α → ℤ} {x : ∀ a, RootEdge (d a) → ℤ}
    {r : ∀ a, RootEdge (d a)}

theorem edges (h : Writer.Source e d) : N e fun a => rootSize (d a) := by
  exact h.agents.add ((h.agents.mul h.goods).add (h.goods.add h.agents))

theorem vertices (h : Writer.Source e d) : N e fun a => vertexSize (d a) := by
  exact ((h.agents.add h.goods).add (N.const 1)).add (N.const 1)

theorem bounded_cast {m n : α → ℕ} (hn : N e n) (hm : Q e fun a => (m a : ℚ))
    (hb : ∀ a, m a < n a) : N e m := by
  have p := (hm.pull Sigma.fst (ask_outer e n)).le (ask_inner e n).rat
  exact hn.first (fun a j => (m a : ℚ) ≤ j.val) p
    (fun a => ⟨m a,hb a⟩) (fun _ => le_rfl)
    (fun _ _ h => by exact_mod_cast h)

theorem edge_cases (h : Writer.Source e d) (hR : N e fun a => arcRank (d a) (r a))
    (v : ∀ a, RootEdge (d a) → ℚ)
    (hs : ∀ {β : Type} {t : β → Word} (l : β → α), W t (fun b => e (l b)) →
      ∀ i : ∀ b, Agent (d (l b)), N t (fun b => (i b).val) →
        Q t fun b => v (l b) (.inl (i b)))
    (ha : ∀ {β : Type} {t : β → Word} (l : β → α), W t (fun b => e (l b)) →
      ∀ i : ∀ b, Agent (d (l b)), N t (fun b => (i b).val) →
      ∀ g : ∀ b, Good (d (l b)), N t (fun b => (g b).val) →
        Q t fun b => v (l b) (.inr (.inl (i b,g b))))
    (hg : ∀ {β : Type} {t : β → Word} (l : β → α), W t (fun b => e (l b)) →
      ∀ g : ∀ b, Good (d (l b)), N t (fun b => (g b).val) →
        Q t fun b => v (l b) (.inr (.inr (.inl (g b)))))
    (he : ∀ {β : Type} {t : β → Word} (l : β → α), W t (fun b => e (l b)) →
      ∀ i : ∀ b, Agent (d (l b)), N t (fun b => (i b).val) →
        Q t fun b => v (l b) (rootExit _ (i b))) : Q e fun a => v a (r a) := by
  let rest (a : α) : (Agent (d a) × Good (d a)) ⊕ Good (d a) ⊕ Agent (d a) ≃
      Fin ((d a).I.n * (d a).I.m + ((d a).I.m + (d a).I.n)) :=
    (Equiv.sumCongr finProdFinEquiv finSumFinEquiv).trans finSumFinEquiv
  refine splitSum (r := r) (fun a => Equiv.refl (Agent (d a))) rest v h.agents hR hs ?_
  intro β t l hl z hz
  have h' : Writer.Source t (fun b => d (l b)) := W.pull h l hl
  refine splitSum (r := z) (fun _ => finProdFinEquiv) (fun _ => finSumFinEquiv)
    (fun b k => v (l b) (.inr k)) (h'.agents.mul h'.goods) hz ?_ ?_
  · intro γ u f hf x hx
    obtain ⟨hi,hg'⟩ := splitProd (x := fun j => (x j).1)
      (y := fun j => (x j).2) (h'.goods.pull f hf) hx
    exact ha (l ∘ f) (hl.pull f hf) (fun j => (x j).1) hi (fun j => (x j).2) hg'
  · intro γ u f hf x hx
    refine splitSum (r := x) (fun _ => Equiv.refl _) (fun _ => Equiv.refl _)
      (fun j k => v (l (f j)) (.inr (.inr k))) (h'.goods.pull f hf) (hx.congr fun j => by cases x j <;> rfl) ?_ ?_
    · intro δ w k hk g hk'
      exact hg (l ∘ f ∘ k) ((hl.pull f hf).pull k hk) g hk'
    · intro δ w k hk i hk'
      exact he (l ∘ f ∘ k) ((hl.pull f hf).pull k hk) i hk'

theorem read_src (h : Writer.Source e d) (hR : N e fun a => arcRank (d a) (r a)) :
    N e fun a => vertexRank (d a) (rootSource (d a) (r a)) := by
  refine bounded_cast (vertices h) ?_ (fun a => (vertexIndex _ _).isLt)
  refine edge_cases (r := r) h hR (fun a z =>
    (vertexRank (d a) (rootSource (d a) z) : ℚ)) ?_ ?_ ?_ ?_
  · intro β t l hl i hi
    exact (N.const 0).rat
  · intro β t l hl i hi g hg
    exact ((hi.add (N.const 1)).add (N.const 1)).rat
  · intro β t l hl g hg
    exact ((((h.agents.pull l hl).add hg).add (N.const 1)).add (N.const 1)).rat
  · intro β t l hl i hi
    exact ((hi.add (N.const 1)).add (N.const 1)).rat

theorem read_dst (h : Writer.Source e d) (hR : N e fun a => arcRank (d a) (r a)) :
    N e fun a => vertexRank (d a) (rootTarget (d a) (r a)) := by
  refine bounded_cast (vertices h) ?_ (fun a => (vertexIndex _ _).isLt)
  refine edge_cases (r := r) h hR (fun a z =>
    (vertexRank (d a) (rootTarget (d a) z) : ℚ)) ?_ ?_ ?_ ?_
  · intro β t l hl i hi
    exact ((hi.add (N.const 1)).add (N.const 1)).rat
  · intro β t l hl i hi g hg
    exact ((((h.agents.pull l hl).add hg).add (N.const 1)).add (N.const 1)).rat
  · intro β t l hl g hg
    have h' : Writer.Source t (fun b => d (l b)) := W.pull h l hl
    have hv := h'.owner (g := g) hg
    refine (((hv.eq (N.const 0)).selectNat (N.const 0) (hv.add (N.const 1))).rat).congr
      fun b => ?_
    rw [rootTarget,rootOwner]
    cases (d (l b)).M (g b) with
    | none => rfl
    | some i => simp [vertex_agent]
  · intro β t l hl i hi
    exact (N.const 1).rat

theorem read_initial (c : RouteWords.Certificate T L) (h : Writer.Source e d)
    (hR : N e fun a => arcRank (d a) (r a)) :
    Q e fun a => rootRat (T (d a) []) (r a) := by
  let top (a : α) : Layout.Node (d a) := ⟨[],by simp⟩
  have hr := c.flow h top (N.const 0)
  refine edge_cases (r := r) h hR (fun a z => rootRat (T (d a) []) z) ?_ ?_ ?_ ?_
  · intro β t l hl i hi
    have h' : Writer.Source t (fun b => d (l b)) := W.pull h l hl
    have hs := (c.flow h' (fun b => top (l b)) (N.const 0)).2.1 i hi
    let m := fun b => (d (l b)).I.m
    have hq := ask_outer t m
    have ha := (hr.2.2.agent (l ∘ Sigma.fst) (hl.pull Sigma.fst hq)
      (fun z => i z.1) (hi.pull Sigma.fst hq)).2 (fun z => z.2) (ask_inner t m)
    exact hs.add (Q.sum h'.goods (fun b g => (T (d (l b)) []).first (i b) g) ha.1)
  · intro β t l hl i hi g hg
    have hh := (hr.2.2.agent l hl i hi).2 g hg
    exact hh.1.add hh.2
  · intro β t l hl g hg
    exact (hr.2.2.pull l hl).load (g := g) hg
  · intro β t l hl i hi
    exact (hr.2.2.agent l hl i hi).1

theorem read_edge_word (h : Writer.Source e d) (f : ∀ a, RootEdge (d a) → ℚ)
    (hf : ∀ {β : Type} {t : β → Word} (l : β → α), W t (fun b => e (l b)) →
      ∀ z : ∀ b, RootEdge (d (l b)), N t (fun b => arcRank _ (z b)) →
      Q t (fun b => f (l b) (z b))) :
    W e fun a => edgeWord (f a) := by
  let n := fun a => rootSize (d a)
  refine W.table (edges h) (fun a j => ratBits (f a ((rootIndex _).symm j))) ?_
  apply hf Sigma.fst (ask_outer e n) (fun z => (rootIndex _).symm z.2)
  exact (ask_inner e n).congr fun z => by rw [arcRank,Equiv.apply_symm_apply]

end SantaClaus.RoundCode
