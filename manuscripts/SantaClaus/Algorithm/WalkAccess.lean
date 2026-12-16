import SantaClaus.Algorithm.RootReaders
import SantaClaus.Algorithm.EstimateWords

/-! Find the least available arc using the current vertex and incoming arc. -/
noncomputable section
namespace SantaClaus.RoundCode
open ExchangeTree ExchangeTree.Writer ExchangeTree.RouteWords
open Complexity
open scoped Classical

variable {α β : Type} {e : α → Word} {t : β → Word} {d : α → ExchangeInput}
    {T : Tree} {L : Routes} {D : α → ℤ} {x : ∀ a, RootEdge (d a) → ℤ}
    {r : ∀ a, RootEdge (d a)}

def scaled {s : ExchangeInput} (D : ℤ) (x : RootEdge s → ℤ) (r : RootEdge s) : ℚ :=
  (x r : ℚ) / D

structure Data (e : α → Word) (d : α → ExchangeInput)
    (D : α → ℤ) (x : ∀ a, RootEdge (d a) → ℤ) : Prop where
  src : Writer.Source e d
  pos : ∀ a, 0 < D a
  code : W e fun a => edgeWord (scaled (D a) (x a))

theorem Data.pull (h : Data e d D x) (l : β → α) (hl : W t fun b => e (l b)) :
    Data t (fun b => d (l b)) (fun b => D (l b)) (fun b => x (l b)) := by
  exact ⟨W.pull h.src l hl,fun b => h.pos _,h.code.pull l hl⟩

theorem Data.value (h : Data e d D x) (hr : N e fun a => arcRank (d a) (r a)) :
    Q e fun a => scaled (D a) (x a) (r a) := by
  exact (h.code.field hr).congr fun a => edgeWord_get _ _

theorem Data.live (h : Data e d D x) (hr : N e fun a => arcRank (d a) (r a)) :
    P e fun a => UnitNetwork.fractional (D a) (x a) (r a) := by
  have q := h.value (r := r) hr
  refine (((Q.const 0).lt q).and (q.lt (Q.const 1))).congr fun a => ?_
  have hd : (0 : ℚ) < D a := by exact_mod_cast h.pos a
  rw [scaled,div_pos_iff_of_pos_right hd,div_lt_one hd,UnitNetwork.fractional]
  norm_cast

theorem edge_first (h : Writer.Source e d) (q : ∀ a, RootEdge (d a) → Prop)
    (hp : P (ask e fun a => rootSize (d a))
      fun u => q u.1 ((rootIndex _).symm u.2))
    (ht : ∀ a, q a (r a)) (hm : ∀ a f, q a f → arcRank _ (r a) ≤ arcRank _ f) :
    N e fun a => arcRank _ (r a) := by
  refine N.first (edges h) (fun a j => q a ((rootIndex _).symm j))
    hp (fun a => rootIndex _ (r a)) ?_ ?_
  · intro a
    rw [Equiv.symm_apply_apply]
    exact ht a
  · intro a j hj
    simpa only [arcRank,Equiv.apply_symm_apply] using hm a _ hj

variable {C : ∀ a, RootCycle (d a) (D a) (x a)} {k : α → ℕ}

theorem Data.seed (h : Data e d D x) (C : ∀ a, RootCycle (d a) (D a) (x a)) :
    N e fun a => arcRank _ ((C a).prev 0) := by
  let n := fun a => rootSize (d a)
  have h' := h.pull Sigma.fst (ask_outer e n)
  refine edge_first (r := fun a => (C a).prev 0) h.src
    (fun a => UnitNetwork.fractional (D a) (x a)) ?_ (fun a => (C a).seed)
    (fun a => (C a).least)
  apply h'.live (r := fun z => (rootIndex _).symm z.2)
  exact (ask_inner e n).congr fun z => by rw [arcRank,Equiv.apply_symm_apply]

theorem Data.eligible (h : Data e d D x)
    (hv : N e fun a => vertexRank _ ((C a).point (k a)))
    (hp : N e fun a => arcRank _ ((C a).prev (k a)))
    (hr : N e fun a => arcRank (d a) (r a)) :
    P e fun a => (rootNetwork (d a)).eligible (D a) (x a) ((C a).point (k a))
      ((C a).prev (k a)) (r a) := by
  have hu := read_src (r := r) h.src hr
  have hw := read_dst (r := r) h.src hr
  have ht := (hu.eq hv).or (hw.eq hv)
  refine (((hr.eq hp).not).and ((h.live (r := r) hr).and ht)).congr fun a => ?_
  simp only [UnitNetwork.eligible,UnitNetwork.touches,arcRank_inj.eq_iff,
    vertexRank_inj.eq_iff]
  rfl

theorem Data.next (h : Data e d D x)
    (hv : N e fun a => vertexRank _ ((C a).point (k a)))
    (hp : N e fun a => arcRank _ ((C a).prev (k a))) :
    N e fun a => arcRank _ ((C a).arc (k a)) := by
  let n := fun a => rootSize (d a)
  have h' := h.pull Sigma.fst (ask_outer e n)
  refine edge_first (r := fun a => (C a).arc (k a)) h.src
    (fun a => (rootNetwork (d a)).eligible (D a) (x a)
      ((C a).point (k a)) ((C a).prev (k a))) ?_
      (fun a => (C a).valid (k a)) (fun a => (C a).minimal (k a))
  refine h'.eligible (C := fun z => C z.1) (k := fun z => k z.1)
    (r := fun z => (rootIndex _).symm z.2)
    (hv.pull Sigma.fst (ask_outer e n)) (hp.pull Sigma.fst (ask_outer e n)) ?_
  exact (ask_inner e n).congr fun z => by rw [arcRank,Equiv.apply_symm_apply]

end SantaClaus.RoundCode
