import SantaClaus.Algorithm.TrailRead
import SantaClaus.Algorithm.BatchCapacity
import SantaClaus.Algorithm.ReleaseWords

/-! Read the two trail collections, the retained allocation and the round
clock. The exact rational shares use the same polynomial arithmetic readers
as the exchange program. -/
noncomputable section
namespace SantaClaus.BatchWords
open ExchangeTree ExchangeTree.Writer
open scoped Classical

variable {α β : Type} {e : α → Word} {b : β → Word} {d : α → ExchangeInput}
    {Y : α → Type} {l : ∀ a, List (Y a)} {code : ∀ a, Y a → Word}
    {i j : ∀ a, Agent (d a)} {g : ∀ a, Good (d a)} {p : ∀ a, TrailSC (d a)}
    {x : ∀ a, ExchangeBatch (d a)} {B : ∀ a, Alloc (d a).I} {t : α → ℕ}

structure Input (e : α → Word) (d : α → ExchangeInput)
    (x : ∀ a, ExchangeBatch (d a)) (B : ∀ a, Alloc (d a).I) (t : α → ℕ) : Prop where
  src : Writer.Source e d
  code : W e fun a => (x a).code
  old : W e fun a => out (d a).I (B a)
  time : N e t

set_option maxHeartbeats 650000 in
theorem Input.pull (h : Input e d x B t) (u : β → α) (hu : W b fun z => e (u z)) :
    Input b (fun z => d (u z)) (fun z => x (u z)) (fun z => B (u z)) (fun z => t (u z)) := by
  exact ⟨W.pull h.src u hu,h.code.pull u hu,h.old.pull u hu,h.time.pull u hu⟩

set_option maxHeartbeats 650000 in
theorem Input.paths (h : Input e d x B t) :
    W e fun a => pack ((x a).P.map (trailBits (d a))) := by
  refine (h.code.field (N.const 0)).congr fun a => ?_
  rw [ExchangeBatch.code,fieldAt_pack _ _ (by simp)]
  rfl

set_option maxHeartbeats 650000 in
theorem Input.switches (h : Input e d x B t) (hi : N e fun a => (i a).val) :
    P e fun a => i a ∈ (x a).X := by
  refine ((h.code.field (N.const 2)).field hi).bit.congr fun a => ?_
  rw [ExchangeBatch.code,fieldAt_pack _ _ (by simp)]
  simp only [List.getElem_cons_succ,List.getElem_cons_zero,setBitsSC,fieldAt_tab]
  simp

def pairTrail (s : ExchangeInput) (v : ℚ × TrailSC s) :=
  pack [ratBits v.1,trailBits s v.2]

set_option maxHeartbeats 650000 in
theorem Input.weighted (h : Input e d x B t) :
    W e fun a => pack ((x a).F.map (pairTrail (d a))) := by
  refine (h.code.field (N.const 3)).congr fun a => ?_
  rw [ExchangeBatch.code,fieldAt_pack _ _ (by simp)]
  rfl

set_option maxHeartbeats 650000 in
theorem Input.main (h : Input e d x B t)
    (hi : N e fun a => (i a).val) (hg : N e fun a => (g a).val) :
    Q e fun a => (x a).main (i a) (g a) := by
  let n := fun a => (x a).P.length
  have he := ask_outer e n
  have hp := atIndex (l := fun z : Index n => (x z.1).P) (code := fun z => trailBits (d z.1))
    (h.paths.pull Sigma.fst he) (fun z : Index n => z.2) (ask_inner e n)
  refine sum (l := fun a => (x a).P) (code := fun a => trailBits (d a)) h.paths
    (fun a y => trailShares (d a) y.1 y.2 (i a) (g a)) ?_
  refine get_share (d := fun z : Index n => d z.1) (p := fun z => (x z.1).P.get z.2)
    (i := fun z => i z.1) (g := fun z => g z.1)
    (h.pull Sigma.fst he).src hp (hi.pull Sigma.fst he) (hg.pull Sigma.fst he) ?_
  intro z
  obtain ⟨j,_,h₁⟩ := (x z.1).ends _ (List.get_mem _ z.2)
  exact ⟨some j,bigTrail.routed h₁⟩

set_option maxHeartbeats 650000 in
theorem Input.extra (h : Input e d x B t)
    (hi : N e fun a => (i a).val) (hg : N e fun a => (g a).val) :
    Q e fun a => (x a).extra (i a) (g a) := by
  let n := fun a => (x a).F.length
  have he := ask_outer e n
  have hp := atIndex (l := fun z : Index n => (x z.1).F) (code := fun z => pairTrail (d z.1))
    (h.weighted.pull Sigma.fst he) (fun z => z.2) (ask_inner e n)
  unfold pairTrail at hp
  have hq : Q (ask e n) (fun z => ((x z.1).F.get z.2).1) := Estimate.get_first hp
  refine sum (l := fun a => (x a).F) (code := fun a => pairTrail (d a)) h.weighted
    (fun a y => y.1 * trailShares (d a) y.2.1 y.2.2 (i a) (g a)) ?_
  refine hq.mul (get_share (d := fun z : Index n => d z.1)
    (p := fun z => ((x z.1).F.get z.2).2) (i := fun z => i z.1) (g := fun z => g z.1)
    (h.pull Sigma.fst he).src (Estimate.get_second hp)
    (hi.pull Sigma.fst he) (hg.pull Sigma.fst he) ?_)
  intro z
  obtain ⟨j,hj,_⟩ := smallTrail.routed ((x z.1).valid _ (List.get_mem _ z.2)).2
  exact ⟨j,hj⟩

set_option maxHeartbeats 650000 in
theorem Input.shift (h : Input e d x B t)
    (hi : N e fun a => (i a).val) (hg : N e fun a => (g a).val) :
    Q e fun a => (x a).shift (t a) (i a) (g a) := by
  have hs : Q e fun a => exchangeScale (d a) (t a) :=
    (Q.const 1).div (((Q.const 4).mul (Estimate.congestion_read h.src).rat).mul
      (h.time.rat.add (Q.const 1)))
  exact ((Q.const (1/2)).mul (h.main hi hg)).add (hs.mul (h.extra hi hg))

set_option maxHeartbeats 650000 in
theorem Input.used (h : Input e d x B t) (hg : N e fun a => (g a).val) :
    Q e fun a => (x a).used (t a) (g a) := by
  let n := fun a => (d a).I.n
  have he := ask_outer e n
  have hh := h.pull Sigma.fst he
  exact Q.sum h.src.agents (fun a i => (x a).shift (t a) i (g a))
    (hh.shift (i := fun z : Index n => z.2) (g := fun z => g z.1)
      (ask_inner e n) (hg.pull Sigma.fst he))

set_option maxHeartbeats 650000 in
theorem Input.fraction (h : Input e d x B t)
    (hi : N e fun a => (i a).val) (hg : N e fun a => (g a).val) :
    Q e fun a => (x a).fraction (B a) (t a) (i a) (g a) := by
  have hr : Q e fun a => (x a).raw (t a) (i a) (g a) :=
    (h.shift hi hg).add ((h.src.matched hi hg).choose
      ((Q.const 1).sub (h.used hg)) (Q.const 0))
  have he := (h.switches hi).and (h.src.large hi hg)
  have hb := Release.assigned (I := fun a => (d a).I) (M := B)
    (i := i) (g := g) h.src.agents h.old hi hg
  exact (he.choose (Q.const 0) hr).add
    (hb.choose (h.time.rat.div (h.time.rat.add (Q.const 1))) (Q.const 0))

set_option maxHeartbeats 650000 in
theorem Input.matrix (h : Input e d x B t) :
    W e fun a => sharesBits (d a).I ((x a).fraction (B a) (t a)) := by
  let n := fun a => (d a).I.n
  let m := fun z : Index n => (d z.1).I.m
  have h₁ := h.pull Sigma.fst (ask_outer e n)
  have he := ask_outer (ask e n) m
  have h₂ := h₁.pull Sigma.fst he
  refine W.table h.src.agents
    (fun a i => tab fun g => ratBits ((x a).fraction (B a) (t a) i g)) ?_
  refine W.table (n := m) h₁.src.goods
    (fun z g => ratBits ((x z.1).fraction (B z.1) (t z.1) z.2 g)) ?_
  exact h₂.fraction (i := fun z : Index m => z.1.2) (g := fun z => z.2)
    ((ask_inner e n).pull Sigma.fst he) (ask_inner _ m)

end SantaClaus.BatchWords
