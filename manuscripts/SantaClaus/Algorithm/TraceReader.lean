import SantaClaus.Algorithm.TraceCursor
import SantaClaus.Algorithm.ForestWords
import SantaClaus.Algorithm.WalkLoop

/-! Locate the unique positive exit or next good in a rounded root flow. -/
noncomputable section
namespace SantaClaus.RoundCode
open ExchangeTree ExchangeTree.Writer ExchangeTree.RouteWords
open Complexity
open scoped Classical

variable {α β : Type} {e : α → Word} {t : β → Word} {d : α → ExchangeInput}
    {T : Tree} {L : Routes} {D : α → ℤ} {x : ∀ a, RootEdge (d a) → ℤ}
    {r : ∀ a, RootEdge (d a)}

variable {f : ∀ a, RootEdge (d a) → ℚ} {i j : ∀ a, Agent (d a)}
    {g : ∀ a, Good (d a)} {gs : ∀ a, List (Good (d a))} {k : α → ℕ}

structure Integral (e : α → Word) (d : α → ExchangeInput) (f : ∀ a, RootEdge (d a) → ℚ) :
    Prop where
  src : Writer.Source e d
  code : W e fun a => edgeWord (f a)
  ok : ∀ a, ∃ t, Feasible t ∧ RoundedRoot t (f a)

theorem Integral.pull (h : Integral e d f) (l : β → α) (hl : W t fun b => e (l b)) :
    Integral t (fun b => d (l b)) (fun b => f (l b)) := by
  exact ⟨W.pull h.src l hl, h.code.pull l hl, fun b => h.ok _⟩

theorem Integral.value (h : Integral e d f) (hr : N e fun a => arcRank _ (r a)) :
    Q e fun a => f a (r a) := by
  exact (h.code.field hr).congr fun z => edgeWord_get (f z) (r z)

theorem Integral.stop (h : Integral e d f) (hi : N e fun a => (i a).val) :
    P e fun a => f a (rootExit _ (i a)) = 1 := by
  have n := h.src.agents
  have m := h.src.goods
  exact ForestWords.qeq (h.value (r := fun z => rootExit _ (i z))
    (n.add ((n.mul m).add (m.add hi)))) 1

theorem Integral.head (h : Integral e d f) (hi : N e fun a => (i a).val)
    (hg : ∀ a, rootVisitWeight (f a) (i a) (g a) = 1) :
    N e fun a => (g a).val := by
  let n := fun a => (d a).I.m
  have hq := ask_outer e n
  have h₁ := h.pull Sigma.fst hq
  have hr := h₁.src.agents.add ((ask_inner e n).add (h₁.src.goods.mul (hi.pull Sigma.fst hq)))
  have hp := ForestWords.qeq (h₁.value (r := fun z : Index n => .inr (.inl (i z.1,z.2))) hr) 1
  refine N.first h.src.goods (fun a b => rootVisitWeight (f a) (i a) b = 1) hp g hg ?_
  intro z b hb
  obtain ⟨_,ht,r⟩ := h.ok z
  exact le_of_eq (congrArg Fin.val ((r.forced ht (hg z)).2 b hb).symm)

theorem Integral.nil (h : Integral e d f) (a : ∀ z, follows (f z) (i z) (gs z) (j z)) :
    ∀ z, f z (rootExit _ (i z)) = 1 ↔ gs z = [] := by
  intro z
  obtain ⟨_,ht,r⟩ := h.ok z
  have ha := a z
  cases hb : gs z with
  | nil =>
    rw [hb] at ha
    exact iff_of_true ha.2 rfl
  | cons y ys =>
    rw [hb] at ha
    exact iff_of_false (r.forced ht ha.1).1 (List.cons_ne_nil _ _)

set_option maxHeartbeats 900000 in
theorem Integral.step (h : Integral e d f) (a : ∀ z, follows (f z) (i z) (gs z) (j z))
    (hw : W e fun z => trailCode (d z) (i z) (gs z) (k z)) :
    W e fun z => trailCode (d z) (i z) (gs z) (k z + 1) := by
  let u := fun z => trailOwner (d z) (i z) (gs z) (k z)
  let v := fun z => (gs z).drop (k z)
  let w := fun z => pack (((gs z).take (k z)).map fun g => natBits g.val)
  have ha (z : α) : follows (f z) (u z) (v z) (j z) := (a z).again (k z)
  change W e (fun z => pack [natBits (u z).val,w z]) at hw
  have hu : N e fun z => (u z).val :=
    ((Estimate.get_first hw).decode h.src.agents).congr fun z => cappedNat_bits (u z).isLt.le
  have test : P e fun z => v z = [] := (h.stop (i := u) hu).congr (h.nil (gs := v) (i := u) (j := j) ha)
  refine Estimate.word_cases test ?_ ?_
  · exact (hw.pull Subtype.val (W.self (fun b : {z // v z = []} => e b.1))).congr fun b => by
      have hb : (gs b.1).drop (k b.1) = [] := b.2
      simp only [trailCode,trailBits,trailOwner_next,trail_take_next,hb,
        List.take_nil,List.append_nil,u,w]
  · let B := {z : α // v z ≠ []}
    have hb (b : B) : ∃ y ys, v b.1 = y :: ys := List.exists_cons_of_ne_nil b.2
    choose y ys hy using hb
    have hh (b : B) : follows (f b.1) (u b.1) (y b :: ys b) (j b.1) := hy b ▸ ha b.1
    have he := W.self (fun b : B => e b.1)
    have h' := h.pull Subtype.val he
    have hg := h'.head (g := y) (i := fun b => u b.1) (hu.pull Subtype.val he) (fun b => (hh b).1)
    have hg' := (h'.src.owner (g := y) hg).sub (N.const 1)
    have hw' := (Estimate.get_second hw).pull Subtype.val he
    refine (hg'.bits.pair (ForestWords.append hw' (ForestWords.framed hg.bits))).congr fun b => ?_
    obtain ⟨l,hl,_⟩ := (hh b).2
    have hd : (gs b.1).drop (k b.1) = y b :: ys b := hy b
    simp only [trailCode,trailBits,trailOwner_next,trail_take_next,hd,hl,w,Option.elim,
      Option.getD_some,Nat.add_sub_cancel,List.take_succ_cons,List.take_zero,List.map_append,
      pack,List.flatMap_append,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
      List.append_nil]

end SantaClaus.RoundCode
