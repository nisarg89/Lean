import SantaClaus.Algorithm.TrailIndex
import SantaClaus.Algorithm.EstimateWords
import SantaClaus.Algorithm.CycleReaders

/-! Sum rational entries of an encoded list and read a single transfer
from its first agent and preceding owners. -/
noncomputable section
namespace SantaClaus.BatchWords
open ExchangeTree ExchangeTree.Writer
open scoped Classical

variable {α β : Type} {e : α → Word} {b : β → Word} {d : α → ExchangeInput}
    {Y : α → Type} {l : ∀ a, List (Y a)} {code : ∀ a, Y a → Word}
    {i j : ∀ a, Agent (d a)} {g : ∀ a, Good (d a)} {p : ∀ a, TrailSC (d a)}
    {B : ∀ a, Alloc (d a).I} {t : α → ℕ}

theorem size (h : W e fun a => pack ((l a).map (code a))) :
    N e fun a => (l a).length := by
  exact h.size.congr fun a => List.length_map _

theorem atIndex (h : W e fun a => pack ((l a).map (code a)))
    (k : ∀ a, Fin (l a).length) (hk : N e fun a => (k a).val) :
    W e fun a => code a ((l a).get (k a)) := by
  refine (h.field hk).congr fun a => ?_
  rw [fieldAt_pack _ _ (by simp)]
  simp

theorem sum (h : W e fun a => pack ((l a).map (code a))) (v : ∀ a, Y a → ℚ)
    (hv : Q (ask e (fun a => (l a).length)) fun z => v z.1 ((l z.1).get z.2)) :
    Q e fun a => ((l a).map (v a)).sum := by
  have hm (a : α) : ∑ i : Fin (l a).length, v a ((l a).get i) = ((l a).map (v a)).sum := by
    have hh := List.sum_ofFn (f := v a ∘ (l a).get)
    rw [←List.map_ofFn,List.ofFn_get] at hh
    exact hh.symm
  exact (Q.sum (size (l := l) (code := code) h) (fun a k => v a ((l a).get k)) hv).congr hm

theorem path_length (h : W e fun a => trailBits (d a) (p a)) :
    N e fun a => (p a).2.length := by
  unfold trailBits at h
  exact size (l := fun a => (p a).2) (code := fun _ g => natBits g.val) (Estimate.get_second h)

theorem get_good (hs : Writer.Source e d) (h : W e fun a => trailBits (d a) (p a))
    (k : ∀ a, Fin (p a).2.length) (hk : N e fun a => (k a).val) :
    N e fun a => ((p a).2.get (k a)).val := by
  unfold trailBits at h
  have hw := atIndex (l := fun a => (p a).2) (code := fun _ g => natBits g.val)
    (Estimate.get_second h) k hk
  exact (hw.decode hs.goods).congr fun a => cappedNat_bits ((p a).2.get (k a)).isLt.le

theorem get_label (hs : Writer.Source e d) (h : W e fun a => trailBits (d a) (p a))
    (k : ∀ a, Fin (p a).2.length) (hk : N e fun a => (k a).val) :
    N e fun a => preceding (d a) (p a).1 (p a).2 (k a) := by
  have hg := get_good (p := p) hs h (fun a => previous (k a)) (hk.sub (N.const 1))
  have hp := hs.owner (g := fun a => (p a).2.get (previous (k a))) hg
  unfold trailBits at h
  have hi : N e fun a => (p a).1.val :=
    ((Estimate.get_first h).decode hs.agents).congr fun a => cappedNat_bits (p a).1.isLt.le
  exact (hk.eq (N.const 0)).selectNat (hi.add (N.const 1)) hp

set_option maxHeartbeats 850000 in
theorem get_share (hs : Writer.Source e d) (h : W e fun a => trailBits (d a) (p a))
    (hi : N e fun a => (i a).val) (hg : N e fun a => (g a).val)
    (ha : ∀ a, ∃ j, routed (d a) (p a).1 (p a).2 j) :
    Q e fun a => trailShares (d a) (p a).1 (p a).2 (i a) (g a) := by
  let n := fun a => (p a).2.length
  have he := ask_outer e n
  have hs' : Writer.Source (ask e n) (fun z => d z.1) := W.pull hs Sigma.fst he
  have hp := h.pull Sigma.fst he
  have hu := get_label (p := fun z : Index n => p z.1) hs' hp (fun z => z.2) (ask_inner e n)
  have hv := get_good (p := fun z : Index n => p z.1) hs' hp (fun z => z.2) (ask_inner e n)
  have h₁ := hu.eq ((hi.add (N.const 1)).pull Sigma.fst he)
  have h₂ := hv.eq (hg.pull Sigma.fst he)
  have hq : Q (ask e n) (fun z => stepShare (d z.1) (p z.1).1 (p z.1).2
      (i z.1) (g z.1) z.2) := by
    refine ((h₁.and h₂).choose (Q.const 1) (Q.const 0)).congr fun z => ?_
    simp only [stepShare,Fin.val_inj]
  refine (Q.sum (n := n) (path_length (p := p) h)
    (fun a => stepShare (d a) (p a).1 (p a).2 (i a) (g a)) hq).congr fun a => ?_
  obtain ⟨j,hj⟩ := ha a
  exact (hj.shares _ _).symm

end SantaClaus.BatchWords
