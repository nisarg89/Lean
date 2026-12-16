import SantaClaus.Algorithm.MixedOptional
import SantaClaus.Algorithm.TrialWords
import SantaClaus.Algorithm.ReleaseWords
import SantaClaus.Appendix.SlotRuntime

/-! Choose the first outcome with the largest optional count. The count
on the best outcome is at least its exact mean over the sorted slots. -/
noncomputable section
namespace SantaClaus
open ExchangeTree ExchangeTree.Writer
open scoped Classical

variable {α : Type} {e : α → Word} {I : α → Inst}

theorem optional_count_read {A : ∀ a, Alloc (I a)} {R : ∀ a, Finset (Fin (I a).n)}
    (he : W e fun a => encode (I a)) (ha : W e fun a => out (I a) (A a))
    (hr : W e fun a => setBitsSC (R a)) :
    N e fun a => optionalCount (I a) (R a) (A a) := by
  let n := fun a => (I a).n
  let m := fun z : Index n => (I z.1).m
  let b := ask e n
  have outer := ask_outer e n
  have inner := ask_inner e n
  have q := ask_outer b m
  have hb : P b (fun z => z.2 ∈ R z.1) := by
    refine (((hr.pull Sigma.fst outer).field inner).bit).congr fun z => ?_
    rw [setBitsSC,fieldAt_tab]
    simp
  have hy := Release.assigned (I := fun z : Index m => I z.1.1)
    (i := fun z => z.1.2) (g := fun z => z.2)
    (((TrialWords.agents he).pull Sigma.fst outer).pull Sigma.fst q)
    ((ha.pull Sigma.fst outer).pull Sigma.fst q) (inner.pull Sigma.fst q) (ask_inner b m)
  have hc := Augment.card_read ((TrialWords.goods he).pull Sigma.fst outer)
    (fun z => Finset.univ.filter fun g => A z.1 g = some z.2)
    (hy.congr fun _ => by simp only [Finset.mem_filter,Finset.mem_univ,true_and])
  exact N.sum (TrialWords.agents he)
    (fun a i => if i ∈ R a then slotCount (I a) (A a) i else 0) (hb.selectNat hc (N.const 0))

theorem support_read {p : ∀ a, Mix (I a)} (hp : W e fun a => mixBits (I a) (p a)) :
    N e (fun a => (p a).length) ∧
    W (ask e (fun a => (p a).length))
      (fun z => out (I z.1) ((p z.1).get z.2).2) := by
  let tape := fun a => (p a).map fun t => pack [ratBits t.1, out (I a) t.2]
  let n := fun a => (p a).length
  have h : W e (fun a => pack (tape a)) := hp
  refine ⟨(W.size h).congr fun a => List.length_map _,?_⟩
  have r := h.pull Sigma.fst (ask_outer e n)
  refine ((r.field (ask_inner e n)).field (N.const 1)).congr fun z => ?_
  have hz : z.2.val < (tape z.1).length := by simp [tape,n]
  rw [fieldAt_pack _ _ hz]
  simp only [tape,List.getElem_map,List.get_eq_getElem]
  rw [fieldAt_pack _ _ (by simp)]
  rfl

theorem optional_slots {s : α → SlotInput} {R : ∀ a, Finset (Fin (s a).I.n)}
    (hpos : ∀ a, 0 < (s a).T) (hs : W e fun a => SlotWords.source (s a))
    (hr : W e fun a => setBitsSC (R a)) :
    ∃ A : ∀ a, Alloc (s a).I, W e (fun a => out (s a).I (A a)) ∧
      ∀ a, ∃ p : Mix (s a).I, MixedOutcomes (s a) p ∧ (∃ z, (z,A a) ∈ p) ∧
        ∀ u ∈ p, optionalCount (s a).I (R a) u.2 ≤ optionalCount (s a).I (R a) (A a) := by
  obtain ⟨f,hf,hf'⟩ := SlotWords.rounded_fp
  choose p hp hd _hm he hw using fun a => hf' (s a)
  have hfp : W e (fun a => mixBits (s a).I (p a)) := by
    have h : W (fun x : Word => x) f := ⟨f,hf,fun _ => rfl⟩
    exact (h.pull (fun a => SlotWords.source (s a)) hs).congr hp
  have hi : W e (fun a => encode (s a).I) := by
    refine (hs.field (N.const 0)).congr fun a => ?_
    rw [SlotWords.source,fieldAt_pack _ _ (by simp)]
    rfl
  have hn (a) : 0 < (p a).length := by
    apply List.length_pos_iff.mpr
    intro hz
    have hx := (hd a).2
    simp [hz] at hx
  obtain ⟨hl,ho⟩ := support_read (I := fun a => (s a).I) (p := p) hfp
  let n := fun a => (p a).length
  let alloc (a) (j : Fin (n a)) := ((p a).get j).2
  have r := ask_outer e n
  have hcount := optional_count_read (I := fun z : Index n => (s z.1).I)
    (A := fun z => alloc z.1 z.2) (R := fun z => R z.1)
    (hi.pull Sigma.fst r) ho (hr.pull Sigma.fst r)
  obtain ⟨j,hj,hmax⟩ := TrialWords.maximum hl hn
    (fun a k => (optionalCount (s a).I (R a) (alloc a k) : ℚ)) hcount.rat
  have hout := ho.pull (fun a => ⟨a,j a⟩) (RoundCode.ask_code (n := n) id (W.self e) j hj)
  refine ⟨fun a => alloc a (j a),hout,fun a =>
    ⟨p a,⟨hpos a,hd a,he a,hw a⟩,⟨((p a).get (j a)).1,List.get_mem (p a) (j a)⟩,?_⟩⟩
  intro u hu
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hu
  exact_mod_cast hmax a k

end SantaClaus
