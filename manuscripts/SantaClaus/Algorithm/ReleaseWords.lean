import SantaClaus.Algorithm.Release
import SantaClaus.Algorithm.AugmentWords
import SantaClaus.Algorithm.ForestWords

/-! Allocation and uncovered-set updates on padded round queries. -/
noncomputable section
namespace SantaClaus.Release
open Augment ExchangeTree ExchangeTree.Writer
open scoped Classical

variable {α : Type} {e : α → Word} {d : α → ExchangeInput}
  {B A : ∀ a, Alloc (d a).I}

variable {I : α → Inst} {M S : ∀ a, Alloc (I a)}
  {i : ∀ a, Fin (I a).n} {g : ∀ a, Fin (I a).m}

theorem label (hn : N e fun a => (I a).n) (hm : W e fun a => out (I a) (M a))
    (hg : N e fun a => (g a).val) :
    N e fun a => (M a (g a)).elim 0 fun i => i.val + 1 := by
  refine ((hm.field hg).decode hn).congr fun a => ?_
  rw [out,fieldAt_tab]
  apply cappedNat_bits
  cases M a (g a) with
  | none => exact Nat.zero_le _
  | some i => exact i.isLt

theorem assigned (hn : N e fun a => (I a).n) (hm : W e fun a => out (I a) (M a))
    (hi : N e fun a => (i a).val) (hg : N e fun a => (g a).val) :
    P e fun a => M a (g a) = some (i a) := by
  refine ((label hn hm hg).eq (hi.add (N.const 1))).congr fun a => ?_
  cases M a (g a) <;> simp [Fin.val_inj]

theorem occupied (hn : N e fun a => (I a).n) (hm : W e fun a => out (I a) (M a))
    (hg : N e fun a => (g a).val) :
    P e fun a => M a (g a) ≠ none := by
  refine ((label hn hm hg).eq (N.const 0)).not.congr fun a => ?_
  cases M a (g a) <;> simp

theorem holds (hn : N e fun a => (I a).n) (hm : N e fun a => (I a).m)
    (hx : W e fun a => out (I a) (M a)) (hi : N e fun a => (i a).val) :
    P e fun a => i a ∈ Owners (M a) := by
  let m := fun a => (I a).m
  have r := ask_outer e m
  have h := assigned (I := fun z : Index m => I z.1) (M := fun z => M z.1)
    (i := fun z => i z.1) (g := fun z => z.2)
    (hn.pull Sigma.fst r) (hx.pull Sigma.fst r) (hi.pull Sigma.fst r) (ask_inner e m)
  exact (RouteWords.test hm (fun a g => M a g = some (i a)) h).congr
    fun _ => (Augment.mem _ _).symm

theorem pack_read (hn : N e fun a => (I a).n) (hm : N e fun a => (I a).m)
    (hx : W e fun a => out (I a) (M a)) (hy : W e fun a => out (I a) (S a)) :
    W e fun a => pack [out (I a) (M a),out (I a) (S a),
      setBitsSC ((Owners (M a) ∪ Owners (S a))ᶜ)] := by
  let n := fun a => (I a).n
  have r := ask_outer e n
  have u := hn.pull Sigma.fst r
  have v := hm.pull Sigma.fst r
  have h := holds (I := fun z : Index n => I z.1) (i := fun z => z.2) u v
    (hx.pull Sigma.fst r) (ask_inner e n)
  have k := holds (I := fun z : Index n => I z.1) (i := fun z => z.2) u v
    (hy.pull Sigma.fst r) (ask_inner e n)
  have p : P (ask e n) (fun z => z.2 ∈ (Owners (M z.1) ∪ Owners (S z.1))ᶜ) :=
    (h.or k).not.congr fun _ => by rw [Finset.mem_compl,Finset.mem_union]
  have hr := W.table hn (fun a i => [decide (i ∈ (Owners (M a) ∪ Owners (S a))ᶜ)])
    (ForestWords.boolean p)
  exact ForestWords.append (ForestWords.framed hx) (hy.pair hr)

theorem drop_read (hn : N e fun a => (I a).n) (hm : N e fun a => (I a).m)
    (hx : W e fun a => out (I a) (M a)) (hy : W e fun a => out (I a) (S a))
    (hi : N e fun a => (i a).val) : P e fun a => i a ∈ drop (S a) (M a) := by
  let m := fun a => (I a).m
  have r := ask_outer e m
  have u := hn.pull Sigma.fst r
  have hx' := occupied (I := fun z : Index m => I z.1) (g := fun z => z.2) u
    (hx.pull Sigma.fst r) (ask_inner e m)
  have hy' := assigned (I := fun z : Index m => I z.1)
    (i := fun z => i z.1) (g := fun z => z.2) u (hy.pull Sigma.fst r)
    (hi.pull Sigma.fst r) (ask_inner e m)
  have ctrl := card_read hm (fun a => lost (S a) (M a) (i a))
    ((hy'.and hx').congr fun _ => by simp only [lost,Finset.mem_filter,Finset.mem_univ,true_and])
  exact (ctrl.lt (N.const 2)).not.congr fun _ => by simp only [drop,Finset.mem_filter,Finset.mem_univ,true_and,not_lt]

theorem rest_read (hn : N e fun a => (I a).n) (hm : N e fun a => (I a).m)
    (hx : W e fun a => out (I a) (M a)) (hy : W e fun a => out (I a) (S a)) :
    W e fun a => out (I a) (rest (S a) (M a)) := by
  let m := fun a => (I a).m
  let b := ask e m
  let n := fun z : Index m => (I z.1).n
  have r := ask_outer e m
  have r' := ask_outer b n
  have u := hn.pull Sigma.fst r
  have v := hm.pull Sigma.fst r
  have h := hx.pull Sigma.fst r
  have k := hy.pull Sigma.fst r
  have x := occupied (I := fun z : Index m => I z.1) (g := fun z => z.2) u h (ask_inner e m)
  have y := assigned (I := fun z : Index n => I z.1.1)
    (i := fun z => z.2) (g := fun z => z.1.2)
    (u.pull Sigma.fst r') (k.pull Sigma.fst r') (ask_inner b n)
    ((ask_inner e m).pull Sigma.fst r')
  have z := drop_read (I := fun z : Index n => I z.1.1) (i := fun z => z.2)
    (u.pull Sigma.fst r') (v.pull Sigma.fst r') (h.pull Sigma.fst r')
    (k.pull Sigma.fst r') (ask_inner b n)
  have keep := RouteWords.test u (fun a i =>
    S a.1 a.2 = some i ∧ i ∈ drop (S a.1) (M a.1)) (y.and z)
  have read := ForestWords.choice (x.or keep) (N.const 0).bits (k.field (ask_inner e m))
  refine W.table hm (fun a g => natBits
    ((rest (S a) (M a) g).elim 0 fun i => i.val + 1)) ?_
  refine read.congr fun a => ?_
  rw [out,fieldAt_tab]
  by_cases ha : M a.1 a.2 = none
  · cases hb : S a.1 a.2 with
    | none => simp [rest,ha,hb]
    | some i =>
      by_cases hd : i ∈ drop (S a.1) (M a.1) <;> simp [rest,ha,hb,hd]
  · simp [rest,ha]


theorem update_read (hs : Writer.Source e d)
    (hb : W e fun a => out (d a).I (B a))
    (ha : W e fun a => out (d a).I (A a)) (ok : ∀ a, Success (d a) (A a)) :
    W e fun a => Round.bits (augmented (B a) (ok a)) (rest (B a) (A a)) := by
  exact pack_read (I := fun a => (d a).I) hs.agents hs.goods ha
    (rest_read hs.agents hs.goods ha hb)

theorem finish_read (hs : Writer.Source e d) (hb : W e fun a => out (d a).I (B a)) :
    W e fun a => out (d a).I (Round.join (d a) (B a)) := by
  let m := fun a => (d a).I.m
  have r := ask_outer e m
  have s : Writer.Source (ask e m) (fun z => d z.1) := W.pull hs Sigma.fst r
  have h := (s.owner (g := fun z => z.2) (ask_inner e m))
  have b := (hb.pull Sigma.fst r).field (ask_inner e m)
  have f := ForestWords.choice (h.eq (N.const 0)) b h.bits
  refine W.table hs.goods (fun a g => natBits
    ((Round.join (d a) (B a) g).elim 0 fun i => i.val + 1)) ?_
  refine f.congr fun z => ?_
  rw [out,fieldAt_tab,Round.join]
  cases (d z.1).M z.2 <;> simp


end SantaClaus.Release
