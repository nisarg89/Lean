import SantaClaus.Algorithm.Augment
import SantaClaus.Algorithm.Matching
import SantaClaus.Algorithm.RouteWords

/-! Check the returned permutation even when the support is infeasible. -/
noncomputable section
namespace SantaClaus.Augment
open ExchangeTree ExchangeTree.Writer
open scoped Classical

variable {α : Type} {e : α → Word} {d : α → ExchangeInput}

theorem all_read {n : α → ℕ} (hn : N e n) (p : ∀ a, Fin (n a) → Prop)
    (hp : P (ask e n) fun z => p z.1 z.2) : P e fun a => ∀ j, p a j := by
  exact (RouteWords.test hn (fun a j => ¬ p a j) hp.not).not.congr fun a => by simp

theorem card_read {n : α → ℕ} (hn : N e n) (t : ∀ a, Finset (Fin (n a)))
    (hp : P (ask e n) fun z => z.2 ∈ t z.1) : N e fun a => (t a).card := by
  exact (hn.sum (fun a i => if i ∈ t a then 1 else 0) hp.indicator).congr fun a => by simp

theorem owner_read (hs : Writer.Source e d) {i : ∀ a, Agent (d a)}
    (hi : N e fun a => (i a).val) : P e fun a => i a ∈ Owners (d a).M := by
  let m := fun a => (d a).I.m
  have ht : Writer.Source (ask e m) (fun z => d z.1) := W.pull hs Sigma.fst (ask_outer e m)
  exact (RouteWords.test hs.goods (fun a g => (d a).M g = some (i a))
    (ht.matched (i := fun z => i z.1) (g := fun z => z.2)
      (hi.pull Sigma.fst (ask_outer e m)) (ask_inner e m))).congr fun _ => (mem _ _).symm

theorem target_read (hs : Writer.Source e d) : N e fun a => target (d a) := by
  let n := fun a => (d a).I.n
  have ht : Writer.Source (ask e n) (fun z => d z.1) := W.pull hs Sigma.fst (ask_outer e n)
  have b := card_read hs.agents (fun a => Owners (d a).M)
    (owner_read ht (i := fun z => z.2) (ask_inner e n))
  have r := card_read hs.agents (fun a => (d a).R)
    (ht.root (i := fun z => z.2) (ask_inner e n))
  exact b.add ((r.add (N.const 1)).div (N.const 2))

theorem width_read (hs : Writer.Source e d) : N e fun a => width (d a) := by
  exact hs.goods.add (hs.agents.sub (target_read hs))

theorem edge_read (hs : Writer.Source e d) {u v : α → ℕ} (hu : N e u) (hv : N e v) :
    P e fun a => edge (d a) (u a) (v a) := by
  let m := fun a => (d a).I.m
  let n := fun a => (d a).I.n
  have t : Writer.Source (ask e m) (fun z => d z.1) := W.pull hs Sigma.fst (ask_outer e m)
  have r : Writer.Source (ask e n) (fun z => d z.1) := W.pull hs Sigma.fst (ask_outer e n)
  have hov := t.owner (g := fun z => z.2) (ask_inner e m)
  have h0 : P (ask e m) (fun z => (d z.1).M z.2 = none) := by
    refine (hov.eq (N.const 0)).congr fun z => ?_
    cases (d z.1).M z.2 <;> simp
  have vb := hv.pull Sigma.fst (ask_outer e m)
  have hleft := (hu.pull Sigma.fst (ask_outer e m)).eq (ask_inner e m)
  have hright := (hv.pull Sigma.fst (ask_outer e n)).eq (ask_inner e n)
  let k := fun z : Index m => n z.1
  let b := ask e m
  have s : Writer.Source (ask b k) (fun z => d z.1.1) := W.pull t Sigma.fst (ask_outer b k)
  have ho := owner_read s (i := fun z => z.2) (ask_inner b k)
  have hr := s.root (i := fun z => z.2) (ask_inner b k)
  have hl := s.large (i := fun z => z.2) (g := fun z => z.1.2)
    (ask_inner b k) ((ask_inner e m).pull Sigma.fst (ask_outer b k))
  have hreal : P b (fun z => ∃ i : Agent (d z.1), v z.1 = i.val ∧
      i ∈ Owners (d z.1).M ∪ (d z.1).R ∧ 1 / loss (d z.1) ≤ (d z.1).I.v i z.2) := by
    refine RouteWords.test t.agents _ ?_
    exact ((vb.pull Sigma.fst (ask_outer b k)).eq (ask_inner b k)).and
      (((ho.or hr).congr fun _ => Finset.mem_union.symm).and hl)
  have hfree := ((vb.lt t.agents).not.congr fun _ => not_lt).and h0
  have hsur := hright.and (owner_read r (i := fun z => z.2) (ask_inner e n)).not
  unfold edge
  apply P.or
  · exact RouteWords.test hs.goods _ (hleft.and (hreal.or hfree))
  · exact ((hu.lt hs.goods).not.congr fun _ => not_lt).and (RouteWords.test hs.agents _ hsur)

def request (s : ExchangeInput) : Word :=
  pack [natBits (width s), tab fun i => tab fun j => ratBits (matrix s i j)]

theorem request_read (hs : Writer.Source e d) : W e fun a => request (d a) := by
  let n := fun a => width (d a)
  let k := fun z : Index n => n z.1
  let b := ask e n
  have t : Writer.Source b (fun z => d z.1) := W.pull hs Sigma.fst (ask_outer e n)
  have s : Writer.Source (ask b k) (fun z => d z.1.1) := W.pull t Sigma.fst (ask_outer b k)
  have he := edge_read s ((ask_inner e n).pull Sigma.fst (ask_outer b k)) (ask_inner b k)
  exact (width_read hs).bits.pair (W.table (width_read hs)
    (fun a i => tab fun j => ratBits (matrix (d a) i j))
    (W.table (width_read t) (fun z j => ratBits (matrix (d z.1) z.2 j))
      (he.choose (Q.const 1) (Q.const 0))))

def proposal (s : ExchangeInput) (w : Word) (u : Fin (width s)) : ℕ :=
  cappedNat (fieldAt w u.val) (width s)

theorem accept_read (hs : Writer.Source e d) {w : α → Word} (hw : W e w) :
    P e fun a => accept (d a) (proposal (d a) (w a)) := by
  let n := fun a => width (d a)
  let k := fun z : Index n => n z.1
  let b := ask e n
  have t : Writer.Source b (fun z => d z.1) := W.pull hs Sigma.fst (ask_outer e n)
  have r := hw.pull Sigma.fst (ask_outer e n)
  have x := (r.field (ask_inner e n)).decode (width_read t)
  have y := ((r.pull Sigma.fst (ask_outer b k)).field (ask_inner b k)).decode
    ((width_read t).pull Sigma.fst (ask_outer b k))
  have he := ((x.pull Sigma.fst (ask_outer b k)).eq y).not.or
    (((ask_inner e n).pull Sigma.fst (ask_outer b k)).eq (ask_inner b k))
  have hi := all_read (width_read t)
    (fun z j => proposal (d z.1) (w z.1) z.2 = proposal (d z.1) (w z.1) j → z.2.val = j.val)
    (he.congr fun _ => by tauto)
  have hk := target_read hs
  refine ((hs.agents.lt hk).not.congr fun _ => not_lt).and
    (((hs.goods.lt hk).not.congr fun _ => not_lt).and ?_)
  exact all_read (width_read hs) _ ((x.lt (width_read t)).and
    ((edge_read t (ask_inner e n) x).and hi))

theorem decode_read (hs : Writer.Source e d) {w : α → Word} (hw : W e w) :
    W e fun a => out (d a).I (decode (d a) (proposal (d a) (w a))) := by
  let m := fun a => (d a).I.m
  have t : Writer.Source (ask e m) (fun z => d z.1) := W.pull hs Sigma.fst (ask_outer e m)
  have r := hw.pull Sigma.fst (ask_outer e m)
  have x := (r.field (ask_inner e m)).decode (width_read t)
  have n := (x.add (N.const 1)).mul (x.lt t.agents).indicator
  refine W.table hs.goods (fun a g =>
    natBits (((decode (d a) (proposal (d a) (w a))) g).elim 0 fun i => i.val + 1)) ?_
  refine n.bits.congr fun z => ?_
  simp only [decode,proposal,Fin.val_castAdd]
  split <;> rename_i hx <;> simp [hx]


theorem solve (hs : Writer.Source e d) :
    ∃ (ok : α → Prop) (A : ∀ a, Alloc (d a).I),
      P e ok ∧ W e (fun a => out (d a).I (A a)) ∧
      (∀ a, ok a → Success (d a) (A a)) ∧
      (∀ a, (∃ Y, Free (d a) Y) → ok a) := by
  obtain ⟨run,hr,hgood⟩ := perfectMatching_fp
  let w := fun a => run (request (d a))
  have hw : W e w := W.pull (show W (fun x : Word => x) run from ⟨run,hr,fun _ => rfl⟩) (fun a => request (d a)) (request_read hs)
  refine ⟨_,_,accept_read hs hw,decode_read hs hw,fun _ ha => sound ha,?_⟩
  rintro a ⟨Y,hY⟩
  obtain ⟨A,hA⟩ := witness hY
  obtain ⟨σ,hσ,hout⟩ := hgood _ (matrix (d a)) (complete hA)
  have hf : proposal (d a) (w a) = fun u => (σ u).val := by
    funext u
    change run (request (d a)) = _ at hout
    unfold proposal w
    rw [hout,fieldAt_tab,cappedNat_bits (σ u).isLt.le]
  rw [hf]
  exact valid hA hσ


end SantaClaus.Augment
