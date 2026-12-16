import SantaClaus.Algorithm.TraceReader

/-! Iterate the trail scanner once per good and pack all selected trails. -/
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

variable {s : ExchangeInput}

def trailLimit (s : ExchangeInput) :=
  2*s.I.n + 2*PermutationLoop.rowBound s.I.m s.I.m + 2

theorem trailLimit_bound (i : Agent s) (gs : List (Good s)) (k : ℕ)
    (h : gs.length ≤ s.I.m) : (trailCode s i gs k).length ≤ trailLimit s := by
  have hb (n : ℕ) : (natBits n).length ≤ n :=
    (Nat.size_eq_bits_len n).le.trans (Nat.size_le.mpr Nat.lt_two_pow_self)
  let l := gs.take k
  have hn := (hb (trailOwner s i gs k).val).trans (trailOwner s i gs k).isLt.le
  have hm : (pack (l.map fun g => natBits g.val)).length ≤ PermutationLoop.rowBound s.I.m s.I.m := by
    have hu := PermutationLoop.tab_bound (b := s.I.m)
      (fun j => natBits (l.get j).val) (fun j => (hb _).trans (l.get j).isLt.le)
    have he : (List.ofFn (fun j => natBits (l.get j).val)) = l.map (fun g => natBits g.val) := by
      change List.ofFn ((fun g : Good s => natBits g.val) ∘ l.get) = _
      rw [← List.map_ofFn (f := l.get) (g := fun g => natBits g.val),List.ofFn_get]
    rw [tab,he] at hu
    exact hu.trans (Nat.mul_le_mul_right _ ((List.length_take_le' k gs).trans h))
  change (pack [natBits (trailOwner s i gs k).val,
    pack (l.map fun g => natBits g.val)]).length ≤ _
  generalize pack (l.map fun g => natBits g.val) = w at *
  simp only [trailLimit,pack,List.flatMap_cons,List.flatMap_nil,frame,List.length_append,
    List.length_replicate,List.length_cons,List.length_nil]
  omega

set_option maxHeartbeats 720000 in
theorem Integral.path (h : Integral e d f) (hi : N e fun a => (i a).val)
    (a : ∀ z, follows (f z) (i z) (gs z) (j z)) :
    W e fun z => trailBits (d z) (i z,gs z) := by
  let m := fun z => (d z).I.m
  let v := fun z k => trailCode (d z) (i z) (gs z) k
  have hn := h.src.agents
  have hm := h.src.goods
  have hcap : N e fun z => trailLimit (d z) :=
    ((N.const 2).mul hn).add ((N.const 2).mul
      (hm.mul (((N.const 2).mul hm).add (N.const 1)))) |>.add (N.const 2)
  have hl (z : α) : (gs z).length ≤ m z := by
    obtain ⟨_,ht,r⟩ := h.ok z
    exact (a z).length r ht
  have hall : W e fun z => v z (m z) := by
    refine Estimate.loop v hm hcap ?_ ?_ (fun z k _ => trailLimit_bound _ _ _ (hl z))
    · exact (hi.bits.pair (ForestWords.empty e)).congr fun z => by
        simp [v,trailCode,trailBits,trailOwner_zero,pack]
    · let enc := fun z : α × ℕ => pair (e z.1) (v z.1 z.2)
      have he : W enc (fun z => e z.1) :=
        ⟨_,Cobham.fstBlock_mem_FP,fun _ => pairFst_pair _ _⟩
      have hw : W enc (fun z => v z.1 z.2) :=
        ⟨_,Cobham.sndBlock_mem_FP,fun _ => pairSnd_pair _ _⟩
      have hp := h.pull (fun z : α × ℕ => z.1) he
      with_reducible
        exact Integral.step (α := α × ℕ) (e := enc) (d := fun z => d z.1)
          (f := fun z => f z.1) (i := fun z => i z.1) (gs := fun z => gs z.1)
          (j := fun z => j z.1) (k := fun z => z.2) hp (fun z => a z.1) hw
  refine (hi.bits.pair (hall.field (N.const 1))).congr fun z => ?_
  unfold v trailCode trailBits
  rw [fieldAt_pack _ _ (by simp)]
  simp only [List.getElem_cons_succ,List.getElem_cons_zero,List.take_of_length_le (hl z)]

set_option maxHeartbeats 720000 in
theorem Integral.item (h : Integral e d f) (hi : N e fun a => (i a).val) :
    W e fun z => if f z (.inl (i z)) = 1 then
      frame (trailBits (d z) (i z,orderedPath (f z) (i z))) else [] := by
  have test := ForestWords.qeq (h.value (r := fun z => .inl (i z)) hi) 1
  refine Estimate.word_cases test ?_ ?_
  · let B := {z : α // f z (.inl (i z)) = 1}
    have hh (b : B) : ∃ j, follows (f b.1) (i b.1) (orderedPath (f b.1) (i b.1)) j := by
      obtain ⟨_,ht,r⟩ := h.ok b.1
      obtain ⟨j,hj,_⟩ := r.read_ordered ht
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b.2⟩)
      exact ⟨j,hj⟩
    choose j hj using hh
    have he := W.self (fun b : B => e b.1)
    have hw := Integral.path (α := B) (e := fun b => e b.1) (d := fun b => d b.1)
      (f := fun b => f b.1) (i := fun b => i b.1) (j := j)
      (gs := fun b => orderedPath (f b.1) (i b.1)) (h.pull Subtype.val he) (hi.pull Subtype.val he) hj
    exact (ForestWords.framed hw).congr fun b => (ite_eq_left b.2).symm
  · exact (ForestWords.empty _).congr fun b => (ite_eq_right b.2).symm

theorem pack_selected (f : RootEdge s → ℚ) :
    (List.ofFn (fun i : Agent s => if f (.inl i) = 1 then
      frame (trailBits s (i,orderedPath f i)) else [])).flatten =
    pack ((tracePaths f).map (trailBits s)) := by
  let v := fun i : Agent s => if f (.inl i) = 1 then
    frame (trailBits s (i,orderedPath f i)) else []
  have h (l : List (Agent s)) :
      (l.map v).flatten =
      pack (((l.filter fun i => decide (f (.inl i) = 1)).map fun i =>
        (i,orderedPath f i)).map (trailBits s)) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons,List.flatten_cons,ih]
      by_cases hi : f (.inl i) = 1 <;> simp [hi,v,pack]
  simpa only [List.map_ofFn,Function.comp_def,v,tracePaths,startList] using
    h (List.ofFn (fun i : Agent s => i))

set_option maxHeartbeats 720000 in
theorem Integral.trails (h : Integral e d f) :
    W e fun z => pack ((tracePaths (f z)).map (trailBits (d z))) := by
  let n := fun a => (d a).I.n
  have hw := h.pull Sigma.fst (ask_outer e n)
  have hp := hw.item (i := fun z : Index n => z.2) (ask_inner e n)
  exact (ForestWords.gather h.src.agents (fun a i => if f a (.inl i) = 1 then
    frame (trailBits (d a) (i,orderedPath (f a) i)) else []) hp).congr fun z => pack_selected (f z)

set_option maxHeartbeats 720000 in
theorem Integral.ends (h : Integral e d f) :
    W e fun z => setBitsSC (ending (f z)) := by
  let n := fun a => (d a).I.n
  have hw := h.pull Sigma.fst (ask_outer e n)
  have hp := hw.stop (i := fun z : Index n => z.2) (ask_inner e n)
  refine W.table h.src.agents (fun a i => [decide (i ∈ ending (f a))]) ?_
  exact ForestWords.boolean (hp.congr fun z => by simp [ending])

end SantaClaus.RoundCode
