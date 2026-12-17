import SantaClaus.Algorithm.Submodular.PathWords
import SantaClaus.Algorithm.Submodular.Subtree
import SantaClaus.Algorithm.EstimateWords
import SantaClaus.Algorithm.CoinSchedule
import Algorithms.SC.Unary
import SantaClaus.Algorithm.TrailRead

/-! Machine-readable subtree load and charge at each numbered history. -/
noncomputable section
open scoped Classical
namespace SantaClaus.Submodular

def subtreeWord {s : SMExchangeInput} {t : SMFlow s} (D : PathData t) : Word :=
  tab fun i =>
    let u := (ExchangeTree.Layout.numbering s.projection s.projection.h).symm i
    tab fun g : Good s => pack [ratBits (U D u.val g), ratBits (W D u.val g)]

private theorem subtree_eq_of_values {s : SMExchangeInput} {f g : FlowHistory s → ℚ}
    (same : ∀ w, w.length ≤ s.projection.h → f w = g w)
    (u : FlowHistory s) (d : ℕ) (dep : u.length + d ≤ s.projection.h) :
    ExchangeTree.subtree f u d = ExchangeTree.subtree g u d := by
  induction d generalizing u with
  | zero => exact same u (by omega)
  | succ d ih =>
    simp only [ExchangeTree.subtree]
    rw [same u (by omega)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => ih (i :: u) (by simp only [List.length_cons]; omega)

private theorem suffix_has_child {s : SMExchangeInput} {u v : FlowHistory s}
    (hs : u <:+ v) (different : u ≠ v) : ∃ i : Agent s, i :: u <:+ v := by
  obtain ⟨head,hv⟩ := List.suffix_iff_exists_append_eq.mp hs
  have nonempty : head ≠ [] := by
    intro eq
    exact different (by simpa [eq] using hv)
  refine ⟨head.getLast nonempty, List.suffix_iff_exists_append_eq.mpr ⟨head.dropLast,?_⟩⟩
  calc
    head.dropLast ++ head.getLast nonempty :: u = (head.dropLast ++ [head.getLast nonempty]) ++ u :=
      by simp only [List.append_assoc, List.singleton_append]
    _ = head ++ u := by rw [List.dropLast_concat_getLast nonempty]
    _ = v := hv

private theorem subtree_singleton {s : SMExchangeInput} (u v : FlowHistory s) (d : ℕ)
    (lengthBound : v.length ≤ u.length+d) (value : ℚ) :
    ExchangeTree.subtree (fun w => if w = v then value else 0) u d =
      if u <:+ v then value else 0 := by
  induction d generalizing u with
  | zero =>
    have h : u = v ↔ u <:+ v := by
      refine ⟨fun eq => eq ▸ List.suffix_rfl, fun hv => ?_⟩
      rw [List.suffix_iff_eq_drop, show v.length-u.length = 0 by omega, List.drop_zero] at hv
      exact hv
    simp only [ExchangeTree.subtree, h]
  | succ d ih =>
    simp only [ExchangeTree.subtree]
    simp_rw [fun i : Agent s => ih (i :: u) (by simp only [List.length_cons]; omega)]
    by_cases eq : u = v
    · subst v
      simp [before_branch (s := s.projection)]
    · by_cases hs : u <:+ v
      · obtain ⟨i,hi⟩ := suffix_has_child hs eq
        rw [ite_eq_right eq, zero_add, ite_eq_left hs,
          Finset.sum_eq_single_of_mem i (Finset.mem_univ _), ite_eq_left hi]
        intro j _ hj
        exact ite_eq_right fun he => hj (suffix_branch (s := s.projection) he hi)
      · have hn (i : Agent s) : ¬ i :: u <:+ v :=
          fun hc => hs ((List.suffix_cons i u).trans hc)
        simp [eq, hs, hn]

private theorem number_injective (s : ExchangeInput) : Function.Injective (ExchangeTree.Layout.number s) := by
  intro u v eq
  let h := max u.length v.length
  let a : ExchangeTree.Layout.Prefix s h := ⟨u, le_max_left _ _⟩
  let b : ExchangeTree.Layout.Prefix s h := ⟨v, le_max_right _ _⟩
  suffices a = b by exact congrArg Subtype.val this
  apply (ExchangeTree.Layout.numbering s h).injective
  apply Fin.ext
  rw [ExchangeTree.Layout.numbering_val, ExchangeTree.Layout.numbering_val]
  exact eq

section
open ExchangeTree.Writer Complexity
variable {α : Type} {e : α → Word} {s : α → SMExchangeInput}

private theorem read_history_drop {v : ∀ a, FlowHistory (s a)} {k : α → ℕ}
    (hs : ExchangeTree.Writer.Source e (fun a => (s a).projection))
    (hv : N e (fun a => ExchangeTree.Layout.number (s a).projection (v a)))
    (hk : N e k) :
    N e (fun a => ExchangeTree.Layout.number (s a).projection ((v a).drop (k a))) := by
  obtain ⟨n, hnf, hn⟩ := hs.agents
  obtain ⟨base, hf, he⟩ := hv
  obtain ⟨count, hc, hk⟩ := hk
  let parent (word : Word) (code : ℕ) := (code-1) / n word
  let seq (word : Word) (j : ℕ) := (parent word)^[j] (base word)
  have hfp : UnaryFn (fun w => seq w (count w)) := by
    refine unary_iteration seq (fun w _ code => parent w code) hc hf hf ?_ ?_ ?_
    · intro j code src _ hcode hsrc
      exact (hcode.sub (UnaryFn.const 1)).div (hnf.comp hsrc)
    · intro w i _
      exact Function.iterate_succ_apply' (parent w) i (base w)
    · intro w i _
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        change (parent w)^[i+1] (base w) ≤ base w
        rw [Function.iterate_succ_apply']
        refine (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans ?_)
        exact ih (by omega)
  refine ⟨_,hfp,fun a => ?_⟩
  have tail_number (u : FlowHistory (s a)) :
      parent (e a) (ExchangeTree.Layout.number (s a).projection u) =
        ExchangeTree.Layout.number (s a).projection u.tail := by
    unfold parent
    rw [hn]
    cases u with
    | nil => simp [ExchangeTree.Layout.number]
    | cons i u =>
      simp only [ExchangeTree.Layout.number, Nat.add_sub_cancel, List.tail_cons]
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt i.isLt),
        Nat.div_eq_of_lt i.isLt, zero_add]
  have represent (j : ℕ) :
      seq (e a) j = ExchangeTree.Layout.number (s a).projection ((v a).drop j) := by
    induction j with
    | zero => simpa [seq] using he a
    | succ j ih =>
      change (parent (e a))^[j+1] (base (e a)) = _
      rw [Function.iterate_succ_apply']
      change parent (e a) (seq (e a) j) = _
      rw [ih, tail_number, List.tail_drop]
  rw [hk]
  exact represent (k a)

end


section LocalAmounts
open ExchangeTree.Writer

variable {α : Type} {e : α → Word} {s : α → SMExchangeInput}
  {p : ∀ a, LocalPath (s a)} {g : ∀ a, Good (s a)}

set_option maxHeartbeats 800000 in
private theorem read_path_marks (hs : ExchangeTree.Writer.Source e (fun a => (s a).projection))
    (entry : ExchangeTree.Writer.W e (fun a => localPathWord (p a)))
    (hg : N e (fun a => (g a).val)) :
    (P e (fun a => g a ∈ (p a).trail.2)) ∧ P e (fun a => (p a).freeEnd (g a)) := by
  let trail (a : α) := (p a).trail
  let n (a : α) := (trail a).2.length
  have ht : ExchangeTree.Writer.W e (fun a => trailBits (s a).projection (trail a)) :=
    (entry.field (N.const 0)).congr fun a => by rw [localPathWord, fieldAt_pack _ _ (by simp)]; rfl
  have hn : N e n := BatchWords.path_length ht
  constructor
  · have he := ask_outer e n
    have hs' : ExchangeTree.Writer.Source (ask e n) (fun b => (s b.1).projection) :=
      ExchangeTree.Writer.W.pull hs Sigma.fst he
    have read := BatchWords.get_good (p := fun b : Index n => trail b.1) hs' (ht.pull Sigma.fst he)
      (fun b => b.2) (ask_inner e n)
    have item : P (ask e n) (fun b => (trail b.1).2.get b.2 = g b.1) :=
      (read.eq (hg.pull Sigma.fst he)).congr fun b => Fin.val_inj
    exact (ExchangeTree.RouteWords.test hn (fun a j => (trail a).2.get j = g a) item).congr
      fun _ => List.mem_iff_get.symm
  · have nonempty (a : α) : (trail a).2 ≠ [] := by
      intro he
      have hfirst := (p a).first_eq
      change (trail a).2.head? = some (p a).first at hfirst
      simp [he] at hfirst
    let lastIndex (a : α) : Fin (n a) :=
      ⟨n a - 1, Nat.sub_lt (List.length_pos_iff.mpr (nonempty a)) (by decide)⟩
    let last (a : α) := (trail a).2.get (lastIndex a)
    have getlast (a : α) : ((p a).trail.2).getLast? = some (last a) := by
      change (trail a).2.getLast? = some (last a)
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (lastIndex a).isLt]
      rfl
    have hlast : N e (fun a => (last a).val) := BatchWords.get_good hs ht lastIndex (hn.sub (N.const 1))
    have free : P e (fun a => (s a).projection.M (g a) = none) :=
      ((hs.owner hg).eq (N.const 0)).congr fun a => by
        cases (s a).projection.M (g a) <;> simp
    exact ((hlast.eq hg).and free).congr fun a => by
      simp [LocalPath.freeEnd, getlast, Fin.val_inj]

set_option maxHeartbeats 800000 in
private theorem read_local_amounts {t : ∀ a, SMFlow (s a)} {D : ∀ a, PathData (t a)}
    {u : ∀ a, FlowHistory (s a)}
    (hs : ExchangeTree.Writer.Source e (fun a => (s a).projection))
    (paths : ExchangeTree.Writer.W e (fun a => pack (((D a).paths (u a)).map localPathWord)))
    (hg : N e (fun a => (g a).val)) :
    Q e (fun a => localLoad (D a) (u a) (g a)) ∧ Q e (fun a => localCharge (D a) (u a) (g a)) := by
  let l (a : α) := (D a).paths (u a)
  let n (a : α) := (l a).length
  let E := ask e n
  let item (b : Index n) := (l b.1).get b.2
  have he := ask_outer e n
  have source : ExchangeTree.Writer.Source E (fun b => (s b.1).projection) :=
    ExchangeTree.Writer.W.pull hs Sigma.fst he
  have data : ExchangeTree.Writer.W E (fun b => localPathWord (item b)) :=
    BatchWords.atIndex (l := fun b : Index n => l b.1) (code := fun _ => localPathWord)
      (paths.pull Sigma.fst he) (fun b => b.2) (ask_inner e n)
  have marks : (P E (fun b => g b.1 ∈ (item b).trail.2)) ∧ P E (fun b => (item b).freeEnd (g b.1)) :=
    @read_path_marks (Index n) E (fun b => s b.1) item (fun b => g b.1) source data
      (hg.pull Sigma.fst he)
  have mass : Q E (fun b => (item b).mass) :=
    (data.field (N.const 2)).congr fun b => by rw [localPathWord, fieldAt_pack _ _ (by simp)]; rfl
  have budget : Q E (fun b => (item b).budget) :=
    (data.field (N.const 3)).congr fun b => by rw [localPathWord, fieldAt_pack _ _ (by simp)]; rfl
  have visited : Q E (fun b => if g b.1 ∈ (item b).trail.2 then (item b).mass else 0) :=
    marks.1.choose mass (Q.const 0)
  have charged : Q E (fun b => if (item b).freeEnd (g b.1) then (item b).mass * (item b).budget else 0) :=
    marks.2.choose (mass.mul budget) (Q.const 0)
  exact ⟨BatchWords.sum (l := l) (code := fun _ => localPathWord) paths
      (fun a p => if g a ∈ p.trail.2 then p.mass else 0) visited,
    BatchWords.sum (l := l) (code := fun _ => localPathWord) paths
      (fun a p => if p.freeEnd (g a) then p.mass * p.budget else 0) charged⟩

end LocalAmounts


private theorem subtree_suffix_sum {s : SMExchangeInput} (u : FlowNode s) (f : FlowHistory s → ℚ) :
    ExchangeTree.subtree f u.val (s.projection.h - u.val.length) =
      ∑ j : Fin (ExchangeTree.Layout.count s.projection.I.n s.projection.h),
        if u.val <:+ ((ExchangeTree.Layout.numbering s.projection s.projection.h).symm j).val then
          f ((ExchangeTree.Layout.numbering s.projection s.projection.h).symm j).val else 0 := by
  let index := ExchangeTree.Layout.numbering s.projection s.projection.h
  let v := index.symm
  let one (j : Fin (ExchangeTree.Layout.count s.projection.I.n s.projection.h)) (w : FlowHistory s) :=
    if w = (v j).val then f (v j).val else 0
  have values (w : FlowHistory s) (hw : w.length ≤ s.projection.h) :
      f w = ∑ j, one j w := by
    let j := index ⟨w,hw⟩
    have e : v j = ⟨w,hw⟩ := index.symm_apply_apply _
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [one,e]
    · intro k _ hk
      apply ite_eq_right
      intro eq
      exact hk (v.injective ((Subtype.ext eq.symm).trans e.symm))
  have depth : u.val.length + (s.projection.h - u.val.length) = s.projection.h :=
    Nat.add_sub_of_le u.property
  rw [subtree_eq_of_values values u.val _ depth.le, ExchangeTree.subtree_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact subtree_singleton u.val (v j).val _
    ((v j).property.trans depth.ge) (f (v j).val)

section
open ExchangeTree.Writer ExchangeTree.RouteWords
variable {α : Type} {e : α → Word} {s : α → SMExchangeInput}
    {u v : ∀ a, FlowNode (s a)}

set_option maxHeartbeats 1200000 in
private theorem read_history_suffix (hs : ExchangeTree.Writer.Source e (fun a => (s a).projection))
    (hu : N e (fun a => ExchangeTree.Layout.number (s a).projection (u a).val))
    (hv : N e (fun a => ExchangeTree.Layout.number (s a).projection (v a).val)) :
    P e (fun a => (u a).val <:+ (v a).val) := by
  let steps (a : α) := (s a).projection.h+1
  let enc := ask e steps
  have steps_read : N e steps := (Estimate.depth_read hs).add (N.const 1)
  have input := ask_outer e steps
  have hs' : ExchangeTree.Writer.Source enc (fun b => (s b.1).projection) :=
    ExchangeTree.Writer.W.pull hs Sigma.fst input
  have drops : N enc (fun b =>
      ExchangeTree.Layout.number (s b.1).projection ((v b.1).val.drop b.2.val)) :=
    read_history_drop (α := Index steps) (e := enc) (s := fun b => s b.1)
      (v := fun b => (v b.1).val) hs' (hv.pull Sigma.fst input) (ask_inner e steps)
  have same := drops.eq (hu.pull Sigma.fst input)
  refine (test (n := steps) steps_read (fun a j => ExchangeTree.Layout.number (s a).projection
    ((v a).val.drop j.val) = ExchangeTree.Layout.number (s a).projection (u a).val) same).congr fun a => ?_
  constructor
  · rintro ⟨j,hj⟩
    rw [← number_injective (s a).projection hj]
    exact List.drop_suffix _ _
  · intro suf
    let j : Fin (steps a) := ⟨(v a).val.length - (u a).val.length, by
      change (v a).val.length - (u a).val.length < (s a).projection.h + 1
      have hv := (v a).property
      omega⟩
    exact ⟨j, congrArg (ExchangeTree.Layout.number (s a).projection)
      (List.suffix_iff_eq_drop.mp suf).symm⟩

end


set_option maxHeartbeats 1200000 in
open ExchangeTree.Writer in
private theorem read_subtree_amounts {α : Type} {e : α → Word} {s : α → SMExchangeInput}
    {x : ∀ a, Layout.Point (s a)} {D : ∀ a, PathData (Layout.readFlow (s a) (x a))}
    {u : ∀ a, FlowNode (s a)} {g : ∀ a, Good (s a)}
    (hs : ExchangeTree.Writer.Source e (fun a => (s a).projection))
    (hx : ExchangeTree.Writer.W e (fun a => Oracle.pointWord (x a)))
    (paths : ExchangeTree.Writer.W e (fun a => normalizedPathWord (D a)))
    (hu : N e (fun a => ExchangeTree.Layout.number (s a).projection (u a).val))
    (hg : N e (fun a => (g a).val)) :
    Q e (fun a => U (D a) (u a).val (g a)) ∧ Q e (fun a => W (D a) (u a).val (g a)) := by
  let n (a : α) := ExchangeTree.Layout.count (s a).projection.I.n (s a).projection.h
  let scan := ask e n
  let v (z : Index n) : FlowNode (s z.1) :=
    (ExchangeTree.Layout.numbering (s z.1).projection (s z.1).projection.h).symm z.2
  let t (a : α) := Layout.readFlow (s a) (x a)
  have outer := ask_outer e n
  have source : ExchangeTree.Writer.Source scan (fun z => (s z.1).projection) :=
    ExchangeTree.Writer.W.pull hs Sigma.fst outer
  have number : N scan (fun z => ExchangeTree.Layout.number (s z.1).projection (v z).val) :=
    (ask_inner e n).congr fun z => by
      rw [← ExchangeTree.Layout.numbering_val (s z.1).projection (s z.1).projection.h]
      exact congrArg Fin.val ((ExchangeTree.Layout.numbering (s z.1).projection
        (s z.1).projection.h).apply_symm_apply z.2).symm
  have suffix : P scan (fun z => (u z.1).val <:+ (v z).val) :=
    read_history_suffix (α := Index n) (e := scan) (s := fun z => s z.1)
      (u := fun z => u z.1) (v := v) source (hu.pull Sigma.fst outer) number
  have localPaths : ExchangeTree.Writer.W scan (fun z => pack
      (((D z.1).paths (v z).val).map localPathWord)) :=
    ((paths.pull Sigma.fst outer).field (ask_inner e n)).congr fun z => fieldAt_tab _ z.2
  obtain ⟨load, charge⟩ := read_local_amounts (α := Index n) (e := scan) (s := fun z => s z.1)
    (t := fun z => t z.1) (D := fun z => D z.1) (u := fun z => (v z).val) (g := fun z => g z.1)
    source localPaths (hg.pull Sigma.fst outer)
  have massAll : Q scan (fun z => ((t z.1).flow (v z).val).mass) :=
    read_path_mass (α := Index n) (e := scan) (s := fun z => s z.1) (x := fun z => x z.1)
      (u := v) source (hx.pull Sigma.fst outer) number
  have massHere : Q e (fun a => ((t a).flow (u a).val).mass) := read_path_mass hs hx hu
  let fx (a : α) (w : FlowHistory (s a)) := ((t a).flow w).mass * localLoad (D a) w (g a)
  let fy (a : α) (w : FlowHistory (s a)) := ((t a).flow w).mass * localCharge (D a) w (g a)
  let vl (a : α) (j : Fin (n a)) := if (u a).val <:+ (v ⟨a,j⟩).val then fx a (v ⟨a,j⟩).val else 0
  let vc (a : α) (j : Fin (n a)) := if (u a).val <:+ (v ⟨a,j⟩).val then fy a (v ⟨a,j⟩).val else 0
  have loadTerm : Q scan (fun z => vl z.1 z.2) := suffix.choose (massAll.mul load) (Q.const 0)
  have chargeTerm : Q scan (fun z => vc z.1 z.2) := suffix.choose (massAll.mul charge) (Q.const 0)
  have loadSum : Q e (fun a => ∑ j : Fin (n a), vl a j) := Q.sum hs.count vl loadTerm
  have chargeSum : Q e (fun a => ∑ j : Fin (n a), vc a j) := Q.sum hs.count vc chargeTerm
  refine ⟨(loadSum.div massHere).congr ?_, (chargeSum.div massHere).congr ?_⟩
  · intro a
    change (∑ j, vl a j) / ((t a).flow (u a).val).mass =
      ExchangeTree.subtree (fx a) (u a).val ((s a).projection.h-(u a).val.length) / ((t a).flow (u a).val).mass
    exact congrArg (fun q : ℚ => q / ((t a).flow (u a).val).mass)
      (subtree_suffix_sum (u a) (fx a)).symm
  · intro a
    change (∑ j, vc a j) / ((t a).flow (u a).val).mass =
      ExchangeTree.subtree (fy a) (u a).val ((s a).projection.h-(u a).val.length) / ((t a).flow (u a).val).mass
    exact congrArg (fun q : ℚ => q / ((t a).flow (u a).val).mass)
      (subtree_suffix_sum (u a) (fy a)).symm


set_option maxHeartbeats 1600000 in
open ExchangeTree.Writer in
theorem read_subtree_words {α : Type} {e : α → Word} {s : α → SMExchangeInput}
    {x : ∀ a, Layout.Point (s a)} {D : ∀ a, PathData (Layout.readFlow (s a) (x a))}
    (hs : ExchangeTree.Writer.Source e (fun a => (s a).projection))
    (hx : ExchangeTree.Writer.W e (fun a => Oracle.pointWord (x a)))
    (paths : ExchangeTree.Writer.W e (fun a => normalizedPathWord (D a))) :
    ExchangeTree.Writer.W e (fun a => subtreeWord (D a)) := by
  let n (a : α) := ExchangeTree.Layout.count (s a).projection.I.n (s a).projection.h
  let outer := ask e n
  let u (b : Index n) : FlowNode (s b.1) :=
    (ExchangeTree.Layout.numbering (s b.1).projection (s b.1).projection.h).symm b.2
  let m (b : Index n) := (s b.1).projection.I.m
  let inner := ask outer m
  let base (b : Index m) : α := b.1.1
  let node (b : Index m) : FlowNode (s (base b)) := u b.1
  let good (b : Index m) : Good (s (base b)) := b.2
  have hOuter := ask_outer e n
  have hSourceOuter : ExchangeTree.Writer.Source outer (fun b => (s b.1).projection) :=
    ExchangeTree.Writer.W.pull hs Sigma.fst hOuter
  have hInner := ask_outer outer m
  have baseWord : ExchangeTree.Writer.W inner (fun b => e (base b)) := hOuter.pull Sigma.fst hInner
  have source : ExchangeTree.Writer.Source inner (fun b => (s (base b)).projection) :=
    ExchangeTree.Writer.W.pull hs base baseWord
  have nodeNumber : N inner (fun b => ExchangeTree.Layout.number
      (s (base b)).projection (node b).val) :=
    ((ask_inner e n).pull Sigma.fst hInner).congr fun b => by
      rw [← ExchangeTree.Layout.numbering_val (s (base b)).projection (s (base b)).projection.h]
      exact congrArg Fin.val ((ExchangeTree.Layout.numbering (s (base b)).projection
        (s (base b)).projection.h).apply_symm_apply b.1.2).symm
  have amounts := read_subtree_amounts (α := Index m) (e := inner) (s := fun b => s (base b))
    (x := fun b => x (base b)) (D := fun b => D (base b)) (u := node) (g := good)
    source (hx.pull base baseWord) (paths.pull base baseWord) nodeNumber (ask_inner outer m)
  have packed : ExchangeTree.Writer.W inner (fun b =>
      pack [ratBits (U (D (base b)) (node b).val (good b)),
        ratBits (W (D (base b)) (node b).val (good b))]) := amounts.1.pair amounts.2
  unfold subtreeWord
  exact ExchangeTree.Writer.W.table hs.count _
    (ExchangeTree.Writer.W.table hSourceOuter.goods _ packed)

end SantaClaus.Submodular
