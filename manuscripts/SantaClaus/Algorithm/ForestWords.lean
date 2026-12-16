import SantaClaus.Algorithm.CoinWords
import SantaClaus.Algorithm.SelectionSize

/-! Serialize the selected forest in depth-first order. At pass k a row carries
the selected descendants within k edges of its starting occurrence. Reading
the depth-one rows in order yields the ordered list used by the recovery proof. -/
noncomputable section
namespace SantaClaus.ForestWords
open ExchangeTree ExchangeTree.Writer ExchangeTree.PathSplit ExchangeTree.RouteWords
open Estimate Complexity FairDivision.Optimization UniformLaxProgramFP
open scoped Classical

variable {α β : Type} {e : α → Word} {t : β → Word} {n k : α → ℕ}
    {s : ExchangeInput} {d : α → ExchangeInput}
    {u : ∀ a, History (d a)} {i : ∀ a, Agent (d a)} {g : ∀ a, Good (d a)}
    {T : Tree} {L : Routes} {p : ∀ a, Coins (d a)} {E : ∀ a, Finset (Agent (d a))}
    {M : ∀ a, List (History (d a))}

theorem append {x y : α → Word} (hx : W e x) (hy : W e y) :
    W e fun a => x a ++ y a := by
  obtain ⟨v,hv,ev⟩ := hx
  obtain ⟨w,hw,ew⟩ := hy
  exact ⟨_,Cobham.appendFn_mem_FP hv hw,fun a => by simp only [ev,ew]⟩

theorem framed {x : α → Word} (hx : W e x) : W e fun a => frame (x a) := by
  obtain ⟨v,hv,ev⟩ := hx
  exact ⟨_,frame_fp hv,fun a => by simp only [ev]⟩

theorem choice {x y : α → Word} {r : α → Prop} [DecidablePred r]
    (h : P e r) (hx : W e x) (hy : W e y) :
    W e fun a => if r a then x a else y a := by
  obtain ⟨u,hu,eu⟩ := h
  obtain ⟨v,hv,ev⟩ := hx
  obtain ⟨w,hw,ew⟩ := hy
  exact ⟨_,hu.ite_mem_FP hv hw,fun a => by simp only [eu,ev,ew]⟩

theorem empty (e : α → Word) : W e fun _ => [] := by
  exact ⟨_,constFn_mem_FP [],fun _ => rfl⟩

theorem gather (hn : N e n) (v : ∀ a, Fin (n a) → Word)
    (h : W (ask e n) fun z => v z.1 z.2) :
    W e fun a => (List.ofFn (v a)).flatten := by
  obtain ⟨r,hr,er⟩ := hn
  obtain ⟨u,hu,eu⟩ := h
  refine ⟨_,emit_fp hr hu,?_⟩
  intro a
  rw [emit,er,List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro j hj _
  have hlt : j < n a := by simpa using hj
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  exact eu ⟨a,⟨j,hlt⟩⟩

theorem pack_flatten {ι : Type} (l : List (List ι)) (f : ι → Word) :
    pack (l.flatten.map f) = (l.map fun y => pack (y.map f)).flatten := by
  unfold pack
  induction l with
  | nil => rfl
  | cons y l ih => simp only [List.flatten_cons,List.map_append,List.flatMap_append,
      List.map_cons,ih]

theorem emit_rows {ι γ : α → Type} {l : ∀ a, List (ι a)}
    (hn : N e fun a => (l a).length) (v : ∀ a, ι a → List (γ a)) (f : ∀ a, γ a → Word)
    (h : W (ask e (fun a => (l a).length))
      fun z => pack ((v z.1 ((l z.1).get z.2)).map (f z.1))) :
    W e fun a => pack (((l a).map (v a)).flatten.map (f a)) := by
  refine (gather hn (fun a j => pack ((v a ((l a).get j)).map (f a))) h).congr fun a => ?_
  rw [pack_flatten,List.map_map]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro j _ _
  simp only [List.getElem_ofFn,List.getElem_map,Function.comp_apply,List.get_eq_getElem]

theorem qeq {f : α → ℚ} (h : Q e f) (r : ℚ) : P e fun a => f a = r := by
  exact ((h.le (Q.const r)).and ((Q.const r).le h)).congr fun _ => le_antisymm_iff.symm

theorem boolean {r : α → Prop} [DecidablePred r] (h : P e r) :
    W e fun a => [decide (r a)] := by
  have ht : W e (fun _ => [true]) := ⟨_,constFn_mem_FP _,fun _ => rfl⟩
  have hf : W e (fun _ => [false]) := ⟨_,constFn_mem_FP _,fun _ => rfl⟩
  exact (choice h ht hf).congr fun a => by split <;> simp_all

def ids (l : List (History s)) := pack (l.map fun u => natBits (Layout.number s u))

theorem single_read (h : Node e d u) : W e fun a => ids (s := d a) [u a] := by
  exact (framed h.number.bits).congr fun _ => by simp [ids,pack]

theorem branches_read (hn : N e n) (b : ∀ a, Fin (n a) → List (History (d a)))
    (h : W (ask e n) fun z => ids (s := d z.1) (b z.1 z.2)) :
    W e fun a => ids (s := d a) (branches (b a)) := by
  refine (gather hn (fun a j => ids (s := d a) (b a j)) h).congr fun a => ?_
  unfold ids branches
  rw [pack_flatten, List.map_ofFn]
  rfl

theorem enabled_read {z : α → ℝ} (hz : P e fun a => z a = 1)
    (h : W e fun a => ids (s := d a) (M a)) :
    W e fun a => ids (s := d a) (enabled (z a) (M a)) := by
  exact (choice hz h (empty e)).congr fun a => by
    unfold enabled
    split <;> rfl

theorem subtree_depth (q : CoinPlan s) (v : History s) (r : ℕ)
    {z : History s} (hz : z ∈ subtreeNodes q v r) :
    v.length ≤ z.length ∧ z.length ≤ v.length+r := by
  induction r generalizing v with
  | zero =>
    obtain rfl : z = v := by simpa only [subtreeNodes,List.mem_singleton] using hz
    simp
  | succ r ih =>
    rw [subtreeNodes,List.mem_cons] at hz
    rcases hz with he|hz
    · simp [he]
    obtain ⟨j,hj⟩ := (mem_branches _ _).mp hz
    have hb := ih (j::v) (mem_enabled.mp hj).2
    simp only [List.length_cons] at hb
    omega

theorem forest_depth (x : Agent s → ℝ) (q : CoinPlan s) {z : History s}
    (hz : z ∈ forestNodes x q) : z ≠ [] ∧ z.length ≤ s.h := by
  obtain ⟨j,hj⟩ := (mem_branches _ _).mp hz
  have h := subtree_depth q [j] (s.h-1) (mem_enabled.mp hj).2
  simp only [List.length_cons,List.length_nil] at h
  have := s.depth.1
  exact ⟨List.ne_nil_of_length_pos h.1,by omega⟩

theorem number_lt (v : History s) (hv : v.length ≤ s.h) :
    Layout.number s v < Layout.count s.I.n s.h := by
  have h := (Layout.numbering s s.h ⟨v,hv⟩).isLt
  rw [Layout.numbering_val] at h
  exact h

def partialTree (q : Coins s) (r : ℕ) (v : History s) :=
  subtreeNodes (realCoins q) v (min r (s.h-v.length))

def table (q : Coins s) (r : ℕ) :=
  board (s := s) (fun v => ids (s := s) (partialTree q r v))

def tableCap (c : ℕ) := PermutationLoop.rowBound c (PermutationLoop.rowBound (2*c) c)

theorem table_bound (q : Coins s) (r : ℕ) :
    (table q r).length ≤ tableCap (Layout.count s.I.n s.h) := by
  let C := Layout.count s.I.n s.h
  unfold table board tableCap
  apply PermutationLoop.tab_bound
  intro j
  let v := history s j
  let m := min r (s.h-v.length)
  let l := subtreeNodes (realCoins q) v m
  have hv : v.length ≤ s.h := ((Layout.numbering _ _).symm j).2
  have hl : l.length ≤ 2*C := by
    have h₁ := subtree_length_bound (realCoins q) v m
    have h₂ := Layout.count_bound s.I.n m s.hn
    have h₃ : s.I.n^m ≤ C := (Nat.pow_le_pow_right (by have := s.hn; omega)
      (show m ≤ s.h by unfold m; omega)).trans (count_lower _ _)
    unfold l
    omega
  let f := fun u : History s => frame (natBits (Layout.number s u))
  have hh : (l.map f).flatten.length ≤ l.length * (2*C+1) := by
    apply emitted_length_bound
    intro z hz
    have hn := subtree_depth (realCoins q) v m hz
    have hnum : Layout.number s z < C := number_lt (s := s) z (by unfold m at hn; omega)
    have hlen : (natBits (Layout.number s z)).length ≤ C := by
      rw [natBits,Nat.size_eq_bits_len]
      exact Nat.size_le.mpr (hnum.trans Nat.lt_two_pow_self)
    simp only [f,frame,List.length_append,List.length_replicate,List.length_cons]
    omega
  change (ids (s := s) l).length ≤ PermutationLoop.rowBound (2*C) C
  rw [ids,pack,List.flatMap_map,List.flatMap_def]
  exact hh.trans (Nat.mul_le_mul_right _ hl)

theorem partial_step (q : Coins s) (r : ℕ) (v : History s) (hv : v.length < s.h) :
    partialTree q (r+1) v = v :: branches fun j =>
      enabled (realCoins q v j) (partialTree q r (j :: v)) := by
  have he : min (r+1) (s.h-v.length) = min r (s.h-(v.length+1))+1 := by omega
  simp only [partialTree,he,subtreeNodes,List.length_cons]

theorem depth_test (h : Node e d u) : P e fun a => (u a).length < (d a).h := by
  refine (h.root.or (internal_read h)).congr fun a => ?_
  by_cases he : u a = []
  · simp [he]; exact (d a).depth.1
  · simp [he]

theorem start (hs : Writer.Source e d) (hv : ∀ a, Valid (d a)) (p : ∀ a, Coins (d a)) :
    W e fun a => table (p a) 0 := by
  refine board_read hs hv (fun a v => ids (s := d a) (partialTree (p a) 0 v)) ?_
  intro β t r hr v h
  exact (single_read h).congr fun _ => by simp [partialTree,subtreeNodes]

theorem inside (h : Node e d u) (hh : ∀ a, (u a).length < (d a).h)
    (hk : W e fun a => table (p a) (k a)) (hp : W e fun a => coins (p a)) :
    W e fun a => ids (s := d a) (partialTree (p a) (k a+1) (u a)) := by
  let m := fun a => (d a).I.n
  let b := fun a j => enabled (realCoins (p a) (u a) j) (partialTree (p a) (k a) (j::u a))
  have he := ask_outer e m
  have hi := ask_inner e m
  have hu := h.pull Sigma.fst he
  have hj := child_node (i := fun z => z.2) hu (fun _ => hh _) hi
  have hc := board_get
    (b := fun z v => ids (s := d z.1) (partialTree (p z.1) (k z.1) v))
    (hk.pull Sigma.fst he) hj
  have hq := qeq (coin_get (i := fun z => z.2) (hp.pull Sigma.fst he) hu hi) 1
  have hx : P (ask e m) (fun z => realCoins (p z.1) (u z.1) z.2 = 1) :=
    hq.congr fun _ => by unfold realCoins; norm_cast
  have hb := branches_read h.src.agents b (enabled_read (d := fun z => d z.1)
    (M := fun z => partialTree (p z.1) (k z.1) (z.2 :: u z.1)) hx hc)
  refine (append (framed h.number.bits) hb).congr fun a => ?_
  rw [partial_step _ _ _ (hh a)]
  rfl

theorem step (h : Node e d u) (hk : W e fun a => table (p a) (k a))
    (hp : W e fun a => coins (p a)) :
    W e fun a => ids (s := d a) (partialTree (p a) (k a+1) (u a)) := by
  let r := fun a => (u a).length < (d a).h
  apply word_cases (depth_test h)
  · have he := W.self (fun z : {z // r z} => e z.1)
    exact inside (k := fun z : {z // r z} => k z.1)
      (h.pull Subtype.val he) (fun z => z.2) (hk.pull Subtype.val he) (hp.pull Subtype.val he)
  · have he := W.self (fun z : {z // ¬r z} => e z.1)
    refine (single_read (h.pull Subtype.val he)).congr fun z => ?_
    have hv : (d z.1).h - (u z.1).length = 0 := Nat.sub_eq_zero_of_le (le_of_not_gt z.2)
    simp [partialTree,hv,subtreeNodes]

theorem run (hs : Writer.Source e d) (hv : ∀ a, Valid (d a))
    (hp : W e fun a => coins (p a)) :
    W e fun a => table (p a) ((d a).h-1) := by
  let v := fun a r => table (p a) r
  let enc := fun z : α × ℕ => pair (e z.1) (v z.1 z.2)
  have he : W enc (fun z => e z.1) := ⟨_,Cobham.fstBlock_mem_FP,fun _ => pairFst_pair _ _⟩
  have hz : W enc (fun z => v z.1 z.2) := ⟨_,Cobham.sndBlock_mem_FP,fun _ => pairSnd_pair _ _⟩
  have hr {a b : α → ℕ} (ha : N e a) (hb : N e b) :
      N e fun z => PermutationLoop.rowBound (a z) (b z) :=
    ha.mul (((N.const 2).mul hb).add (N.const 1))
  have hc := hr hs.count (hr ((N.const 2).mul hs.count) hs.count)
  refine loop v ((depth_read hs).sub (N.const 1)) hc (start hs hv p) ?_
    (fun a j _ => table_bound (p a) j)
  refine board_read (d := fun z : α × ℕ => d z.1) (W.pull hs Prod.fst he) (fun _ => hv _)
    (fun z j => ids (s := d z.1) (partialTree (p z.1) (z.2+1) j)) ?_
  intro β t l hl u hu
  exact step (k := fun b => (l b).2) hu (hz.pull l hl) ((hp.pull Prod.fst he).pull l hl)

theorem read_forest (hs : Writer.Source e d) (hv : ∀ a, Valid (d a))
    (hE : W e fun a => setBitsSC (E a)) (hp : W e fun a => coins (p a)) :
    W e fun a => ids (s := d a) (forestNodes (endpointBit (E a)) (realCoins (p a))) := by
  let m := fun a => (d a).I.n
  have he := ask_outer e m
  have hi := ask_inner e m
  have ho : Node e d (fun _ => []) := ⟨hs,hv,fun _ => Nat.zero_le _,N.const 0⟩
  have hj := child_node (i := fun z => z.2) (ho.pull Sigma.fst he)
    (fun z => (d z.1).depth.1) hi
  have ht := run hs hv hp
  have hc := board_get
    (b := fun z v => ids (s := d z.1) (partialTree (p z.1) ((d z.1).h-1) v))
    (ht.pull Sigma.fst he) hj
  have hbit := ((hE.pull Sigma.fst he).field hi).bit
  have hx : P (ask e m) (fun z => endpointBit (E z.1) z.2 = 1) := by
    refine hbit.congr fun z => ?_
    simp only [setBitsSC,fieldAt_tab]
    simp [endpointBit]
  have h := enabled_read (d := fun z => d z.1)
    (M := fun z => partialTree (p z.1) ((d z.1).h-1) [z.2]) hx hc
  refine branches_read hs.agents (fun a j => enabled (endpointBit (E a) j)
    (subtreeNodes (realCoins (p a)) [j] ((d a).h-1))) ?_
  exact h.congr fun z => by simp [partialTree]

structure Forest (e : α → Word) (d : α → ExchangeInput)
    (M : ∀ a, List (History (d a))) : Prop where
  src : Writer.Source e d
  valid : ∀ a, Valid (d a)
  short : ∀ a v, v ∈ M a → v ≠ [] ∧ v.length ≤ (d a).h
  data : W e fun a => ids (s := d a) (M a)

theorem Forest.pull (h : Forest e d M) (l : β → α) (hl : W t fun b => e (l b)) :
    Forest t (fun b => d (l b)) (fun b => M (l b)) := by
  exact ⟨W.pull h.src l hl,fun _ => h.valid _,fun _ => h.short _,h.data.pull l hl⟩

theorem Forest.size (h : Forest e d M) : N e fun a => (M a).length := by
  exact (W.size (v := fun a => (M a).map (fun v => natBits (Layout.number (d a) v))) h.data).congr
    fun a => List.length_map _

theorem Forest.get (h : Forest e d M) (j : ∀ a, Fin (M a).length)
    (hj : N e fun a => (j a).val) :
    Node e d (fun a => (M a).get (j a)) ∧ ∀ a, (M a).get (j a) ≠ [] := by
  have hm (a : α) := h.short a _ ((M a).get_mem (j a))
  refine ⟨⟨h.src,h.valid,fun a => (hm a).2,?_⟩,fun a => (hm a).1⟩
  refine ((h.data.field hj).decode h.src.count).congr fun a => ?_
  rw [ids,fieldAt_pack _ _ (by simp),List.getElem_map]
  exact cappedNat_bits (number_lt (s := d a) _ (hm a).2).le

theorem start_read (hu : Node e d u) (hne : ∀ a, u a ≠ []) :
    N e fun a => (pathStart (d a) (u a)).val := by
  obtain ⟨j,hj,he⟩ := hu.label hne
  refine hj.congr fun a => ?_
  rw [he a]
  rfl

theorem Forest.chosen (h : Forest e d M) (hi : N e fun a => (i a).val) :
    P e fun a => i a ∈ chosenLabels (M a) := by
  let m := fun a => (M a).length
  have he := ask_outer e m
  obtain ⟨hu,hne⟩ := (h.pull Sigma.fst he).get (fun z => z.2) (ask_inner e m)
  have hp := (start_read hu hne).eq (hi.pull Sigma.fst he)
  refine (test h.size (fun a j => (pathStart (d a) ((M a).get j)).val = (i a).val)
    hp).congr fun a => ?_
  simp only [Fin.val_inj,chosenLabels,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,hj⟩
    have hm := (M a).get_mem j
    cases hz : (M a).get j with
    | nil => exact ((h.short a _ hm).1 hz).elim
    | cons b v =>
      rw [hz] at hm hj
      have hb : b = i a := hj
      exact ⟨v,hb ▸ hm⟩
  · rintro ⟨v,hv⟩
    obtain ⟨j,hj⟩ := List.get_of_mem hv
    exact ⟨j,by rw [hj]; rfl⟩

theorem Forest.labels (h : Forest e d M) : W e fun a => setBitsSC (chosenLabels (M a)) := by
  let m := fun a => (d a).I.n
  have hz := (h.pull Sigma.fst (ask_outer e m)).chosen (i := fun z => z.2) (ask_inner e m)
  exact W.table h.src.agents (fun a j => [decide (j ∈ chosenLabels (M a))]) (boolean hz)

theorem Forest.deleted (h : Forest e d M) (c : Certificate T L)
    (hg : N e fun a => (g a).val) :
    P e fun a => g a ∈ overloaded (T (d a)) (parts (L (d a))) (M a) := by
  let m := fun a => (M a).length
  have he := ask_outer e m
  obtain ⟨hu,hne⟩ := (h.pull Sigma.fst he).get (fun z => z.2) (ask_inner e m)
  have hl := hu.load (g := fun z : Index m => g z.1) c hne (hg.pull Sigma.fst he)
  have hw := Q.sum h.size
    (fun a j => ExchangeTree.d (T (d a)) (parts (L (d a))) ((M a).get j) (g a)) hl
  refine ((congestion_read h.src).rat.lt hw).congr fun a => ?_
  rw [← Rat.cast_lt (K := ℝ),Rat.cast_natCast,Rat.cast_sum]
  exact ⟨fun hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩,
    fun hz => (Finset.mem_filter.mp hz).2⟩

variable {σ : ∀ a, PathSplit.Cycle (d a)} {q : α → ℚ}

theorem child_read (hu : Node e d u) (c : Certificate T L)
    (hp : W e fun a => coins (p a)) (hi : N e fun a => (i a).val) :
    Q e fun a => childRate (T (d a)) (realCoins (p a)) (u a) (i a) := by
  have hx : P e (fun a => realCoins (p a) (u a) (i a) = 1) :=
    (qeq (coin_get (i := i) hp hu hi) 1).congr fun _ => by unfold realCoins; norm_cast
  exact hx.choose (hu.stop c hi).inv (Q.const 0)

theorem Forest.free_read (h : Forest e d M) (hu : Node e d u) (c : Certificate T L)
    (hg : N e fun a => (g a).val) :
    Q e fun a => freeRate (T (d a)) (overloaded (T (d a)) (parts (L (d a))) (M a))
      (u a) (g a) := by
  exact (h.deleted c hg).choose (Q.const 0) ((hu.flow c).1.inv.div (Q.const 4))

set_option maxHeartbeats 600000 in
theorem Forest.rate (h : Forest e d M) (hu : Node e d u) (c : Certificate T L)
    (hp : W e fun a => coins (p a)) (hσ : ReadCycle e d σ) :
    Q e fun a => pathRate (T (d a)) (realCoins (p a))
      (overloaded (T (d a)) (parts (L (d a))) (M a)) (u a) (σ a) := by
  let n := fun a => (d a).I.n
  let m := fun a => (d a).I.m
  have hn := ask_outer e n
  have hm := ask_outer e m
  have hi := ask_inner e n
  have hg := ask_inner e m
  have hj := child_read (i := fun z : Index n => z.2) (hu.pull Sigma.fst hn) c
    (hp.pull Sigma.fst hn) hi
  have hf := (h.pull Sigma.fst hm).free_read (g := fun z : Index m => z.2) (hu.pull Sigma.fst hm) c hg
  have ht := (hσ.pull Sigma.fst hn).terminal (i := fun z : Index n => z.2) hi
  have hs := hσ.pull Sigma.fst hm
  have hlast := hs.lastGood (g := fun z : Index m => z.2) hg
  have hv := Q.sum h.src.agents (fun a j => childRate (T (d a)) (realCoins (p a)) (u a) j *
    mark (terminal (σ a) = some j)) (hj.mul (marker ht))
  have hw := Q.sum h.src.goods (fun a j => freeRate (T (d a))
    (overloaded (T (d a)) (parts (L (d a))) (M a)) (u a) j *
    mark (terminal (σ a) = none ∧ (σ a).symm none = some j)) (hf.mul (marker (hs.free.and hlast)))
  exact (hv.add hw).congr fun _ => (pathRate_split _ _ _ _ _).symm

def weighted (s : ExchangeInput) (t : Weighted s) : Word := pack [ratBits t.1, trailBits s t.2]

theorem Forest.entry (h : Forest e d M) (hu : Node e d u) (hne : ∀ a, u a ≠ [])
    (c : Certificate T L) (hp : W e fun a => coins (p a))
    (hσ : ReadCycle e d σ) (hq : Q e q) :
    W e fun a => pack ((issuedEntry (T (d a)) (realCoins (p a))
      (overloaded (T (d a)) (parts (L (d a))) (M a)) (u a) (q a,σ a)).map (weighted (d a))) := by
  have hr := h.rate hu c hp hσ
  have hs : Q e (fun a => scale (d a)) := h.src.goods.rat.add (Q.const 1)
  have hw := (hs.mul hq).mul hr
  have ht := W.pair (start_read hu hne).bits hσ.path
  refine (choice (qeq hr 0) (empty e) (framed (W.pair hw ht))).congr fun a => ?_
  simp only [issuedEntry,pathWord]
  split <;> simp [pack,weighted,trailBits]

theorem Forest.line (h : Forest e d M) (hu : Node e d u) (hne : ∀ a, u a ≠ [])
    (c : Certificate T L) (hp : W e fun a => coins (p a)) :
    W e fun a => pack ((issued (T (d a)) (L (d a)) (realCoins (p a))
      (overloaded (T (d a)) (parts (L (d a))) (M a)) (u a)).map (weighted (d a))) := by
  let n := fun a => (L (d a) (u a)).length
  have ht := hu.tape c hne
  have he := ask_outer e n
  obtain ⟨hq,hσ⟩ := (ht.pull Sigma.fst he).atIndex (fun z => z.2) (ask_inner e n)
  exact emit_rows (l := fun a => L (d a) (u a)) ht.length
    (fun a => issuedEntry (T (d a)) (realCoins (p a))
      (overloaded (T (d a)) (parts (L (d a))) (M a)) (u a)) (fun a => weighted (d a))
    ((h.pull Sigma.fst he).entry (hu.pull Sigma.fst he) (fun _ => hne _) c
      (hp.pull Sigma.fst he) hσ hq)

theorem Forest.paths (h : Forest e d M) (c : Certificate T L) (hp : W e fun a => coins (p a)) :
    W e fun a => pack (((M a).map (issued (T (d a)) (L (d a)) (realCoins (p a))
      (overloaded (T (d a)) (parts (L (d a))) (M a)))).flatten.map (weighted (d a))) := by
  let n := fun a => (M a).length
  have he := ask_outer e n
  have h' := h.pull Sigma.fst he
  obtain ⟨hu,hne⟩ := h'.get (fun z => z.2) (ask_inner e n)
  exact emit_rows (l := M) h.size
    (fun a => issued (T (d a)) (L (d a)) (realCoins (p a))
      (overloaded (T (d a)) (parts (L (d a))) (M a))) (fun a => weighted (d a))
    (h'.line hu hne c (hp.pull Sigma.fst he))

def output (U : History s → ExchangeTree.Flow s) (A : History s → Tape s)
    (Y : List (TrailSC s)) (D : Finset (Agent s)) (q : Coins s) : Word :=
  let m := forestNodes (endpointBit D) (realCoins q)
  let K := overloaded U (parts A) m
  let paths := (m.map (issued U A (realCoins q) K)).flatten
  pack [pack (Y.map (trailBits s)), setBitsSC D, setBitsSC (chosenLabels m),
    pack (paths.map fun t => pack [ratBits t.1, trailBits s t.2])]

theorem output_read (c : Certificate T L) (hs : Writer.Source e d) (hv : ∀ a, Valid (d a))
    {Y : ∀ a, List (TrailSC (d a))} (hP : W e fun a => pack ((Y a).map (trailBits (d a))))
    (hE : W e fun a => setBitsSC (E a)) (hp : W e fun a => coins (p a)) :
    W e fun a => output (T (d a)) (L (d a)) (Y a) (E a) (p a) := by
  let m := fun a => forestNodes (endpointBit (E a)) (realCoins (p a))
  have h : Forest e d m := ⟨hs,hv,fun _ _ hz => forest_depth _ _ hz,read_forest hs hv hE hp⟩
  exact append (framed hP) (append (framed hE) (W.pair h.labels (h.paths c hp)))

end SantaClaus.ForestWords
