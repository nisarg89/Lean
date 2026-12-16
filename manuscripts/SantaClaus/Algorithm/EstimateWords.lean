import SantaClaus.Algorithm.EstimateHeight
import SantaClaus.Algorithm.RouteWords
import ArithmeticPrograms.Rational.RationalWordFoldFP

/-! Polynomial-time evaluation of the rational estimator on a padded tree. -/
noncomputable section
namespace SantaClaus.Estimate
open ExchangeTree ExchangeTree.Writer ExchangeTree.PathSplit ExchangeTree.RouteWords
open Complexity FairDivision.Optimization UniformLaxProgramFP
open scoped Classical

variable {α β : Type} {e : α → Word} {t : β → Word} {n : α → ℕ}
  {s : ExchangeInput} {d : α → ExchangeInput} {f : α → ℚ}
  {u : ∀ a, History (d a)} {i : ∀ a, Agent (d a)} {g : ∀ a, Good (d a)}
  {T : Tree} {L : Routes} {p : ∀ a, Coins (d a)}

theorem product (hn : N e n) (v : ∀ a, Fin (n a) → ℚ)
    (h : Q (ask e n) fun z => v z.1 z.2) : Q e fun a => ∏ j, v a j := by
  obtain ⟨k,hk,ek⟩ := hn
  obtain ⟨u,hu,eu⟩ := h.fields
  refine ⟨_,mem_FP_comp (RationalWordFoldFP.fold_fp true hk hu) recoverRat_fp,?_⟩
  intro a
  let F (j : ℕ) := if h : j < n a then v a ⟨j,h⟩ else 1
  have he (j : ℕ) (hj : j < k (e a)) : u (child (e a) j) = RationalWordOpsFP.rat (F j) := by
    rw [ek] at hj
    rw [show F j = v a ⟨j,hj⟩ by simp [F,hj]]
    exact eu ⟨a,⟨j,hj⟩⟩
  rw [Function.comp_apply, RationalWordFoldFP.fold_exact true (e a) F he, recoverRat_rat,
    ek, ite_eq_left rfl]
  change ratBits (∏ j ∈ Finset.range (n a), F j) = ratBits (∏ i, v a i)
  rw [Finset.prod_fin_eq_prod_range]

theorem two_power (hn : N e n) : Q e fun a => (2 : ℚ)^(n a) := by
  refine (product hn (fun _ _ => 2) (Q.const 2)).congr fun a => ?_
  simp

theorem log_read (hs : Writer.Source e d) : N e fun a => roundsLog (d a).I.n := by
  refine (((N.const 2).mul hs.agents).sub (N.const 1)).bits.length.congr fun a => ?_
  rw [roundsLog_eq, natBits, Nat.size_eq_bits_len]
  apply eq_of_forall_ge_iff
  intro k
  rw [Nat.size_le, Nat.clog_le_iff_le_pow (by decide)]
  have hn := (d a).hn
  omega

theorem depth_read (hs : Writer.Source e d) : N e fun a => (d a).h := by
  refine ((hs.request.field (N.const 1)).decode (log_read hs)).congr fun a => ?_
  rw [request,fieldAt_pack _ _ (by simp)]
  exact cappedNat_bits (d a).depth.2

theorem congestion_read (hs : Writer.Source e d) :
    N e fun a => congestionSC (d a).I.n (d a).h := by
  exact (N.const 256).mul ((((N.const 2).mul (log_read hs)).add (depth_read hs)).add (N.const 10))

theorem internal_read (h : Node e d u) :
    P e fun a => u a ≠ [] ∧ (u a).length < (d a).h := by
  refine h.root.not.and ((((h.number.mul h.src.agents).add (N.const 1)).lt h.src.count).congr ?_)
  intro a
  let j : Agent (d a) := ⟨0, lt_of_lt_of_le (by decide) (d a).hn⟩
  have he : Layout.number (d a) (j :: u a) = Layout.number (d a) (u a) * (d a).I.n + 1 := by
    simp [Layout.number,j]
  rw [← he]
  constructor
  · intro ht
    by_contra hx
    exact (not_le_of_gt ht) (past _ _ _ (by simp; omega))
  · intro hu
    let b : Layout.Node (d a) := ⟨j :: u a,hu⟩
    exact (Layout.numbering_val _ _ b) ▸ ((Layout.numbering _ _ b).isLt)

theorem child_node (h : Node e d u) (hh : ∀ a, (u a).length < (d a).h)
    (hi : N e fun a => (i a).val) : Node e d (fun a => i a :: u a) := by
  exact ⟨h.src,h.valid,hh,((h.number.mul h.src.agents).add hi).add (N.const 1)⟩

theorem word_cases {r : α → Prop} {v : α → Word} (h : P e r)
    (hy : W (fun a : {a // r a} => e a.1) (fun a => v a.1))
    (hn : W (fun a : {a // ¬r a} => e a.1) (fun a => v a.1)) : W e v := by
  obtain ⟨u,hu,eu⟩ := h
  obtain ⟨v,hv,ev⟩ := hy
  obtain ⟨w,hw,ew⟩ := hn
  refine ⟨_,hu.ite_mem_FP hv hw,?_⟩
  intro a
  split
  · rename_i ha
    exact ev ⟨a,(eu a).mp ha⟩
  · rename_i ha
    exact ew ⟨a,mt (eu a).mpr ha⟩

theorem loop (v : α → ℕ → Word) {cap : α → ℕ} (hn : N e n) (hc : N e cap)
    (h0 : W e (fun a => v a 0))
    (hs : W (fun z : α × ℕ => pair (e z.1) (v z.1 z.2)) (fun z => v z.1 (z.2+1)))
    (hb : ∀ a k, k ≤ n a → (v a k).length ≤ cap a) :
    W e fun a => v a (n a) := by
  obtain ⟨time,ht,et⟩ := hn
  obtain ⟨size,hz,ez⟩ := hc
  obtain ⟨init,hi,ei⟩ := h0
  obtain ⟨step,hs,es⟩ := hs
  have hi' := mem_FP_pair id_mem_FP hi
  have hs' := mem_FP_pair Cobham.fstBlock_mem_FP hs
  have hc' := (((UnaryFn.const 2).mul (UnaryFn.length id_mem_FP)).add (UnaryFn.const 2)).add hz
  refine ⟨_, mem_FP_comp (UniformBoundedLoop.run_mem_FP hs' hi' ht hc')
    Cobham.sndBlock_mem_FP,?_⟩
  intro a
  have hiter (k : ℕ) :
      (fun z => pair (pairFst z) (step z))^[k] (pair (e a) (init (e a))) =
        pair (e a) (v a k) := by
    induction k with
    | zero => simp [ei]
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih]
      simp only [pairFst_pair]
      exact congrArg (pair (e a)) (es (a,k))
  rw [Function.comp_apply,UniformBoundedLoop.run_exact]
  · rw [id_eq,hiter, pairSnd_pair, et]
  · intro j hj
    rw [et] at hj
    rw [id_eq,hiter,pair_length,ez]
    exact Nat.add_le_add_left (hb a j hj) _

def D (e : α → Word) (v : α → DualNumber ℚ) :=
  Q e (fun a => (v a).fst) ∧ Q e (fun a => (v a).snd)

variable {v w : α → DualNumber ℚ}

theorem D.pull (h : D e v) (r : β → α) (hr : W t fun b => e (r b)) :
    D t fun b => v (r b) := by
  exact ⟨h.1.pull r hr,h.2.pull r hr⟩

theorem D.mul (hv : D e v) (hw : D e w) : D e fun a => v a * w a := by
  exact ⟨hv.1.mul hw.1,(hv.1.mul hw.2).add (hv.2.mul hw.1)⟩

theorem D.keep (hv : D e v) (hp : Q e f) : D e fun a => keepMoment (f a) (v a) := by
  exact ⟨(Q.const 1).add (hp.mul (hv.1.sub (Q.const 1))),hp.mul hv.2⟩

theorem D.prod (hn : N e n) (c : ∀ a, Fin (n a) → DualNumber ℚ)
    (h : D (ask e n) fun z => c z.1 z.2) :
    D e fun a => ∏ j, c a j := by
  constructor
  · exact (product hn (fun a j => (c a j).fst) h.1).congr fun _ => (fst_prod _ _).symm
  · let m := fun z : Index n => n z.1
    let b := ask e n
    have hm : N b m := hn.pull Sigma.fst (ask_outer e n)
    have hkey := (ask_inner e n).pull Sigma.fst (ask_outer b m)
    have htest := hkey.eq (ask_inner b m)
    have hrest := h.1.pull (t := ask b m) (fun z : Index m => (⟨z.1.1,z.2⟩ : Index n))
      (by
        obtain ⟨u,hu,eu⟩ := (ask_outer e n).pull Sigma.fst (ask_outer b m)
        obtain ⟨j,hj,ej⟩ := ask_inner b m
        refine ⟨_,mem_FP_pair hu hj.mem_FP,?_⟩
        intro a
        simp only [eu,ej]; rfl)
    have ht : P (ask b m) (fun z => z.1.2 = z.2) := htest.congr fun _ => Fin.ext_iff.symm
    have hpart := product hm (fun z j => if z.2 = j then 1 else (c z.1 j).fst)
      (ht.choose (Q.const 1) hrest)
    exact (Q.sum hn (fun a i => (c a i).snd * ∏ j, if i = j then 1 else (c a j).fst)
      (h.2.mul hpart)).congr fun _ => (snd_prod _ _).symm

def history (s : ExchangeInput) (j : Fin (Layout.count s.I.n s.h)) : History s :=
  ((Layout.numbering s s.h).symm j).1
def board (v : History s → Word) := tab fun j => v (history s j)
def vector {n : ℕ} (x : Fin n → ℚ) := tab fun i => ratBits (x i)
def coins (p : Coins s) := board (s := s) (fun u => vector (p u))
def message (v : DualNumber ℚ) := pack [ratBits v.fst,ratBits v.snd]
def line (v : Row s) := pack [ratBits v.value,tab fun g => message (v.load g)]
def state (v : History s → Row s) := board (s := s) (fun u => line (v u))

theorem get_first {x y : α → Word} (h : W e fun a => pack [x a,y a]) : W e x := by
  refine (h.field (N.const 0)).congr fun a => ?_
  rw [fieldAt_pack _ _ (by simp)]
  rfl

theorem get_second {x y : α → Word} (h : W e fun a => pack [x a,y a]) : W e y := by
  refine (h.field (N.const 1)).congr fun a => ?_
  rw [fieldAt_pack _ _ (by simp)]
  rfl

theorem vector_get {x : ∀ a, Fin (n a) → ℚ} (h : W e fun a => vector (x a))
    {j : ∀ a, Fin (n a)} (hj : N e fun a => (j a).val) : Q e fun a => x a (j a) := by
  exact W.congr (h.field hj) fun a => fieldAt_tab _ (j a)

theorem board_get {b : ∀ a, History (d a) → Word}
    (h : W e fun a => board (s := d a) (b a)) (hu : Node e d u) :
    W e fun a => b a (u a) := by
  refine (h.field hu.number).congr fun a => ?_
  let j : Layout.Node (d a) := ⟨u a,hu.depth a⟩
  have he : (Layout.numbering (d a) (d a).h j).val = Layout.number (d a) (u a) :=
    Layout.numbering_val _ _ _
  rw [board,← he,fieldAt_tab]
  simp [history,j]

theorem board_read (hs : Writer.Source e d) (hv : ∀ a, Valid (d a))
    (b : ∀ a, History (d a) → Word)
    (hb : ∀ {β : Type} {t : β → Word}, ∀ r : β → α, W t (fun z => e (r z)) →
      ∀ u : ∀ z, History (d (r z)), Node t (fun z => d (r z)) u →
        W t fun z => b (r z) (u z)) : W e fun a => board (s := d a) (b a) := by
  let m := fun a => Layout.count (d a).I.n (d a).h
  have hh := ask_outer e m
  refine W.table hs.count (fun a j => b a (history (d a) j))
    (hb Sigma.fst hh (fun z => history (d z.1) z.2) ?_)
  refine ⟨W.pull hs Sigma.fst hh,fun _ => hv _,fun z => ?_,?_⟩
  · exact ((Layout.numbering _ _).symm z.2).2
  · refine (ask_inner e m).congr fun z => ?_
    unfold history
    rw [← Layout.numbering_val,Equiv.apply_symm_apply]

theorem coin_get (hp : W e fun a => coins (p a)) (hu : Node e d u)
    (hi : N e fun a => (i a).val) : Q e fun a => p a (u a) (i a) := by
  exact vector_get (j := i) (board_get (b := fun a v => vector (p a v)) hp hu) hi

theorem coins_read (hs : Writer.Source e d) (hv : ∀ a, Valid (d a))
    (hp : ∀ {β : Type} {t : β → Word}, ∀ r : β → α, W t (fun b => e (r b)) →
      ∀ u : ∀ b, History (d (r b)), Node t (fun b => d (r b)) u →
      ∀ i : ∀ b, Agent (d (r b)), (N t fun b => (i b).val) →
        Q t fun b => p (r b) (u b) (i b)) :
    W e fun a => coins (p a) := by
  refine board_read hs hv (fun a u => vector (p a u)) ?_
  intro β t r hr u hu
  let m := fun b => (d (r b)).I.n
  have he := ask_outer t m
  exact W.table hu.src.agents (fun b j => ratBits (p (r b) (u b) j))
    (hp (fun z : Index m => r z.1) (hr.pull Sigma.fst he) _
      (hu.pull Sigma.fst he) (fun z => z.2) (ask_inner t m))

theorem line_value {r : ∀ a, Row (d a)} (h : W e fun a => line (r a)) :
    Q e fun a => (r a).value := by
  exact get_first h

theorem line_load {r : ∀ a, Row (d a)} (h : W e fun a => line (r a))
    (hg : N e fun a => (g a).val) : D e fun a => (r a).load (g a) := by
  have hd : W e (fun a => message ((r a).load (g a))) :=
    ((get_second h).field hg).congr fun a => fieldAt_tab _ (g a)
  exact ⟨get_first hd,get_second hd⟩

theorem line_read (hs : Writer.Source e d) (r : ∀ a, Row (d a))
    (hv : Q e fun a => (r a).value)
    (hl : ∀ {β : Type} {t : β → Word}, ∀ l : β → α, W t (fun b => e (l b)) →
      ∀ g : ∀ b, Good (d (l b)), (N t fun b => (g b).val) →
        D t fun b => (r (l b)).load (g b)) :
    W e fun a => line (r a) := by
  let m := fun a => (d a).I.m
  have h := hl Sigma.fst (ask_outer e m) (fun z => z.2) (ask_inner e m)
  exact W.pair hv (W.table hs.goods (fun a j => message ((r a).load j)) (W.pair h.1 h.2))

theorem board_entry (b : History s → Word) (j : History s) (hj : j.length ≤ s.h) :
    (b j).length ≤ (board (s := s) b).length := by
  let k := Layout.numbering s s.h ⟨j,hj⟩
  have h := PermutationLoop.tab_entry (fun i => b (history s i)) k
  simpa only [board,history,k,Equiv.symm_apply_apply] using h

theorem pair_length_le (a b : Word) :
    a.length ≤ (pack [a,b]).length ∧ b.length ≤ (pack [a,b]).length := by
  simp [pack,frame]
  omega

theorem line_bound (r : Row s) : RowBound (line r).length r := by
  have h := pair_length_le (ratBits r.value) (tab fun j => message (r.load j))
  refine ⟨(bits_height _).mono h.1,?_⟩
  intro j
  have hm := (PermutationLoop.tab_entry (fun i => message (r.load i)) j).trans h.2
  have hp := pair_length_le (ratBits (r.load j).fst) (ratBits (r.load j).snd)
  exact ⟨(bits_height _).mono (hp.1.trans hm),(bits_height _).mono (hp.2.trans hm)⟩

def initialSize (v : History s → Row s) (q : Coins s) :=
  1 + (state v).length + (coins q).length

theorem initial_bound (U : History s → ExchangeTree.Flow s) (A : Parts s) (q : Coins s) :
    InitialBound U A q (initialSize (seed U A q) q) := by
  refine ⟨by unfold initialSize; omega,?_⟩
  intro j hj
  have hr : (line (seed U A q j)).length ≤ (state (seed U A q)).length :=
    board_entry (fun v => line (seed U A q v)) j hj
  refine ⟨(line_bound _).mono (by unfold initialSize; omega),?_⟩
  intro i
  have h : (ratBits (q j i)).length ≤ (coins q).length :=
    (PermutationLoop.tab_entry (fun i => ratBits (q j i)) i).trans
      (board_entry (fun v => vector (q v)) j hj)
  exact (bits_height _).mono (by unfold initialSize; omega)

def pairSize (j k : ℕ) := 2*j+1+(2*k+1)

def capacity (count m b : ℕ) :=
  let j := 4*(count^10*b)+9
  PermutationLoop.rowBound count (pairSize j (PermutationLoop.rowBound m (pairSize j j)))

theorem state_bound (U : History s → ExchangeTree.Flow s) (A : Parts s) (q : Coins s)
    (k : ℕ) (hk : k ≤ s.h) :
    (state (rows U A q k)).length ≤
      capacity (Layout.count s.I.n s.h) s.I.m (initialSize (seed U A q) q) := by
  have hpair {a b : Word} {j l : ℕ} (ha : a.length ≤ j) (hb : b.length ≤ l) :
      (pack [a,b]).length ≤ pairSize j l := by
    simp [pairSize,pack,frame]
    omega
  unfold capacity state board
  apply PermutationLoop.tab_bound
  intro j
  have h := bounded (initial_bound U A q) k hk (history s j) ((Layout.numbering s s.h).symm j).2
  apply hpair (bits_bound h.1)
  apply PermutationLoop.tab_bound
  intro g
  exact hpair (bits_bound (h.2 g).1) (bits_bound (h.2 g).2)

theorem capacity_read {b m : α → ℕ} (hn : N e n) (hm : N e m) (hb : N e b) :
    N e fun a => capacity (n a) (m a) (b a) := by
  have pow (k : ℕ) : N e (fun a => n a ^ k) := by
    induction k with
    | zero => simpa only [pow_zero] using (N.const (e := e) 1)
    | succ k ih => simpa only [pow_succ] using ih.mul hn
  have hp {x y : α → ℕ} (hx : N e x) (hy : N e y) : N e fun a => pairSize (x a) (y a) :=
    (((N.const 2).mul hx).add (N.const 1)).add (((N.const 2).mul hy).add (N.const 1))
  have hr {x y : α → ℕ} (hx : N e x) (hy : N e y) :
      N e fun a => PermutationLoop.rowBound (x a) (y a) :=
    hx.mul (((N.const 2).mul hy).add (N.const 1))
  have hj := ((N.const 4).mul ((pow 10).mul hb)).add (N.const 9)
  exact hr hn (hp hj (hr hm (hp hj hj)))

theorem state_get {F : ∀ a, History (d a) → Row (d a)}
    (h : W e fun a => state (F a)) (hu : Node e d u) : W e fun a => line (F a (u a)) := by
  exact board_get (b := fun a z => line (F a z)) h hu

theorem local_read (c : Certificate T L) (h : Node e d u) (hne : ∀ a, u a ≠ [])
    (hp : W e fun a => coins (p a)) :
    Q e fun a => localCost (T (d a)) (parts (L (d a))) (p a) (u a) := by
  have G := h.src.loss.rat
  have hpow := two_power ((h.src.loss.add (N.const 15)).div (N.const 16))
  let n := fun a => (d a).I.n
  let m := fun a => (d a).I.m
  have hn := ask_outer e n
  have hm := ask_outer e m
  have ci := (h.pull Sigma.fst hn).childValue (i := fun z => z.2)
    c (fun z => hne _) (ask_inner e n)
  have pi := coin_get (i := fun z => z.2) (hp.pull Sigma.fst hn)
    (h.pull Sigma.fst hn) (ask_inner e n)
  have cg := (h.pull Sigma.fst hm).charge (g := fun z => z.2)
    c (fun z => hne _) (ask_inner e m)
  have ai := product h.src.agents
    (fun a j => 1 - (lossSC (d a).I.n (d a).h : ℚ) *
      (p a (u a) j * ExchangeTree.childValue (T (d a)) (parts (L (d a))) (u a) j) / 2)
    ((Q.const 1).sub (((G.pull Sigma.fst hn).mul (pi.mul ci)).div (Q.const 2)))
  have ag := product h.src.goods
    (fun a j => 1 - (lossSC (d a).I.n (d a).h : ℚ) *
      (ExchangeTree.charge (T (d a)) (parts (L (d a))) (u a) j / 4) / 2)
    ((Q.const 1).sub (((G.pull Sigma.fst hm).mul (cg.div (Q.const 4))).div (Q.const 2)))
  exact (h.own c).mul (hpow.mul (ai.mul ag))

theorem initial_read (c : Certificate T L) (hs : Writer.Source e d) (hv : ∀ a, Valid (d a))
    (hp : W e fun a => coins (p a)) :
    W e fun a => state (seed (T (d a)) (parts (L (d a))) (p a)) := by
  refine board_read hs hv (fun a z => line (seed (T (d a)) (parts (L (d a))) (p a) z)) ?_
  intro β t l hl z hz
  apply word_cases hz.root
  · have h := hz.pull Subtype.val (W.self (fun b : {b // z b = []} => t b.1))
    exact (line_read h.src (fun _ => ⟨0,fun _ => 0⟩) (Q.const 0)
      (fun _ _ _ _ => ⟨Q.const 0,Q.const 0⟩)).congr fun b => by simp [seed,b.2]
  · let r := fun b : {b // ¬z b = []} => b.val
    have he := W.self (fun b => t (r b))
    have h := hz.pull r he
    have hc := local_read c h (fun b => b.2) ((hp.pull l hl).pull r he)
    let v (b : {b // ¬ z b = []}) : Row (d (l b.1)) :=
      ⟨localCost (T (d (l b.1))) (parts (L (d (l b.1)))) (p (l b.1)) (z b.1),
        fun j => nodeMoment
          (ExchangeTree.d (T (d (l b.1))) (parts (L (d (l b.1)))) (z b.1) j)
          (charge (T (d (l b.1))) (parts (L (d (l b.1)))) (z b.1) j / 4)⟩
    refine (line_read h.src v hc ?_).congr fun b => by simp [seed,b.2,v]
    intro γ w l' hl' j hj
    have h' := h.pull l' hl'
    have hd := h'.load c (fun y => (l' y).2) hj
    have hw := h'.charge c (fun y => (l' y).2) hj
    have hu := (Q.const 1).add (hd.div (Q.const 16))
    exact ⟨hu,(hw.div (Q.const 4)).mul hu⟩

variable {x : ∀ a, Agent (d a) → ℚ} {F : ∀ a, History (d a) → Row (d a)}

theorem child_value (h : Node e d u) (hh : ∀ a, (u a).length < (d a).h)
    (hx : W e fun a => vector (x a)) (hf : W e fun a => state (F a)) :
    Q e fun a => ∑ j, x a j * (F a (j :: u a)).value := by
  let n := fun a => (d a).I.n
  have he := ask_outer e n
  have hi := ask_inner e n
  have z := child_node (i := fun b => b.2) (h.pull Sigma.fst he) (fun _ => hh _) hi
  have hc := line_value (state_get (hf.pull Sigma.fst he) z)
  have hp := vector_get (j := fun b => b.2) (hx.pull Sigma.fst he) hi
  exact Q.sum h.src.agents (fun a j => x a j * (F a (j :: u a)).value) (hp.mul hc)

theorem child_load (h : Node e d u) (hh : ∀ a, (u a).length < (d a).h)
    (hx : W e fun a => vector (x a)) (hf : W e fun a => state (F a))
    (hg : N e fun a => (g a).val) :
    D e fun a => ∏ j, keepMoment (x a j) ((F a (j :: u a)).load (g a)) := by
  let n := fun a => (d a).I.n
  have he := ask_outer e n
  have hi := ask_inner e n
  have z := child_node (i := fun b => b.2) (h.pull Sigma.fst he) (fun _ => hh _) hi
  have hc := line_load (g := fun b : Index n => g b.1) (state_get (hf.pull Sigma.fst he) z)
    (hg.pull Sigma.fst he)
  have hp := vector_get (j := fun b => b.2) (hx.pull Sigma.fst he) hi
  exact D.prod h.src.agents (fun a j => keepMoment (x a j) ((F a (j :: u a)).load (g a)))
    (hc.keep hp)

theorem joined_read (h : Node e d u) (hh : ∀ a, (u a).length < (d a).h)
    {r : ∀ a, Row (d a)} (hr : W e fun a => line (r a))
    (hx : W e fun a => vector (x a)) (hf : W e fun a => state (F a)) :
    W e fun a => line (join (r a) (x a) (fun j => F a (j :: u a))) := by
  refine line_read h.src (fun a => join (r a) (x a) (fun j => F a (j :: u a)))
    ((line_value hr).add (child_value h hh hx hf)) ?_
  intro β t l hl j hj
  have hr' := line_load (g := j) (hr.pull l hl) hj
  exact hr'.mul (child_load (g := j) (h.pull l hl) (fun _ => hh _) (hx.pull l hl)
    (hf.pull l hl) hj)

theorem next_read {k : α → ℕ} (hs : Writer.Source e d) (hv : ∀ a, Valid (d a))
    (hp : W e fun a => coins (p a)) (h0 : W e fun a => state (seed (T (d a)) (parts (L (d a))) (p a)))
    (hk : W e fun a => state (rows (T (d a)) (parts (L (d a))) (p a) (k a))) :
    W e fun a => state (rows (T (d a)) (parts (L (d a))) (p a) (k a+1)) := by
  refine board_read hs hv (fun a z => line (rows (T (d a)) (parts (L (d a))) (p a) (k a+1) z)) ?_
  intro β t l hl z hz
  let b := fun j => z j ≠ [] ∧ (z j).length < (d (l j)).h
  have hi := state_get (h0.pull l hl) hz
  have hx := board_get (b := fun a z => vector (p (l a) z)) (hp.pull l hl) hz
  have hc := hk.pull l hl
  apply word_cases (internal_read hz)
  · have he := W.self (fun j : {j // b j} => t j.1)
    refine (joined_read (hz.pull Subtype.val he) (fun j => j.2.2)
      (hi.pull Subtype.val he) (hx.pull Subtype.val he) (hc.pull Subtype.val he)).congr ?_
    intro j
    rw [rows,ite_eq_left j.2]
  · have he := W.self (fun j : {j // ¬ b j} => t j.1)
    refine (hi.pull Subtype.val he).congr fun j => ?_
    rw [rows,ite_eq_right j.2]

set_option maxHeartbeats 800000 in
theorem iterate_read (c : Certificate T L) (hs : Writer.Source e d) (hv : ∀ a, Valid (d a))
    (hp : W e fun a => coins (p a)) :
    W e fun a => state (rows (T (d a)) (parts (L (d a))) (p a) ((d a).h-1)) := by
  have h0 := initial_read c hs hv hp
  let v := fun a k => state (rows (T (d a)) (parts (L (d a))) (p a) k)
  let enc := fun z : α × ℕ => pair (e z.1) (v z.1 z.2)
  have he : W enc (fun z => e z.1) := ⟨_,Cobham.fstBlock_mem_FP,fun _ => pairFst_pair _ _⟩
  have hz : W enc (fun z => v z.1 z.2) := ⟨_,Cobham.sndBlock_mem_FP,fun _ => pairSnd_pair _ _⟩
  have hb := ((N.const 1).add h0.length).add hp.length
  have hi : W e (fun a => v a 0) := h0.congr fun a => by
    have h : rows (T (d a)) (parts (L (d a))) (p a) 0 =
        seed (T (d a)) (parts (L (d a))) (p a) := funext fun _ => by rw [rows]
    exact congrArg state h.symm
  refine loop v ((depth_read hs).sub (N.const 1)) (capacity_read hs.count hs.goods hb)
    hi ?_ (fun a k hk => state_bound (T (d a)) (parts (L (d a))) (p a) k
      (hk.trans (Nat.sub_le _ _)))
  exact next_read (T := T) (L := L) (k := Prod.snd) (d := fun z : α × ℕ => d z.1)
    (p := fun z : α × ℕ => p z.1) (W.pull hs Prod.fst he) (fun _ => hv _) (hp.pull Prod.fst he)
    (h0.pull Prod.fst he) hz

theorem total_read (hs : Writer.Source e d) (hv : ∀ a, Valid (d a))
    (hx : W e fun a => vector (x a)) (hf : W e fun a => state (F a)) :
    Q e fun a => total (x a) (fun j => F a [j]) := by
  have h : Node e d (fun _ => []) := ⟨hs,hv,fun _ => Nat.zero_le _,N.const 0⟩
  have hh : ∀ a, ([] : History (d a)).length < (d a).h := fun a => (d a).depth.1
  have hc : Q e fun a => ∑ j, (F a [j]).value * x a j :=
    (child_value h hh hx hf).congr (fun _ => Finset.sum_congr rfl (fun _ _ => mul_comm _ _))
  let m := fun a => (d a).I.m
  have he := ask_outer e m
  have hi := ask_inner e m
  have hu := h.pull Sigma.fst he
  have hw := child_load (g := fun z => z.2) hu (fun _ => hh _)
    (hx.pull Sigma.fst he) (hf.pull Sigma.fst he) hi
  have hp : P (ask e m) (fun z => (d z.1).M z.2 ≠ none) :=
    ((hu.src.owner (g := fun z => z.2) hi).eq (N.const 0)).not.congr fun z => by
      cases (d z.1).M z.2 <;> simp
  let M := fun a g => ∏ i, keepMoment (x a i) ((F a [i]).load g)
  have hl := Q.sum hs.goods (fun a g => if (d a).M g ≠ none then (M a g).fst else 0)
    (hp.choose hw.1 (Q.const 0))
  have hp' := Q.sum hs.goods (fun a g => (M a g).snd) hw.2
  have ht := two_power ((congestion_read hs).div (N.const 16))
  exact hc.add ((hl.add ((Q.const 32).mul hp')).div ht)

theorem score_read (c : Certificate T L) (hs : Writer.Source e d) (hv : ∀ a, Valid (d a))
    {x : ∀ a, Agent (d a) → ℚ} (hx : W e fun a => vector (x a)) (hp : W e fun a => coins (p a)) :
    Q e fun a => score (T (d a)) (parts (L (d a))) (x a) (p a) := by
  exact total_read hs hv hx (iterate_read c hs hv hp)

end SantaClaus.Estimate
