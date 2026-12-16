import SantaClaus.Algorithm.ReleaseWords
import SantaClaus.Algorithm.TrialWords

/-! The bounded round loop. Its immutable input supplies the original
instance and depth padding. A moving state holds a unary clock, two
allocations and the complementary set of uncovered agents. -/
noncomputable section
namespace SantaClaus.RoundLoop
open ExchangeTree ExchangeTree.Writer Augment
open Complexity
open scoped Classical

def reset (s : ExchangeInput) (A B : Alloc s.I)
    (single : ∀ i g k, A g = some i → A k = some i → g = k)
    (big : ∀ i g, A g = some i → 1 / (lossSC s.I.n s.h : ℚ) ≤ s.I.v i g) : ExchangeInput where
  I := s.I
  h := s.h
  hn := s.hn
  depth := s.depth
  M := A
  R := (Owners A ∪ Owners B)ᶜ
  single := single
  big := big
  unmatched := by
    intro i hi g hg
    exact Finset.mem_compl.mp hi (Finset.mem_union.mpr (.inl ((Augment.mem _ _).mpr ⟨g,hg⟩)))

def Step (s : ExchangeInput) (t : ℕ) (w : Word) : Prop :=
  ∃ (A B : Alloc s.I)
    (single : ∀ i g k, A g = some i → A k = some i → g = k)
    (big : ∀ i g, A g = some i → 1 / (lossSC s.I.n s.h : ℚ) ≤ s.I.v i g),
    let u := reset s A B single big
    w = Round.bits u B ∧ Round u B (t+1) ∧ 4*u.R.card ≤ 3*s.R.card

def Mixed : Prop :=
  ∀ {α : Type} {e : α → Word} {d : α → ExchangeInput} {B : ∀ a, Alloc (d a).I} {t : α → ℕ},
    Writer.Source e d → W e (fun a => out (d a).I (B a)) → N e t →
    (∀ a, Round (d a) (B a) (t a)) → (∀ a, t a < 4 * roundsLog (d a).I.n) →
    (∀ a, 0 < (d a).R.card) → (∀ a, ¬ ∃ Y, Free (d a) Y) → (∀ a, 1 ≤ opt (d a).I) →
    ∃ w, W e w ∧ ∀ a, Step (d a) (t a) (w a)

variable {α : Type} {e : α → Word} {d : α → ExchangeInput}
  {B : ∀ a, Alloc (d a).I} {t : α → ℕ} {s : ExchangeInput} {k : ℕ}

set_option maxHeartbeats 1200000 in
theorem one (h : Mixed) (hs : Writer.Source e d) (hb : W e fun a => out (d a).I (B a))
    (ht : N e t) (hv : ∀ a, Round (d a) (B a) (t a))
    (hl : ∀ a, t a < 4 * roundsLog (d a).I.n) (ho : ∀ a, 1 ≤ opt (d a).I) :
    ∃ w, W e w ∧ ∀ a, Step (d a) (t a) (w a) := by
  obtain ⟨ok,A,hp,ha,good,free⟩ := Augment.solve hs
  let yes := {a // ok a}
  let no := {a // ¬ ok a}
  have pos (a : no) : 0 < (d a.1).R.card := by
    by_contra! hz
    have h0 := Nat.eq_zero_of_le_zero hz
    exact a.2 (free a.1 ⟨[],by simp [Free,initialSC,h0]⟩)
  have sy : Writer.Source (fun a : yes => e a.1) (fun a => d a.1) :=
    W.pull hs Subtype.val (W.self _)
  have sn : Writer.Source (fun a : no => e a.1) (fun a => d a.1) :=
    W.pull hs Subtype.val (W.self _)
  obtain ⟨w,hw,hw'⟩ := h (d := fun a : no => d a.1) (B := fun a : no => B a.1) (t := fun a => t a.1) sn
    (hb.pull Subtype.val (W.self _)) (ht.pull Subtype.val (W.self _))
    (fun a => hv a.1) (fun a => hl a.1) pos (fun a => mt (free a.1) a.2) (fun a => ho a.1)
  let y (a : yes) := Round.bits (Release.augmented (B a.1) (good a.1 a.2))
    (Release.rest (B a.1) (A a.1))
  have hy : W (fun a : yes => e a.1) y :=
    Release.update_read (d := fun a : yes => d a.1) (B := fun a => B a.1) (A := fun a => A a.1) sy
      (hb.pull Subtype.val (W.self _)) (ha.pull Subtype.val (W.self _)) (fun a => good a.1 a.2)
  let f (a : α) := if h : ok a then y ⟨a,h⟩ else w ⟨a,h⟩
  refine ⟨f,Estimate.word_cases hp ?_ ?_,fun a => ?_⟩
  · exact hy.congr fun a => by simp only [f,dite_eq_left a.2]; rfl
  · exact hw.congr fun a => by simp only [f,dite_eq_right a.2]; rfl
  · unfold f
    split
    · next he =>
      have q := good a he
      exact ⟨A a,Release.rest (B a) (A a),q.single,q.big,rfl,
        Release.update (hv a) q,Release.progress (hv a) q (hl a)⟩
    · next he => exact hw' ⟨a,he⟩

structure State (s : ExchangeInput) (k : ℕ) where
  A : Alloc s.I
  B : Alloc s.I
  single : ∀ i g g', A g = some i → A g' = some i → g = g'
  big : ∀ i g, A g = some i → 1 / (lossSC s.I.n s.h : ℚ) ≤ s.I.v i g
  valid : Round (reset s A B single big) B k

def current (x : State s k) := reset s x.A x.B x.single x.big

def stamp (x : State s k) : Word :=
  pack [List.replicate k true,Round.bits (current x) x.B]

def limit (s : ExchangeInput) := 4 * roundsLog s.I.n

def cap (s : ExchangeInput) :=
  2*limit s + 8*(s.I.m * (2*s.I.n+1)) + 12*s.I.n + 8

theorem size (x : State s k) (hk : k ≤ limit s) : (stamp x).length ≤ cap s := by
  have hl (A : Alloc s.I) : (out s.I A).length ≤ s.I.m * (2*s.I.n+1) := by
    apply PermutationLoop.tab_bound (b := s.I.n)
    intro g
    rw [natBits,Nat.size_eq_bits_len]
    apply Nat.size_le.mpr
    apply lt_of_le_of_lt _ Nat.lt_two_pow_self
    cases A g with
    | none => exact Nat.zero_le _
    | some i => exact i.isLt
  have hm : (setBitsSC (current x).R).length ≤ s.I.n * 3 :=
    PermutationLoop.tab_bound (b := 1) _ (fun _ => le_rfl)
  have h₁ := hl x.A
  have h₂ := hl x.B
  change (pack [List.replicate k true,pack [out s.I x.A,out s.I x.B,
    setBitsSC (current x).R]]).length ≤ _
  simp only [pack,List.flatMap_cons,List.flatMap_nil,frame,List.length_append,
    List.length_replicate,List.length_cons,List.length_nil,cap]
  omega

theorem start (s : ExchangeInput) :
    ∃ x : State s 0, x.A = s.M ∧ x.B = fun _ => none := by
  have he : Owners (I := s.I) (fun _ => none) = ∅ := by ext; simp [Owners]
  have h : Round (reset s s.M (fun _ => none) s.single s.big) (fun _ => none) 0 := by
    apply Round.start
    change (Owners s.M ∪ Owners (I := s.I) (fun _ => none))ᶜ = (Owners s.M)ᶜ
    rw [he,Finset.union_empty]
  exact ⟨⟨s.M,fun _ => none,s.single,s.big,h⟩,rfl,rfl⟩

theorem fresh (hs : Writer.Source e d) {x : ∀ a, State (d a) (t a)}
    (hx : W e fun a => stamp (x a)) :
    Writer.Source e (fun a => current (x a)) ∧
      W e (fun a => out (d a).I (x a).B) ∧ N e t := by
  have h : W e (fun a => Round.bits (current (x a)) (x a).B) := by
    refine (hx.field (N.const 1)).congr fun a => ?_
    rw [stamp,fieldAt_pack _ _ (by simp)]
    rfl
  have field (l : ℕ) (hl : l < 3) :
      W e (fun a => [out (d a).I (x a).A,out (d a).I (x a).B,
        setBitsSC (current (x a)).R][l]'(by simpa using hl)) := by
    refine (h.field (N.const l)).congr fun a => ?_
    exact fieldAt_pack [out (d a).I (x a).A,out (d a).I (x a).B,
      setBitsSC (current (x a)).R] l (by simpa using hl)
  refine ⟨?_,field 1 (by decide),?_⟩
  · have q := ForestWords.append (ForestWords.framed hs.request)
      ((field 0 (by decide)).pair (field 2 (by decide)))
    exact ForestWords.append (ForestWords.framed q)
      ((Estimate.unary hs.count).pair (Estimate.unary hs.loss))
  · refine (hx.field (N.const 0)).length.congr fun a => ?_
    rw [stamp,fieldAt_pack _ _ (by simp)]
    simp


abbrev Stage (d : α → ExchangeInput) := Σ a, Σ j : Fin (limit (d a)), State (d a) j.val

def stage (e : α → Word) (d : α → ExchangeInput) (z : Stage d) :=
  pair (e z.1) (stamp z.2.2)

def Drives (e : α → Word) (d : α → ExchangeInput) (f : Word → Word) :=
  ∀ a k, k < limit (d a) → ∀ x : State (d a) k,
    ∃ y : State (d a) (k+1), f (pair (e a) (stamp x)) = stamp y ∧
      4 * (current y).R.card ≤ 3 * (current x).R.card

theorem drive (h : Mixed) (hs : Writer.Source e d) (ho : ∀ a, 1 ≤ opt (d a).I) :
    ∃ f ∈ FP, Drives e d f := by
  let b := stage e d
  have h₁ : W b (fun z => e z.1) := ⟨_,Cobham.fstBlock_mem_FP,fun _ => pairFst_pair _ _⟩
  have h₂ : W b (fun z => stamp z.2.2) := ⟨_,Cobham.sndBlock_mem_FP,fun _ => pairSnd_pair _ _⟩
  have h₃ : Writer.Source b (fun z => d z.1) := W.pull hs Sigma.fst h₁
  obtain ⟨hu,hb,ht⟩ := fresh (t := fun z : Stage d => z.2.1.val) (x := fun z => z.2.2) h₃ h₂
  obtain ⟨w,hw,hstep⟩ := one (d := fun z : Stage d => current z.2.2)
    (B := fun z : Stage d => z.2.2.B) h hu hb ht
    (fun z => z.2.2.valid) (fun z => z.2.1.isLt) (fun z => ho z.1)
  obtain ⟨f,hf,he⟩ := (Estimate.unary (ht.add (N.const 1))).pair hw
  refine ⟨f,hf,?_⟩
  intro a k hk x
  let z : Stage d := ⟨a,⟨k,hk⟩,x⟩
  obtain ⟨A,B,hu,hg,hword,hv,hl⟩ := hstep z
  let y : State (d a) (k+1) := ⟨A,B,hu,hg,hv⟩
  refine ⟨y,?_,hl⟩
  change f (b z) = _
  exact (he z).trans (congrArg (fun v => pack [List.replicate (k+1) true,v]) hword)

def states (e : α → Word) (f : Word → Word) (init : α → Word) (a : α) : ℕ → Word
  | 0 => init a
  | j+1 => f (pair (e a) (states e f init a j))

theorem trace {f : Word → Word} (hf : Drives e d f)
    (x : ∀ a, State (d a) 0) (a : α) (k : ℕ) (hk : k ≤ limit (d a)) :
    ∃ (r : ℕ → ℕ) (y : State (d a) k),
      r 0 ≤ (d a).I.n ∧ (∀ j < k, 4*r (j+1) ≤ 3*r j) ∧
      (current y).R.card = r k ∧
      states e f (fun a => stamp (x a)) a k = stamp y := by
  induction k with
  | zero =>
    refine ⟨fun _ => (current (x a)).R.card,x a,?_,by simp,rfl,rfl⟩
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  | succ k ih =>
    obtain ⟨r,y,hr,hp,hc,hy⟩ := ih (by omega)
    obtain ⟨z,hz,hb⟩ := hf a k hk y
    let u (j : ℕ) := if j = k+1 then (current z).R.card else r j
    refine ⟨u,z,by simpa [u] using hr,?_,by simp [u],?_⟩
    · intro j hj
      by_cases he : j = k
      · subst j
        simpa [u,hc] using hb
      · simpa [u,show j ≠ k+1 by omega,he] using hp j (by omega)
    · rw [states,hy,hz]

set_option maxHeartbeats 1200000 in
theorem valid_run (h : Mixed) (hs : Writer.Source e d)
    (_hr : ∀ a, (d a).R = (Owners (d a).M)ᶜ) (ho : ∀ a, 1 ≤ opt (d a).I) :
    ∃ A : ∀ a, Alloc (d a).I, W e (fun a => out (d a).I (A a)) ∧
      ∀ a, 1 / (lossSC (d a).I.n (d a).h : ℚ) ≤ score (d a).I (A a) := by
  obtain ⟨f,hf,hd⟩ := drive h hs ho
  choose x hA hB using fun a => start (d a)
  have h₀ : W e (fun a => stamp (x a)) := by
    have hm : W e (fun a => out (d a).I (d a).M) := by
      refine (hs.word.field (N.const 1)).congr fun a => ?_
      rw [exchangeBits,fieldAt_pack _ _ (by simp)]
      rfl
    have hb : W e (fun a => out (d a).I (fun _ => none)) :=
      W.table hs.goods (fun _ _ => natBits 0) (N.const 0).bits
    have hs' := (Estimate.unary (N.const 0)).pair
      (Release.pack_read (I := fun a => (d a).I) hs.agents hs.goods hm hb)
    refine hs'.congr fun a => ?_
    change _ = pack [List.replicate 0 true,pack [out (d a).I (x a).A,
      out (d a).I (x a).B,setBitsSC (Owners (x a).A ∪ Owners (x a).B)ᶜ]]
    rw [hA,hB]
  have ht : N e (fun a => limit (d a)) := (N.const 4).mul (Estimate.log_read hs)
  have hc : N e (fun a => cap (d a)) :=
    ((((N.const 2).mul ht).add ((N.const 8).mul (hs.goods.mul
      (((N.const 2).mul hs.agents).add (N.const 1))))).add
      ((N.const 12).mul hs.agents)).add (N.const 8)
  have final (a) : ∃ y : State (d a) (limit (d a)), (current y).R.card = 0 ∧
      states e f (fun a => stamp (x a)) a (limit (d a)) = stamp y := by
    obtain ⟨r,y,h₁,h₂,h₃,h₄⟩ := trace hd x a _ le_rfl
    exact ⟨y,h₃.trans (rounds_complete r h₁ h₂),h₄⟩
  choose y he hy using final
  have read := Estimate.loop (states e f (fun a => stamp (x a))) ht hc h₀
    ⟨f,hf,fun _ => rfl⟩ (by
      intro a k hk
      obtain ⟨_,z,_,_,_,hz⟩ := trace hd x a k hk
      rw [hz]
      exact size z hk)
  obtain ⟨hu,hb,_⟩ := fresh (t := fun a => limit (d a)) (x := y) hs (read.congr hy)
  exact ⟨fun a => Round.join (current (y a)) (y a).B,
    Release.finish_read (d := fun a => current (y a)) (B := fun a => (y a).B) hu hb,
    fun a => (y a).valid.finish le_rfl (he a)⟩

theorem run (h : Mixed) (hs : Writer.Source e d)
    (hr : ∀ a, (d a).R = (Owners (d a).M)ᶜ) :
    ∃ w, W e w ∧ ∀ a, 1 ≤ opt (d a).I →
      ∃ A, w a = out (d a).I A ∧
        1 / (lossSC (d a).I.n (d a).h : ℚ) ≤ score (d a).I A := by
  let good := {a // 1 ≤ opt (d a).I}
  have h' : Writer.Source (fun a : good => e a.1) (fun a => d a.1) :=
    W.pull hs Subtype.val (W.self _)
  obtain ⟨A,⟨f,hf,ha⟩,hv⟩ := valid_run h h' (fun a => hr a.1) (fun a => a.2)
  exact ⟨fun a => f (e a),⟨f,hf,fun _ => rfl⟩,
    fun a ho => ⟨A ⟨a,ho⟩,ha ⟨a,ho⟩,hv ⟨a,ho⟩⟩⟩

def initial (I : Inst) (j : ℕ) (hn : 2 ≤ I.n) (hj : 1 ≤ j ∧ j ≤ roundsLog I.n) :
    ExchangeInput where
  I := I
  h := j
  hn := hn
  depth := hj
  M _ := none
  R := Finset.univ
  single := by simp
  big := by simp
  unmatched := fun _ _ _ => by simp

theorem initial_read {I : α → Inst} {j : α → ℕ}
    (hn : ∀ a, 2 ≤ (I a).n) (hj : ∀ a, 1 ≤ j a ∧ j a ≤ roundsLog (I a).n)
    (he : W e fun a => encode (I a)) (hd : N e j)
    (hc : N e fun a => Layout.count (I a).n (j a))
    (hl : N e fun a => lossSC (I a).n (j a)) :
    Writer.Source e (fun a => initial (I a) (j a) (hn a) (hj a)) := by
  have hq := he.pair hd.bits
  have h0 : W e (fun a => out (I a) (fun _ => none)) :=
    W.table (TrialWords.goods he) (fun _ _ => natBits 0) (N.const 0).bits
  have h1 : W e (fun a => setBitsSC (n := (I a).n) Finset.univ) := by
    refine W.table (TrialWords.agents he)
      (fun _ i => [decide (i ∈ Finset.univ)]) ?_
    exact ⟨_,constFn_mem_FP [true],fun _ => by simp⟩
  have hw := ForestWords.append (ForestWords.framed hq) (h0.pair h1)
  exact ForestWords.append (ForestWords.framed hw)
    ((Estimate.unary hc).pair (Estimate.unary hl))

set_option maxHeartbeats 1000000 in
theorem normalized_run (h : Mixed) {I : α → Inst} {j : α → ℕ}
    (hn : ∀ a, 2 ≤ (I a).n) (hj : ∀ a, 1 ≤ j a ∧ j a ≤ roundsLog (I a).n)
    (he : W e fun a => encode (I a)) (hd : N e j)
    (hc : N e fun a => Layout.count (I a).n (j a))
    (hl : N e fun a => lossSC (I a).n (j a)) :
    ∃ w, W e w ∧ ∀ a, 1 ≤ opt (I a) →
      ∃ A, w a = out (I a) A ∧ 1 / (lossSC (I a).n (j a) : ℚ) ≤ score (I a) A := by
  let D (a) := initial (I a) (j a) (hn a) (hj a)
  have h₀ : Writer.Source e D := initial_read (I := I) (j := j) hn hj he hd hc hl
  have hr (a) : (D a).R = (Owners (D a).M)ᶜ := by
    change Finset.univ = (Owners (I := I a) (fun _ => none))ᶜ
    ext i
    simp [Augment.mem]
  exact run (d := D) h h₀ hr

theorem solve (h : Mixed) {I : α → Inst} {j : α → ℕ}
    (hn : ∀ a, 2 ≤ (I a).n) (hj : ∀ a, 1 ≤ j a ∧ j a ≤ roundsLog (I a).n)
    (he : W e fun a => encode (I a)) (hd : N e j)
    (hc : N e fun a => Layout.count (I a).n (j a))
    (hl : N e fun a => lossSC (I a).n (j a)) :
    ∃ A : ∀ a, Alloc (I a), W e (fun a => out (I a) (A a)) ∧
      ∀ a, opt (I a) ≤ 2 * (lossSC (I a).n (j a) : ℚ) * score (I a) (A a) := by
  let n := fun a => TrialWords.tests (I a)
  let T := fun z : Index n => TrialWords.trial (I z.1) z.2.val
  let r := ask_outer e n
  obtain ⟨w,hw,hgood⟩ := normalized_run (I := T) (j := fun z => j z.1) h
    (fun z => hn z.1) (fun z => hj z.1) (TrialWords.queries he)
    (hd.pull Sigma.fst r) (hc.pull Sigma.fst r) (hl.pull Sigma.fst r)
  refine TrialWords.pick he hw (fun a => lossSC (I a).n (j a)) ?_ hgood
  intro a
  have hb := ExchangeTree.loss_lower (initial (I a) (j a) (hn a) (hj a))
  exact lt_of_lt_of_le (by norm_num : (0 : ℚ) < 4) hb

end SantaClaus.RoundLoop
