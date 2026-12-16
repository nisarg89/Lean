import SantaClaus.Algorithm.PathSplit
import SantaClaus.Algorithm.ExchangeWriter
import SantaClaus.Appendix.PermutationLoop
import SantaClaus.Hardness.ScanControl

/-! Source cycles and their finite word representation. -/

noncomputable section
namespace SantaClaus.ExchangeTree.PathSplit

open FairDivision.LinearAlgebra.CountedBirkhoff
open scoped Classical

theorem transport {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {A : Matrix α α ℚ} {l : List (ℚ × Equiv.Perm α)}
    (h : GreedyTrace A l) (M : Matrix β β ℚ) (he : ∀ i j, M (e i) (e j) = A i j) :
    GreedyTrace M (l.map fun p => (p.1,e.permCongr p.2)) := by
  induction h generalizing M with
  | zero =>
    have h0 : M = 0 := by
      ext i j
      obtain ⟨i,rfl⟩ := e.surjective i
      obtain ⟨j,rfl⟩ := e.surjective j
      exact he i j
    rw [h0]
    exact .zero
  | @subtract A σ i hs hm l _ ih =>
    let τ := e.permCongr σ
    have hτ (a : α) : τ (e a) = e (σ a) := by simp [τ]
    have hv (a : α) : M (e a) (τ (e a)) = A a (σ a) := by rw [hτ,he]
    rw [List.map_cons]
    change GreedyTrace M ((A i (σ i),τ) :: _)
    rw [←hv i]
    refine GreedyTrace.subtract (e i) ?_ ?_ (ih _ ?_)
    · intro j
      obtain ⟨a,rfl⟩ := e.surjective j
      rw [hv]
      exact hs a
    · intro j
      obtain ⟨a,rfl⟩ := e.surjective j
      rw [hv,hv]
      exact hm a
    · intro a b
      simp [he,Equiv.toPEquiv_apply,hτ]

variable {s : ExchangeInput}

theorem visit (σ : Cycle s) (x : Vertex s) (xs : List (Good s)) (h : walk σ x xs)
    (k : ℕ) (hk : k ≤ xs.length) : (σ ^ (k+1)) x = xs[k]? := by
  induction xs generalizing x k with
  | nil =>
    have he := Nat.eq_zero_of_le_zero hk
    simpa [he,walk] using h
  | cons g gs ih =>
    rw [walk] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      rw [pow_succ,Equiv.Perm.mul_apply,h.1]
      exact ih (some g) h.2 k (Nat.le_of_succ_le_succ hk)

theorem path_length (σ : Cycle s) : (path σ).length ≤ s.I.m := by
  have h := (path_nodup σ).length_le_card
  simpa [Good] using h

def flip (w : Word) := pack [fieldAt w 0,fieldAt w 2,fieldAt w 1]

theorem flip_exact (q : ℚ) (h : q ≠ 0) : flip (ratBits q) = ratBits q⁻¹ := by
  have hn := Rat.num_ne_zero.mpr h
  have hs : q.num.sign.natAbs = 1 := by
    rcases lt_or_gt_of_ne hn with hl | hr
    · rw [Int.sign_eq_neg_one_of_neg hl]
      rfl
    · rw [Int.sign_eq_one_of_pos hr]
      rfl
  simp only [flip,ratBits]
  rw [fieldAt_pack _ _ (by simp),fieldAt_pack _ _ (by simp),fieldAt_pack _ _ (by simp)]
  simp [Rat.num_inv,Rat.den_inv,hn,Int.natAbs_mul,hs]

end SantaClaus.ExchangeTree.PathSplit

namespace SantaClaus.ExchangeTree.Writer
open Complexity FairDivision.Optimization UniformLaxProgramFP PathSplit
open scoped Classical

variable {α : Type} {e : α → Word} {n : α → ℕ} {x y : α → Word} {f g : α → ℚ}

theorem W.pair (hx : W e x) (hy : W e y) : W e fun a => pack [x a,y a] := by
  obtain ⟨v,hv,ev⟩ := hx
  obtain ⟨w,hw,ew⟩ := hy
  exact ⟨_, SlotWords.pairPack_fp hv hw,fun a => by simp only [ev,ew]⟩

theorem N.bits (hn : N e n) : W e fun a => natBits (n a) := by
  obtain ⟨u,hu,eu⟩ := hn
  exact ⟨_, bits_mem_FP hu,fun a => by simp only [eu,natBits]⟩

theorem flip_fp : PathSplit.flip ∈ FP := by
  have h (i : ℕ) := frame_fp (fieldAt_fp id_mem_FP (UnaryFn.const i))
  exact Cobham.appendFn_mem_FP (h 0) (Cobham.appendFn_mem_FP (h 2)
    (Cobham.appendFn_mem_FP (h 1) (constFn_mem_FP [])))

theorem Q.inv (hf : Q e f) : Q e fun a => (f a)⁻¹ := by
  have he := (hf.le (Q.const 0)).and ((Q.const 0).le hf)
  have hz := he.congr (q := fun a => f a = 0) (fun _ => le_antisymm_iff.symm)
  apply Q.split hz
  · exact (Q.const 0).congr fun a => by rw [a.2,inv_zero]
  · obtain ⟨u,hu,eu⟩ := hf
    refine ⟨_,mem_FP_comp hu flip_fp,?_⟩
    intro a
    simp only [Function.comp_apply,eu,flip_exact _ a.2]

theorem Q.div (hf : Q e f) (hg : Q e g) : Q e fun a => f a / g a := by
  exact (hf.mul hg.inv).congr fun _ => (div_eq_mul_inv _ _).symm

theorem W.size {v : α → List Word} (h : W e fun a => pack (v a)) :
    N e fun a => (v a).length := by
  obtain ⟨u,hu,eu⟩ := h
  exact ⟨_,packedCount_fp.comp hu,fun a => by simp only [eu,packedCount_pack]⟩

theorem N.unpack {v : α → List Word} (h : W e fun a => pack (v a))
    (i : ∀ a, Fin (v a).length) (hi : N e fun a => (i a).val) :
    W e fun a => (v a)[(i a).val] := by
  exact (h.field hi).congr fun a => fieldAt_pack (v a) (i a).val (i a).isLt

end SantaClaus.ExchangeTree.Writer

namespace SantaClaus.ExchangeTree.RouteWords
open Complexity FairDivision.Optimization UniformLaxProgramFP Writer PathSplit
open FairDivision.LinearAlgebra.CountedBirkhoff
open scoped Classical

variable {s : ExchangeInput}

def idx (s : ExchangeInput) (x : Vertex s) := ((finSuccEquiv s.I.m).symm x).val

def encoded (σ : Cycle s) : Word := tab fun i => natBits (idx s (σ (finSuccEquiv s.I.m i)))

def step (m : ℕ) (w : Word) (k : ℕ) := cappedNat (fieldAt w k) m

def run (m : ℕ) (w : Word) (k : ℕ) := (step m w)^[k] 0

def size (m : ℕ) (w : Word) :=
  (List.range (m+1)).findIdx fun j => decide (run m w (j+1) = 0)

theorem idx_none (s : ExchangeInput) : idx s none = 0 := by
  rfl

theorem idx_some (g : Good s) : idx s (some g) = g.val + 1 := by
  rfl

theorem idx_inj {x y : Vertex s} : idx s x = idx s y ↔ x = y := by
  rw [idx,idx,Fin.val_inj,Equiv.apply_eq_iff_eq]

theorem run_exact (σ : Cycle s) (k : ℕ) :
    run s.I.m (encoded σ) k = idx s ((σ ^ k) none) := by
  induction k with
  | zero => simp [run,idx_none]
  | succ k ih =>
    rw [run,Function.iterate_succ_apply',←run,ih,pow_succ',Equiv.Perm.mul_apply]
    unfold step encoded idx
    rw [fieldAt_tab,Equiv.apply_symm_apply]
    exact cappedNat_bits (Nat.le_of_lt_succ (Fin.isLt _))

theorem run_fp {m k : Word → ℕ} {u : Word → Word}
    (hm : UnaryFn m) (hu : u ∈ FP) (hk : UnaryFn k) :
    UnaryFn fun z => run (m z) (u z) (k z) := by
  have h := cappedNat_fp
    (fieldAt_fp (mem_FP_comp Cobham.fstBlock_mem_FP hu) UnaryFn.index) hm.lift
  apply UnaryFn.iterate (s := fun z => step (m z) (u z)) h (UnaryFn.const 0) hk hm
  intro z j _
  cases j with
  | zero => exact Nat.zero_le _
  | succ j =>
    rw [Function.iterate_succ_apply']
    exact min_le_right _ _

theorem size_exact (σ : Cycle s) : size s.I.m (encoded σ) = (path σ).length := by
  have hb : (path σ).length < (List.range (s.I.m + 1)).length := by
    rw [List.length_range]
    exact Nat.lt_succ_of_le (path_length σ)
  rw [size,List.findIdx_eq hb]
  constructor
  · simp only [List.getElem_range,run_exact,visit σ none _ (walk_path σ) _ le_rfl,
      List.getElem?_eq_none (le_refl _),idx_none,decide_true]
  · intro j hj
    simp only [List.getElem_range,run_exact,visit σ none _ (walk_path σ) _ hj.le,
      List.getElem?_eq_getElem hj,idx_some]
    simp

theorem size_fp {m : Word → ℕ} {u : Word → Word}
    (hm : UnaryFn m) (hu : u ∈ FP) : UnaryFn fun z => size (m z) (u z) := by
  have hv := run_fp hm.lift (mem_FP_comp Cobham.fstBlock_mem_FP hu)
    (UnaryFn.index.add (UnaryFn.const 1))
  refine ((hm.add (UnaryFn.const 1)).find (FPPred.eq hv (UnaryFn.const 0))).of_eq ?_
  intro z
  simp only [size,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]

def pathWord {s : ExchangeInput} (σ : Cycle s) :=
  pack ((path σ).map fun g => natBits g.val)

variable {α : Type} {e : α → Word} {d : α → ExchangeInput}
    {σ : ∀ a, Cycle (d a)} {k : α → ℕ}

structure ReadCycle (e : α → Word) (d : α → ExchangeInput) (σ : ∀ a, Cycle (d a)) : Prop where
  src : Writer.Source e d
  code : W e fun a => encoded (σ a)

theorem ReadCycle.pull {β : Type} {t : β → Word} (h : ReadCycle e d σ)
    (l : β → α) (hl : W t fun b => e (l b)) :
    ReadCycle t (fun b => d (l b)) (fun b => σ (l b)) := by
  exact ⟨W.pull h.src l hl,h.code.pull l hl⟩

theorem ReadCycle.length (h : ReadCycle e d σ) : N e fun a => (path (σ a)).length := by
  obtain ⟨m,hm,em⟩ := h.src.goods
  obtain ⟨u,hu,eu⟩ := h.code
  refine ⟨_,size_fp hm hu,?_⟩
  intro a
  simp only [em,eu,size_exact]

theorem ReadCycle.visit (h : ReadCycle e d σ) (hk : N e k) :
    N e fun a => idx (d a) ((σ a ^ k a) none) := by
  obtain ⟨m,hm,em⟩ := h.src.goods
  obtain ⟨u,hu,eu⟩ := h.code
  obtain ⟨v,hv,ev⟩ := hk
  refine ⟨_,run_fp hm hu hv,?_⟩
  intro a
  simp only [em,eu,ev,run_exact]

theorem ReadCycle.good (h : ReadCycle e d σ) (hk : N e k)
    (hb : ∀ a, k a < (path (σ a)).length) :
    N e fun a => ((path (σ a))[k a]'(hb a)).val := by
  refine ((h.visit (hk.add (N.const 1))).sub (N.const 1)).congr fun a => ?_
  rw [PathSplit.visit _ _ _ (walk_path (σ a)) _ (hb a).le,List.getElem?_eq_getElem (hb a),idx_some]
  simp

theorem ReadCycle.last (h : ReadCycle e d σ) :
    N e fun a => idx (d a) ((σ a).symm none) := by
  refine (h.visit h.length).congr fun a => ?_
  have hp := PathSplit.visit _ _ _ (walk_path (σ a)) _ le_rfl
  rw [pow_succ',Equiv.Perm.mul_apply,List.getElem?_eq_none (le_refl _)] at hp
  exact congrArg _ ((σ a).eq_symm_apply.mpr hp)

theorem ReadCycle.path (h : ReadCycle e d σ) : W e fun a => pathWord (σ a) := by
  let n := fun a => (PathSplit.path (σ a)).length
  have t := h.pull Sigma.fst (ask_outer e n)
  have htab := W.table h.length
    (fun a i => natBits ((PathSplit.path (σ a)).get i).val)
    (t.good (ask_inner e n) (fun z => z.2.isLt)).bits
  refine htab.congr fun a => ?_
  rw [tab,pathWord]
  apply congrArg pack
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

end SantaClaus.ExchangeTree.RouteWords

namespace SantaClaus.ExchangeTree.RouteWords
open Complexity FairDivision.Optimization UniformLaxProgramFP Writer PathSplit
open FairDivision.LinearAlgebra.CountedBirkhoff
open scoped Classical

variable {α β : Type} {e : α → Word} {t : β → Word} {d : α → ExchangeInput}
    {f : ∀ a, Flow (d a)} {i : ∀ a, Agent (d a)} {g k : ∀ a, Good (d a)}
    {x y : ∀ a, Vertex (d a)}

structure ReadFlow (e : α → Word) (d : α → ExchangeInput) (f : ∀ a, Flow (d a)) : Prop where
  src : Writer.Source e d
  agent : ∀ {β : Type} {t : β → Word} (l : β → α), W t (fun b => e (l b)) →
    ∀ i : ∀ b, Agent (d (l b)), (N t fun b => (i b).val) →
    (Q t fun b => (f (l b)).stop (i b)) ∧
    ∀ g : ∀ b, Good (d (l b)), (N t fun b => (g b).val) →
      (Q t fun b => (f (l b)).first (i b) (g b)) ∧ (Q t fun b => (f (l b)).more (i b) (g b))

theorem ReadFlow.pull (h : ReadFlow e d f) (l : β → α) (hl : W t fun b => e (l b)) :
    ReadFlow t (fun b => d (l b)) (fun b => f (l b)) := by
  refine ⟨W.pull h.src l hl,?_⟩
  intro γ w r hr j hj
  exact h.agent (l ∘ r) (hl.pull r hr) j hj

theorem ReadFlow.source (h : ReadFlow e d f) (hg : N e fun a => (g a).val) :
    Q e fun a => PathSplit.source (f a) (g a) := by
  let n := fun a => (d a).I.n
  have t := h.agent Sigma.fst (ask_outer e n) (fun b => b.2) (ask_inner e n)
  exact Q.sum h.src.agents (fun a i => (f a).first i (g a))
    (t.2 (fun b => g b.1) (hg.pull Sigma.fst (ask_outer e n))).1

theorem ReadFlow.load (h : ReadFlow e d f) (hg : N e fun a => (g a).val) :
    Q e fun a => (f a).load (g a) := by
  let n := fun a => (d a).I.n
  have t := h.agent Sigma.fst (ask_outer e n) (fun b => b.2) (ask_inner e n)
  have z := t.2 (fun b => g b.1) (hg.pull Sigma.fst (ask_outer e n))
  exact Q.sum h.src.agents (fun a i => (f a).first i (g a) + (f a).more i (g a)) (z.1.add z.2)

theorem ReadFlow.sink (h : ReadFlow e d f) (hg : N e fun a => (g a).val) :
    Q e fun a => PathSplit.sink (f a) (g a) := by
  let n := fun a => (d a).I.n
  have t := h.agent Sigma.fst (ask_outer e n) (fun b => b.2) (ask_inner e n)
  have s : Writer.Source (ask e n) (fun b => d b.1) := W.pull h.src Sigma.fst (ask_outer e n)
  have p := s.matched (i := fun b => b.2) (g := fun b => g b.1)
    (ask_inner e n) (hg.pull Sigma.fst (ask_outer e n))
  have q := Q.sum h.src.agents
    (fun a i => if (d a).M (g a) = some i then (f a).stop i else 0)
    (p.choose t.1 (Q.const 0))
  have hp := (h.src.owner hg).eq (N.const 0)
  refine (hp.choose (h.load hg) q).congr fun a => ?_
  cases he : (d a).M (g a) <;> simp [PathSplit.sink,he]

theorem ReadFlow.arc (h : ReadFlow e d f)
    (hg : N e fun a => (g a).val) (hk : N e fun a => (k a).val) :
    Q e fun a => PathSplit.arc (f a) (g a) (k a) := by
  let n := fun a => (d a).I.n
  have t := h.agent Sigma.fst (ask_outer e n) (fun b => b.2) (ask_inner e n)
  have s : Writer.Source (ask e n) (fun b => d b.1) := W.pull h.src Sigma.fst (ask_outer e n)
  have p := s.matched (i := fun b => b.2) (g := fun b => g b.1)
    (ask_inner e n) (hg.pull Sigma.fst (ask_outer e n))
  have v := (t.2 (fun b => k b.1) (hk.pull Sigma.fst (ask_outer e n))).2
  have q := Q.sum h.src.agents
    (fun a i => if (d a).M (g a) = some i then (f a).more i (k a) else 0)
    (p.choose v (Q.const 0))
  refine q.congr fun a => ?_
  cases he : (d a).M (g a) <;> simp [PathSplit.arc,he]

theorem vertex (hx : N e fun a => idx (d a) (x a)) (v : ∀ a, Vertex (d a) → ℚ)
    (zero : Q e fun a => v a none)
    (next : ∀ {β : Type} {t : β → Word} (l : β → α), W t (fun b => e (l b)) →
      ∀ g : ∀ b, Good (d (l b)), (N t fun b => (g b).val) →
        Q t fun b => v (l b) (some (g b))) : Q e fun a => v a (x a) := by
  have hp := (hx.eq (N.const 0)).congr (q := fun a => x a = none)
    (fun a => idx_inj (s := d a) (x := x a) (y := none))
  apply Q.split hp
  · exact (zero.pull Subtype.val (W.self _)).congr fun a => by rw [a.2]
  · let B := {a // x a ≠ none}
    have hs (b : B) : ∃ g, x b.1 = some g := by
      cases he : x b.1 with
      | none => exact (b.2 he).elim
      | some g => exact ⟨g,rfl⟩
    choose g hg using hs
    have h0 := W.self (fun b : B => e b.1)
    have hi : N (fun b : B => e b.1) fun b => (g b).val := by
      refine ((hx.pull Subtype.val h0).sub (N.const 1)).congr fun b => ?_
      rw [hg,idx_some,Nat.add_sub_cancel]
    exact (next Subtype.val h0 g hi).congr fun b => by rw [hg]

attribute [local irreducible] PathSplit.source Q

theorem ReadFlow.rate (h : ReadFlow e d f) (hx : N e fun a => idx (d a) (x a)) :
    Q e fun a => PathSplit.rate (f a) (x a) := by
  refine vertex (x := x) hx (fun a z => PathSplit.rate (f a) z) ?_ ?_
  · let m := fun a => (d a).I.m
    have t := h.pull Sigma.fst (ask_outer e m)
    refine Q.sum h.src.goods (fun a b => PathSplit.source (f a) b) ?_
    with_reducible
      exact t.source (g := fun z : Index m => z.2) (ask_inner e m)
  · intro β t l hl b hb
    exact (h.pull l hl).load (g := b) hb

theorem ReadFlow.weight (h : ReadFlow e d f)
    (hx : N e fun a => idx (d a) (x a)) (hy : N e fun a => idx (d a) (y a)) :
    Q e fun a => PathSplit.weight (f a) (x a) (y a) := by
  refine vertex (x := x) hx (fun a z => PathSplit.weight (f a) z (y a)) ?_ ?_
  · refine vertex (x := y) hy (fun a z => PathSplit.weight (f a) none z) (Q.const 0) ?_
    intro β t l hl b hb
    exact (h.pull l hl).source (g := b) hb
  · intro β t l hl b hb
    have a := h.pull l hl
    refine vertex (d := fun c => d (l c)) (x := fun c => y (l c)) (hy.pull l hl)
      (fun c z => PathSplit.weight (f (l c)) (some (b c)) z) (a.sink (g := b) hb) ?_
    intro γ v p hp c hc
    exact (a.pull p hp).arc (g := fun z => b (p z)) (k := c) (hb.pull p hp) hc

theorem ReadFlow.matrix (h : ReadFlow e d f)
    (hx : N e fun a => idx (d a) (x a)) (hy : N e fun a => idx (d a) (y a)) :
    Q e fun a => PathSplit.matrix (f a) (x a) (y a) := by
  have hs : Q e (fun a => scale (d a)) := h.src.goods.rat.add (Q.const 1)
  have hp := (hx.eq hy).congr (q := fun a => x a = y a) fun _ => idx_inj
  exact ((h.weight hx hy).add (hp.choose (hs.sub (h.rate hx)) (Q.const 0))).div hs

attribute [local semireducible] PathSplit.source Q

def square {s : ExchangeInput} (f : Flow s) : PermutationLoop.Square (s.I.m+1) :=
  Matrix.reindex (finSuccEquiv _).symm (finSuccEquiv _).symm (matrix f)

theorem ReadFlow.square (h : ReadFlow e d f) :
    W e fun a => PermutationLoop.input (RouteWords.square (f a)) := by
  let n := fun a => (d a).I.m + 1
  have hn := h.src.goods.add (N.const 1)
  have h₁ := h.pull Sigma.fst (ask_outer e n)
  let m := fun z : Index n => n z.1
  have hm := hn.pull Sigma.fst (ask_outer e n)
  have h₂ := h₁.pull Sigma.fst (ask_outer (ask e n) m)
  let x := fun z : Index m => finSuccEquiv _ z.1.2
  let y := fun z : Index m => finSuccEquiv _ z.2
  have hx := (ask_inner e n).pull Sigma.fst (ask_outer (ask e n) m)
  have hy := ask_inner (ask e n) m
  have hw := h₂.matrix (x := x) (y := y)
    (hx.congr (fun z => by simp [x,idx])) (hy.congr (fun z => by simp [y,idx]))
  exact hn.bits.pair (W.table hn
    (fun a i => tab (fun j => ratBits (RouteWords.square (f a) i j)))
    (W.table hm (fun z j => ratBits (RouteWords.square (f z.1) z.2 j)) hw))

end SantaClaus.ExchangeTree.RouteWords

namespace SantaClaus.ExchangeTree.RouteWords
open Complexity FairDivision.Optimization UniformLaxProgramFP Writer PathSplit
open FairDivision.LinearAlgebra.CountedBirkhoff
open scoped Classical

def fields {s : ExchangeInput} (p : ℚ × Cycle s) := pack [ratBits p.1, encoded p.2]
def code {s : ExchangeInput} (l : Tape s) := pack (l.map fields)

theorem encoded_transport (s : ExchangeInput) (p : Equiv.Perm (Fin (s.I.m+1))) :
    encoded (s := s) ((finSuccEquiv _).permCongr p) = PermutationLoop.perm p := by
  simp [encoded,idx,PermutationLoop.perm]

theorem decompose :
    ∃ v ∈ FP, ∀ (s : ExchangeInput) (f : Flow s),
      matrix f ∈ doublyStochastic ℚ (Vertex s) →
      ∃ l : Tape s, GreedyTrace (matrix f) l ∧ l.length ≤ (s.I.m+1)^2 ∧
        v (PermutationLoop.input (square f)) = code l := by
  obtain ⟨v,hv,hs⟩ := PermutationLoop.decomposition_fp
  refine ⟨v,hv,?_⟩
  intro s f hd
  have hsq : square f ∈ doublyStochastic ℚ (Fin (s.I.m+1)) :=
    reindex_mem_doublyStochastic hd
  obtain ⟨l,hl,hb,he⟩ := hs _ (Nat.succ_pos _) _ hsq
  let e : Fin (s.I.m+1) ≃ Vertex s := finSuccEquiv _
  refine ⟨_,transport e hl (matrix f) (fun _ _ => rfl),by simpa using hb,?_⟩
  rw [he]
  simp only [code,pack,List.map_map,List.flatMap_map,PermutationLoop.tape,
    Function.comp_def,fields,encoded_transport,e]
  rfl

def Valid (s : ExchangeInput) := 1 ≤ opt s.I ∧
  ¬ ∃ p, initialSC s p ∧ ∀ t ∈ p, bigTrail s t.1 t.2 none

abbrev Tree := ∀ s, History s → Flow s
abbrev Routes := ∀ s, History s → Tape s

structure Certificate (T : Tree) (L : Routes) : Prop where
  feasible : ∀ s, Valid s → Feasible (T s)
  paths : ∀ s, Valid s → Partition (T s) (parts (L s))
  trace : ∀ s, Valid s → ∀ u : History s, u.length ≤ s.h → u ≠ [] →
    GreedyTrace (matrix (T s u)) (L s u) ∧ (L s u).length ≤ (s.I.m+1)^2
  flow : ∀ {α : Type} {e : α → Word} {d : α → ExchangeInput}, Writer.Source e d →
    ∀ u : ∀ a, Layout.Node (d a), (N e fun a => Layout.number (d a) (u a).1) →
      (Q e fun a => (T (d a) (u a).1).mass) ∧
      (∀ i : ∀ a, Agent (d a), (N e fun a => (i a).val) →
        Q e fun a => (T (d a) (u a).1).empty (i a)) ∧
      ReadFlow e d (fun a => T (d a) (u a).1)
  tape : ∀ {α : Type} {e : α → Word} {d : α → ExchangeInput}, Writer.Source e d →
    (∀ a, Valid (d a)) → ∀ u : ∀ a, Layout.Node (d a), (∀ a, (u a).1 ≠ []) →
      (N e fun a => Layout.number (d a) (u a).1) → W e fun a => code (L (d a) (u a).1)

theorem solve : ∃ (T : Tree) (L : Routes), Certificate T L := by
  obtain ⟨T,ht,ha⟩ := Writer.solve
  obtain ⟨v,hv,hv'⟩ := decompose
  have hf (s : ExchangeInput) (hs : Valid s) : Feasible (T s) := ht s hs.1 hs.2
  have hl (s : ExchangeInput) (u : History s) : ∃ l : Tape s,
      Valid s → u.length ≤ s.h → u ≠ [] →
        GreedyTrace (matrix (T s u)) l ∧ l.length ≤ (s.I.m+1)^2 ∧
        v (PermutationLoop.input (square (T s u))) = code l := by
    by_cases h : Valid s ∧ u.length ≤ s.h ∧ u ≠ []
    · have he := hf s h.1
      obtain ⟨l,hl⟩ := hv' s _ (ds (he.localFlow u h.2.1) h.2.2
        (fun g => (he.load_le _ h.2.1 g).trans (mass_le _ he u h.2.1)))
      exact ⟨l,fun _ _ _ => hl⟩
    · exact ⟨[],fun hs hu hn => (h ⟨hs,hu,hn⟩).elim⟩
  choose L hL using hl
  have reader {α : Type} {e : α → Word} {d : α → ExchangeInput}
      (h : Writer.Source e d) (u : ∀ a, Layout.Node (d a))
      (hu : N e fun a => Layout.number (d a) (u a).1) :
      ReadFlow e d (fun a => T (d a) (u a).1) := by
    refine ⟨h,?_⟩
    intro β t p hp i hi
    exact ((ha (s := fun b => d (p b)) (W.pull h p hp) (fun b => u (p b))
      (hu.pull p hp)).2 i hi).2
  refine ⟨T,L,hf,?_,?_,?_,?_⟩
  · intro s hs u hu hn
    exact split_at (L s) ((hf s hs).localFlow u hu) hn (hL s u hs hu hn).1
  · intro s hs u hu hn
    have hh := hL s u hs hu hn
    exact ⟨hh.1,hh.2.1⟩
  · intro α e d h u hu
    exact ⟨(ha h u hu).1,fun i hi => ((ha h u hu).2 i hi).1,reader h u hu⟩
  · intro α e d h hs u hn hu
    obtain ⟨w,hw,ew⟩ := (reader h u hu).square
    refine ⟨_,mem_FP_comp hw hv,?_⟩
    intro a
    simp only [Function.comp_apply,ew]
    exact (hL _ _ (hs a) (u a).2 (hn a)).2.2

end SantaClaus.ExchangeTree.RouteWords

namespace SantaClaus.ExchangeTree.RouteWords
open Complexity FairDivision.Optimization UniformLaxProgramFP Writer PathSplit
open FairDivision.LinearAlgebra.CountedBirkhoff
open scoped Classical

variable {α β : Type} {e : α → Word} {t : β → Word} {d : α → ExchangeInput}
    {σ : ∀ a, Cycle (d a)} {i : ∀ a, Agent (d a)} {g : ∀ a, Good (d a)}
    {l : ∀ a, Tape (d a)} {u : ∀ a, History (d a)}

theorem test {n : α → ℕ} (hn : N e n) (p : ∀ a, Fin (n a) → Prop)
    (hp : P (ask e n) fun z => p z.1 z.2) : P e fun a => ∃ j, p a j := by
  obtain ⟨u,hu,eu⟩ := hn
  obtain ⟨v,hv,ev⟩ := hp
  refine ⟨_,FPPred.exists_lt hu hv,?_⟩
  intro a
  simp only [eu]
  constructor
  · rintro ⟨j,hj,he⟩
    exact ⟨⟨j,hj⟩,(ev ⟨a,⟨j,hj⟩⟩).mp he⟩
  · rintro ⟨j,hj⟩
    exact ⟨j.val,j.isLt,(ev ⟨a,j⟩).mpr hj⟩

theorem ReadCycle.member (h : ReadCycle e d σ) (hg : N e fun a => (g a).val) :
    P e fun a => g a ∈ PathSplit.path (σ a) := by
  let n := fun a => (PathSplit.path (σ a)).length
  have t := h.pull Sigma.fst (ask_outer e n)
  have he := (t.good (ask_inner e n) (fun b => b.2.isLt)).eq
    (hg.pull Sigma.fst (ask_outer e n))
  refine (test h.length (fun a j => ((PathSplit.path (σ a)).get j).val = (g a).val)
    he).congr fun a => ?_
  simp only [Fin.val_inj,List.mem_iff_get]

theorem ReadCycle.terminal (h : ReadCycle e d σ) (hi : N e fun a => (i a).val) :
    P e fun a => PathSplit.terminal (σ a) = some (i a) := by
  let m := fun a => (d a).I.m
  have t := h.pull Sigma.fst (ask_outer e m)
  have he := (t.last.eq ((ask_inner e m).add (N.const 1))).congr
    (q := fun z => (σ z.1).symm none = some z.2)
    fun z => idx_inj (s := d z.1) (x := (σ z.1).symm none) (y := some z.2)
  have hm := t.src.matched (i := fun z => i z.1) (g := fun z => z.2)
    (hi.pull Sigma.fst (ask_outer e m)) (ask_inner e m)
  refine (test h.src.goods (fun a b => (σ a).symm none = some b ∧
    (d a).M b = some (i a)) (he.and hm)).congr fun a => ?_
  cases hv : (σ a).symm none <;> simp [PathSplit.terminal,hv]

theorem ReadCycle.free (h : ReadCycle e d σ) :
    P e fun a => PathSplit.terminal (σ a) = none := by
  let n := fun a => (d a).I.n
  have t := h.pull Sigma.fst (ask_outer e n)
  have he := t.terminal (i := fun z => z.2) (ask_inner e n)
  refine (test h.src.agents (fun a b => PathSplit.terminal (σ a) = some b)
    he).not.congr fun a => ?_
  cases PathSplit.terminal (σ a) <;> simp

theorem ReadCycle.lastGood (h : ReadCycle e d σ) (hg : N e fun a => (g a).val) :
    P e fun a => (σ a).symm none = some (g a) := by
  exact (h.last.eq (hg.add (N.const 1))).congr fun a =>
    idx_inj (s := d a) (x := (σ a).symm none) (y := some (g a))

theorem ReadCycle.reward (h : ReadCycle e d σ) (hi : N e fun a => (i a).val)
    (u : ∀ a, History (d a)) : Q e fun a => PathSplit.reward (i a :: u a) (σ a) := by
  have hx := (h.visit (N.const 1)).congr
    (m := fun a => idx (d a) (σ a none)) (fun a => by rw [pow_one])
  refine vertex (x := fun a => σ a none) hx
    (fun a b => b.elim 0 ((d a).I.v (i a))) (Q.const 0) ?_
  intro β t r hr g hg
  have hs : Writer.Source t (fun b => d (r b)) := W.pull h.src r hr
  exact hs.value (i := fun b => i (r b)) (g := g) (hi.pull r hr) hg

structure ReadTape (e : α → Word) (d : α → ExchangeInput) (l : ∀ a, Tape (d a)) : Prop where
  src : Writer.Source e d
  tape : W e fun a => code (l a)

theorem ReadTape.length (h : ReadTape e d l) : N e fun a => (l a).length := by
  exact (W.size (v := fun a => (l a).map fields) h.tape).congr fun a => List.length_map _

theorem ReadTape.pull (h : ReadTape e d l) (r : β → α) (hr : W t fun b => e (r b)) :
    ReadTape t (fun b => d (r b)) (fun b => l (r b)) := by
  exact ⟨W.pull h.src r hr,h.tape.pull r hr⟩

theorem ReadTape.atIndex (h : ReadTape e d l) (j : ∀ a, Fin (l a).length)
    (hj : N e fun a => (j a).val) :
    (Q e fun a => ((l a).get (j a)).1) ∧ ReadCycle e d (fun a => ((l a).get (j a)).2) := by
  have hw : W e (fun a => fields ((l a).get (j a))) := by
    refine (h.tape.field hj).congr fun a => ?_
    rw [code,fieldAt_pack _ _ (by simp),List.getElem_map]
    rfl
  refine ⟨W.congr (hw.field (N.const 0)) ?_,h.src,(hw.field (N.const 1)).congr ?_⟩
  · intro a
    rw [fields,fieldAt_pack _ _ (by simp)]
    rfl
  · intro a
    rw [fields,fieldAt_pack _ _ (by simp)]
    rfl

theorem ReadTape.integrate (h : ReadTape e d l) (v : ∀ a, Cycle (d a) → ℚ)
    (hv : ∀ {β : Type} {t : β → Word} (r : β → α), W t (fun b => e (r b)) →
      ∀ σ : ∀ b, Cycle (d (r b)), ReadCycle t (fun b => d (r b)) σ →
        Q t fun b => v (r b) (σ b)) :
    Q e fun a => PathSplit.integrate (l a) (v a) := by
  let n := fun a => (l a).length
  have t := h.pull Sigma.fst (ask_outer e n)
  obtain ⟨hq,hc⟩ := t.atIndex (fun z => z.2) (ask_inner e n)
  have he := hv Sigma.fst (ask_outer e n) _ hc
  have hs : Q (ask e n) (fun z => scale (d z.1)) := t.src.goods.rat.add (Q.const 1)
  refine (Q.sum h.length
    (fun a b => scale (d a) * ((l a).get b).1 * v a ((l a).get b).2)
    ((hs.mul hq).mul he)).congr fun a => ?_
  unfold PathSplit.integrate
  conv_rhs => rw [←List.ofFn_get (l a),List.map_ofFn,List.sum_ofFn]
  rfl

theorem marker {p : α → Prop} (h : P e p) : Q e fun a => mark (p a) := by
  exact h.choose (Q.const 1) (Q.const 0)

attribute [local irreducible] Q mark PathSplit.integrate

theorem ReadTape.childUse (h : ReadTape e d l) (hi : N e fun a => (i a).val)
    (hg : N e fun a => (g a).val) :
    Q e fun a => PathSplit.integrate (l a)
      (fun p => mark (terminal p = some (i a) ∧ g a ∈ path p)) := by
  refine h.integrate (fun a p => mark (terminal p = some (i a) ∧ g a ∈ path p)) ?_
  intro β t r hr σ hσ
  have ht := hσ.terminal (i := fun b => i (r b)) (hi.pull r hr)
  have hm := hσ.member (g := fun b => g (r b)) (hg.pull r hr)
  with_reducible exact marker (ht.and hm)

theorem ReadTape.freeUse (h : ReadTape e d l) (hg : N e fun a => (g a).val) :
    Q e fun a => PathSplit.integrate (l a)
      (fun p => mark (terminal p = none ∧ g a ∈ path p)) := by
  refine h.integrate (fun a p => mark (terminal p = none ∧ g a ∈ path p)) ?_
  intro β t r hr σ hσ
  have hm := hσ.member (g := fun b => g (r b)) (hg.pull r hr)
  with_reducible exact marker (hσ.free.and hm)

theorem ReadTape.childValue (h : ReadTape e d l) (hi : N e fun a => (i a).val)
    {j : ∀ a, Agent (d a)} (hj : N e fun a => (j a).val) (u : ∀ a, History (d a)) :
    Q e fun a => PathSplit.integrate (l a)
      (fun p => mark (terminal p = some (i a)) * reward (j a :: u a) p) := by
  refine h.integrate (fun a p => mark (terminal p = some (i a)) * reward (j a :: u a) p) ?_
  intro β t r hr σ hσ
  have ht := hσ.terminal (i := fun b => i (r b)) (hi.pull r hr)
  have hv := hσ.reward (i := fun b => j (r b)) (hj.pull r hr) (fun b => u (r b))
  with_reducible exact (marker ht).mul hv

theorem ReadTape.freeValue (h : ReadTape e d l) (hg : N e fun a => (g a).val)
    {j : ∀ a, Agent (d a)} (hj : N e fun a => (j a).val) (u : ∀ a, History (d a)) :
    Q e fun a => PathSplit.integrate (l a)
      (fun p => mark (terminal p = none ∧ p.symm none = some (g a)) * reward (j a :: u a) p) := by
  refine h.integrate (fun a p =>
    mark (terminal p = none ∧ p.symm none = some (g a)) * reward (j a :: u a) p) ?_
  intro β t r hr σ hσ
  have ht := hσ.lastGood (g := fun b => g (r b)) (hg.pull r hr)
  have hv := hσ.reward (i := fun b => j (r b)) (hj.pull r hr) (fun b => u (r b))
  with_reducible exact (marker (hσ.free.and ht)).mul hv

attribute [local semireducible] Q mark PathSplit.integrate

variable {T : Tree} {L : Routes}
structure Node (e : α → Word) (d : α → ExchangeInput) (u : ∀ a, History (d a)) : Prop where
  src : Writer.Source e d
  valid : ∀ a, Valid (d a)
  depth : ∀ a, (u a).length ≤ (d a).h
  number : N e fun a => Layout.number (d a) (u a)

theorem Node.pull (h : Node e d u) (r : β → α) (hr : W t fun b => e (r b)) :
    Node t (fun b => d (r b)) (fun b => u (r b)) := by
  exact ⟨W.pull h.src r hr,fun b => h.valid _,fun b => h.depth _,h.number.pull r hr⟩

theorem Node.flow (h : Node e d u) (c : Certificate T L) :
    (Q e fun a => (T (d a) (u a)).mass) ∧ ReadFlow e d (fun a => T (d a) (u a)) := by
  have ht := c.flow h.src (fun a => ⟨u a,h.depth a⟩) h.number
  exact ⟨ht.1,ht.2.2⟩

theorem Node.root (h : Node e d u) : P e fun a => u a = [] := by
  refine (h.number.eq (N.const 0)).congr fun a => ?_
  cases u a <;> simp [Layout.number]

theorem Node.tail (h : Node e d u) : Node e d (fun a => (u a).tail) := by
  refine ⟨h.src,h.valid,fun a => ?_,?_⟩
  · rw [List.length_tail]
    exact (Nat.sub_le _ _).trans (h.depth a)
  · refine ((h.number.sub (N.const 1)).div h.src.agents).congr fun a => ?_
    cases u a with
    | nil => simp [Layout.number]
    | cons b l =>
      have hb := Nat.zero_lt_of_lt b.isLt
      simp only [Layout.number,List.tail_cons,Nat.add_sub_cancel]
      rw [Nat.add_comm,Nat.mul_comm, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt b.isLt,zero_add]

theorem Node.tape (h : Node e d u) (c : Certificate T L) (hn : ∀ a, u a ≠ []) :
    ReadTape e d (fun a => L (d a) (u a)) := by
  exact ⟨h.src,c.tape h.src h.valid (fun a => ⟨u a,h.depth a⟩) hn h.number⟩

theorem Node.stop (h : Node e d u) (c : Certificate T L) (hi : N e fun a => (i a).val) :
    Q e fun a => (T (d a) (u a)).stop (i a) := by
  exact ((h.flow c).2.agent id (W.self e) i hi).1

theorem Node.transition (h : Node e d u) (c : Certificate T L) (hi : N e fun a => (i a).val) :
    Q e fun a => ExchangeTree.transition (T (d a)) (u a) (i a) := by
  exact (h.stop c hi).div (h.flow c).1

theorem Node.own (h : Node e d u) (c : Certificate T L) :
    Q e fun a => ownMass (T (d a)) (u a) := by
  have m := (h.flow c).1
  exact h.root.choose (Q.const 0) (m.div m)

theorem Node.label (h : Node e d u) (hn : ∀ a, u a ≠ []) :
    ∃ j : ∀ a, Agent (d a), (N e fun a => (j a).val) ∧
      ∀ a, u a = j a :: (u a).tail := by
  have hb (a : α) : ∃ j, u a = j :: (u a).tail := by
    cases he : u a with
    | nil => exact (hn a he).elim
    | cons j l => exact ⟨j,rfl⟩
  choose j hj using hb
  refine ⟨j,?_,hj⟩
  refine ((h.number.sub (N.const 1)).mod h.src.agents).congr fun a => ?_
  rw [hj,Layout.number,Nat.add_sub_cancel,Nat.mul_comm,Nat.mul_add_mod,
    Nat.mod_eq_of_lt (j a).isLt]

theorem Node.childValue (h : Node e d u) (c : Certificate T L) (hn : ∀ a, u a ≠ [])
    (hi : N e fun a => (i a).val) :
    Q e fun a => ExchangeTree.childValue (T (d a)) (parts (L (d a))) (u a) (i a) := by
  obtain ⟨j,hj,he⟩ := h.label hn
  have q := (h.tape c hn).childValue hi hj (fun a => (u a).tail)
  refine Q.div (q.congr ?_) (h.stop c hi)
  intro a
  simp only [parts,←he a]

theorem Node.charge (h : Node e d u) (c : Certificate T L) (hn : ∀ a, u a ≠ [])
    (hg : N e fun a => (g a).val) :
    Q e fun a => ExchangeTree.charge (T (d a)) (parts (L (d a))) (u a) (g a) := by
  obtain ⟨j,hj,he⟩ := h.label hn
  have q := (h.tape c hn).freeValue hg hj (fun a => (u a).tail)
  refine Q.div (q.congr ?_) (h.flow c).1
  intro a
  simp only [parts,←he a]

theorem Node.incoming (h : Node e d u) (c : Certificate T L) (hn : ∀ a, u a ≠ [])
    (hg : N e fun a => (g a).val) :
    Q e fun a => ExchangeTree.incoming (T (d a)) (parts (L (d a))) (u a) (g a) := by
  obtain ⟨j,hj,he⟩ := h.label hn
  have hp := h.tail.root
  apply Q.split hp
  · refine (Q.const 0).congr fun a => ?_
    rw [he,ExchangeTree.incoming,ite_eq_left a.2]
  · let B := {a // (u a).tail ≠ []}
    have h0 := W.self (fun b : B => e b.1)
    have ht := h.tail.pull Subtype.val h0
    have v := ht.tape c (fun b : B => b.2)
    have hu := v.childUse (i := fun b : B => j b.1) (g := fun b : B => g b.1)
      (hj.pull Subtype.val h0) (hg.pull Subtype.val h0)
    have hs := ht.stop c (i := fun b : B => j b.1) (hj.pull Subtype.val h0)
    refine (hu.div hs).congr fun a => ?_
    conv_rhs => rw [he,ExchangeTree.incoming,ite_eq_right a.2]
    rfl

theorem Node.load (h : Node e d u) (c : Certificate T L) (hn : ∀ a, u a ≠ [])
    (hg : N e fun a => (g a).val) :
    Q e fun a => ExchangeTree.d (T (d a)) (parts (L (d a))) (u a) (g a) := by
  have hv := (h.tape c hn).freeUse hg
  exact (h.incoming c hn hg).add ((hv.div (h.flow c).1).div (Q.const 4))

end SantaClaus.ExchangeTree.RouteWords
