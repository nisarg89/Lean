import SantaClaus.Algorithm.ExchangeProgram
import SantaClaus.Algorithm.Solver
import SantaClaus.Algorithm.ExchangeData

/-! A uniform writer of exchange constraints. Unary padding supplies the
number of histories and the integral loss threshold. The word routines are
total and polynomial even away from inputs describing valid exchanges. -/
noncomputable section
namespace SantaClaus.ExchangeTree.Writer

open Complexity FairDivision.Optimization UniformLaxProgramFP RationalWordOpsFP
open scoped Classical

def input (s : ExchangeInput) : Word :=
  pack [exchangeBits s, List.replicate (Layout.count s.I.n s.h) true,
    List.replicate (lossSC s.I.n s.h) true]

variable {α β : Type} {e : α → Word} {t : β → Word}
  {s : α → ExchangeInput} {n m : α → ℕ}

abbrev Source (e : α → Word) (s : α → ExchangeInput) : Prop := W e fun a => input (s a)

theorem Source.word (h : Source e s) : W e fun a => exchangeBits (s a) := by
  refine (W.field h (N.const 0)).congr fun a => ?_
  unfold input
  rw [fieldAt_pack _ _ (by simp)]
  rfl

theorem Source.request (h : Source e s) : W e fun a => SantaClaus.request (s a).I (s a).h := by
  refine (h.word.field (N.const 0)).congr fun a => ?_
  unfold exchangeBits
  rw [fieldAt_pack _ _ (by simp)]
  rfl

theorem Source.count (h : Source e s) : N e fun a => Layout.count (s a).I.n (s a).h := by
  refine (W.field h (N.const 1)).length.congr fun a => ?_
  unfold input
  rw [fieldAt_pack _ _ (by simp)]
  simp

theorem Source.loss (h : Source e s) : N e fun a => lossSC (s a).I.n (s a).h := by
  refine (W.field h (N.const 2)).length.congr fun a => ?_
  unfold input
  rw [fieldAt_pack _ _ (by simp)]
  simp

theorem Source.query (h : Source e s) : W e fun a => Capped.queryWord (s a).I 0 := by
  obtain ⟨u,hu,eu⟩ := h.request.field (N.const 0)
  refine ⟨_,SlotWords.pairPack_fp hu (constFn_mem_FP (ratBits 0)),?_⟩
  intro a
  have he : u (e a) = encode (s a).I :=
    (eu a).trans (fieldAt_pack [encode (s a).I,natBits (s a).h] 0 (by simp))
  rw [he]
  rfl
theorem Source.agents (h : Source e s) : N e fun a => (s a).I.n := by
  obtain ⟨u,hu,eu⟩ := h.query
  refine ⟨_,Capped.field_dimensions_fp.1.comp hu,?_⟩
  intro a
  simp only [eu]
  exact (Capped.access _ _).1

theorem Source.goods (h : Source e s) : N e fun a => (s a).I.m := by
  obtain ⟨u,hu,eu⟩ := h.query
  refine ⟨_,Capped.field_dimensions_fp.2.comp hu,?_⟩
  intro a
  simp only [eu]
  exact (Capped.access _ _).2.1

theorem Source.value (h : Source e s)
    {i : ∀ a, Agent (s a)} {g : ∀ a, Good (s a)}
    (hi : N e fun a => (i a).val) (hg : N e fun a => (g a).val) :
    Q e fun a => (s a).I.v (i a) (g a) := by
  exact W.congr ((((h.query.field (N.const 0)).field (N.const 2)).field hi).field hg)
    (fun a => (Capped.access (s a).I 0).2.2.2 (i a) (g a))

theorem Source.root (h : Source e s) {i : ∀ a, Agent (s a)}
    (hi : N e fun a => (i a).val) : P e fun a => i a ∈ (s a).R := by
  refine ((h.word.field (N.const 2)).field hi).bit.congr fun a => ?_
  rw [exchangeBits,fieldAt_pack _ _ (by simp)]
  simp only [List.getElem_cons_succ,List.getElem_cons_zero,setBitsSC,fieldAt_tab]
  simp

theorem Source.owner (h : Source e s) {g : ∀ a, Good (s a)}
    (hg : N e fun a => (g a).val) :
    N e fun a => ((s a).M (g a)).elim 0 (fun i => i.val + 1) := by
  refine (((h.word.field (N.const 1)).field hg).decode h.agents).congr fun a => ?_
  rw [exchangeBits,fieldAt_pack _ _ (by simp)]
  simp only [List.getElem_cons_succ,List.getElem_cons_zero,out,fieldAt_tab]
  apply cappedNat_bits
  cases (s a).M (g a) with
  | none => exact Nat.zero_le _
  | some i => exact i.isLt

theorem Source.matched (h : Source e s)
    {i : ∀ a, Agent (s a)} {g : ∀ a, Good (s a)}
    (hi : N e fun a => (i a).val) (hg : N e fun a => (g a).val) :
    P e fun a => (s a).M (g a) = some (i a) := by
  refine ((h.owner hg).eq (hi.add (N.const 1))).congr fun a => ?_
  cases (s a).M (g a) <;> simp [Fin.val_inj]

theorem Source.demand (h : Source e s) : Q e fun a => Layout.demand (s a) := by
  have hcard : N e (fun a => (s a).R.card) := by
    let n := fun a => (s a).I.n
    have he : Source (ask e n) (fun z => s z.1) := W.pull h Sigma.fst (ask_outer e n)
    have ht := (he.root (i := fun z => z.2) (ask_inner e n)).indicator
    refine (h.agents.sum (fun a i => if i ∈ (s a).R then 1 else 0) ht).congr fun a => ?_
    simp
  exact ((hcard.add (N.const 1)).div (N.const 2)).rat

theorem Source.width (h : Source e s) : N e fun a => Layout.width (s a) := by
  have n := h.agents
  have m := h.goods
  have k := N.const (e := e) 2
  exact k.add ((k.mul n).add ((k.mul (n.mul m)).add m))

theorem Source.height (h : Source e s) : N e fun a => Layout.height (s a) := by
  have n := h.agents
  have m := h.goods
  have k := N.const (e := e) 2
  exact (N.const 9).add (((N.const 6).mul n).add ((k.mul (n.mul m)).add (k.mul m)))

theorem Source.large (h : Source e s)
    {i : ∀ a, Agent (s a)} {g : ∀ a, Good (s a)}
    (hi : N e fun a => (i a).val) (hg : N e fun a => (g a).val) :
    P e fun a => 1 / ExchangeTree.loss (s a) ≤ (s a).I.v (i a) (g a) := by
  refine ((Q.const 1).le ((h.value hi hg).mul h.loss.rat)).congr fun a => ?_
  have hl : 0 < ExchangeTree.loss (s a) := by linarith [loss_lower (s a)]
  exact (div_le_iff₀ hl).symm

open Layout

theorem past (s : ExchangeInput) (d : ℕ) (u : History s) (h : d < u.length) :
    count s.I.n d ≤ number s u := by
  induction d generalizing u with
  | zero =>
    cases u with
    | nil => simp at h
    | cons i u => simp [count,number]
  | succ d ih =>
    cases u with
    | nil => simp at h
    | cons i u =>
      have hle := Nat.mul_le_mul_right s.I.n (ih u (Nat.lt_of_succ_lt_succ h))
      rw [count,number]
      omega

theorem lookup_single (s : ExchangeInput) (u : History s) (l : Field s) (j : Fin (cols s)) :
    lookup s u l (Pi.single j 1) =
      if (fieldIndex s l).val + width s * number s u = j.val then 1 else 0 := by
  unfold lookup
  split
  · rename_i hu
    have hv : (column s (⟨u,hu⟩,l)).val = (fieldIndex s l).val + width s * number s u := by
      change (finProdFinEquiv (numbering s s.h ⟨u,hu⟩,fieldIndex s l)).val = _
      rw [finProdFinEquiv_apply_val]
      exact congrArg (fun r => (fieldIndex s l).val + width s * r) (numbering_val s _ _)
    simp only [LinearMap.proj_apply,Pi.single_apply,←Fin.val_inj,hv]
  · rename_i hu
    have h := Nat.mul_le_mul_left (width s) (past s s.h u (not_le.mp hu))
    rw [Nat.mul_comm (width s) (count s.I.n s.h)] at h
    have hj := j.isLt
    unfold cols at hj
    rw [ite_eq_right (by omega)]
    rfl

structure Basis (e : α → Word) (s : α → ExchangeInput)
    (u : ∀ a, History (s a)) (j : ∀ a, Fin (cols (s a))) : Prop where
  src : Source e s
  node : N e fun a => number (s a) (u a)
  col : N e fun a => (j a).val

variable {u : ∀ a, History (s a)} {j : ∀ a, Fin (cols (s a))}
  {i : ∀ a, Agent (s a)} {b : ∀ a, Good (s a)}

theorem Basis.pull (h : Basis e s u j) (l : β → α) (hl : W t fun a => e (l a)) :
    Basis t (fun a => s (l a)) (fun a => u (l a)) (fun a => j (l a)) := by
  exact ⟨W.pull h.src l hl,h.node.pull l hl,h.col.pull l hl⟩

theorem Basis.child (h : Basis e s u j) (hi : N e fun a => (i a).val) :
    Basis e s (fun a => i a :: u a) j := by
  exact ⟨h.src,((h.node.mul h.src.agents).add hi).add (N.const 1),h.col⟩

theorem Basis.root (h : Basis e s u j) : P e fun a => u a = [] := by
  refine (h.node.eq (N.const 0)).congr fun a => ?_
  cases u a <;> simp [number]

theorem Basis.head (h : Basis e s u j) (hi : N e fun a => (i a).val) :
    P e fun a => (u a).head? = some (i a) := by
  have hmod := ((h.node.sub (N.const 1)).mod h.src.agents).eq hi
  refine ((h.node.eq (N.const 0)).not.and hmod).congr fun a => ?_
  cases u a with
  | nil => simp [number]
  | cons b l =>
    simp [number,Nat.mul_comm (number (s a) l) (s a).I.n,Nat.mod_eq_of_lt b.isLt,Fin.val_inj]

theorem Basis.legal (h : Basis e s u j) (hi : N e fun a => (i a).val)
    (hb : N e fun a => (b a).val) : P e fun a => legal (u a) (i a) (b a) := by
  have hbig := h.src.large hi hb
  have hpos := (Q.const 0).lt (h.src.value hi hb)
  have hr := h.root.and ((h.src.root hi).and hbig)
  have ht := h.root.not.and ((h.head hi).and (hpos.and hbig.not))
  refine (hr.or ht).congr fun a => ?_
  by_cases he : u a = [] <;> simp [ExchangeTree.legal,he]

theorem Basis.field (h : Basis e s u j) (l : ∀ a, Field (s a))
    (hl : N e fun a => (fieldIndex (s a) (l a)).val) :
    Q e fun a => lookup (s a) (u a) (l a) (Pi.single (j a) 1) := by
  have hc := (hl.add (h.src.width.mul h.node)).eq h.col
  exact (hc.choose (Q.const 1) (Q.const 0)).congr fun a => (lookup_single _ _ _ _).symm

theorem Basis.mass (h : Basis e s u j) :
    Q e fun a => mass (s a) (u a) (Pi.single (j a) 1) := by
  exact h.field (fun a => .inl 0) (N.const 0)

theorem Basis.amount (h : Basis e s u j) :
    Q e fun a => amount (s a) (u a) (Pi.single (j a) 1) := by
  exact h.field (fun a => .inl 1) (N.const 1)

theorem Basis.empty (h : Basis e s u j) (hi : N e fun a => (i a).val) :
    Q e fun a => empty (s a) (u a) (i a) (Pi.single (j a) 1) := by
  exact h.field (fun a => .inr (.inl (0,i a))) ((N.const 2).add (hi.add (h.src.agents.mul (N.const 0))))

theorem Basis.stop (h : Basis e s u j) (hi : N e fun a => (i a).val) :
    Q e fun a => stop (s a) (u a) (i a) (Pi.single (j a) 1) := by
  exact h.field (fun a => .inr (.inl (1,i a))) ((N.const 2).add (hi.add (h.src.agents.mul (N.const 1))))

theorem Basis.first (h : Basis e s u j) (hi : N e fun a => (i a).val) (hb : N e fun a => (b a).val) :
    Q e fun a => first (s a) (u a) (i a) (b a) (Pi.single (j a) 1) := by
  have n := h.src.agents
  have m := h.src.goods
  exact h.field (fun a => .inr (.inr (.inl (0,i a,b a)))) ((N.const 2).add (((N.const 2).mul n).add ((hb.add (m.mul hi)).add ((n.mul m).mul (N.const 0)))))

theorem Basis.more (h : Basis e s u j) (hi : N e fun a => (i a).val) (hb : N e fun a => (b a).val) :
    Q e fun a => more (s a) (u a) (i a) (b a) (Pi.single (j a) 1) := by
  have n := h.src.agents
  have m := h.src.goods
  exact h.field (fun a => .inr (.inr (.inl (1,i a,b a)))) ((N.const 2).add (((N.const 2).mul n).add ((hb.add (m.mul hi)).add ((n.mul m).mul (N.const 1)))))

theorem Basis.cap (h : Basis e s u j) (hb : N e fun a => (b a).val) :
    Q e fun a => cap (s a) (u a) (b a) (Pi.single (j a) 1) := by
  have n := h.src.agents
  have m := h.src.goods
  exact h.field (fun a => .inr (.inr (.inr (b a)))) ((N.const 2).add (((N.const 2).mul n).add (((N.const 2).mul (n.mul m)).add hb)))

theorem form_if {s : ExchangeInput} (p : Prop) [Decidable p] (f g : Form s) (x : Vec s) :
    (if p then f else g) x = if p then f x else g x := by
  split <;> rfl

attribute [local irreducible] Layout.lookup Layout.mass Layout.amount Layout.cap Layout.stop
  Layout.first Layout.more Layout.empty Q
set_option maxHeartbeats 300000

theorem Basis.load (h : Basis e s u j) (hb : N e fun a => (b a).val) :
    Q e fun a => Layout.load (s a) (u a) (b a) (Pi.single (j a) 1) := by
  let n := fun a => (s a).I.n
  have t := h.pull Sigma.fst (ask_outer e n)
  have hc := hb.pull Sigma.fst (ask_outer e n)
  simp only [Layout.load,LinearMap.sum_apply,LinearMap.add_apply]
  refine Q.sum h.src.agents (fun a l =>
    Layout.first (s a) (u a) l (b a) (Pi.single (j a) 1) + Layout.more (s a) (u a) l (b a) (Pi.single (j a) 1)) ?_
  with_reducible
    exact (t.first (i := fun z : Index n => z.2) (b := fun z : Index n => b z.1) (ask_inner e n) hc).add
      (t.more (i := fun z : Index n => z.2) (b := fun z : Index n => b z.1) (ask_inner e n) hc)

theorem Basis.starts (h : Basis e s u j) (hi : N e fun a => (i a).val) :
    Q e fun a => Layout.starts (s a) (u a) (i a) (Pi.single (j a) 1) := by
  let m := fun a => (s a).I.m
  have t := h.pull Sigma.fst (ask_outer e m)
  have hc := hi.pull Sigma.fst (ask_outer e m)
  simp only [Layout.starts,LinearMap.sum_apply,LinearMap.add_apply]
  refine (h.empty hi).add ?_
  refine Q.sum h.src.goods (fun a l =>
    Layout.first (s a) (u a) (i a) l (Pi.single (j a) 1)) ?_
  with_reducible
    exact t.first (i := fun z : Index m => i z.1) (b := fun z : Index m => z.2) hc (ask_inner e m)

theorem Basis.arrival (h : Basis e s u j) (hi : N e fun a => (i a).val) :
    Q e fun a => Layout.arrival (s a) (u a) (i a) (Pi.single (j a) 1) := by
  let m := fun a => (s a).I.m
  have t := h.pull Sigma.fst (ask_outer e m)
  have hc := hi.pull Sigma.fst (ask_outer e m)
  have hp := t.src.matched (i := fun z => i z.1) (g := fun z => z.2) hc (ask_inner e m)
  have hl := t.load (b := fun z => z.2) (ask_inner e m)
  simp only [Layout.arrival,LinearMap.sum_apply]
  refine Q.sum h.src.goods (fun a l =>
    (if (s a).M l = some (i a) then Layout.load (s a) (u a) l else 0) (Pi.single (j a) 1)) ?_
  refine (hp.choose hl (Q.const 0)).congr fun z => ?_
  split <;> rfl

theorem Basis.outgoing (h : Basis e s u j) (hi : N e fun a => (i a).val) :
    Q e fun a => ∑ g, Layout.more (s a) (u a) (i a) g (Pi.single (j a) 1) := by
  let m := fun a => (s a).I.m
  have t := h.pull Sigma.fst (ask_outer e m)
  have hc := hi.pull Sigma.fst (ask_outer e m)
  refine Q.sum h.src.goods (fun a l =>
    Layout.more (s a) (u a) (i a) l (Pi.single (j a) 1)) ?_
  with_reducible
    exact t.more (i := fun z : Index m => i z.1) (b := fun z : Index m => z.2) hc (ask_inner e m)

theorem Basis.reward (h : Basis e s u j) (hi : N e fun a => (i a).val) :
    Q e fun a => ∑ g, (s a).I.v (i a) g * Layout.first (s a) (u a) (i a) g (Pi.single (j a) 1) := by
  let m := fun a => (s a).I.m
  have t := h.pull Sigma.fst (ask_outer e m)
  have hc := hi.pull Sigma.fst (ask_outer e m)
  refine Q.sum h.src.goods (fun a l =>
    (s a).I.v (i a) l * Layout.first (s a) (u a) (i a) l (Pi.single (j a) 1)) ?_
  with_reducible
    exact (t.src.value (i := fun z : Index m => i z.1) (g := fun z : Index m => z.2) hc (ask_inner e m)).mul
      (t.first (i := fun z : Index m => i z.1) (b := fun z : Index m => z.2) hc (ask_inner e m))

theorem Basis.value (h : Basis e s u j) :
    Q e fun a => Layout.value (s a) (u a) (Pi.single (j a) 1) := by
  let n := fun a => (s a).I.n
  have t := h.pull Sigma.fst (ask_outer e n)
  simp only [Layout.value,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  refine Q.sum h.src.agents (fun a l =>
    ∑ g, (s a).I.v l g * Layout.first (s a) (u a) l g (Pi.single (j a) 1)) ?_
  with_reducible
    exact t.reward (i := fun z => z.2) (ask_inner e n)

theorem Basis.totalStarts (h : Basis e s u j) :
    Q e fun a => ∑ i, Layout.starts (s a) (u a) i (Pi.single (j a) 1) := by
  let n := fun a => (s a).I.n
  have t := h.pull Sigma.fst (ask_outer e n)
  refine Q.sum h.src.agents (fun a l =>
    Layout.starts (s a) (u a) l (Pi.single (j a) 1)) ?_
  with_reducible
    exact t.starts (i := fun z => z.2) (ask_inner e n)

theorem Basis.totalStop (h : Basis e s u j) :
    Q e fun a => ∑ i, Layout.stop (s a) (u a) i (Pi.single (j a) 1) := by
  let n := fun a => (s a).I.n
  have t := h.pull Sigma.fst (ask_outer e n)
  refine Q.sum h.src.agents (fun a l =>
    Layout.stop (s a) (u a) l (Pi.single (j a) 1)) ?_
  with_reducible
    exact t.stop (i := fun z => z.2) (ask_inner e n)

theorem Basis.totalAmount (h : Basis e s u j) :
    Q e fun a => ∑ i, Layout.amount (s a) (i :: u a) (Pi.single (j a) 1) := by
  let n := fun a => (s a).I.n
  have t := h.pull Sigma.fst (ask_outer e n)
  refine Q.sum h.src.agents (fun a l =>
    Layout.amount (s a) (l :: u a) (Pi.single (j a) 1)) ?_
  with_reducible
    exact (t.child (i := fun z => z.2) (ask_inner e n)).amount

theorem Basis.totalCap (h : Basis e s u j) (hb : N e fun a => (b a).val) :
    Q e fun a => ∑ i, Layout.cap (s a) (i :: u a) (b a) (Pi.single (j a) 1) := by
  let n := fun a => (s a).I.n
  have t := h.pull Sigma.fst (ask_outer e n)
  have hc := hb.pull Sigma.fst (ask_outer e n)
  refine Q.sum h.src.agents (fun a l =>
    Layout.cap (s a) (l :: u a) (b a) (Pi.single (j a) 1)) ?_
  with_reducible
    exact (t.child (i := fun z : Index n => z.2) (ask_inner e n)).cap (b := fun z : Index n => b z.1) hc

theorem Basis.scalar (h : Basis e s u j) (k : Fin 9) :
    Q e fun a => Layout.scalar (s a) (u a) k (Pi.single (j a) 1) := by
  have z := Q.const (e := e) 0
  have d := h.src.demand.mul h.mass
  fin_cases k <;> simp [Layout.scalar,-one_div,form_if,LinearMap.sum_apply]
  · exact h.root.choose h.mass z
  · exact h.root.choose (h.totalStarts.sub d) z
  · exact h.root.choose (d.sub h.totalStarts) z
  · exact h.root.choose (h.totalStop.sub d) z
  · exact h.root.choose (d.sub h.totalStop) z
  · exact h.root.choose z (((Q.const (1/2)).mul h.mass).sub h.value)
  · exact h.root.choose z (h.value.sub h.mass)
  · exact ((h.root.choose z h.mass).add h.totalAmount).sub h.amount
  · exact h.amount.sub (h.src.agents.rat.mul h.mass)

theorem Basis.agentRow (h : Basis e s u j) (k : Fin 6) (hi : N e fun a => (i a).val) :
    Q e fun a => Layout.agentRow (s a) (u a) (i a) k (Pi.single (j a) 1) := by
  have z := Q.const (e := e) 0
  have before := (h.empty hi).add (h.arrival hi)
  have after := (h.stop hi).add (h.outgoing hi)
  fin_cases k <;> simp [Layout.agentRow,form_if,LinearMap.sum_apply]
  · exact (h.root.and (h.src.root hi)).choose z (h.empty hi)
  · exact after.sub before
  · exact before.sub after
  · exact h.root.choose ((h.starts hi).sub h.mass) z
  · exact (h.stop hi).sub (h.child hi).mass
  · exact (h.child hi).mass.sub (h.stop hi)

theorem Basis.pairRow (h : Basis e s u j) (k : Fin 2)
    (hi : N e fun a => (i a).val) (hb : N e fun a => (b a).val) :
    Q e fun a => Layout.pairRow (s a) (u a) (i a) (b a) k (Pi.single (j a) 1) := by
  have z := Q.const (e := e) 0
  fin_cases k <;> simp [Layout.pairRow,form_if,-one_div]
  · exact (h.legal hi hb).choose z (h.first hi hb)
  · have hs := (h.src.large hi hb).not.congr fun _ => not_le
    exact hs.choose (h.more hi hb) z

theorem Basis.goodRow (h : Basis e s u j) (k : Fin 2) (hb : N e fun a => (b a).val) :
    Q e fun a => Layout.goodRow (s a) (u a) (b a) k (Pi.single (j a) 1) := by
  fin_cases k <;> simp [Layout.goodRow,LinearMap.sum_apply]
  · exact ((h.load hb).add (h.totalCap hb)).sub (h.cap hb)
  · exact (h.cap hb).sub h.mass

theorem splitSum {L R : α → Type} {r : ∀ a, L a ⊕ R a}
    (f : ∀ a, L a ≃ Fin (n a)) (g : ∀ a, R a ≃ Fin (m a))
    (v : ∀ a, L a ⊕ R a → ℚ) (hn : N e n)
    (hr : N e fun a => (((f a).sumCongr (g a)).trans finSumFinEquiv (r a)).val)
    (hl : ∀ {β : Type} {t : β → Word} (l : β → α), W t (fun b => e (l b)) →
      ∀ x : ∀ b, L (l b), N t (fun b => (f (l b) (x b)).val) →
        Q t fun b => v (l b) (.inl (x b)))
    (hg : ∀ {β : Type} {t : β → Word} (l : β → α), W t (fun b => e (l b)) →
      ∀ y : ∀ b, R (l b), N t (fun b => (g (l b) (y b)).val) →
        Q t fun b => v (l b) (.inr (y b))) : Q e fun a => v a (r a) := by
  let code (a : α) := ((f a).sumCongr (g a)).trans finSumFinEquiv
  let p (a : α) := (code a (r a)).val < n a
  apply Q.split (hr.lt hn)
  · let B := {a // p a}
    have hs (b : B) : ∃ x : L b.1, r b.1 = .inl x := by
      have hb := b.2
      change (code b.1 (r b.1)).val < n b.1 at hb
      cases ha : r b.1 with
      | inl x => exact ⟨x,rfl⟩
      | inr y =>
        have he : (code b.1 (.inr y)).val = n b.1 + (g b.1 y).val := rfl
        rw [ha,he] at hb
        omega
    choose x hx using hs
    have h0 := W.self (fun b : B => e b.1)
    have h1 := (hr.pull Subtype.val h0).congr
      (m := fun b => (f b.1 (x b)).val) (fun b => by rw [hx b]; rfl)
    exact (hl Subtype.val h0 x h1).congr fun b => by rw [hx b]
  · let B := {a // ¬p a}
    have hs (b : B) : ∃ y : R b.1, r b.1 = .inr y := by
      have hb := b.2
      change ¬(code b.1 (r b.1)).val < n b.1 at hb
      cases ha : r b.1 with
      | inl x =>
        have he : (code b.1 (.inl x)).val < n b.1 := (f b.1 x).isLt
        rw [ha] at hb
        exact (hb he).elim
      | inr y => exact ⟨y,rfl⟩
    choose y hy using hs
    have h0 := W.self (fun b : B => e b.1)
    have h1 := ((hr.sub hn).pull Subtype.val h0).congr
      (m := fun b => (g b.1 (y b)).val) (fun b => by
        rw [hy b]
        exact Nat.add_sub_cancel_left _ _)
    exact (hg Subtype.val h0 y h1).congr fun b => by rw [hy b]

theorem splitProd {x : ∀ a, Fin (n a)} {y : ∀ a, Fin (m a)}
    (hm : N e m) (h : N e fun a => (finProdFinEquiv (x a,y a)).val) :
    (N e fun a => (x a).val) ∧ (N e fun a => (y a).val) := by
  constructor
  · refine (h.div hm).congr fun a => ?_
    have hpos := (y a).isLt
    rw [finProdFinEquiv_apply_val]
    exact (Nat.add_mul_div_left (y a).val (x a).val (Nat.zero_lt_of_lt hpos)).trans
      (by rw [Nat.div_eq_of_lt hpos,zero_add])
  · refine (h.mod hm).congr fun a => ?_
    rw [finProdFinEquiv_apply_val]
    exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt (y a).isLt)

def arcIndex (s : ExchangeInput) : (Fin 2 × (Agent s × Good s)) ⊕ (Fin 2 × Good s) ≃
    Fin (2 * (s.I.n * s.I.m) + 2 * s.I.m) :=
  (Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)
    finProdFinEquiv).trans finSumFinEquiv

def restIndex (s : ExchangeInput) :
    (Fin 6 × Agent s) ⊕ (Fin 2 × (Agent s × Good s)) ⊕ (Fin 2 × Good s) ≃
      Fin (6 * s.I.n + (2 * (s.I.n * s.I.m) + 2 * s.I.m)) :=
  (Equiv.sumCongr finProdFinEquiv (arcIndex s)).trans finSumFinEquiv

theorem Basis.arcs (h : Basis e s u j)
    (r : ∀ a, (Fin 2 × (Agent (s a) × Good (s a))) ⊕ (Fin 2 × Good (s a)))
    (hr : N e fun a => (arcIndex (s a) (r a)).val) :
    Q e fun a => Layout.line (s a) (u a) (.inr (.inr (r a))) (Pi.single (j a) 1) := by
  let F (a : α) : (Fin 2 × (Agent (s a) × Good (s a))) ≃ Fin (2 * ((s a).I.n*(s a).I.m)) :=
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
  let G (a : α) : (Fin 2 × Good (s a)) ≃ Fin (2 * (s a).I.m) := finProdFinEquiv
  refine splitSum (r := r) F G (fun a k => Layout.line (s a) (u a)
    (.inr (.inr k)) (Pi.single (j a) 1))
    ((N.const 2).mul (h.src.agents.mul h.src.goods)) hr ?_ ?_
  · intro β t l hl x hx
    have a := h.pull l hl
    obtain ⟨hk,hi⟩ := splitProd (x := fun b => (x b).1)
      (y := fun b => finProdFinEquiv (x b).2) (a.src.agents.mul a.src.goods) hx
    obtain ⟨hi,hg⟩ := splitProd (x := fun b => (x b).2.1)
      (y := fun b => (x b).2.2) a.src.goods hi
    exact Q.select (k := fun b => (x b).1) hk
      (fun b k => Layout.pairRow (s (l b)) (u (l b)) (x b).2.1 (x b).2.2 k (Pi.single (j (l b)) 1))
      (fun k => a.pairRow k (i := fun b => (x b).2.1) (b := fun b => (x b).2.2) hi hg)
  · intro β t l hl x hx
    have a := h.pull l hl
    obtain ⟨hk,hg⟩ := splitProd (x := fun b => (x b).1)
      (y := fun b => (x b).2) a.src.goods hx
    exact Q.select (k := fun b => (x b).1) hk
      (fun b k => Layout.goodRow (s (l b)) (u (l b)) (x b).2 k (Pi.single (j (l b)) 1))
      (fun k => a.goodRow k (b := fun b => (x b).2) hg)

theorem Basis.rest (h : Basis e s u j)
    (r : ∀ a, (Fin 6 × Agent (s a)) ⊕
      (Fin 2 × (Agent (s a) × Good (s a))) ⊕ (Fin 2 × Good (s a)))
    (hr : N e fun a => (restIndex (s a) (r a)).val) :
    Q e fun a => Layout.line (s a) (u a) (.inr (r a)) (Pi.single (j a) 1) := by
  let F (a : α) : (Fin 6 × Agent (s a)) ≃ Fin (6 * (s a).I.n) := finProdFinEquiv
  refine splitSum (r := r) F (fun a => arcIndex (s a)) (fun a k => Layout.line (s a) (u a)
    (.inr k) (Pi.single (j a) 1)) ((N.const 6).mul h.src.agents) hr ?_ ?_
  · intro β t l hl x hx
    have a := h.pull l hl
    obtain ⟨hk,hi⟩ := splitProd (x := fun b => (x b).1)
      (y := fun b => (x b).2) a.src.agents hx
    exact Q.select (k := fun b => (x b).1) hk
      (fun b k => Layout.agentRow (s (l b)) (u (l b)) (x b).2 k (Pi.single (j (l b)) 1))
      (fun k => a.agentRow k (i := fun b => (x b).2) hi)
  · intro β t l hl x hx
    exact (h.pull l hl).arcs x hx

theorem Basis.line (h : Basis e s u j) (r : ∀ a, Row (s a))
    (hr : N e fun a => (rowIndex (s a) (r a)).val) :
    Q e fun a => Layout.line (s a) (u a) (r a) (Pi.single (j a) 1) := by
  refine splitSum (r := r) (fun _ => Equiv.refl (Fin 9)) (fun a => restIndex (s a))
    (fun a k => Layout.line (s a) (u a) k (Pi.single (j a) 1)) (N.const 9) hr ?_ ?_
  · intro β t l hl x hx
    have a := h.pull l hl
    exact Q.select (k := x) hx
      (fun b k => Layout.scalar (s (l b)) (u (l b)) k (Pi.single (j (l b)) 1))
      (fun k => a.scalar k)
  · intro β t l hl x hx
    exact (h.pull l hl).rest x hx

attribute [local semireducible] Layout.lookup Layout.mass Layout.amount Layout.cap Layout.stop
  Layout.first Layout.more Layout.empty Q

variable {r : ∀ a, Fin (rows (s a))}

theorem Source.row_number (h : Source e s) (hr : N e fun a => (r a).val) :
    (N e fun a => number (s a) (((row (s a)).symm (r a)).1.1)) ∧
    (N e fun a => (rowIndex (s a) (((row (s a)).symm (r a)).2)).val) := by
  let a := fun z => (row (s z)).symm (r z)
  let f := fun z => numbering (s z) (s z).h (a z).1
  let g := fun z => rowIndex (s z) (a z).2
  have he : N e fun z => (finProdFinEquiv (f z,g z)).val := by
    refine hr.congr fun z => ?_
    exact congrArg Fin.val ((row (s z)).apply_symm_apply (r z)).symm
  obtain ⟨hf,hg⟩ := splitProd (x := f) (y := g) h.height he
  exact ⟨hf.congr (fun z => numbering_val (s z) _ (a z).1),hg⟩

theorem Source.entry (h : Source e s) (hr : N e fun a => (r a).val)
    (hj : N e fun a => (j a).val) :
    Q e fun a => (program (s a)).A (r a) (j a) := by
  obtain ⟨hu,hk⟩ := h.row_number hr
  have b : Basis e s (fun a => ((row (s a)).symm (r a)).1.1) j := ⟨h,hu,hj⟩
  exact b.line (fun a => ((row (s a)).symm (r a)).2) hk

theorem Source.bound (h : Source e s) (hr : N e fun a => (r a).val) :
    Q e fun a => (program (s a)).b (r a) := by
  have hp := (h.row_number hr).2.eq (N.const 0)
  refine (hp.choose (Q.const 1) (Q.const 0)).congr fun a => ?_
  let k := ((row (s a)).symm (r a)).2
  change (if (rowIndex (s a) k).val = 0 then (1 : ℚ) else 0) = upper (s a) k
  have he : (rowIndex (s a) k).val = 0 ↔ k = .inl 0 := by
    change (rowIndex (s a) k).val = (rowIndex (s a) (.inl 0)).val ↔ _
    rw [Fin.val_inj,Equiv.apply_eq_iff_eq]
  simp only [he]
  cases k <;> simp [upper]

theorem Source.cost (h : Source e s) (hj : N e fun a => (j a).val) :
    Q e fun a => (program (s a)).c (j a) := by
  have b : Basis e s (fun _ => []) j := ⟨h,N.const 0,hj⟩
  exact b.mass

theorem represents : ∃ w : LPWriter, ∀ s, w.Represents (input s) (program s) := by
  have h0 : Source input id := W.self _
  obtain ⟨u,hu,eu⟩ := h0.count.mul h0.height
  obtain ⟨v,hv,ev⟩ := h0.count.mul h0.width
  have hb : Source (ask input rows) Sigma.fst := ask_outer input rows
  have hc : Source (ask input cols) Sigma.fst := ask_outer input cols
  let w := ask input rows
  let n := fun a : Index rows => cols a.1
  have ha : Source (ask w n) (fun z => z.1.1) := W.pull hb Sigma.fst (ask_outer w n)
  obtain ⟨A,hA,eA⟩ := (ha.entry (r := fun z => z.1.2) (j := fun z => z.2)
    ((ask_inner input rows).pull Sigma.fst (ask_outer w n)) (ask_inner w n)).fields
  obtain ⟨b,hb',eb⟩ := (hb.bound (r := fun z => z.2) (ask_inner input rows)).fields
  obtain ⟨c,hc',ec⟩ := (hc.cost (j := fun z => z.2) (ask_inner input cols)).fields
  refine ⟨⟨u,v,A,b,c,hu,hv,hA,hb',hc'⟩,fun s => ?_⟩
  exact ⟨eu s,ev s,fun i j => eA ⟨⟨s,i⟩,j⟩,fun i => eb ⟨s,i⟩,fun j => ec ⟨s,j⟩⟩

theorem primal :
    ∃ X : ∀ s, Vec s,
      (∀ s, Lax109476.LinearProgram.IsPrimalOptimal (program s) (X s)) ∧
      ∀ {α : Type} {e : α → Word} {s : α → ExchangeInput}, Source e s →
        ∀ j : ∀ a, Fin (cols (s a)), (N e fun a => (j a).val) →
          Q e fun a => X (s a) (j a) := by
  obtain ⟨w,hw⟩ := represents
  have hex (s : ExchangeInput) := w.primal_optimal_rat (hw s)
    ⟨0, Layout.zero s⟩ ⟨1, fun _ h => bounded s h⟩
  choose X hX using hex
  refine ⟨X,fun s => (hX s).2.1,?_⟩
  intro α e s hs j hj
  obtain ⟨u,hu,eu⟩ := hs
  obtain ⟨k,hk,ek⟩ := hj
  have ht := OptimalPrimalWordFP.read_fp hk (mem_FP_comp hu w.reply_fp)
  refine ⟨_,mem_FP_comp ht recoverRat_fp,?_⟩
  intro a
  have he := (hX (s a)).2.2 (fun _ => k (e a)) (j a) (ek a)
  change recoverRat (OptimalPrimalWordFP.read k (w.reply ∘ u) (e a)) = ratBits (X (s a) (j a))
  rw [←recoverRat_rat,←he]
  simp only [LPWriter.coord,OptimalPrimalWordFP.read,RationalWordInputsFP.readAt,
    Function.comp_apply,eu]

theorem solve : ∃ T : ∀ s, History s → Flow s,
    (∀ s, 1 ≤ opt s.I →
      (¬ ∃ p, initialSC s p ∧ ∀ t ∈ p, bigTrail s t.1 t.2 none) → Feasible (T s)) ∧
    ∀ {α : Type} {e : α → Word} {s : α → ExchangeInput}, Source e s →
      ∀ u : ∀ a, Node (s a), (N e fun a => number (s a) (u a).1) →
      (Q e fun a => (T (s a) (u a).1).mass) ∧
      (∀ i : ∀ a, Agent (s a), (N e fun a => (i a).val) →
        (Q e fun a => (T (s a) (u a).1).empty (i a)) ∧
        (Q e fun a => (T (s a) (u a).1).stop (i a)) ∧
        ∀ g : ∀ a, Good (s a), (N e fun a => (g a).val) →
          (Q e fun a => (T (s a) (u a).1).first (i a) (g a)) ∧
          (Q e fun a => (T (s a) (u a).1).more (i a) (g a))) := by
  obtain ⟨X,ho,hX⟩ := primal
  refine ⟨fun s => Layout.read s (X s),fun s ha hn => solver_correct s ha hn (ho s),?_⟩
  intro α e s hs u hu
  have hf (l : ∀ a, Field (s a)) (hl : N e fun a => (fieldIndex (s a) (l a)).val) :
      Q e fun a => lookup (s a) (u a).1 (l a) (X (s a)) := by
    let j := fun a => column (s a) (u a,l a)
    have hj : N e fun a => (j a).val := by
      refine (hl.add (hs.width.mul hu)).congr fun a => ?_
      rw [←numbering_val (s a) (s a).h (u a)]
      rfl
    refine (hX hs j hj).congr fun a => ?_
    rw [lookup,dite_eq_left (u a).2]
    rfl
  refine ⟨hf (fun _ => .inl 0) (N.const 0),?_⟩
  intro i hi
  have n := hs.agents
  have m := hs.goods
  have d := N.const (e := e) 2
  refine ⟨hf (fun a => .inr (.inl (0,i a))) (d.add (hi.add (n.mul (N.const 0)))),
    hf (fun a => .inr (.inl (1,i a))) (d.add (hi.add (n.mul (N.const 1)))),?_⟩
  intro g hg
  have b := hg.add (m.mul hi)
  exact ⟨hf (fun a => .inr (.inr (.inl (0,i a,g a))))
      (d.add ((d.mul n).add (b.add ((n.mul m).mul (N.const 0))))),
    hf (fun a => .inr (.inr (.inl (1,i a,g a))))
      (d.add ((d.mul n).add (b.add ((n.mul m).mul (N.const 1)))))⟩

end SantaClaus.ExchangeTree.Writer
