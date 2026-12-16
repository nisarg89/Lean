import SantaClaus.Algorithm.BatchStep
import SantaClaus.Algorithm.BatchReader
import SantaClaus.Algorithm.RetainRows
import SantaClaus.Algorithm.OptionalWords
import SantaClaus.Algorithm.ExchangeRoutine

/-! Assemble the two projected allocations and the uncovered-set word in
one polynomial-time exchange round on the padded query. -/
noncomputable section
namespace SantaClaus.BatchWords
open ExchangeTree ExchangeTree.Writer
open scoped Classical

variable {α β : Type} {e : α → Word} {b : β → Word} {d : α → ExchangeInput}
    {Y : α → Type} {l : ∀ a, List (Y a)} {code : ∀ a, Y a → Word}
    {i j : ∀ a, Agent (d a)} {g : ∀ a, Good (d a)} {p : ∀ a, TrailSC (d a)}
    {x : ∀ a, ExchangeBatch (d a)} {B : ∀ a, Alloc (d a).I} {t : α → ℕ}

set_option maxHeartbeats 800000 in
theorem Input.recipients (h : Input e d x B t) :
    W e fun a => setBitsSC ((x a).smallSet (B a)) := by
  let n := fun a => (d a).I.n
  have h' := h.pull Sigma.fst (ask_outer e n)
  have hm := h'.switches (i := fun z : Index n => z.2) (ask_inner e n)
  have hb := Release.holds (I := fun z : Index n => (d z.1).I) (M := fun z => B z.1)
    (i := fun z => z.2) h'.src.agents h'.src.goods h'.old (ask_inner e n)
  refine W.table h.src.agents (fun a i => [decide (i ∈ (x a).smallSet (B a))]) ?_
  exact ForestWords.boolean ((hm.or hb).congr fun _ => Finset.mem_union.symm)

set_option maxHeartbeats 800000 in
theorem Input.optional (h : Input e d x B t) :
    W e fun a => setBitsSC ((d a).R \ (x a).X) := by
  let n := fun a => (d a).I.n
  have h' := h.pull Sigma.fst (ask_outer e n)
  have hm := h'.switches (i := fun z : Index n => z.2) (ask_inner e n)
  have hr := h'.src.root (i := fun z : Index n => z.2) (ask_inner e n)
  refine W.table h.src.agents (fun a i => [decide (i ∈ (d a).R \ (x a).X)]) ?_
  exact ForestWords.boolean ((hr.and hm.not).congr fun _ => Finset.mem_sdiff.symm)

set_option maxHeartbeats 800000 in
theorem Input.slot_query (h : Input e d x B t)
    (hr : ∀ a, Round (d a) (B a) (t a)) (ho : ∀ a, 1 ≤ opt (d a).I) :
    W e fun a => SlotWords.source ((x a).slots (hr a) (ho a)) := by
  have he : W e fun a => encode (d a).I := by
    refine (h.src.request.field (N.const 0)).congr fun a => ?_
    rw [request,fieldAt_pack _ _ (by simp)]
    rfl
  have hc : W e fun a => ratBits (1 / loss (d a)) := (Q.const 1).div h.src.loss.rat
  exact ForestWords.append (ForestWords.framed he) (h.matrix.pair hc)

set_option maxHeartbeats 800000 in
theorem Input.outcome (h : Input e d x B t)
    (hr : ∀ a, Round (d a) (B a) (t a)) (ho : ∀ a, 1 ≤ opt (d a).I) :
    ∃ A : ∀ a, Alloc (d a).I, (W e fun a => out (d a).I (A a)) ∧
      ∀ a, Pick (x a) (hr a) (ho a) (A a) := by
  exact optional_slots (s := fun a => (x a).slots (hr a) (ho a))
    (R := fun a => (d a).R \ (x a).X) (fun a => batch_cap_pos (d a))
    (h.slot_query hr ho) h.optional

set_option maxHeartbeats 800000 in
theorem Input.result (h : Input e d x B t)
    {A : ∀ a, Alloc (d a).I} (ha : W e fun a => out (d a).I (A a)) :
    W e fun a => (x a).update (B a) (A a) := by
  have hh := h.recipients
  have hc := complement (H := fun a => (x a).smallSet (B a)) h.src hh
  have h₀ := mask (A := A) (H := fun a => ((x a).smallSet (B a))ᶜ) h.src hc ha
  have h₁ := mask (A := A) (H := fun a => (x a).smallSet (B a)) h.src hh ha
  exact Release.pack_read (I := fun a => (d a).I)
    (M := fun a => retainRows ((x a).smallSet (B a))ᶜ (A a))
    (S := fun a => retainRows ((x a).smallSet (B a)) (A a))
    h.src.agents h.src.goods h₀ h₁

set_option maxHeartbeats 800000 in
theorem mixed : RoundLoop.Mixed := by
  intro α e d B t hs hb ht hr hl _ hn ho
  have hv (a : α) : RouteWords.Valid (d a) := ⟨ho a,hn a⟩
  obtain ⟨w,hw,hcert⟩ := RoundCode.routine hs hv
  choose x hx using fun a => batch_of_spec (hcert a)
  have h : Input e d x B t := ⟨hs,hw.congr hx,hb,ht⟩
  obtain ⟨A,ha,hp⟩ := h.outcome hr ho
  exact ⟨_,h.result (A := A) ha,fun a => (hp a).step (hl a)⟩

end SantaClaus.BatchWords
