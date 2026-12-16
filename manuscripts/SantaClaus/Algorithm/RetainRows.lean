import SantaClaus.Algorithm.CycleReaders
import SantaClaus.Algorithm.BatchResult
import SantaClaus.Algorithm.ReleaseWords

/-! Given the bitmap of a set of recipients, mask the allocation to
these recipients, preserving the labels used in the state word. -/
noncomputable section
namespace SantaClaus.BatchWords
open ExchangeTree ExchangeTree.Writer
open scoped Classical

variable {α β : Type} {e : α → Word} {b : β → Word} {d : α → ExchangeInput}
    {Y : α → Type} {l : ∀ a, List (Y a)} {code : ∀ a, Y a → Word}
    {i j : ∀ a, Agent (d a)} {g : ∀ a, Good (d a)} {p : ∀ a, TrailSC (d a)}
    {x : ∀ a, ExchangeBatch (d a)} {B : ∀ a, Alloc (d a).I} {t : α → ℕ}

variable {A : ∀ a, Alloc (d a).I} {H : ∀ a, Finset (Agent (d a))}

theorem member (hh : W e fun a => setBitsSC (H a)) (hi : N e fun a => (i a).val) :
    P e fun a => i a ∈ H a := by
  refine ((hh.field hi).bit).congr fun a => ?_
  rw [setBitsSC,fieldAt_tab]
  simp

theorem kept (hs : Writer.Source e d) (hh : W e fun a => setBitsSC (H a))
    (ha : W e fun a => out (d a).I (A a)) (hg : N e fun a => (g a).val) :
    P e fun a => ∃ i ∈ H a, A a (g a) = some i := by
  let n := fun a => (d a).I.n
  have he := ask_outer e n
  have hm := member (d := fun z : Index n => d z.1) (H := fun z => H z.1)
    (i := fun z => z.2) (hh.pull Sigma.fst he) (ask_inner e n)
  have hp := Release.assigned (I := fun z : Index n => (d z.1).I)
    (M := fun z => A z.1) (g := fun z => g z.1) (i := fun z => z.2)
    (hs.agents.pull Sigma.fst he) (ha.pull Sigma.fst he) (ask_inner e n) (hg.pull Sigma.fst he)
  exact RouteWords.test hs.agents (fun a i => i ∈ H a ∧ A a (g a) = some i) (hm.and hp)

theorem mask (hs : Writer.Source e d) (hh : W e fun a => setBitsSC (H a))
    (ha : W e fun a => out (d a).I (A a)) :
    W e fun a => out (d a).I (retainRows (H a) (A a)) := by
  let m := fun a => (d a).I.m
  have he := ask_outer e m
  have hs' : Writer.Source (ask e m) (fun z => d z.1) := W.pull hs Sigma.fst he
  have hp := kept (d := fun z : Index m => d z.1) (H := fun z => H z.1)
    (A := fun z => A z.1) (g := fun z => z.2)
    hs' (hh.pull Sigma.fst he) (ha.pull Sigma.fst he) (ask_inner e m)
  have hl := Release.label (I := fun z : Index m => (d z.1).I)
    (M := fun z => A z.1) (g := fun z => z.2)
    hs'.agents (ha.pull Sigma.fst he) (ask_inner e m)
  refine W.table hs.goods (fun a g => natBits ((retainRows (H a) (A a) g).elim 0
    fun i => i.val+1)) ?_
  refine (hp.selectNat hl (N.const 0)).bits.congr fun z => ?_
  unfold retainRows
  split <;> rfl

theorem complement (hs : Writer.Source e d) (hh : W e fun a => setBitsSC (H a)) :
    W e fun a => setBitsSC (H a)ᶜ := by
  let n := fun a => (d a).I.n
  have hm := member (d := fun z : Index n => d z.1) (H := fun z => H z.1)
    (i := fun z => z.2) (hh.pull Sigma.fst (ask_outer e n)) (ask_inner e n)
  refine W.table hs.agents (fun a i => [decide (i ∈ (H a)ᶜ)]) ?_
  exact ForestWords.boolean (hm.not.congr fun _ => Finset.mem_compl.symm)

end SantaClaus.BatchWords
