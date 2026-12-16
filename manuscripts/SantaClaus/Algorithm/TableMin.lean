import SantaClaus.Algorithm.CycleReaders

/-! Read the minimum of a rational table, with ties broken by index. -/
noncomputable section
namespace SantaClaus.RoundCode
open ExchangeTree ExchangeTree.Writer ExchangeTree.RouteWords
open scoped Classical
open Complexity FairDivision.Optimization UniformLaxProgramFP

variable {α : Type} {e : α → Word} {n : α → ℕ}

theorem ask_code {β : Type} {t : β → Word} (l : β → α) (he : W t fun b => e (l b))
    (i : ∀ b, Fin (n (l b))) (hi : N t fun b => (i b).val) :
    W t fun b => ask e n ⟨l b,i b⟩ := by
  obtain ⟨u,hu,eu⟩ := he
  obtain ⟨j,hj,ej⟩ := hi
  refine ⟨_,mem_FP_pair hu hj.mem_FP,?_⟩
  intro a
  simp only [eu,ej,ask,child]

theorem table_min (hn : N e n) (f : ∀ a, Fin (n a) → ℚ)
    (hf : Q (ask e n) fun z => f z.1 z.2) (v : α → ℚ)
    (hle : ∀ a i, v a ≤ f a i) (heq : ∀ a, ∃ i, v a = f a i) :
    Q e v := by
  let m (z : Index n) := n z.1
  let q (a : α) (i : Fin (n a)) := ∀ j, f a i ≤ f a j
  have hp : P (ask e n) (fun z => q z.1 z.2) := by
    have ht := ask_outer (ask e n) m
    have hk := hf.pull Sigma.fst ht
    have hj := hf.pull (fun u : Index m => ⟨u.1.1,u.2⟩)
      (ask_code (n := n) (fun u : Index m => u.1.1)
        ((ask_outer e n).pull Sigma.fst ht) (fun u : Index m => u.2) (ask_inner (ask e n) m))
    refine (test (hn.pull Sigma.fst (ask_outer e n))
      (fun z j => f z.1 j < f z.1 z.2) (hj.lt hk)).not.congr fun _ => ?_
    simp [q]
  have hmin (a : α) : ∃ i, q a i ∧ ∀ j, q a j → i.val ≤ j.val := by
    obtain ⟨i,hi⟩ := heq a
    have hq : q a i := fun j => hi.ge.trans (hle a j)
    obtain ⟨k,hk,hord⟩ := Finset.exists_min_image (Finset.univ.filter (q a)) Fin.val
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩⟩
    exact ⟨k,(Finset.mem_filter.mp hk).2,
      fun j h => hord j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩
  choose k hk hleast using hmin
  have hk' := hn.first q hp k hk hleast
  have ht := hf.pull (fun a => ⟨a,k a⟩) (ask_code id (W.self e) k hk')
  refine ht.congr fun a => ?_
  obtain ⟨i,hi⟩ := heq a
  exact le_antisymm ((hk a i).trans hi.ge) (hle a _)

end SantaClaus.RoundCode
