import SantaClaus.Algorithm.Submodular.AttemptWords
import SantaClaus.Algorithm.TableMin

/-! Read the least eligible index achieving the minimum exact score. -/
noncomputable section
namespace SantaClaus.Submodular.AttemptWords
open scoped Classical
open ExchangeTree.Writer
open Complexity
-- uses: RoundCode.ask_code ExchangeTree.RouteWords.test ExchangeTree.Writer.N.first
theorem minimizingReader {α : Type} {e : α → Word} {n : α → ℕ} (hn : N e n)
    (eligible : ∀ a, Fin (n a) → Prop) (hp : P (ask e n) fun j => eligible j.1 j.2)
    (score : ∀ a, Fin (n a) → ℚ) (hf : Q (ask e n) fun j => score j.1 j.2)
    (he : ∀ a, ∃ j, eligible a j) :
    ∃ i : ∀ a, Fin (n a), N e (fun a => (i a).val) ∧
      ∀ a, eligible a (i a) ∧ ∀ j, eligible a j → score a (i a) ≤ score a j := by
  let q (a : α) (i : Fin (n a)) := eligible a i ∧ ∀ j, eligible a j → score a i ≤ score a j
  let m (z : Index n) := n z.1
  let b := ask e n
  have hparent := ask_outer b m
  have hcode := RoundCode.ask_code (n := n) (fun z : Index m => z.1.1)
    ((ask_outer e n).pull Sigma.fst hparent) (fun z : Index m => z.2) (ask_inner b m)
  have hotherScore := hf.pull (fun z : Index m => ⟨z.1.1, z.2⟩) hcode
  have hcurrentScore := hf.pull Sigma.fst hparent
  have hotherEligible : P (ask b m) (fun z => eligible z.1.1 z.2) := by
    obtain ⟨run, hrun, hyes⟩ := hp
    obtain ⟨code, hcodeFP, hcodeExact⟩ := hcode
    refine ⟨run ∘ code, hrun.comp hcodeFP, ?_⟩
    intro z
    rw [Function.comp_apply, hcodeExact]
    exact hyes ⟨z.1.1, z.2⟩
  have hlt := ExchangeTree.RouteWords.test (hn.pull Sigma.fst (ask_outer e n))
    (fun z j => eligible z.1 j ∧ score z.1 j < score z.1 z.2)
    (hotherEligible.and (hotherScore.lt hcurrentScore))
  have hq : P b (fun z => q z.1 z.2) := (hp.and hlt.not).congr fun z => by
    constructor
    · rintro ⟨hel, hno⟩
      exact ⟨hel, fun j hj => le_of_not_gt (fun h => hno ⟨j, hj, h⟩)⟩
    · rintro ⟨hel, hle⟩
      refine ⟨hel, ?_⟩
      rintro ⟨j, hj, hlt'⟩
      exact (not_lt_of_ge (hle j hj)) hlt'
  have first (a : α) : ∃ i, q a i ∧ ∀ j, q a j → i.val ≤ j.val := by
    let candidates := Finset.univ.filter (eligible a)
    obtain ⟨i, hi⟩ := he a
    have hnonempty : candidates.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    obtain ⟨best, hbest, hmin⟩ := Finset.exists_min_image candidates (score a) hnonempty
    have hqbest : q a best := ⟨(Finset.mem_filter.mp hbest).2,
      fun j hj => hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩
    obtain ⟨k, hk, hkleast⟩ := Finset.exists_min_image (Finset.univ.filter (q a)) Fin.val
      ⟨best, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqbest⟩⟩
    exact ⟨k, (Finset.mem_filter.mp hk).2,
      fun j hj => hkleast j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩
  choose i hi hleast using first
  exact ⟨i, hn.first q hq i hi hleast, hi⟩
end SantaClaus.Submodular.AttemptWords
