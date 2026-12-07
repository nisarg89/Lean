import Lax218471.Combinators
import Lax218471Proofs.Substitution
import Lax218471Proofs.OutputBounds

namespace Lax218471Proofs.Combinators

open Lax218471.Subroutine Lax218471.Programs Lax218471.PolynomialTime
open Lax218471.Substitution Polynomial

/--
---
conclusion: Lax218471.Combinators.output_size
---
-/
theorem output_size {α β A B : Type} {ea : α → List A} {eb : β → List B} {f : α → β}
    (h : Polytime ea eb f) :
    ∃ p : Polynomial ℕ, ∀ a, (eb (f a)).length ≤ p.eval (ea a).length :=
  OutputBounds.polytime_size h

/--
---
conclusion: Lax218471.Combinators.graph_realizable
---
-/
theorem graph_realizable {α β A : Type} {ea : α → List A} {eb : β → List A} {f : α → β}
    (h : Polytime ea eb f) : Nonempty (Implementation (Graph ea eb f)) :=
  OutputBounds.graph_realizable h

theorem store_replace {A σ : Type} (initial : σ) (xs ys : List A) :
    (⟨(ioStore () initial xs).state,
      Function.update (ioStore () initial xs).stk () ys⟩ : Store (fun _ : Unit => A) σ) =
      ioStore () initial ys := by
  simp [ioStore]

/--
---
conclusion: Lax218471.Combinators.comp
---
-/
theorem comp {α β γ A : Type} [Fintype A] [Inhabited A]
    {ea : α → List A} {eb : β → List A} {ec : γ → List A}
    {f : α → β} {g : β → γ} (hf : Polytime ea eb f) (hg : Polytime eb ec g) :
    Polytime ea ec (g ∘ f) := by
  classical
  obtain ⟨sf, hsf⟩ := output_size hf
  obtain ⟨sg, hsg⟩ := output_size hg
  let R : Bool → List A → List A → Prop := fun b =>
    if b then Graph eb ec g else Graph ea eb f
  have library : ∀ b, Nonempty (Implementation (R b)) := by
    intro b; cases b
    · exact graph_realizable hf
    · exact graph_realizable hg
  let p : Program Unit A Unit Bool := .seq (.call false ()) (.call true ())
  apply Substitution.polytime R library p () () () ea ec (g ∘ f) (C 2) (X + sf + sg.comp sf)
  intro a
  have hmid := hsf a
  have hout := (hsg (f a)).trans (PolynomialBounds.eval_mono sg hmid)
  have hinput : (ea a).length ≤ (X + sf + sg.comp sf).eval (ea a).length := by simp; omega
  have hmiddle : (eb (f a)).length ≤ (X + sf + sg.comp sf).eval (ea a).length := by simp; omega
  have houtput : (ec (g (f a))).length ≤ (X + sf + sg.comp sf).eval (ea a).length := by simp; omega
  have hfirst := Executes.call (R := R) (σ := Unit) false () (ioStore () () (ea a)) (eb (f a))
    (by exact ⟨a, by simp [ioStore], rfl⟩) (by simpa [ioStore] using hinput) hmiddle
  rw [store_replace] at hfirst
  have hsecond := Executes.call (R := R) (σ := Unit) true () (ioStore () () (eb (f a))) (ec (g (f a)))
    (by exact ⟨f a, by simp [ioStore], rfl⟩) (by simpa [ioStore] using hmiddle) houtput
  rw [store_replace] at hsecond
  exact ⟨2, by simp, Executes.seq hfirst hsecond⟩

end Lax218471Proofs.Combinators
