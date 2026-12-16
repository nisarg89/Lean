import Algorithms.SC.SearchFP
import SantaClaus.Hardness.SparseTest
import SantaClaus.Hardness.SparseRates

/-! An unbounded search for the first completely evaluated sparsification. -/
noncomputable section
namespace SantaClaus.Sparse
open Complexity
open scoped Classical

theorem solver (ht : Traversal) (ρ : ℝ) (hρ : 0 < ρ) (h : ρ < 1) :
    SATExp (fun n => (n:ℝ)^ρ) → VariableSaving := by
  obtain ⟨K,witness⟩ := ht
  rintro ⟨M,C,d,hM⟩
  obtain ⟨q,τ,J,_,hτ,hτ',hb,hd⟩ := fuel ρ hρ h K C d
  obtain ⟨B,hB,ok⟩ := witness q
  let f := fun w => test M (B (searchBody w) (frameSize w)) (frameSize w)
  have hf : f ∈ FP := by
    have hs : UnaryFn frameSize := UnaryFn.leadingTrueLength id_mem_FP
    exact test_fp M (hB searchBody_fp hs) hs
  obtain ⟨P,D,r,hP⟩ := searchPolynomial hf
  obtain ⟨E,e,he⟩ := hd D r
  refine ⟨P,E,e,τ,hτ,hτ',?_⟩
  intro v cs hw
  let u := SATInput.cnf v cs
  let y := [decide (satYes u)]
  have hf' (j : ℕ) : f (searchInput (satBits u) j) = test M (B (satBits u) j) j := by
    simp only [f,(searchBody_input _ _).1,(searchBody_input _ _).2]
  have hs (j : ℕ) : f (searchInput (satBits u) j) = [] ∨ f (searchInput (satBits u) j) = y := by
    rw [hf']
    by_cases hz : B (satBits u) j = []
    · exact Or.inl (by rw [hz,pending])
    obtain ⟨L,hL,hsat,_⟩ := (ok v cs hw j).1 hz
    change B (satBits u) j = packet L at hL
    rw [hL]
    have htest := verdict M L j (fun a _ => ⟨_,hM a⟩)
    have hy : y = [decide (∃ a ∈ L, satYes a)] := by
      exact congrArg (fun b : Bool => [b]) (decide_eq_decide.mpr hsat)
    rw [hy]
    exact htest
  obtain ⟨hj,hv,hc,htime⟩ := hb v
  have hi : f (searchInput (satBits u) (J v)) ≠ [] := by
    have h₀ := (ok v cs hw (J v)).2 hv hc
    obtain ⟨L,hL,_,hsize⟩ := (ok v cs hw (J v)).1 h₀
    change B (satBits u) (J v) = packet L at hL
    rw [hf',hL]
    apply complete
    intro a ha
    exact ⟨_,hM a,htime _ (hsize a ha)⟩
  have hok := hP (satBits u) y (J v) hj (by simp [y]) hs ((hs _).resolve_left hi)
  have hl : 0 < (satBits u).length := by simp [u,satBits]
  exact ⟨decide (satYes u),hok.mono (he v _ hl),decide_eq_true_iff⟩

end SantaClaus.Sparse
