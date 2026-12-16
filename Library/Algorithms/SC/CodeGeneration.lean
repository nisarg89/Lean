import Algorithms.SC.CodeParameter
import Algorithms.SC.TowerBasis
import Algorithms.SC.TowerProgram

/-! Uniform polynomial-time generation of multiplicative code pairs. -/
noncomputable section
namespace SantaClaus

private theorem generatorPrograms (e : CodeField ≃ Fin 16384) : Tower.Programs e := by
  obtain ⟨s⟩ := Tower.nonemptySeeds
  intro j hj hs
  exact Tower.towerProgram s e hj hs

private theorem alphabetExists : Nonempty (CodeField ≃ Fin 16384) := by
  let _ : Fintype CodeField := Fintype.ofFinite _
  exact ⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin]; exact Tower.cardField)⟩

/-- Uniform generator for a target supplied by an arbitrary unary polynomial-time function. -/
theorem multiplicativeCodesFP (e : CodeField ≃ Fin 16384) {r : Word → ℕ}
    (hr : Complexity.UnaryFn r) :
    ∃ F : Word → Word, F ∈ Complexity.FP ∧ ∀ w, ∃ p : CodePair,
      r w ≤ p.r ∧ (1 ≤ r w → p.r ≤ 16256 * r w) ∧ p.Good ∧
      F w = codeBits e p := by
  have hu := (hr.add (Complexity.UnaryFn.const 16255)).div (Complexity.UnaryFn.const 16256)
  have hj : Complexity.UnaryFn (fun w => Tower.firstLevel (r w)) :=
    (Complexity.UnaryFn.const 128).clog hu
  have hs : Complexity.UnaryFn (fun w => 128 ^ Tower.firstLevel (r w)) :=
    (Complexity.UnaryFn.const 128).pow_clog hu
  obtain ⟨F,hF,hout⟩ := generatorPrograms e hj hs
  refine ⟨F,hF,fun w => ?_⟩
  obtain ⟨p,hp,hu',hv⟩ := hout w
  obtain ⟨hl,hh⟩ := Tower.firstLevelBounds (r w)
  exact ⟨p,hl.trans_eq hp.symm,fun h => hp.trans_le (hh h),Tower.computedGood hu',hv⟩

theorem towerGenerators :
    ∃ (e : CodeField ≃ Fin 16384) (M : Machine) (d : ℕ), ∀ j : ℕ, ∃ p : CodePair,
      p.r = towerLength j ∧ p.Good ∧
      Runs M (natBits j) (codeBits e p) (((p.r : ℝ) + 1) ^ d) := by
  obtain ⟨e⟩ := alphabetExists
  obtain ⟨M,d,hM⟩ := Tower.levelProgram (generatorPrograms e)
  refine ⟨e,M,d,fun j => ?_⟩
  obtain ⟨p,hp,hu,hv⟩ := hM j
  exact ⟨p,hp,Tower.computedGood hu,hv⟩

-- uses: Tower.lengthProgram Tower.computedGood Tower.firstLevelBounds
theorem multiplicativeCodes :
    ∃ (e : CodeField ≃ Fin 16384) (M : Machine) (d : ℕ), ∀ r₀ : ℕ, 1 ≤ r₀ →
      ∃ p : CodePair, r₀ ≤ p.r ∧ p.r ≤ 16256 * r₀ ∧ p.Good ∧
      Runs M (natBits r₀) (codeBits e p) (((p.r : ℝ) + 1) ^ d) := by
  obtain ⟨e⟩ := alphabetExists
  obtain ⟨M,d,hM⟩ := Tower.lengthProgram (generatorPrograms e)
  refine ⟨e,M,d,fun r₀ hr => ?_⟩
  obtain ⟨p,hp,hu,hv⟩ := hM r₀
  obtain ⟨hl,hh⟩ := Tower.firstLevelBounds r₀
  exact ⟨p,hl.trans_eq hp.symm,hp.trans_le (hh hr),Tower.computedGood hu,hv⟩

end SantaClaus
