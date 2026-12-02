import FairDivision.Cake.Probability.UniformChoice
import RandomizedProportionalCake.Upper.ProbePool

/-! Apply independently sampled finite choices to the burnt probe quarter law. -/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.Upper.ProbeDraw

open FairDivision.Cake

open MeasureTheory ProbabilityTheory Set FairDivision.Cake.UniformChoice
open scoped ENNReal unitInterval

/-- Independent Point ranks supply the conditional quarter law for the executed
prefix. The replay chooses the labels and proves the fresh-rank hypotheses. -/
theorem quarterLaw_of_fresh_ranks {Ω β : Type*} [MeasurableSpace Ω] [Finite β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (μ : Measure Ω) {k : ℕ}
    (cost : Fin k → ℝ) (hn : ∀ i, 0 ≤ cost i) (hk : 0 < k)
    (start : Set Ω) (n cap : ℕ) (hcap : 4*cap ≤ k) (hb : n ≤ cap)
    (history : ℕ → Ω → β) (listed drawn : ℕ → β → Finset (Fin k))
    (hl : ∀ i < n, ∀ a, (listed i a).card ≤ cap)
    (hd : ∀ i < n, ∀ a, (drawn i a).card ≤ i)
    (hstart : MeasurableSet start) (hhist : ∀ i a, MeasurableSet {ω | history i ω = a})
    (rank : ℕ → Ω → I) (picked : ℕ → Ω → Fin k)
    (hr : ∀ i < n, Measurable (rank i)) (hlaw : ∀ i < n, μ.map (rank i) = volume)
    (hind : ∀ i < n, (executedHistory start (history i)) ⟂ᵢ[μ] rank i)
    (hprior : ∀ i < n, ∀ j < i, ∀ ω ω', history i ω = history i ω' →
      (picked j ω ∈ ProbePool.badAgents cost ↔ picked j ω' ∈ ProbePool.badAgents cost))
    (hpicked : ∀ i < n, ∀ a, ∃ hp : (ProbePool.available (listed i a) (drawn i a)).Nonempty,
      ∀ ω ∈ start, history i ω = a →
        picked i ω = draw (ProbePool.available (listed i a) (drawn i a)) hp (rank i ω)) :
    ProbeTail.QuarterLaw μ start (fun i => picked i ⁻¹' (↑(ProbePool.badAgents cost))) n := by
  apply ProbePool.quarterLaw_of_uniform_prefix μ cost hn hk start _ n cap hcap hb history
    listed drawn hl hd hstart hhist hprior
  intro i hi a
  obtain ⟨hp, hs⟩ := hpicked i hi a
  exact executed_fiber_draw μ start (history i) a _ hp (rank i) (picked i)
    (hr i hi) (hlaw i hi) (hind i hi) hs _ (ProbePool.badAgents cost).finite_toSet.measurableSet

end RandomizedProportionalCake.Upper.ProbeDraw
