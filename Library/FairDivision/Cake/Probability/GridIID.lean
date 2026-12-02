import FairDivision.Cake.Probability.GridSampling
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Finite iid physical samples from adaptive cuts

At each step the reply can depend on the entire earlier seed prefix. A
constant section law for the fresh seed, together with joint measurability,
is enough: the skew-product law appends an independent output to the earlier
outputs. The finite seed product supplies the independence of the next seed.
-/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.GridIID

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal unitInterval

/-- The next output has a constant law given the raw prefix. It is therefore
independent of any measurable summary of the prefix. -/
theorem map_joint_of_section_law {P S Y X : Type*}
    [MeasurableSpace P] [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace X]
    (prefixLaw : Measure P) (seedLaw : Measure S) (outputLaw : Measure X)
    [SFinite prefixLaw] [SFinite seedLaw]
    (summary : P → Y) (step : P × S → X) (hsummary : Measurable summary)
    (hstep : Measurable step)
    (hsection : ∀ᵐ p ∂prefixLaw, seedLaw.map (fun s => step (p, s)) = outputLaw) :
    (prefixLaw.prod seedLaw).map (fun z => (summary z.1, step z)) =
      (prefixLaw.map summary).prod outputLaw :=
  (MeasurePreserving.skew_product
    (show MeasurePreserving summary prefixLaw (prefixLaw.map summary) from ⟨hsummary, rfl⟩)
    (g := fun p s => step (p, s)) hstep hsection).map_eq

/-- Each coordinate uses only the preceding seeds and its own fresh seed. -/
def adaptiveSample {S X : Type*} (step : ∀ j : ℕ, ((Fin j → S) × S) → X)
    (n : ℕ) (seed : Fin n → S) (i : Fin n) : X :=
  step i.val ((fun j => seed ⟨j.val, j.isLt.trans i.isLt⟩), seed i)

theorem measurable_adaptiveSample {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    (step : ∀ j : ℕ, ((Fin j → S) × S) → X) (n : ℕ)
    (hm : ∀ j < n, Measurable (step j)) : Measurable (adaptiveSample step n) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (hm i.val i.isLt).comp
    ((measurable_pi_iff.mpr fun _ => measurable_pi_apply _).prodMk (measurable_pi_apply i))

private def splitLast {X : Type*} [MeasurableSpace X] (n : ℕ) :
    (Fin (n + 1) → X) ≃ᵐ (Fin n → X) × X :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => X) (Fin.last n)).trans MeasurableEquiv.prodComm

@[simp] private theorem splitLast_apply {X : Type*} [MeasurableSpace X] {n : ℕ}
    (x : Fin (n + 1) → X) : splitLast n x = (Fin.init x, x (Fin.last n)) := by
  simp [splitLast, MeasurableEquiv.prodComm]

private theorem measurePreserving_splitLast {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (n : ℕ) :
    MeasurePreserving (splitLast n) (Measure.pi fun _ : Fin (n + 1) => μ)
      ((Measure.pi fun _ : Fin n => μ).prod μ) := by
  exact (Measure.measurePreserving_swap (μ := μ) (ν := Measure.pi fun _ : Fin n => μ)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) (Fin.last n))

/-- The entire finite output vector has the iid product law if each step's
fresh-seed pushforward is constant for almost every preceding seed prefix. -/
theorem adaptiveSample_iid {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    (seedLaw : Measure S) (outputLaw : Measure X) [SigmaFinite seedLaw] [SigmaFinite outputLaw]
    (step : ∀ j : ℕ, ((Fin j → S) × S) → X) (n : ℕ)
    (hm : ∀ j < n, Measurable (step j))
    (hsection : ∀ j < n, ∀ᵐ p ∂(Measure.pi fun _ : Fin j => seedLaw),
      seedLaw.map (fun s => step j (p, s)) = outputLaw) :
    (Measure.pi fun _ : Fin n => seedLaw).map (adaptiveSample step n) =
      Measure.pi fun _ : Fin n => outputLaw := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty, Measure.map_dirac' (measurable_adaptiveSample step 0 hm),
      Measure.pi_of_empty]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    have hlt (j : ℕ) (hj : j < n) : j < n + 1 := Nat.lt_succ_of_lt hj
    have hprev := ih (fun j hj => hm j (hlt j hj)) (fun j hj => hsection j (hlt j hj))
    have hmeas := measurable_adaptiveSample step n (fun j hj => hm j (hlt j hj))
    have hmeas' := measurable_adaptiveSample step (n + 1) hm
    let joint : (Fin n → S) × S → (Fin n → X) × X :=
      fun z => (adaptiveSample step n z.1, step n z)
    have hjoint : Measurable joint :=
      (hmeas.comp measurable_fst).prodMk (hm n (Nat.lt_succ_self n))
    have hcomp : (splitLast n : (Fin (n + 1) → X) ≃ᵐ _) ∘ adaptiveSample step (n + 1) =
        joint ∘ (splitLast n : (Fin (n + 1) → S) ≃ᵐ _) := by
      funext x
      simp only [Function.comp_apply, splitLast_apply]
      rfl
    apply MeasurableEquiv.map_measurableEquiv_injective (splitLast (X := X) n)
    rw [Measure.map_map (splitLast (X := X) n).measurable hmeas', hcomp,
      ← Measure.map_map hjoint (splitLast (X := S) n).measurable,
      (measurePreserving_splitLast seedLaw n).map_eq,
      (measurePreserving_splitLast outputLaw n).map_eq]
    have h := map_joint_of_section_law (Measure.pi fun _ : Fin n => seedLaw) seedLaw outputLaw
      (adaptiveSample step n) (step n) hmeas (hm n (Nat.lt_succ_self n))
      (hsection n (Nat.lt_succ_self n))
    exact h.trans (congrArg (fun μ => μ.prod outputLaw) hprev)

/-- A fresh uniform agent and a fresh unit-interval rank for each cut. -/
abbrev agentRankLaw (A : Type*) [MeasurableSpace A] : Measure (A × I) :=
  (uniformOn (univ : Set A)).prod (volume : Measure I)

/-- The physical output tuple has the iid average valuation law. The step may
encode a different measurable legal tie rule at each reachable seed prefix. -/
theorem physical_grid_iid {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : A → Measure I) [∀ a, IsProbabilityMeasure (μ a)]
    (step : ∀ j : ℕ, ((Fin j → A × I) × (A × I)) → I) (n : ℕ)
    (hm : ∀ j < n, Measurable (step j))
    (hlegal : ∀ j < n, ∀ᵐ p ∂(Measure.pi fun _ : Fin j => agentRankLaw A),
      ∀ a r, (μ a).real (Icc 0 (step j (p, (a, r)))) = (r : ℝ)) :
    (Measure.pi fun _ : Fin n => agentRankLaw A).map (adaptiveSample step n) =
      Measure.pi fun _ : Fin n => (Fintype.card A : ℝ≥0∞)⁻¹ • (∑ a, μ a) := by
  let avg : Measure I := (Fintype.card A : ℝ≥0∞)⁻¹ • (∑ a, μ a)
  let _ : IsFiniteMeasure avg := (∑ a, μ a).smul_finite (by
    exact ENNReal.inv_ne_top.mpr (by exact_mod_cast Fintype.card_ne_zero))
  apply adaptiveSample_iid (agentRankLaw A) avg step n hm
  intro j hj
  filter_upwards [hlegal j hj] with p hp
  exact GridSampling.uniform_agent_cut_law μ (fun a r => step j (p, (a, r)))
    (fun a => (hm j hj).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) hp

end FairDivision.Cake.GridIID
