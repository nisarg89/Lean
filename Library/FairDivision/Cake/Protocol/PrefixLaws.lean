import FairDivision.Cake.Protocol.FreshTape
import Mathlib.MeasureTheory.Measure.Prod

/-! Prefix events, a measured prefix–tail product, and conditioning of a finite consumed prefix. -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.PrefixLaws

open MeasureTheory Set Replay
open scoped ENNReal

private instance : IsProbabilityMeasure seedLaw := by
  unfold seedLaw
  infer_instance

def PrefixEvent (d : ℕ) (E : Set Seed) : Prop :=
  ∃ A : Set (Fin d → Point), MeasurableSet A ∧ E = seedPrefix d ⁻¹' A

theorem PrefixEvent.measurable {d : ℕ} {E : Set Seed} (hE : PrefixEvent d E) : MeasurableSet E := by
  obtain ⟨A, hA, rfl⟩ := hE
  exact (measurable_pi_iff.mpr fun j : Fin d => measurable_pi_apply j.val) hA

theorem PrefixEvent.mono {d e : ℕ} (hde : d ≤ e) {E : Set Seed} (hE : PrefixEvent d E) :
    PrefixEvent e E := by
  obtain ⟨A, hA, rfl⟩ := hE
  let f (w : Fin e → Point) (j : Fin d) : Point := w (j.castLE hde)
  exact ⟨f ⁻¹' A, (measurable_pi_iff.mpr fun j => measurable_pi_apply (j.castLE hde)) hA, rfl⟩

theorem PrefixEvent.inter {d : ℕ} {E F : Set Seed} (hE : PrefixEvent d E) (hF : PrefixEvent d F) :
    PrefixEvent d (E ∩ F) := by
  obtain ⟨A, hA, rfl⟩ := hE
  obtain ⟨B, hB, rfl⟩ := hF
  exact ⟨A ∩ B, hA.inter hB, rfl⟩

/-- A measured function of a fixed consumed prefix is independent of
the full untouched tail. -/
theorem fixedPrefixTail_product {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    (obs : (Fin d → Point) → Ω) (ho : Measurable obs) :
    seedLaw.map (fun u => (obs (Replay.seedPrefix d u), Replay.seedTail d u)) =
      (seedLaw.map (obs ∘ Replay.seedPrefix d)).prod seedLaw := by
  have hd : Replay.IsStoppingCursor (fun _ => d) := by
    intro m
    by_cases he : d = m
    · exact ⟨univ, MeasurableSet.univ, by simp [he]⟩
    · exact ⟨∅, MeasurableSet.empty, by simp [he]⟩
  have hs : Replay.IsPrefixObservation (fun _ => d) (obs ∘ Replay.seedPrefix d) := by
    intro m
    by_cases he : d = m
    · subst m
      exact ⟨obs, ho, fun _ _ => rfl⟩
    · exact ⟨fun _ => obs (fun _ => 0), measurable_const, fun _ h => (he h).elim⟩
  exact Replay.stopped_seedTail_law (fun _ => d) _ hd hs

theorem measurable_fixedPrefixTail {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    (obs : (Fin d → Point) → Ω) (ho : Measurable obs) :
    Measurable (fun u => (obs (Replay.seedPrefix d u), Replay.seedTail d u)) := by
  have hp : Measurable (Replay.seedPrefix d) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  have ht : Measurable (Replay.seedTail d) :=
    Measurable.of_eval fun i => measurable_pi_apply (d + i)
  exact (ho.comp hp).prodMk ht

theorem fixedPrefixTail_measure {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    (obs : (Fin d → Point) → Ω) (ho : Measurable obs)
    (E : Set (Ω × Seed)) (he : MeasurableSet E) :
    seedLaw ((fun u => (obs (Replay.seedPrefix d u), Replay.seedTail d u)) ⁻¹' E) =
      ∫⁻ x, seedLaw (Prod.mk x ⁻¹' E) ∂seedLaw.map (obs ∘ Replay.seedPrefix d) := by
  rw [← Measure.map_apply (measurable_fixedPrefixTail d obs ho) he,
    fixedPrefixTail_product d obs ho, Measure.prod_apply he]

theorem fixedPrefixTail_section_le {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    (obs : (Fin d → Point) → Ω) (ho : Measurable obs)
    (E : Set (Ω × Seed)) (he : MeasurableSet E) (c : ℝ≥0∞)
    (hc : ∀ x, seedLaw (Prod.mk x ⁻¹' E) ≤ c) :
    seedLaw ((fun u => (obs (Replay.seedPrefix d u), Replay.seedTail d u)) ⁻¹' E) ≤ c := by
  rw [fixedPrefixTail_measure d obs ho E he]
  exact (lintegral_mono hc).trans_eq (by simp)

theorem fixedPrefixTail_section_ge {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    (obs : (Fin d → Point) → Ω) (ho : Measurable obs)
    (E : Set (Ω × Seed)) (he : MeasurableSet E) (active : Set Ω) (ha : MeasurableSet active)
    (c : ℝ≥0∞) (hc : ∀ x ∈ active, c ≤ seedLaw (Prod.mk x ⁻¹' E)) :
    seedLaw ((obs ∘ Replay.seedPrefix d) ⁻¹' active) * c ≤
      seedLaw ((fun u => (obs (Replay.seedPrefix d u), Replay.seedTail d u)) ⁻¹' E) := by
  rw [fixedPrefixTail_measure d obs ho E he]
  have hp : Measurable (Replay.seedPrefix d) := Measurable.of_eval fun i => measurable_pi_apply i.val
  have hh (x : Ω) : active.indicator (fun _ => c) x ≤ seedLaw (Prod.mk x ⁻¹' E) := by
    by_cases hx : x ∈ active
    · rw [indicator_of_mem hx]
      exact hc x hx
    · simp [hx]
  have hi := lintegral_mono (μ := seedLaw.map (obs ∘ Replay.seedPrefix d)) hh
  rw [lintegral_indicator_const ha, Measure.map_apply (ho.comp hp) ha, mul_comm] at hi
  exact hi

/-- Insert a fixed private prefix before an arbitrary fresh tail. -/
def joinSeed {d : ℕ} (x : (Fin d → Point) × Seed) (j : ℕ) : Point :=
  if hj : j < d then x.1 ⟨j, hj⟩ else x.2 (j - d)

theorem measurable_joinSeed (d : ℕ) : Measurable (@joinSeed d) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j < d
  · have h : (fun x : (Fin d → Point) × Seed => joinSeed x j) =
        (fun f : Fin d → Point => f ⟨j, hj⟩) ∘ Prod.fst := by
      funext x
      simp only [joinSeed, dite_eq_left hj, Function.comp_apply]
    rw [h]
    exact (measurable_pi_apply (⟨j, hj⟩ : Fin d)).comp measurable_fst
  · have h : (fun x : (Fin d → Point) × Seed => joinSeed x j) =
        (fun f : Seed => f (j - d)) ∘ Prod.snd := by
      funext x
      simp only [joinSeed, dite_eq_right hj, Function.comp_apply]
    rw [h]
    exact (measurable_pi_apply (j - d)).comp measurable_snd

@[simp] theorem joinSeed_prefix {d : ℕ} (pre : Fin d → Point) (tail : Seed) :
    Replay.seedPrefix d (joinSeed (pre, tail)) = pre := by
  funext j
  simp [Replay.seedPrefix, joinSeed, j.isLt]

@[simp] theorem joinSeed_tail {d : ℕ} (pre : Fin d → Point) (tail : Seed) :
    Replay.seedTail d (joinSeed (pre, tail)) = tail := by
  funext j
  have hj : ¬d + j < d := by omega
  simp [Replay.seedTail, joinSeed, hj]

@[simp] theorem joinSeed_prefix_tail (d : ℕ) (u : Seed) :
    joinSeed (Replay.seedPrefix d u, Replay.seedTail d u) = u := by
  funext j
  by_cases hj : j < d
  · simp [joinSeed, Replay.seedPrefix, hj]
  · have he : d + (j - d) = j := by omega
    simp [joinSeed, Replay.seedTail, hj, he]

/-- Integrate a bound on the fresh-tail sections of a measured physical event. -/
theorem seedLaw_le_of_sections (d : ℕ) (B : Set Seed) (hB : MeasurableSet B) (c : ℝ≥0∞)
    (hsec : ∀ pre : Fin d → Point, seedLaw {tail | joinSeed (pre, tail) ∈ B} ≤ c) :
    seedLaw B ≤ c := by
  let E := (@joinSeed d) ⁻¹' B
  have he : MeasurableSet E := (measurable_joinSeed d) hB
  have hc : ∀ pre : Fin d → Point, seedLaw (Prod.mk pre ⁻¹' E) ≤ c := hsec
  have h := fixedPrefixTail_section_le d id measurable_id E he c hc
  have heq : (fun u => (id (Replay.seedPrefix d u), Replay.seedTail d u)) ⁻¹' E = B := by
    ext u
    simp [E]
  rwa [heq] at h

end FairDivision.Cake.PrefixLaws
