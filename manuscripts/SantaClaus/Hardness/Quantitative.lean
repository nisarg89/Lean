import SantaClaus.Hardness.SATPower
import SantaClaus.Hardness.SATLogProgram
import SantaClaus.Hardness.SATTimeBounds
import SantaClaus.Hardness.SATLogRates
import SantaClaus.Hardness.Sparsification
import SantaClaus.Hardness.ListResults
import SantaClaus.Hardness.Rates
import SantaClaus.Hardness.Passing
import SantaClaus.Hardness.ScoreVerifier
import SantaClaus.Hardness.Grouping

/-! Explicit SAT, Clique and list bounds. -/
noncomputable section
namespace SantaClaus
open Filter Topology
open scoped Classical

-- endpoint
-- uses: groupingEquality scoreVerifier firstCrossing_spec Passing.solve satTime_of_passing
theorem quantitativeHardness :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : SizeMode) (α : ℕ → ℝ),
    MonotoneOn α (Set.Ici 1) → (∃ d : ℕ, ∀ n : ℕ, 1 ≤ n → α n ≤ ((n : ℝ)+1)^d) →
    (LogEvaluator α ∨ UpperEvaluator α) → Approx u α →
    (∀ x : ℝ, 2 ≤ firstCrossing α x ∧ x ≤ satRate α (firstCrossing α x)) ∧
    SATTime (fun n => (firstCrossing α (C * n) : ℝ)) := by
  obtain ⟨M,B,C,_,hC,h⟩ := groupingEquality
  have hG : Passing.Grouping M B C := by
    intro s t ht hk h₄
    have hx : (Source.sat s).x = (satSize s : ℝ) := by
      have h₂ : lg 2 = 1 := Real.logb_self_eq_one (by norm_num)
      simp only [Source.x,Source.k,Source.V,Nat.cast_one,mul_one,h₂]
    have h₄' : (t : ℝ)^((Source.sat s).a+1) ≤ (Source.sat s).x := by
      rw [hx]
      change (t : ℝ)^4 ≤ _
      exact_mod_cast h₄
    have hr := (h (.sat s) (Or.inl ⟨s,rfl⟩) t ht hk).2 h₄'
    rw [hx] at hr
    exact hr
  have hK : 0 < scanConstant C := by unfold scanConstant; positivity
  refine ⟨48*(scanConstant C : ℝ),by positivity,?_⟩
  intro u α hmono hp he ha
  exact ⟨firstCrossing_spec ha.1 hp, satTime_of_passing ha.1 hp he hK
    (fun _ hg => Passing.solve hG hC scoreVerifier ha hmono hg)⟩

-- endpoint
-- uses: ListRates.builder SATPower.solve SATLogProgram.solve SATLogProgram.bases SATLogRates.logarithmic SATLogRates.polylog SATLogRates.subpower SATTimeBounds.mono SATTimeBounds.fraction BoundedPower.round BoundedPower.factor sparsificationTransfer scoreVerifier
theorem satTable (u : SizeMode) (α : ℕ → ℝ) (h : Approx u α) :
    (∀ ε : ℝ, 0 < ε → PowerRounding (1/2 + ε) →
      LogBound α (fun n => lg n / lg (lg n) ^ (3/2 + 3*(ε : ℝ))) →
      SATExp (fun n => (n : ℝ) / lg n ^ (1/2 + (ε : ℝ)))) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → PowerRounding (3 / (3 + ε)) → PowerFactor α ε →
      SATExp (fun n => (n : ℝ) ^ (3 / (3 + (ε : ℝ)))) ∧ VariableSaving) ∧
    (Polylog α → SATExp (fun n => (n : ℝ) ^ (3/4 : ℝ) * lg n ^ (1/4 : ℝ)) ∧ VariableSaving) ∧
    ((∃ C, ∀ n, α n ≤ C) → SATExp (fun n => (n : ℝ) ^ (3/4 : ℝ)) ∧ VariableSaving) := by
  obtain ⟨G⟩ := ListRates.builder 0
  have hs : ∀ s : SATInput, (Source.sat s).bounded 0 := by
    intro s
    simp [Source.bounded, Source.magnitudes]
  have pow (ε : ℝ) (hε : 0 < ε) (he : ε ≤ 1)
      (hr : PowerRounding (3/(3+ε))) (hf : PowerFactor α ε) :
      SATExp (fun n => (n:ℝ)^(3/(3+ε))) ∧ VariableSaving := by
    have ht := SATPower.solve G hs hε he hr hf scoreVerifier h
    obtain ⟨hp,hl⟩ := SATTimeBounds.fraction hε
    exact ⟨ht,sparsificationTransfer _ hp hl ht⟩
  obtain ⟨_,_,hr,hq⟩ := BoundedPower.round
  refine ⟨?_,pow,?_,?_⟩
  · intro ε he hr₁ hl
    exact SATLogProgram.solve G hs SATLogProgram.bases.1 hr₁
      (SATLogRates.logarithmic h.1 ε he hl) scoreVerifier h
  · intro hp
    have hf := SATLogProgram.solve G hs SATLogProgram.bases.2 hq
      (SATLogRates.polylog hp) scoreVerifier h
    exact ⟨hf,sparsificationTransfer (7/8) (by norm_num) (by norm_num)
      (SATTimeBounds.mono hf (fun _ => by positivity) SATLogRates.subpower)⟩
  · intro hb
    have h' := pow 1 (by norm_num) le_rfl hr (BoundedPower.factor h.1 hb)
    simpa only [show (3:ℝ)+1=4 by norm_num] using h'

end SantaClaus
