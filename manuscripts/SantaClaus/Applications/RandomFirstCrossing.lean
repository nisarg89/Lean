import SantaClaus.Applications.RandomGate
import SantaClaus.Applications.RandomPacket
import SantaClaus.Hardness.Grouping

/-! Randomized SAT decision at the first-crossing rate with one-sided error. -/
noncomputable section
namespace SantaClaus

-- endpoint
-- uses: groupingEquality scanEvaluator_of_factor randomPassing randomScan
theorem randomizedQuantitative :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : SizeMode) (α : ℕ → ℝ),
    MonotoneOn α (Set.Ici 1) → (∃ d : ℕ, ∀ n : ℕ, 1 ≤ n → α n ≤ ((n : ℝ)+1)^d) →
    (LogEvaluator α ∨ UpperEvaluator α) → RandomApprox u α →
    RandomSATTime (fun n => (firstCrossing α (C * n) : ℝ)) := by
  obtain ⟨G,B,C,_,hC,hG⟩ := groupingEquality
  have grouped : Passing.Grouping G B C := by
    intro s t ht hn hpow
    have hx : (Source.sat s).x = (satSize s : ℝ) := by
      have h₂ : lg 2 = 1 := Real.logb_self_eq_one (by norm_num)
      simp only [Source.x,Source.k,Source.V,Nat.cast_one,mul_one,h₂]
    have run := (hG (.sat s) (Or.inl ⟨s,rfl⟩) t ht hn).2
    rw [hx] at run
    apply run
    change (t : ℝ)^4 ≤ _
    exact_mod_cast hpow
  have hK : 0 < scanConstant C := by unfold scanConstant; positivity
  refine ⟨48 * (scanConstant C : ℝ),by positivity,?_⟩
  intro u α hmono hp he h
  obtain ⟨g,eval,est⟩ := scanEvaluator_of_factor h.1 he
  obtain ⟨N,check,hc,prepare⟩ := randomPassing grouped hC h hmono est
  exact randomScan (M := N) (check := check) h.1 hp est hK eval hc prepare

end SantaClaus
