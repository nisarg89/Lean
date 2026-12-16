import SantaClaus.Hardness.BoundedPower
import SantaClaus.Hardness.ListTimes
import SantaClaus.Hardness.ListRates
import SantaClaus.Hardness.ScoreVerifier

/-! The two simultaneous list guarantees, Subset Sum and the constant-factor
specialization for a row-constrained clique. -/
noncomputable section
namespace SantaClaus
open Filter Topology
open scoped Classical

-- endpoint
-- uses: ListRates.builder ListRequests.decider ListTimes.both ListTimes.subset ListLengths.positive scoreVerifier
theorem listConsequences (α : ℕ → ℝ) (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1)
    (hr₄ : PowerRounding (ε / (4 + ε))) (hr₆ : PowerRounding (ε / (6 + ε)))
    (h : Approx .agents α) (hf : PowerFactor α ε) (B : ℕ) :
    ∃ (M : Machine) (C : ℕ),
      (∀ rs u, 0 < (Source.xor rs u).k → (Source.xor rs u).bounded B → ListBounds M (.xor rs u) ε C) ∧
      (∀ rs u, 0 < (Source.sum rs u).k → (Source.sum rs u).bounded B → ListBounds M (.sum rs u) ε C) ∧
      (∀ G : CliqueInput, 0 < G.k → ListBounds M (.clique G) ε C) ∧
      (∀ (k : ℕ) (e : Fin (k*k) → Fin (k*k) → Bool), 1 ≤ k → ListBounds M (.grid k e) ε C) ∧
      (∀ xs u, (Source.subset xs u).bounded B →
        Decision M (Source.subset xs u).bits (Source.subset xs u).yes
          ((2 : ℝ) ^ (C * ((xs.length : ℝ)+1) ^ (6 / (6 + ε))))) := by
  obtain ⟨G⟩ := ListRates.builder B
  obtain ⟨M,C,hM⟩ := ListRequests.decider G he he' hr₄ hr₆ scoreVerifier h hf
  have both (s : Source) (hs : ListNormalize.Allowed s) (hk : 1 ≤ s.k)
      (hb : s.bounded B) : ListBounds M s ε (4*C) :=
    ListTimes.both he hk (ListLengths.positive hk) (hM s hs hb)
  refine ⟨M,4*C,?_,?_,?_,?_,?_⟩
  · exact fun rs u hk => both (.xor rs u) hk hk
  · exact fun rs u hk => both (.sum rs u) hk hk
  · exact fun g hk => both (.clique g) hk hk (by simp [Source.bounded,Source.magnitudes])
  · exact fun k e hk => both (.grid k e) hk hk (by simp [Source.bounded,Source.magnitudes])
  · exact fun xs u hb => ListTimes.subset he (hM (.subset xs u) trivial hb)

-- endpoint
-- uses: listConsequences ListTimes.grid ListTimes.extend BoundedPower.round BoundedPower.factor
theorem gridConstant (α : ℕ → ℝ) (h : Approx .agents α) (hb : ∃ c, ∀ n, α n ≤ c) :
    ∃ (M : Machine) (C : ℕ), ∀ (k : ℕ) (e : Fin (k*k) → Fin (k*k) → Bool), 1 ≤ k →
      Decision M (Source.grid k e).bits (Source.grid k e).yes
        ((2 : ℝ) ^ (C * ((k : ℝ) * lg (2 * k)) ^ (6/7 : ℝ))) := by
  obtain ⟨h₄,h₆,_⟩ := BoundedPower.round
  obtain ⟨M,C,_,_,_,hg,_⟩ := listConsequences α 1 (by norm_num) le_rfl h₄ h₆ h
    (BoundedPower.factor h.1 hb) 0
  exact ⟨M,12*C,fun k e hk =>
    ListTimes.extend (hg k e hk).1 (ListTimes.grid k hk C)⟩

end SantaClaus
