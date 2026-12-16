import SantaClaus.Applications.CompressionClock
import SantaClaus.Applications.CompressionOracle
import SantaClaus.Applications.CompressionWriter

/-! Assemble the compressed list decision algorithm, charging all
preparation and every random tape to a fixed worst-case deadline. -/
noncomputable section
namespace SantaClaus.Compression
open RunEnvelope PowerControl

variable {ε : ℝ}

-- uses: clockCall attempt_fp query_fp certify_fp paddedDecision attempt_probability attempt_sound height_lower valid_iff deadline
theorem decision (he : 0 < ε) (hr₄ : PowerRounding (ε/(4+ε))) (hr₆ : PowerRounding (ε/(6+ε)))
    (ho : Oracle ε) :
    ∃ (M : RandomMachine) (C d : ℕ), ∀ s : Source, s.lists →
      HaltsBy M s.bits (((s.bits.length + 1 : ℝ)^d) *
        (2 : ℝ) ^ (C * (1 + s.x ^ ((s.a : ℝ) / (s.a + ε))))) ∧
      OneSidedSC M s.bits s.yes := by
  obtain ⟨F,K,hF,hG⟩ := ho
  obtain ⟨m,⟨B,t,ht,hB⟩,hm⟩ := clockCall he hr₄ hr₆ K
  obtain ⟨M,C,d,hM⟩ := paddedDecision (attempt_fp certify_fp query_fp hF) B
  have hs (s : Listed) :
      HaltsBy M (src s) ((C:ℝ)*((src s).length+t s+1:ℝ)^d) ∧ OneSidedSC M (src s) s.val.yes := by
    let r := read (src s)
    let b := clock K r (m s)
    have hg (hk : 1 ≤ r.k) : Ready r F b := by
      intro z hz
      obtain ⟨ha,hstop⟩ := hG z hz.1 (hk.trans_eq hz.2.1.symm) hz.2.2.2.2
      refine ⟨ha,hstop b ?_⟩
      apply le_trans (height_lower he (hm s) hz K)
      have hle : 2^height K r (m s) ≤ b := Nat.le_add_left _ _
      exact_mod_cast hle
    apply hM (src s) s.val.yes b (tape r b) (t s) (hB s)
    · intro hy
      exact attempt_probability rfl hg (Nat.le_add_right _ _) ((valid_iff s.property).mpr hy)
    · intro hn
      exact attempt_sound (fun h => hn ((valid_iff s.property).mp h))
  obtain ⟨D,hD⟩ := deadline ht (fun s => (hB s).pos.le) C d (fun s => (hs s).1)
  refine ⟨M,D,D,fun s h => ?_⟩
  exact ⟨hD ⟨s,h⟩,(hs ⟨s,h⟩).2⟩

-- uses: power_bound exact_post random_post build_oracle decision
theorem randomizedCompressionOfRounding (ε : ℝ) (hε : 0 < ε) (h1 : ε ≤ 1)
    (hr₄ : PowerRounding (ε/(4+ε))) (hr₆ : PowerRounding (ε/(6+ε)))
    (α : ℕ → ℝ) (hα : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → α n ≤ (2 : ℝ) ^ (C * lg n ^ (1 - ε)))
    (h : Approx .agents α ∨ RandomApprox .agents α) :
    ∃ (M : RandomMachine) (C d : ℕ), ∀ s : Source, s.lists →
      HaltsBy M s.bits (((s.bits.length + 1 : ℝ)^d) *
        (2 : ℝ) ^ (C * (1 + s.x ^ ((s.a : ℝ) / (s.a + ε))))) ∧
      OneSidedSC M s.bits s.yes := by
  have ha : Factor α := h.elim (fun hd => hd.1) (fun hr => hr.1)
  have hp : AfterTest α := h.elim exact_post random_post
  exact decision hε hr₄ hr₆ (build_oracle hε h1 hr₄ hr₆ ha (power_bound ha hα) hp)

end SantaClaus.Compression
