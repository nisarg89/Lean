import SantaClaus.Hardness.ListRound
import SantaClaus.Hardness.ListNormalize

/-! The grouped packet is common to deterministic decision and the
randomized compression oracle. All powers are rounded on binary inputs. -/
noncomputable section
namespace SantaClaus.ListRequests
open RateCompiler ListScale ListNormalize RunEnvelope GroupDecision

abbrev Domain (B : ℕ) := {s : Source // Allowed s ∧ s.bounded B}
abbrev MachineFor (B : ℕ) := Builder (fun s => s.bounded B)

variable {B : ℕ} {ε : ℝ} {α : ℕ → ℝ}


-- uses: ListNormalize.nonempty ListScale.lower
theorem lower (hε : 0 < ε) (s : Domain B) : 1 ≤ expense ε s.val := by
  exact (show (1:ℝ) ≤ 2 by norm_num).trans
    (ListScale.lower hε (ListNormalize.nonempty s.property.1)).2.2

-- uses: ListNormalize.fix_fp ListNormalize.fix_eq ListNormalize.positive ListRound.select Poly.bind poly_of_fp
theorem setup (B D : ℕ) (hε : 0 < ε)
    (h₄ : PowerRounding (ε/(4+ε))) (h₆ : PowerRounding (ε/(6+ε))) :
    Poly (fun s : Domain B => s.val.bits)
      (fun s w => ∃ t, Choice ε (normal s.val) t ∧ w = RateCompiler.setup D (normal s.val) t) := by
  have pre : Poly (fun s : Domain B => s.val.bits) (fun s w => w = (normal s.val).bits) :=
    poly_of_fp fix_fp (fun s => fix_eq s.property.1)
  have sel := ListRound.select D hε h₄ h₆ (src := fun s : Domain B => normal s.val)
    (fun s => (ListNormalize.positive s.property.1).2)
    (fun s => (ListNormalize.positive s.property.1).1)
  apply pre.bind
  obtain ⟨M,C,d,h⟩ := sel
  refine ⟨M,C,d,?_⟩
  rintro ⟨⟨s,y⟩,hy⟩
  change y = (normal s.val).bits at hy
  subst y
  exact h s

-- uses: RateCompiler.prepare setup ListNormalize.positive ListNormalize.answer ListNormalize.bounded ListNormalize.cost ListScale.positive ListLengths.positive Runs.mono Poly.map
theorem requests (G : MachineFor B) (hε : 0 < ε) (he : ε ≤ 1)
    (h₄ : PowerRounding (ε/(4+ε))) (h₆ : PowerRounding (ε/(6+ε)))
    (ha : Factor α) (hf : PowerFactor α ε) :
    ∃ K : ℕ, Poly (fun s : Domain B => s.val.bits)
      (fun s => Request .agents α G.M K s.val.yes (expense ε s.val)) := by
  obtain ⟨D,K,h⟩ := prepare G hε he ha hf .agents
  refine ⟨K,(setup B D hε h₄ h₆).map ?_⟩
  rintro s _ ⟨t,ht,rfl⟩
  have hk := (ListNormalize.positive s.property.1).1
  have hv := ListLengths.positive hk
  obtain ⟨z,hz,ho⟩ := h _ (ListNormalize.bounded s.property.2) hv t ht
  rw [ListNormalize.answer s.property.2] at ho
  have hh := ListNormalize.cost hε s.property.1
  rw [ListScale.positive hk hv] at hh
  exact ⟨z,hz.mono (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))),ho⟩

-- uses: lower ListNormalize.nonempty ListScale.small
theorem length (B : ℕ) (hε : 0 < ε) (he : ε ≤ 1) :
    (scale _ (lower (B := B) hε)).Small (fun s => s.val.bits.length) := by
  exact ListScale.small (f := fun s : Domain B => s.val) hε he
    (fun s => ListNormalize.nonempty s.property.1) (fun s => s.property.2) (lower hε)

-- uses: requests length lower RunEnvelope.packet RunEnvelope.absorb Scale.Call.time Runs.mono ListScale.positive ListLengths.positive
theorem packet (G : MachineFor B) (hε : 0 < ε) (he : ε ≤ 1)
    (h₄ : PowerRounding (ε/(4+ε))) (h₆ : PowerRounding (ε/(6+ε)))
    (ha : Factor α) (hf : PowerFactor α ε) :
    ∃ (M : Machine) (C : ℕ), ∀ s : Source, s.lists → 1 ≤ s.k → s.bounded B →
      ∃ w, Runs M s.bits w ((2:ℝ)^(C*bill ε s)) ∧ Testable .agents α s.yes w := by
  obtain ⟨K,hK⟩ := requests G hε he h₄ h₆ ha hf
  obtain ⟨out,hout,ht⟩ := RunEnvelope.packet (P := fun s : Domain B => s.val.yes)
    (lower hε) (length B hε he) hK
  obtain ⟨M,C,d,hM⟩ := hout.time
  refine ⟨M,C+d,?_⟩
  intro s hs hk hb
  have h : Allowed s := by
    cases s <;> first | exact hk | exact trivial | exact hs.elim
  let x : Domain B := ⟨s,h,hb⟩
  have run := (hM x).mono (absorb (lower hε x) C d)
  rw [← ListScale.positive hk (ListLengths.positive hk)]
  exact ⟨_,run,ht x⟩

-- uses: requests length lower RunEnvelope.decide
theorem decider (G : MachineFor B) (hε : 0 < ε) (he : ε ≤ 1)
    (h₄ : PowerRounding (ε/(4+ε))) (h₆ : PowerRounding (ε/(6+ε)))
    (hv : Verifier) (ha : Approx .agents α) (hf : PowerFactor α ε) :
    ∃ (M : Machine) (C : ℕ), ∀ s : Source, Allowed s → s.bounded B →
      Decision M s.bits s.yes ((2:ℝ)^(C*expense ε s)) := by
  obtain ⟨K,hK⟩ := requests G hε he h₄ h₆ ha.1 hf
  obtain ⟨M,C,hM⟩ := RunEnvelope.decide (P := fun s : Domain B => s.val.yes)
    (lower hε) (length B hε he) hK hv ha
  exact ⟨M,C,fun s hs hb => hM ⟨s,hs,hb⟩⟩

end SantaClaus.ListRequests
