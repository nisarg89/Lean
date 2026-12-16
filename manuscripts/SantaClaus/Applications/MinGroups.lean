import SantaClaus.Hardness.GroupingCore
import SantaClaus.Applications.MakespanRatios
import SantaClaus.Applications.SteinerRatios

/-! Uniform grouped equality reductions. The machine handles a no
certificate produced before the optimization problem is emitted. -/
noncomputable section
namespace SantaClaus.MinGroup

def width (s : Source) (t : ℕ) := t ^ (if s.a = 3 then 1 else 2 : ℕ)

def Allowed (s : Source) (d t H : ℕ) : Prop :=
  EqualityMachine.Admissible s ∧ 1 ≤ t ∧ t ≤ s.k ∧ t ≤ H ∧
    24 * (s.x / t) ≤ H ∧ width s t ^ d ≤ H

def Result (R : GapSource → Word → Prop) (s : Source) (t H : ℕ) (w : Word) : Prop :=
  (w = [] ∧ ¬s.yes) ∨ ∃ x : GapSource, GapValid x ∧ x.H = H ∧ x.d = 3 ∧
    x.K ≤ width s t ∧ (gapYes x ↔ s.yes) ∧ w ≠ [] ∧ R x w

def Builder (d : ℕ) (R : GapSource → Word → Prop) : Prop :=
  ∃ (P : Machine) (C : ℕ), 0 < C ∧ ∀ (s : Source) (t H : ℕ), Allowed s d t H →
    ∃ w, Runs P (EqualityMachine.input s t H) w ((2:ℝ)^((C:ℝ)*H)) ∧ Result R s t H w

def Schedules (c : ℝ) (x : GapSource) (w : Word) : Prop :=
  ∃ (s : ScheduleInput) (A D : ℕ), w = pack [schedBits s,natBits A] ∧ SchedGap x s A D ∧
    (2:ℝ)^(c*x.H/(x.K:ℝ)^3) ≤ A

def Networks (c C : ℝ) (x : GapSource) (w : Word) : Prop :=
  ∃ (g : DSTInput) (J r Λ : ℕ), w = pack [dstBits g,natBits J,natBits r,natBits Λ] ∧
    SteinerGapOutput x g J r Λ c C

-- uses: EqualityMachine.uniform GroupingCore.time Runs.skipEmpty skipEmpty_nil
theorem group {d : ℕ} {R : GapSource → Word → Prop} {M : Machine} {C : ℝ}
    (hm : ∀ x : GapSource, GapValid x → x.d = 3 → x.K^d ≤ x.H →
      ∃ w, Runs M (gapBits x) w ((2:ℝ)^(C*x.H)) ∧
        ((w = [] ∧ ¬gapYes x) ∨ (w ≠ [] ∧ R x w))) : Builder d R := by
  obtain ⟨P,B,_,g⟩ := EqualityMachine.uniform
  obtain ⟨m,hc⟩ := exists_nat_ge C
  let L := B + m
  refine ⟨compose P (skipEmpty M),L+3,by omega,?_⟩
  intro s t H h
  obtain ⟨hs,ht,hk,htH,hb,hsize⟩ := h
  let W := (2:ℝ)^((L:ℝ)*H)
  have h₁ : 1 ≤ W := Real.one_le_rpow (by norm_num) (by positivity)
  have hB : (2:ℝ)^((B:ℝ)*H) ≤ W :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right B m) (by positivity))
  have hC : (2:ℝ)^(C*H) ≤ W :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (hc.trans (by exact_mod_cast Nat.le_add_left m B))
        (by positivity))
  have time := GroupingCore.time (L := L) (R := L+3) (scale := H) (ht.trans htH) (by simp)
  obtain ⟨w,hp,⟨rfl,no⟩|⟨x,rfl,hv,he,h₃,hw,hy⟩⟩ := g s hs t H ht hk htH hb
  · refine ⟨[],(hp.comp (skipEmpty_nil M)).mono ?_,Or.inl ⟨rfl,no⟩⟩
    simp only [List.length_nil,Nat.cast_zero]
    linarith only [hB,h₁,time]
  have hx : x.K^d ≤ x.H := by
    rw [he]
    exact (Nat.pow_le_pow_left hw d).trans hsize
  obtain ⟨z,hz,out⟩ := hm x hv h₃ hx
  have hn : gapBits x ≠ [] := by simp [gapBits,pack,frame]
  refine ⟨z,(hp.comp (hz.skipEmpty hn)).mono ?_,?_⟩
  · rw [he]
    linarith only [hp.length_le,hB,hC,h₁,time]
  · rcases out with ⟨empty,no⟩ | pair
    · exact Or.inl ⟨empty,mt hy.mpr no⟩
    · exact Or.inr ⟨x,hv,he,h₃,hw,hy,pair⟩

end SantaClaus.MinGroup
