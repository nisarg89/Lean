import SantaClaus.Applications.RandomBuilder
import SantaClaus.Hardness.ScoreVerifier

/-! Amplify either guarantee for a restricted Santa Claus instance. -/
noncomputable section
namespace SantaClaus
open scoped ENNReal

/-- The input carries the gap, so the test need not evaluate the factor. -/
-- uses: scoreTest scoreVerifier randomTrial requestBounds HaltsBy.mono
theorem amplifyGapTest (u : SizeMode) (α : ℕ → ℝ) (h : RandomApprox u α) :
    ∃ (M : RandomMachine) (C d : ℕ), ∀ (I : Inst) (A : ℕ), Restricted I →
    2 ≤ A → A ≤ I.n → I.n ≤ I.m → α (sizeOfSC u I) ≤ (A : ℝ) / 2 →
    (opt I = 1 ∨ opt I < 1 / (A : ℚ)) →
    HaltsBy M (request I A) ((C : ℝ) * (bits I + 1 : ℝ)^d) ∧
    OneSidedSC M (request I A) (opt I = 1) := by
  obtain ⟨B,M,check,C,d,hc,hB⟩ := scoreTest scoreVerifier h
  obtain ⟨N,D,e,hN⟩ := randomTrial B M hc
  refine ⟨N,D*(C*5^d+5)^e,(d+1)*e,?_⟩
  intro I A hi ha hn hm hf hg
  have hr : ScoreReady u α (opt I = 1) (request I A) := by
    exact .inr ⟨I,A,rfl,hi,hm,by omega,hn,by linarith,id,fun hno => hg.resolve_left hno⟩
  obtain ⟨v,T,hv,ht⟩ := hB _ _ hr
  obtain ⟨hstop,hgood⟩ := hN _ _ _ _ _ hv ht
  refine ⟨hstop.mono ?_,hgood⟩
  let L : ℝ := (request I A).length
  let U : ℝ := (bits I:ℝ)+1
  have hU : 1 ≤ U := by unfold U; simp
  have hL : 0 ≤ L := by unfold L; positivity
  have hl : L + 1 ≤ 5 * U := by
    unfold L U
    exact_mod_cast (requestBounds I hn).2
  have hh : L + C * (L+1)^d + 1 ≤ ((C:ℝ)*5^d+5) * U^(d+1) := by
    calc
      _ = C * (L+1)^d + 1 * (L+1) := by ring
      _ ≤ C * (5*U)^d + 1 * (5*U) := by gcongr
      _ = C * 5^d * U^d + 5 * U := by rw [mul_pow,mul_assoc,one_mul]
      _ ≤ C * 5^d * U^(d+1) + 5 * U^(d+1) :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU (Nat.le_succ d))
          (by positivity)) (mul_le_mul_of_nonneg_left (le_self_pow₀ hU (by omega)) (by norm_num))
      _ = _ := by rw [add_mul]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh e)
    (Nat.cast_nonneg D)).trans
  unfold U
  push_cast
  rw [mul_pow,← pow_mul]
  exact le_of_eq (mul_assoc _ _ _).symm

end SantaClaus
