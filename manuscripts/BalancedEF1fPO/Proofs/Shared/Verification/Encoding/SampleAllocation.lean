import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalFaceLP
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.FractionalDual

/-! The rational LP for EF and complementary slackness at a sampled signed price pattern. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval
open Lax109476.LinearProgram

def sampleRowTest {n m : ℕ} (v : Fin n → Fin m → ℚ) (w ξ : Fin n → ℚ) (r : QuotaRow n m) : Prop :=
  match r with
    | .inl (i,g) => ∃ j, w i*v i g-ξ i < w j*v j g-ξ j
    | .inr (.inl _) => False
    | .inr (.inr (.inl i)) => 0<ξ i
    | .inr (.inr (.inr i)) => ξ i<0

def sampleMask {n m : ℕ} (v : Fin n → Fin m → ℚ) (w ξ : Fin n → ℚ) : Finset (QuotaRow n m) := by
  letI : DecidablePred (sampleRowTest v w ξ) := fun r => by
    rcases r with ⟨i,g⟩ | ((g | g) | (i | i)) <;> dsimp [sampleRowTest] <;> infer_instance
  exact Finset.univ.filter (sampleRowTest v w ξ)

private theorem mem_sampleMask {n m : ℕ} (v : Fin n → Fin m → ℚ) (w ξ : Fin n → ℚ) (r : QuotaRow n m) : r∈sampleMask v w ξ ↔ sampleRowTest v w ξ r := by
  simp [sampleMask]

theorem sampleMask_tight {n m : ℕ} (lo hi : ℚ) (v : Fin n → Fin m → ℚ) (w ξ : Fin n → ℚ)
    (x : Fin n → Fin m → ℝ) (hx : FractionalFeasible lo hi x) :
    (∀ r∈sampleMask v w ξ,quotaRow r x = quotaRhs (lo:ℝ) (hi:ℝ) r) ↔
    FaceSupport lo hi (toReal v) x (fun i => (w i:ℝ)) (fun i => (ξ i:ℝ)) := by
  classical
  have rowE (i : Fin n) (g : Fin m) : quotaRow (.inl (i,g)) x = -(x i g) := rfl
  have rowU (i : Fin n) : quotaRow (.inr (.inr (.inl i))) x = ∑ g,x i g := by simp [quotaRow,entryForm]
  have rowL (i : Fin n) : quotaRow (.inr (.inr (.inr i))) x = -(∑ g,x i g) := by simp [quotaRow,entryForm]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro i g hp j
      by_contra! hgt
      have hg : w i*v i g-ξ i < w j*v j g-ξ j := by
        change (w i:ℝ)*(v i g:ℝ)-(ξ i:ℝ)<(w j:ℝ)*(v j g:ℝ)-(ξ j:ℝ) at hgt
        exact_mod_cast hgt
      have hm : Sum.inl (i,g) ∈ sampleMask v w ξ := by simpa [sampleMask,sampleRowTest] using (show ∃ j,w i*v i g-ξ i < w j*v j g-ξ j from ⟨j,hg⟩)
      have hz := h _ hm
      rw [rowE] at hz
      change -(x i g)=0 at hz
      linarith
    · intro i hi
      have hp : 0<ξ i := by change 0 < (ξ i : ℝ) at hi; exact_mod_cast hi
      have hm : Sum.inr (.inr (.inl i)) ∈ sampleMask v w ξ := by simpa [sampleMask,sampleRowTest] using hp
      exact (rowU i).symm.trans (h _ hm)
    · intro i hi
      have hp : ξ i<0 := by change (ξ i : ℝ) < 0 at hi; exact_mod_cast hi
      have hm : Sum.inr (.inr (.inr i)) ∈ sampleMask v w ξ := by simpa [sampleMask,sampleRowTest] using hp
      have he := (rowL i).symm.trans (h _ hm)
      exact neg_injective he
  · rintro ⟨hs,hU,hL⟩ r hm
    rcases r with ⟨i,g⟩ | ((g | g) | (i | i))
    · obtain ⟨j,hj⟩ := (mem_sampleMask v w ξ _).mp hm
      rw [rowE]
      change -(x i g)=0
      apply neg_eq_zero.mpr
      apply le_antisymm _ (hx.1 i g)
      by_contra! hp
      have hu := hs i g hp j
      change (w j:ℝ)*(v j g:ℝ)-(ξ j:ℝ)≤(w i:ℝ)*(v i g:ℝ)-(ξ i:ℝ) at hu
      exact (not_le.mpr hj) (by exact_mod_cast hu)
    · exact False.elim ((mem_sampleMask v w ξ _).mp hm)
    · exact False.elim ((mem_sampleMask v w ξ _).mp hm)
    · rw [rowU]
      exact hU i (by change 0 < (ξ i : ℝ); exact_mod_cast (show 0<ξ i from (mem_sampleMask v w ξ _).mp hm))
    · rw [rowL]
      exact congrArg Neg.neg (hL i (by change (ξ i : ℝ) < 0; exact_mod_cast (show ξ i<0 from (mem_sampleMask v w ξ _).mp hm)))

theorem sample_feasible {n m : ℕ} (lo hi : ℚ) (v : Fin n → Fin m → ℚ) (w ξ : Fin n → ℚ)
    (x : Fin n → Fin m → ℝ) :
    PrimalFeasible (Lax109476.RationalCertificates.toReal (faceProgram lo hi v (sampleMask v w ξ))) (flat x) ↔
    FractionalFeasible lo hi x ∧ FaceSupport lo hi (toReal v) x (fun i => (w i:ℝ)) (fun i => (ξ i:ℝ)) ∧
      IsDivisibleEF (toReal v) x := by
  rw [faceProgram_feasible]
  exact and_congr_right (fun hx => and_congr (sampleMask_tight lo hi v w ξ x hx) Iff.rfl)

theorem sample_sound {n m : ℕ} (hn : 0<n) (lo hi : ℚ) (v : Fin n → Fin m → ℚ) (w ξ : Fin n → ℚ)
    (hw : ∀ i, 0 < w i) (x : Fin n → Fin m → ℚ)
    (hx : PrimalFeasible (Lax109476.RationalCertificates.toReal (faceProgram lo hi v (sampleMask v w ξ))) (flat (toReal x))) :
    DivisibleSolution lo hi (toReal v) (toReal x) := by
  obtain ⟨hf,hs,he⟩ := (sample_feasible lo hi v w ξ (toReal x)).1 hx
  refine ⟨hf,he,supported_paretoOptimal (supported_of_faceSupport hn lo hi (toReal v) (toReal x)
    (fun i => (w i:ℝ)) (fun i => (ξ i:ℝ)) ?_ hf hs)⟩
  intro i
  change (0:ℝ)<(w i:ℝ)
  exact_mod_cast hw i

end FairDivision.FE.MixedManna.Interval
