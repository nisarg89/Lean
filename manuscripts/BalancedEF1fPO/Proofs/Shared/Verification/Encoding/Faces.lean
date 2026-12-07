import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.Model
import FairDivision.Computation.Optimization.Convexity.LexicographicActiveRows

/-! The tight assignment inequalities preserve welfare support, including at limits. -/

set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval

abbrev QuotaRow (n m : ℕ) := (Fin n × Fin m) ⊕ ((Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin n))

noncomputable def entryForm {K : Type*} [Field K] {n m : ℕ} (i : Fin n) (g : Fin m) :
    (Fin n → Fin m → K) →ₗ[K] K :=
  (LinearMap.proj g : (Fin m → K) →ₗ[K] K).comp
    (LinearMap.proj i : (Fin n → Fin m → K) →ₗ[K] (Fin m → K))

noncomputable def quotaRow {K : Type*} [Field K] {n m : ℕ} (r : QuotaRow n m) :
    (Fin n → Fin m → K) →ₗ[K] K :=
  match r with
  | .inl (i,g) => -entryForm i g
  | .inr (.inl (.inl g)) => ∑ i, entryForm i g
  | .inr (.inl (.inr g)) => -(∑ i, entryForm i g)
  | .inr (.inr (.inl i)) => ∑ g, entryForm i g
  | .inr (.inr (.inr i)) => -(∑ g, entryForm i g)

def quotaRhs {K : Type*} [Field K] {n m : ℕ} (lo hi : K) (r : QuotaRow n m) : K :=
  match r with
  | .inl _ => 0
  | .inr (.inl (.inl _)) => 1
  | .inr (.inl (.inr _)) => -1
  | .inr (.inr (.inl _)) => hi
  | .inr (.inr (.inr _)) => -lo

theorem quotaRows_feasible {n m : ℕ} (lo hi : ℝ) (x : Fin n → Fin m → ℝ) :
    FractionalFeasible lo hi x ↔ Optimization.LexicographicActiveRows.Feasible
      (quotaRow (K := ℝ)) (quotaRhs lo hi) x := by
  classical
  have hentry (i : Fin n) (g : Fin m) : entryForm i g x = x i g := rfl
  constructor
  · rintro ⟨hpos,hcol,hrow⟩ (⟨i,g⟩ | ((g | g) | (i | i)))
    all_goals simp only [quotaRow,quotaRhs,LinearMap.neg_apply,LinearMap.sum_apply,hentry]
    · exact neg_nonpos.mpr (hpos i g)
    · exact (hcol g).le
    · exact neg_le_neg (hcol g).ge
    · exact (hrow i).2
    · exact neg_le_neg (hrow i).1
  · intro h
    refine ⟨fun i g => ?_,fun g => ?_,fun i => ⟨?_,?_⟩⟩
    · simpa [quotaRow,quotaRhs,hentry] using h (.inl (i,g))
    · have h1 := h (.inr (.inl (.inl g)))
      have h2 := h (.inr (.inl (.inr g)))
      simp only [quotaRow,quotaRhs,LinearMap.neg_apply,LinearMap.sum_apply,hentry] at h1 h2
      exact le_antisymm h1 (neg_le_neg_iff.mp h2)
    · simpa [quotaRow,quotaRhs,hentry] using h (.inr (.inr (.inr i)))
    · simpa [quotaRow,quotaRhs,hentry] using h (.inr (.inr (.inl i)))

theorem support_on_face {n m : ℕ} (lo hi : ℝ) (v x y : Fin n → Fin m → ℝ) (w : Fin n → ℝ)
    (hx : FractionalFeasible lo hi x) (hy : FractionalFeasible lo hi y)
    (hw : Supported lo hi v x w) (hface : ∀ r : QuotaRow n m,
      quotaRow r x = quotaRhs lo hi r → quotaRow r y = quotaRhs lo hi r) :
    Supported lo hi v y w := by
  refine ⟨hw.1,?_⟩
  intro z hz
  let f : (Fin n → Fin m → ℝ) →ₗ[ℝ] ℝ := ∑ i, ∑ g, (w i*v i g) • entryForm i g
  have hf (a : Fin n → Fin m → ℝ) : f a = Optimization.weightedWelfare v w a := by
    simp only [f,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,entryForm,LinearMap.comp_apply,
      LinearMap.proj_apply,Optimization.weightedWelfare,fractionalValue,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro g _
    ring
  have hd (r : QuotaRow n m) (h : quotaRow r x = quotaRhs lo hi r) : quotaRow r (z-y) ≤ 0 := by
    rw [map_sub,sub_nonpos,hface r h]
    exact (quotaRows_feasible lo hi z).1 hz r
  obtain ⟨t,ht,htfeas⟩ := Optimization.LexicographicActiveRows.exists_feasible_step
    ((quotaRows_feasible lo hi x).1 hx) hd
  have hl := hw.2 _ ((quotaRows_feasible lo hi _).2 htfeas)
  rw [←hf,←hf,map_add,map_smul,map_sub,smul_eq_mul] at hl
  rw [←hf,←hf]
  by_contra! h
  linarith only [hl,mul_pos ht (sub_pos.mpr h)]

theorem compact_supported {n m : ℕ} (lo hi : ℝ) (v : Fin n → Fin m → ℝ) :
    IsCompact {x | FractionalFeasible lo hi x ∧ ∃ w, Supported lo hi v x w} := by
  classical
  let X := Fin n → Fin m → ℝ
  let R := QuotaRow n m
  let mask (a : X) := Finset.univ.filter fun r : R => quotaRow r a = quotaRhs lo hi r
  let feasible (a : X) := FractionalFeasible lo hi a
  let realized (J : Finset R) := ∃ (a : X) (w : Fin n → ℝ),
    feasible a ∧ Supported lo hi v a w ∧ mask a = J
  let face (J : Finset R) := {a : X | realized J ∧ feasible a ∧ ∀ r ∈ J, quotaRow r a = quotaRhs lo hi r}
  have faces : {a : X | feasible a ∧ ∃ w, Supported lo hi v a w} = ⋃ J : Finset R, face J := by
    ext a
    constructor
    · rintro ⟨ha,w,hw⟩
      refine Set.mem_iUnion.mpr ⟨mask a,⟨a,w,ha,hw,rfl⟩,ha,?_⟩
      exact fun r hr => (Finset.mem_filter.mp hr).2
    · intro ha
      obtain ⟨J,⟨b,w,hb,hw,hmask⟩,hfeas,ht⟩ := Set.mem_iUnion.mp ha
      exact ⟨hfeas,w,support_on_face lo hi v b a w hb hfeas hw
        (fun r hr => ht r (by rw [←hmask]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩))⟩
  have hfeas := fractionalFeasible_isCompact n m lo hi
  have hclosed : IsClosed {a : X | feasible a ∧ ∃ w, Supported lo hi v a w} := by
    rw [faces]
    apply isClosed_iUnion_of_finite
    intro J
    have hc (r : R) : Continuous (fun a : X => quotaRow r a) := (quotaRow (K := ℝ) (n := n) (m := m) r).continuous_of_finiteDimensional
    have hJ : IsClosed {a : X | ∀ r ∈ J, quotaRow r a = quotaRhs lo hi r} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun r => isClosed_iInter fun _ => isClosed_eq (hc r) continuous_const
    exact isClosed_const.inter (hfeas.isClosed.inter hJ)
  exact hfeas.of_isClosed_subset hclosed (fun _ h => h.1)

end FairDivision.FE.MixedManna.Interval
