import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.Model
import BalancedEF1fPO.Proofs.Shared.Verification.Sperner.SpernerNGeometric
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedFromTop
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnDirectedEOL
import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.SpernerLemmas.SpernerKuhnRainbowNearRegion
import FairDivision.Computation.Optimization.Convexity.SimplexWeights

/-! Exact Kuhn cells, uniform score comparison and normalization of degenerate quotas. -/

set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval
open CRNT.Analysis.SpernerN FairDivision.Optimization

noncomputable def latticeWeight {d N : ℕ} (hN : 0 < N) (x : Pt d N) : stdSimplex ℝ (Fin (d+1)) :=
  ⟨realize x,realize_mem_stdSimplex hN x⟩

theorem mesh_continuous_family {d : ℕ} {ι : Type*} [Fintype ι]
    (f : stdSimplex ℝ (Fin (d+1)) → ι → ℝ) (hf : ∀ i, Continuous (fun x => f x i))
    (e : ℝ) (he : 0 < e) : ∃ N : ℕ, ∃ hN : 0 < N, ∀ (c : Cell d N) (a b : Fin (d+1)) (i : ι),
    |f (latticeWeight hN (c.vertex a)) i - f (latticeWeight hN (c.vertex b)) i| < e := by
  have hu := CompactSpace.uniformContinuous_of_continuous (continuous_pi hf)
  obtain ⟨δ,hδ,hc⟩ := Metric.uniformContinuous_iff.mp hu e he
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hδ
  let N := k+1
  have hN : 0 < N := Nat.succ_pos _
  refine ⟨N,hN,fun c a b i => ?_⟩
  have hdist : dist (latticeWeight hN (c.vertex a)) (latticeWeight hN (c.vertex b)) < δ := by
    apply (cell_vertex_dist_le hN c a b).trans_lt
    simpa [N] using hk
  have hh := (dist_le_pi_dist (f (latticeWeight hN (c.vertex a)))
    (f (latticeWeight hN (c.vertex b))) i).trans_lt (hc hdist)
  exact hh

theorem exists_fully_labeled_cell {d N : ℕ} (hN : 0 < N) (C : SpernerColoring d N) :
    ∃ c : Cell d N, ∀ i, ∃ k, C.color (c.vertex k) = i := by
  classical
  cases d with
  | zero =>
    let c : Cell 0 N := ⟨fun _ => N, Equiv.refl _, by simp, by
      intro k i
      simp [voff]⟩
    exact ⟨c,fun i => ⟨0,by apply Fin.ext; omega⟩⟩
  | succ d =>
    obtain ⟨j,c,hj,hpan⟩ := (kuhnNestedColoringFromTop C).exists_top_rainbow_from_eol
      (Nat.succ_pos _) hN
    have hj' : j = Fin.last d := by apply Fin.ext; simp only [Fin.val_last]; omega
    subst j
    have hpan' : SpernerND.isPanchromatic C.color c.simplexVerts := by
      simpa [kuhnNestedColoringFromTop, kuhnNestedColorAt] using hpan
    exact ⟨c,kuhnCell_rainbow_vertex_for_color c C.color hpan'⟩

theorem shifted_weight_simplex {n : ℕ} (rho : ℝ) (hr : 0 ≤ rho) (hup : (n:ℝ)*rho ≤ 1)
    (w : stdSimplex ℝ (Fin n)) :
    simplexWeights rho w ∈ stdSimplex ℝ (Fin n) ∧ ∀ i, rho ≤ simplexWeights rho w i := by
  have hl (i : Fin n) : rho ≤ simplexWeights rho w i := by
    unfold simplexWeights
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hup) (w.2.1 i))
  refine ⟨⟨fun i => hr.trans (hl i), ?_⟩,hl⟩
  simp only [simplexWeights,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,w.2.2,mul_one]
  ring

theorem normalized_quotas {n m : ℕ} (hn : 0 < n) (lo hi : ℤ) (ha : Admissible n m lo hi) :
    ∃ (L H : ℕ), 0 < H ∧ L ≤ H ∧ Admissible n m L H ∧
      (∀ A : Allocation n m, IntegralFeasible lo hi A ↔ IntegralFeasible L H A) ∧
      (∀ x : Fin n → Fin m → ℝ, FractionalFeasible lo hi x → FractionalFeasible L H x) := by
  obtain ⟨A,hA⟩ := exists_integralFeasible hn lo hi ha
  let L := lo.toNat
  let H := max 1 hi.toNat
  have hH : 0 < H := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hhi : 0 ≤ hi := (Int.natCast_nonneg _).trans (hA ⟨0,hn⟩).2
  have hUpper (t : ℕ) (ht : (t:ℤ) ≤ hi) : t ≤ H := by
    dsimp [H]; omega
  have hLower (t : ℕ) : (lo ≤ (t:ℤ)) ↔ L ≤ t := by dsimp [L]; omega
  have hLH : L ≤ H := ((hLower _).mp (hA ⟨0,hn⟩).1).trans (hUpper _ (hA ⟨0,hn⟩).2)
  refine ⟨L,H,hH,hLH,⟨by exact_mod_cast (hLower _).mp ha.1, by exact_mod_cast hUpper _ ha.2⟩,?_,?_⟩
  · intro X
    constructor
    · intro h i
      exact ⟨by exact_mod_cast (hLower _).mp (h i).1,by exact_mod_cast hUpper _ (h i).2⟩
    · intro h i
      have ha' : L ≤ (bundle X i).card ∧ (bundle X i).card ≤ H := by exact_mod_cast h i
      refine ⟨(hLower _).mpr ha'.1,?_⟩
      by_cases hh : 0 < hi
      · dsimp [H] at ha'
        omega
      · have he : IsEmpty (Fin m) := ⟨fun g => by
          have hmem : g ∈ bundle A (A g) := by simp [bundle]
          have hp := Finset.card_pos.mpr ⟨g,hmem⟩
          have hc := (hA (A g)).2
          omega⟩
        have hb : bundle X i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun g => he.false g |>.elim)
        simpa [hb] using hhi
  · intro x hx
    refine ⟨hx.1,hx.2.1,fun i => ⟨?_,?_⟩⟩
    · by_cases h : lo ≤ 0
      · have hl : L = 0 := by dsimp [L]; omega
        simp only [hl,Nat.cast_zero]
        exact Finset.sum_nonneg fun g _ => hx.1 i g
      · have hl : (L:ℤ) = lo := by dsimp [L]; omega
        exact le_trans (by exact_mod_cast hl.le) (hx.2.2 i).1
    · have hh : hi ≤ (H:ℤ) := by dsimp [H]; omega
      exact ((hx.2.2 i).2).trans (by exact_mod_cast hh)

end FairDivision.FE.MixedManna.Interval
