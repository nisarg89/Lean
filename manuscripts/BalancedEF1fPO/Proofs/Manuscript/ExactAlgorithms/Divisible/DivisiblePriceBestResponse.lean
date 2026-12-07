import FairDivision.Computation.Topology.FinitePriceBoxKakutani

/-!
# Convex price response to excess demand

For a fixed excess vector, a price vector is a best response when every
coordinate maximizes `price * excess` on `[0, cap]`. This formulation gives a
closed graph and convex values, avoiding the nonconvex clipped-image step in
the external pseudo-market proof. It is equivalent to maximizing the total
price-weighted excess because the price box is a finite product.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Coordinatewise best response to an excess-demand vector. -/
def divisiblePriceBestResponse (m : ℕ) (cap : ℝ)
    (excess : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {p | p ∈ FairDivision.Topology.finitePriceBox m cap ∧
    ∀ g, p g * excess g = max 0 (cap * excess g)}

theorem divisiblePriceBestResponse_subset_box (m : ℕ) (cap : ℝ)
    (excess : Fin m → ℝ) :
    divisiblePriceBestResponse m cap excess ⊆
      FairDivision.Topology.finitePriceBox m cap := by
  intro p hp
  exact hp.1

theorem divisiblePriceBestResponse_nonempty (m : ℕ) (cap : ℝ)
    (hcap : 0 ≤ cap) (excess : Fin m → ℝ) :
    (divisiblePriceBestResponse m cap excess).Nonempty := by
  let p : Fin m → ℝ := fun g => if 0 ≤ excess g then cap else 0
  refine ⟨p, ?_, ?_⟩
  · intro g _
    by_cases h : 0 ≤ excess g
    · simp [p, h, hcap]
    · simp [p, h, hcap]
  · intro g
    by_cases h : 0 ≤ excess g
    · have hprod : 0 ≤ cap * excess g := mul_nonneg hcap h
      simp [p, h, max_eq_right hprod]
    · have hprod : cap * excess g ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hcap (le_of_lt (lt_of_not_ge h))
      simp [p, h, max_eq_left hprod]

theorem divisiblePriceBestResponse_convex (m : ℕ) (cap : ℝ)
    (excess : Fin m → ℝ) :
    Convex ℝ (divisiblePriceBestResponse m cap excess) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact (FairDivision.Topology.finitePriceBox_convex m cap)
      hx.1 hy.1 ha hb hab
  · intro g
    have hxg := hx.2 g
    have hyg := hy.2 g
    change (a * x g + b * y g) * excess g =
      max 0 (cap * excess g)
    calc
      (a * x g + b * y g) * excess g =
          a * (x g * excess g) + b * (y g * excess g) := by ring
      _ = (a + b) * max 0 (cap * excess g) := by rw [hxg, hyg, add_mul]
      _ = max 0 (cap * excess g) := by rw [hab, one_mul]

/-- A positive excess requires the ceiling price. -/
theorem divisiblePriceBestResponse_pos {m : ℕ} {cap : ℝ}
    {excess p : Fin m → ℝ} (hcap : 0 < cap)
    (hp : p ∈ divisiblePriceBestResponse m cap excess)
    (g : Fin m) (hg : 0 < excess g) : p g = cap := by
  have h := hp.2 g
  have hprod : 0 ≤ cap * excess g := mul_nonneg hcap.le hg.le
  rw [max_eq_right hprod] at h
  exact (mul_right_cancel₀ (ne_of_gt hg)) h

/-- A negative excess requires zero price. -/
theorem divisiblePriceBestResponse_neg {m : ℕ} {cap : ℝ}
    {excess p : Fin m → ℝ} (hcap : 0 ≤ cap)
    (hp : p ∈ divisiblePriceBestResponse m cap excess)
    (g : Fin m) (hg : excess g < 0) : p g = 0 := by
  have h := hp.2 g
  have hprod : cap * excess g ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcap hg.le
  rw [max_eq_left hprod] at h
  exact (mul_eq_zero.mp h).resolve_right (ne_of_lt hg)

/-- The best-response graph is closed in excess-price product space. -/
theorem divisiblePriceBestResponse_closedGraph (m : ℕ) (cap : ℝ) :
    IsClosed {t : (Fin m → ℝ) × (Fin m → ℝ) |
      t.2 ∈ divisiblePriceBestResponse m cap t.1} := by
  have hbox : IsClosed {t : (Fin m → ℝ) × (Fin m → ℝ) |
      t.2 ∈ FairDivision.Topology.finitePriceBox m cap} := by
    have hclosed : IsClosed (FairDivision.Topology.finitePriceBox m cap) := by
      unfold FairDivision.Topology.finitePriceBox
      exact isClosed_set_pi (fun _ _ => isClosed_Icc)
    exact hclosed.preimage continuous_snd
  have heq : IsClosed {t : (Fin m → ℝ) × (Fin m → ℝ) |
      ∀ g, t.2 g * t.1 g = max 0 (cap * t.1 g)} := by
    have h : IsClosed (⋂ g : Fin m,
      {t : (Fin m → ℝ) × (Fin m → ℝ) |
        t.2 g * t.1 g = max 0 (cap * t.1 g)}) := by
      apply isClosed_iInter
      intro g
      apply isClosed_eq
      · exact ((continuous_apply g).comp continuous_snd).mul
          ((continuous_apply g).comp continuous_fst)
      · exact continuous_const.max
          (continuous_const.mul ((continuous_apply g).comp continuous_fst))
    convert h using 1 <;> ext t <;> simp
  change IsClosed ({t : (Fin m → ℝ) × (Fin m → ℝ) |
    t.2 ∈ FairDivision.Topology.finitePriceBox m cap} ∩
    {t : (Fin m → ℝ) × (Fin m → ℝ) |
      ∀ g, t.2 g * t.1 g = max 0 (cap * t.1 g)})
  exact hbox.inter heq

end FairDivision.FE
