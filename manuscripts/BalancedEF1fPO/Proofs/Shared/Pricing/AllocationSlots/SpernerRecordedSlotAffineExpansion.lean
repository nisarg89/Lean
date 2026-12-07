import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotQueryCoefficients

/-!
# Finite affine expansion for the FE recorded-slot query matrix

The fixed-template query rows are affine functions of finitely many rational
coordinates. This generic lemma identifies their coefficients with values at
zero and coordinate basis vectors, exactly the extraction used by
`SpernerRecordedSlotQueryAugmented`. It contains no query-point or solver data.

 The remaining FE-specific step is
to prove that each recorded-slot row is finite affine.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A finite rational function is affine when it has a constant and a fixed
coefficient for each coordinate. -/
def IsFiniteRationalAffine {α : Type*} [Fintype α]
    (f : (α → ℚ) → ℚ) : Prop :=
  ∃ (c : ℚ) (a : α → ℚ),
    ∀ x : α → ℚ, f x = c + ∑ i : α, a i * x i

/-- The unit vector at one finite coordinate. -/
def finiteRationalBasis {α : Type*} [DecidableEq α]
    (j : α) : α → ℚ :=
  fun i => if i = j then 1 else 0

theorem finiteRationalAffine_const {α : Type*} [Fintype α]
    (c : ℚ) : IsFiniteRationalAffine (fun _ : α → ℚ => c) := by
  refine ⟨c, fun _ => 0, ?_⟩
  intro x
  simp

theorem finiteRationalAffine_coord {α : Type*}
    [Fintype α] [DecidableEq α] (j : α) :
    IsFiniteRationalAffine (fun x : α → ℚ => x j) := by
  refine ⟨0, (fun i => if i = j then 1 else 0), ?_⟩
  intro x
  simp

theorem finiteRationalAffine_add {α : Type*} [Fintype α]
    {f g : (α → ℚ) → ℚ}
    (hf : IsFiniteRationalAffine f)
    (hg : IsFiniteRationalAffine g) :
    IsFiniteRationalAffine (fun x => f x + g x) := by
  obtain ⟨cf, af, hf⟩ := hf
  obtain ⟨cg, ag, hg⟩ := hg
  refine ⟨cf + cg, fun i => af i + ag i, ?_⟩
  intro x
  change f x + g x = _
  rw [hf x, hg x]
  simp only [add_mul, Finset.sum_add_distrib]
  ring

theorem finiteRationalAffine_neg {α : Type*} [Fintype α]
    {f : (α → ℚ) → ℚ}
    (hf : IsFiniteRationalAffine f) :
    IsFiniteRationalAffine (fun x => -f x) := by
  obtain ⟨c, a, hf⟩ := hf
  refine ⟨-c, fun i => -a i, ?_⟩
  intro x
  change -f x = _
  rw [hf x]
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

theorem finiteRationalAffine_sub {α : Type*} [Fintype α]
    {f g : (α → ℚ) → ℚ}
    (hf : IsFiniteRationalAffine f)
    (hg : IsFiniteRationalAffine g) :
    IsFiniteRationalAffine (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using
    finiteRationalAffine_add hf (finiteRationalAffine_neg hg)

theorem finiteRationalAffine_smul {α : Type*} [Fintype α]
    (r : ℚ) {f : (α → ℚ) → ℚ}
    (hf : IsFiniteRationalAffine f) :
    IsFiniteRationalAffine (fun x => r * f x) := by
  obtain ⟨c, a, hf⟩ := hf
  refine ⟨r * c, fun i => r * a i, ?_⟩
  intro x
  change r * f x = _
  rw [hf x, mul_add, Finset.mul_sum]
  simp_rw [mul_assoc]

theorem finiteRationalAffine_sum {α β : Type*}
    [Fintype α] [DecidableEq β]
    (s : Finset β) (f : β → (α → ℚ) → ℚ)
    (hf : ∀ b ∈ s, IsFiniteRationalAffine (f b)) :
    IsFiniteRationalAffine (fun x => ∑ b ∈ s, f b x) := by
  induction s using Finset.induction_on with
  | empty =>
      simpa using (finiteRationalAffine_const (α := α) 0)
  | @insert b s hb ih =>
      have hfb : IsFiniteRationalAffine (f b) := hf b (by simp)
      have hfs : ∀ c ∈ s, IsFiniteRationalAffine (f c) := by
        intro c hc
        exact hf c (by simp [hc])
      simpa [Finset.sum_insert hb] using
        finiteRationalAffine_add hfb (ih hfs)

/-- Basis evaluation recovers every coefficient of a finite affine function.
This is the generic algebra behind the concrete augmented FE matrix. -/
theorem finiteRationalAffine_basis_expansion {α : Type*}
    [Fintype α] [DecidableEq α]
    {f : (α → ℚ) → ℚ}
    (hf : IsFiniteRationalAffine f)
    (x : α → ℚ) :
    f x = f (fun _ => 0) +
      ∑ j : α,
        (f (finiteRationalBasis j) - f (fun _ => 0)) * x j := by
  obtain ⟨c, a, h⟩ := hf
  have hzero : f (fun _ => 0) = c := by
    simpa using h (fun _ => 0)
  have hbasis (j : α) : f (finiteRationalBasis j) = c + a j := by
    simpa [finiteRationalBasis] using h (finiteRationalBasis j)
  calc
    f x = c + ∑ j : α, a j * x j := h x
    _ = f (fun _ => 0) +
        ∑ j : α,
          (f (finiteRationalBasis j) - f (fun _ => 0)) * x j := by
      simp [hzero, hbasis]

end FairDivision.FE
