import SantaClaus.Algorithm.Moments

/-! Interpolating between the two choices for a single deeper coin.
In every product, at most one of the factors can depend on this coin. -/
noncomputable section
namespace SantaClaus
variable {ι : Type*}

def CoinAverage (p : ℝ) (f : ℝ → ℝ) : Prop :=
  f p = (1 - p) * f 0 + p * f 1

def PairAverage (p : ℝ) (f : ℝ → DualNumber ℝ) : Prop :=
  CoinAverage p (fun t => (f t).fst) ∧ CoinAverage p (fun t => (f t).snd)

def FixedCoin {α : Type*} (f : ℝ → α) : Prop := ∀ t, f t = f 0

variable {p : ℝ} {f g : ℝ → ℝ} {F G : ℝ → DualNumber ℝ}

theorem FixedCoin.average (h : FixedCoin f) : CoinAverage p f := by
  unfold CoinAverage
  rw [h p,h 1]
  ring

theorem CoinAverage.add (hf : CoinAverage p f) (hg : CoinAverage p g) :
    CoinAverage p (fun t => f t + g t) := by
  simp only [CoinAverage] at *
  rw [hf,hg]
  ring

theorem CoinAverage.mul (hf : CoinAverage p f) (hg : CoinAverage p g)
    (h : FixedCoin f ∨ FixedCoin g) : CoinAverage p (fun t => f t * g t) := by
  simp only [CoinAverage] at *
  rcases h with h|h
  · rw [h p,h 1,hg]
    ring
  · rw [h p,h 1,hf]
    ring

theorem CoinAverage.scale (hf : CoinAverage p f) (a : ℝ) :
    CoinAverage p (fun t => a * f t) := by
  simp only [CoinAverage] at *
  rw [hf]
  ring

theorem CoinAverage.total (S : Finset ι) (q : ι → ℝ → ℝ)
    (h : ∀ i ∈ S, CoinAverage p (q i)) :
    CoinAverage p (fun t => ∑ i ∈ S, q i t) := by
  simp only [CoinAverage] at *
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl h

theorem CoinAverage.choose (hf : CoinAverage p f) (hp : 0 ≤ p) (hq : p ≤ 1) :
    min (f 0) (f 1) ≤ f p := by
  have hl := mul_le_mul_of_nonneg_left (min_le_left (f 0) (f 1)) (sub_nonneg.mpr hq)
  have hr := mul_le_mul_of_nonneg_left (min_le_right (f 0) (f 1)) hp
  unfold CoinAverage at hf
  linarith

theorem FixedCoin.pairAverage (h : FixedCoin F) : PairAverage p F := by
  exact ⟨FixedCoin.average (fun t => congrArg TrivSqZeroExt.fst (h t)),
    FixedCoin.average (fun t => congrArg TrivSqZeroExt.snd (h t))⟩

theorem PairAverage.mul (hf : PairAverage p F) (hg : PairAverage p G)
    (h : FixedCoin F ∨ FixedCoin G) : PairAverage p (fun t => F t * G t) := by
  unfold PairAverage
  simp only [TrivSqZeroExt.fst_mul, DualNumber.snd_mul]
  rcases h with h|h
  · have h₁ : FixedCoin (fun t => (F t).fst) := fun t => congrArg TrivSqZeroExt.fst (h t)
    have h₂ : FixedCoin (fun t => (F t).snd) := fun t => congrArg TrivSqZeroExt.snd (h t)
    exact ⟨hf.1.mul hg.1 (.inl h₁), (hf.1.mul hg.2 (.inl h₁)).add
      (hf.2.mul hg.1 (.inl h₂))⟩
  · have h₁ : FixedCoin (fun t => (G t).fst) := fun t => congrArg TrivSqZeroExt.fst (h t)
    have h₂ : FixedCoin (fun t => (G t).snd) := fun t => congrArg TrivSqZeroExt.snd (h t)
    exact ⟨hf.1.mul hg.1 (.inr h₁), (hf.1.mul hg.2 (.inr h₂)).add
      (hf.2.mul hg.1 (.inr h₁))⟩

theorem PairAverage.keep (hf : PairAverage p F) (hg : CoinAverage p g)
    (h : FixedCoin F ∨ FixedCoin g) :
    PairAverage p (fun t => keepMoment (g t) (F t)) := by
  obtain ⟨h₁,h₂⟩ := hf
  change CoinAverage p (fun t => 1 + g t * ((F t).fst - 1)) ∧
    CoinAverage p (fun t => g t * (F t).snd)
  simp only [CoinAverage] at *
  rcases h with h|h
  · rw [h p,h 1,hg]
    constructor <;> ring
  · rw [h p,h 1,h₁,h₂]
    constructor <;> ring

theorem product_one_coin {R : Type*} [CommMonoid R] (P : (ℝ → R) → Prop)
    (base : ∀ f, FixedCoin f → P f)
    (mul : ∀ f g, P f → P g → FixedCoin f ∨ FixedCoin g → P (fun t => f t * g t))
    (S : Finset ι) (q : ι → ℝ → R) (h : ∀ i ∈ S, P (q i))
    (hu : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → FixedCoin (q i) ∨ FixedCoin (q j)) :
    P (fun t => ∏ i ∈ S, q i t) := by
  classical
  by_cases he : ∃ i ∈ S, ¬ FixedCoin (q i)
  · obtain ⟨i,hi,hf⟩ := he
    let a (t : ℝ) := ∏ j ∈ S.erase i, q j t
    have ha : FixedCoin a := by
      intro t
      exact Finset.prod_congr rfl fun j hj =>
        ((hu j (Finset.mem_erase.mp hj).2 i hi (Finset.mem_erase.mp hj).1).resolve_right hf) t
    have eq : (fun t => ∏ j ∈ S, q j t) = fun t => a t * q i t :=
      funext fun t => (Finset.prod_erase_mul S (fun j => q j t) hi).symm
    rw [eq]
    exact mul _ _ (base _ ha) (h i hi) (.inl ha)
  · push Not at he
    exact base _ (fun t => Finset.prod_congr rfl fun i hi => he i hi t)

end SantaClaus
