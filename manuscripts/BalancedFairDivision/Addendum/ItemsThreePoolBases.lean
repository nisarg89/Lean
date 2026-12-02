import BalancedFairDivision.Addendum.ItemsThreeBoundedIntervals
import BalancedFairDivision.Addendum.ItemsThreeModel

/-! Choose a short augmented base of each admissible pool. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreePoolBases

open ItemsThreeModel ItemsThreeBoundedIntervals PoolExchangeConnectivity

abbrev poolStock {m r : ℕ} (pool : Pool m r) : Finset ℕ :=
  pool.val.1.map Fin.valEmbedding

abbrev poolCredit {m r : ℕ} (pool : Pool m r) : Bool :=
  decide (pool.val.2 ≠ 0)

abbrev PoolBase {m r : ℕ} (pool : Pool m r) : Type :=
  {b : AugmentedBase // ValidBase (poolStock pool) (poolCredit pool) r b}

def dummyUse (dummy : Bool) : Fin 2 := if dummy then 1 else 0

@[simp] theorem dummyUse_val (dummy : Bool) : (dummyUse dummy : ℕ) = if dummy then 1 else 0 := by
  cases dummy <;> rfl

theorem dummyUse_le {m r : ℕ} (pool : Pool m r) (dummy : Bool)
    (allowed : dummy = true → poolCredit pool = true) : dummyUse dummy ≤ pool.val.2 := by
  cases d : dummy
  · exact Fin.zero_le _
  · have positive : pool.val.2 ≠ 0 := by
      have used : poolCredit pool = true := allowed (by simp [d])
      simpa [poolCredit] using used
    have nonzero : pool.val.2.val ≠ 0 := fun h => positive (Fin.ext h)
    change 1 ≤ pool.val.2.val
    omega

theorem decoded_base_valid {m r : ℕ} {pool : Pool m r} {B : AugmentedBase}
    (valid : ValidBase (poolStock pool) (poolCredit pool) r B) :
    realItems m B.real ⊆ pool.val.1 ∧ HasAtMostIntervals 2 (realItems m B.real) ∧
      dummyUse B.dummy ≤ pool.val.2 ∧ (realItems m B.real).card + (dummyUse B.dummy : ℕ) = r := by
  have projected := map_realItems_of_subset valid.inside
  refine ⟨Finset.preimage_subset valid.inside, (twoIntervals_map_val_iff _).mp ?_,
    dummyUse_le pool B.dummy valid.allowed, ?_⟩
  · rw [projected]
    exact valid.intervals
  · have card : (realItems m B.real).card = B.real.card := by
      rw [← Finset.card_map (f := Fin.valEmbedding) (s := realItems m B.real), projected]
    simpa only [card, dummyUse_val] using valid.card_eq

private theorem exists_real_base {stock : Finset ℕ} (shape : TwoIntervals stock)
    (k : ℕ) (fits : k ≤ stock.card) :
    ∃ B ⊆ stock, TwoIntervals B ∧ B.card = k := by
  induction k with
  | zero =>
      exact ⟨∅, Finset.empty_subset _, ⟨0, 0, 0, 0, by simp⟩, rfl⟩
  | succ k hyp =>
      obtain ⟨B, inside, intervals, count⟩ := hyp (Nat.le_of_succ_le fits)
      have proper : B ≠ stock := by
        intro h
        rw [h] at count
        omega
      obtain ⟨g, hg, fresh, inserted⟩ := extend_real shape intervals inside proper
      exact ⟨insert g B, Finset.insert_subset_iff.mpr ⟨hg, inside⟩, inserted,
        by rw [Finset.card_insert_of_notMem fresh, count]⟩

theorem exists_poolBase {m r : ℕ} (pool : Pool m r) : Nonempty (PoolBase pool) := by
  have stockShape : TwoIntervals (poolStock pool) :=
    (twoIntervals_map_val_iff _).mpr pool.property.1
  by_cases fits : r ≤ (poolStock pool).card
  · obtain ⟨stock, inside, shape, count⟩ := exists_real_base stockShape r fits
    refine ⟨⟨⟨stock, false⟩, inside, shape, by simp, ?_⟩⟩
    simpa using count
  · have cap : r ≤ (poolStock pool).card + (pool.val.2 : ℕ) := by
      simpa [poolStock] using pool.property.2
    have hasCredit : pool.val.2 ≠ 0 := by
      intro h
      exact fits (by simpa [h] using cap)
    refine ⟨⟨⟨poolStock pool, true⟩, Finset.Subset.rfl, stockShape, ?_, ?_⟩⟩
    · intro _
      exact decide_eq_true hasCredit
    · change (poolStock pool).card + 1 = r
      have credit := pool.val.2.isLt
      omega

noncomputable abbrev baseValues {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (B : AugmentedBase) : Fin n → ℝ :=
  fun observer => v observer (realItems m B.real)

theorem choice_of_poolBase {n m q : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (pool : Pool m (q - 1)) (base : PoolBase pool) (owner : Fin n) :
    PoolChoice v owner (baseValues v base.val) pool := by
  obtain ⟨inside, intervals, credit, size⟩ := decoded_base_valid base.property
  exact ⟨_, _, inside, credit, intervals, Or.inl ⟨size, rfl, fun _ => le_rfl⟩⟩


end FairDivision.BF.Addendum.ItemsThreePoolBases
