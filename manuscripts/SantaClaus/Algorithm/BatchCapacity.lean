import SantaClaus.Algorithm.ExchangeBatch
import SantaClaus.Algorithm.Round

/-! The unused part of a matched good stays with its owner. At a free good
the remaining capacity suffices to retain the old small bundle fraction. -/
noncomputable section
namespace SantaClaus
open ExchangeTree Augment

variable {s : ExchangeInput} (a : ExchangeBatch s) {B : Alloc s.I} {t : ℕ}

def ExchangeBatch.raw (t : ℕ) (i : Agent s) (g : Good s) :=
  a.shift t i g + if s.M g = some i then 1 - a.used t g else 0

def ExchangeBatch.fraction (B : Alloc s.I) (t : ℕ) (i : Agent s) (g : Good s) :=
  (if i ∈ a.X ∧ 1 / loss s ≤ s.I.v i g then 0 else a.raw t i g) +
    if B g = some i then (t : ℚ) / (t + 1) else 0

theorem ExchangeBatch.load_limit (t : ℕ) (g : Good s) :
    a.used t g ≤ 1 ∧ (s.M g = none → a.used t g + t / ((t : ℚ)+1) ≤ 1) := by
  have hκ : 0 < (congestionSC s.I.n s.h : ℚ) := by exact_mod_cast congestion_pos _ _
  have ha : exchangeScale s t * (∑ i, a.extra i g) ≤ (1/2) / ((t : ℚ)+1) := by
    refine (mul_le_mul_of_nonneg_left (a.extra_load g) (exchangeScale_pos s t).le).trans ?_
    unfold exchangeScale
    apply le_of_eq
    field_simp
    ring
  have ht : (1/2 : ℚ) / ((t : ℚ)+1) ≤ 1/2 :=
    div_le_self (by norm_num) (by simp)
  rw [used]
  unfold shift
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,a.main_load]
  constructor
  · split <;> linarith
  · intro hg
    have hn : g ∉ a.P.flatMap Prod.snd := by
      intro hh
      obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hh
      obtain ⟨j,_,h⟩ := a.ends p hp
      exact (bigTrail.routed (e := some j) h).matched hm hg
    rw [ite_eq_right hn,mul_zero,zero_add]
    refine (add_le_add_left ha _).trans ?_
    rw [← add_div,div_le_iff₀ (by positivity)]
    linarith

theorem ExchangeBatch.raw_nonneg (t : ℕ) (i : Agent s) (g : Good s) :
    0 ≤ a.raw t i g := by
  exact add_nonneg (a.shift_nonneg _ _ _) (by
    split
    · exact sub_nonneg.mpr (a.load_limit t g).1
    · exact le_rfl)

theorem ExchangeBatch.fraction_valid (h : Round s B t) :
    fractionalSC s.I (a.fraction B t) := by
  constructor
  · intro i g
    unfold fraction
    exact add_nonneg (by split;exact le_rfl;exact a.raw_nonneg _ _ _) (by split <;> positivity)
  · intro g
    have hh (i : Agent s) (_ : i ∈ Finset.univ) :
        a.fraction B t i g ≤ a.raw t i g +
          if B g = some i then (t : ℚ) / (t + 1) else 0 := by
      apply add_le_add_left
      split
      · exact a.raw_nonneg _ _ _
      · exact le_rfl
    refine (Finset.sum_le_sum hh).trans ?_
    simp only [raw,Finset.sum_add_distrib]
    cases hg : s.M g with
    | none =>
      cases hb : B g with
      | none => simpa [used] using (a.load_limit t g).1
      | some i => simpa [used] using (a.load_limit t g).2 hg
    | some i =>
      have hb : B g = none := by
        cases hp : B g with
        | none => rfl
        | some j => exact (Option.some_ne_none i (hg.symm.trans (h.outside _ _ hp))).elim
      simp [hb,used]

end SantaClaus
