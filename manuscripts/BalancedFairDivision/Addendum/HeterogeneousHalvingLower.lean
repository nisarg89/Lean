import FairDivision.Query.MembershipHalving
import BalancedFairDivision.Addendum.TwoAgentProtocol
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Log

open scoped BigOperators

namespace FairDivision.BF.Addendum.HeterogeneousHalvingLower

export FairDivision.Query.MembershipHalving (card_le_twice_larger markedValue QueryProgram
  QueryProgram.run profile hits exists_consistent_run sum_hits_le_length)

theorem incompatible_output {Pair : Type*} {n m k : ℕ} (owner : Fin n → Option Pair)
    (pair : Pair) {left right : Fin n} (distinct : left ≠ right)
    (hleft : owner left = some pair) (hright : owner right = some pair)
    (A : Allocation n m) (pool : Finset (Fin m)) (large : n * k < pool.card) :
    ∃ marks ⊆ pool, marks.card = k + 1 ∧
      ∀ chosen : Pair → Finset (Fin m), chosen pair = marks → ¬ IsEFkk k (profile owner chosen) A := by
  obtain ⟨recipient, _, many⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := pool) (t := Finset.univ) (f := A) (fun item _ => Finset.mem_univ (A item))
    (by simpa using large)
  obtain ⟨marks, sub, size⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt many)
  have markedBundle : marks ⊆ bundle A recipient := by
    intro item hit
    simpa [bundle] using (Finset.mem_filter.mp (sub hit)).2
  obtain ⟨observer, owned, different⟩ :
      ∃ observer, owner observer = some pair ∧ observer ≠ recipient := by
    by_cases same : left = recipient
    · exact ⟨right, hright, fun eq => distinct (same.trans eq.symm)⟩
    · exact ⟨left, hleft, same⟩
  refine ⟨marks, sub.trans (Finset.filter_subset _ _), size, ?_⟩
  intro chosen choiceEq fair
  obtain ⟨removedOwn, removedOther, _, hremoved, comparison⟩ := fair observer recipient
  have ownZero : markedValue marks (bundle A observer \ removedOwn) = 0 := by
    unfold markedValue
    apply ite_eq_right
    rintro ⟨item, hit⟩
    obtain ⟨marked, own⟩ := Finset.mem_inter.mp hit
    have hown : A item = observer := by simpa [bundle] using (Finset.mem_sdiff.mp own).1
    have hother : A item = recipient := by simpa [bundle] using markedBundle marked
    exact different (hown.symm.trans hother)
  have otherOne : markedValue marks (bundle A recipient \ removedOther) = 1 := by
    unfold markedValue
    apply ite_eq_left
    have smaller : removedOther.card < marks.card := by have := hremoved.2; omega
    obtain ⟨item, hit⟩ := Finset.sdiff_nonempty_of_card_lt_card smaller
    obtain ⟨marked, retained⟩ := Finset.mem_sdiff.mp hit
    exact ⟨item, Finset.mem_inter.mpr ⟨marked,
      Finset.mem_sdiff.mpr ⟨markedBundle marked, retained⟩⟩⟩
  have impossible : (1 : ℝ) ≤ 0 := by
    simpa [profile, owned, choiceEq, ownZero, otherOne] using comparison
  exact (not_le_of_gt zero_lt_one) impossible

def pairedOwner {n : ℕ} (agent : Fin n) : Option (Fin (n / 2)) :=
  if valid : agent.val / 2 < n / 2 then some ⟨agent.val / 2, valid⟩ else none

private theorem pairedOwner_members {n : ℕ} (pair : Fin (n / 2)) :
    ∃ left right : Fin n, left ≠ right ∧ pairedOwner left = some pair ∧ pairedOwner right = some pair := by
  have bound := pair.isLt
  let left : Fin n := ⟨2 * pair.val, by omega⟩
  let right : Fin n := ⟨2 * pair.val + 1, by omega⟩
  have hleft : left.val / 2 = pair.val := by dsimp [left]; omega
  have hright : right.val / 2 = pair.val := by dsimp [right]; omega
  refine ⟨left, right, ?_, by simp [pairedOwner, hleft, bound], by simp [pairedOwner, hright, bound]⟩
  intro eq
  have same := congrArg Fin.val eq
  dsimp [left, right] at same
  omega

/-- One shared-OR profile forces the ceiling of `log₂(q/k)` queries to every pair. -/
theorem heterogeneous_halving_lower {n q k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) (hkq : k < q)
    (program : QueryProgram n (n * q) (Allocation n (n * q)))
    (correct : ∀ marks : Fin (n / 2) → Finset (Fin (n * q)),
      (∀ pair, (marks pair).card = k + 1) →
      IsEFkk k (profile pairedOwner marks) (program.run (profile pairedOwner marks)).1) :
    ∃ marks : Fin (n / 2) → Finset (Fin (n * q)),
      (∀ pair, (marks pair).card = k + 1) ∧
      (∀ pair, Nat.clog 2 ((q - 1) / k + 1) ≤
        hits pairedOwner pair (program.run (profile pairedOwner marks)).2) ∧
      (n / 2) * Nat.clog 2 ((q - 1) / k + 1) ≤ (program.run (profile pairedOwner marks)).2.length := by
  classical
  have hcut : 2 * k ≤ n * k := Nat.mul_le_mul_right k hn
  have huniv : k + 1 ≤ (Finset.univ : Finset (Fin (n * q))).card := by
    have bound : q ≤ n * q := Nat.le_mul_of_pos_left q (by omega)
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨final, output, trace, inv, consistent⟩ :=
    exists_consistent_run pairedOwner program hcut (fun _ => Finset.univ) (fun _ => huniv)
  let base (pair : Fin (n / 2)) := (Finset.exists_subset_card_eq (inv pair).2.1).choose
  have base_ok (pair : Fin (n / 2)) : base pair ⊆ final pair ∧ (base pair).card = k + 1 :=
    (Finset.exists_subset_card_eq (inv pair).2.1).choose_spec
  have each (pair : Fin (n / 2)) : Nat.clog 2 ((q - 1) / k + 1) ≤ hits pairedOwner pair trace := by
    by_contra! short
    have powLt := (Nat.lt_clog_iff_pow_lt (by decide : 1 < (2 : ℕ))).mp short
    have scaled : 2 ^ hits pairedOwner pair trace * k ≤ q - 1 :=
      (Nat.le_div_iff_mul_le hk).mp (by omega)
    have strict : 2 ^ hits pairedOwner pair trace * (n * k) < n * q := by
      have below : 2 ^ hits pairedOwner pair trace * k < q := by omega
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        Nat.mul_lt_mul_of_pos_left below (show 0 < n by omega)
    have large : n * k < (final pair).card := by
      by_contra! small
      have bound := (inv pair).2.2
      simp only [Finset.card_univ, Fintype.card_fin, max_eq_left small] at bound
      exact (not_le_of_gt strict) bound
    obtain ⟨left, right, distinct, hleft, hright⟩ := pairedOwner_members pair
    obtain ⟨selected, contained, size, conflict⟩ :=
      incompatible_output pairedOwner pair distinct hleft hright output (final pair) large
    let marks := Function.update base pair selected
    have marks_ok (other : Fin (n / 2)) : marks other ⊆ final other ∧ (marks other).card = k + 1 := by
      by_cases eq : other = pair
      · subst other; simpa [marks] using And.intro contained size
      · simpa [marks, eq] using base_ok other
    have fair := correct marks (fun other => (marks_ok other).2)
    rw [consistent marks marks_ok] at fair
    exact conflict marks (by simp [marks]) fair
  refine ⟨base, fun pair => (base_ok pair).2, ?_, ?_⟩
  · rw [consistent base base_ok]
    exact each
  · rw [consistent base base_ok]
    have total : (∑ _pair : Fin (n / 2), Nat.clog 2 ((q - 1) / k + 1)) ≤
        ∑ pair : Fin (n / 2), hits pairedOwner pair trace := Finset.sum_le_sum (fun pair _ => each pair)
    simpa [nsmul_eq_mul] using total.trans (sum_hits_le_length pairedOwner trace)

end FairDivision.BF.Addendum.HeterogeneousHalvingLower
