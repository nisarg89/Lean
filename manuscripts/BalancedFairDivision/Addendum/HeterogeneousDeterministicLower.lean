import BalancedFairDivision.Addendum.HeterogeneousCoverageLower
import BalancedFairDivision.Addendum.HeterogeneousHalvingLower

namespace FairDivision.BF.Addendum.HeterogeneousDeterministicLower

open HeterogeneousCoverage HeterogeneousHalvingLower

private def project {n m : ℕ} {Output : Type} :
    HeterogeneousCoverage.ValueProgram n m Output → QueryProgram n m Output
  | .done output => .done output
  | .ask agent items next => .ask agent items fun reply => project (next reply)

private theorem project_run {n m : ℕ} {Output : Type}
    (program : HeterogeneousCoverage.ValueProgram n m Output) (v : Valuation n m) :
    (project program).run v = ((program.run v).1, (program.run v).2.map Prod.fst) := by
  induction program with
  | done output => rfl
  | ask agent items next ih =>
    simp [project, QueryProgram.run, HeterogeneousCoverage.ValueProgram.run, ih]

private theorem profile_normalizedMonotone {Pair : Type*} {n m : ℕ}
    (owner : Fin n → Option Pair) (marks : Pair → Finset (Fin m)) :
    NormalizedMonotone (profile owner marks) := by
  classical
  intro agent
  cases howner : owner agent with
  | none => simp [profile, howner, Monotone]
  | some pair =>
    refine ⟨by simp [profile, howner, markedValue], ?_⟩
    intro small large hsub
    simp only [profile, howner, Option.elim_some, markedValue]
    have enlarge : (marks pair ∩ small).Nonempty → (marks pair ∩ large).Nonempty :=
      Finset.Nonempty.mono (Finset.inter_subset_inter (fun _ h => h) hsub)
    split_ifs with hsmall hlarge hlarge <;> first | exact (hlarge (enlarge hsmall)).elim | norm_num

theorem heterogeneous_deterministic_lower {n q k budget : ℕ}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hkq : k < q)
    (program : HeterogeneousCoverage.ValueProgram n (n * q) (Allocation n (n * q)))
    (correct : ∀ v, NormalizedMonotone v →
      IsBalanced (program.run v).1 ∧ IsEFkk k v (program.run v).1)
    (capped : ∀ v, NormalizedMonotone v → (program.run v).2.length ≤ budget) :
    n * (n - 1) * (q - k) + q * ((n / 2) * Nat.clog 2 ((q - 1) / k + 1)) ≤
      2 * (q * budget) := by
  have coverage := (heterogeneous_coverage_lower hn hk hkq program correct).trans
    (Nat.mul_le_mul_left q (capped (baseline q)
      (thresholdOracle_normalizedMonotone q fun _ => ∅)))
  obtain ⟨marks, _, _, cost⟩ := heterogeneous_halving_lower hn hk hkq (project program) (by
    intro marks _
    rw [project_run]
    exact (correct _ (profile_normalizedMonotone pairedOwner marks)).2)
  rw [project_run, Prod.snd, List.length_map] at cost
  have logarithmic := cost.trans (capped _ (profile_normalizedMonotone pairedOwner marks))
  simpa [two_mul] using Nat.add_le_add coverage (Nat.mul_le_mul_left q logarithmic)


end FairDivision.BF.Addendum.HeterogeneousDeterministicLower
