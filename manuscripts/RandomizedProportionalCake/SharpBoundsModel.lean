import RandomizedProportionalCake.Model
import RandomizedProportionalCake.Lower.LinearLowerBound
import FairDivision.Cake.Algorithms.OutputCompression

/-! Interpreting definitions for the revised optimal query-order statements. -/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake

open FairDivision.Cake

open scoped ENNReal

/-- A randomized protocol has an input and legal cut policy needing at least n
queries in expectation. For cake the lower benchmark also allows partial output. -/
def LinearLower (kind : Kind) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : Protocol n, LinearLowerBound.SolvesAE p kind →
    ∃ (profile : Profile n) (policy : CutPolicy n), policy.Legal profile ∧
      (n : ℝ≥0∞) ≤ p.expectedQueries profile policy

def LinearSharp (kind : Kind) : Prop := LinearUpper kind ∧ LinearLower kind

/-- The upper benchmark for a connected division is uniform over profiles
and legal policies, with the expectation over protocol draws alone. -/
def ConnectedLogUpper (kind : Kind) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∃ p : Protocol n,
    p.Solves kind (fun _ D => D.Connected) ∧
    ∀ profile policy, policy.Legal profile →
      p.expectedQueries profile policy ≤ ENNReal.ofReal (C * n * Real.log n)

def ConnectedLogLower (kind : Kind) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
    ∀ n : ℕ, n₀ ≤ n → ∀ p : Protocol n, p.Solves kind (fun _ D => D.Connected) →
      ∃ (profile : Profile n) (policy : CutPolicy n), policy.Legal profile ∧
        ENNReal.ofReal (c * n * Real.log n) ≤ p.expectedQueries profile policy

def ConnectedSharp (kind : Kind) : Prop := ConnectedLogUpper kind ∧ ConnectedLogLower kind

/-- The deterministic upper benchmark counts queries on each input, with no
averaging, and returns a complete connected proportional division. -/
def DeterministicLogUpper (kind : Kind) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∃ p : Protocol n,
    TranscriptExtension.IsDeterministic p ∧ p.Solves kind (fun _ D => D.Connected) ∧
    ∀ profile policy, policy.Legal profile →
      p.queryCost profile policy TranscriptExtension.deterministicSeed ≤
        ENNReal.ofReal (C * n * Real.log n)

/-- Exactly proportional ordinary-cake output may be partial. The burnt-cake
lower benchmark requires complete output. -/
def DeterministicLogLower (kind : Kind) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
    ∀ n : ℕ, n₀ ≤ n → ∀ p : Protocol n, OutputCompression.SolvesDeterministic p kind 1 →
      ∃ (profile : Profile n) (policy : CutPolicy n), policy.Legal profile ∧
        ENNReal.ofReal (c * n * Real.log n) ≤
          p.queryCost profile policy TranscriptExtension.deterministicSeed

def DeterministicSharp (kind : Kind) : Prop :=
  DeterministicLogUpper kind ∧ DeterministicLogLower kind

end RandomizedProportionalCake
