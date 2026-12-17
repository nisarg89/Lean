import SantaClaus.Algorithm.Submodular.Uniform
import SantaClaus.Algorithm.Submodular.Additive

/-! Revised Theorem 1 with deterministic value queries and exact additive simulation. -/
noncomputable section
namespace SantaClaus

namespace Submodular

private theorem factor_mono {c : Clause} (valid : c.valid) {n C C' : ℕ}
    (hn : 0 < n) (constant : C ≤ C') : c.factor C n ≤ c.factor C' n := by
  have Ccast : (C : ℝ) ≤ C' := by exact_mod_cast constant
  have hncast : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have log_nonneg : 0 ≤ lg n := Real.logb_nonneg (by norm_num) hncast
  have logTwo_nonneg : 0 ≤ lg (2 * (n : ℝ)) := by linarith [(roundsLog_bounds hn).1]
  cases c with
  | uniform b => exact mul_le_mul_of_nonneg_right Ccast (by positivity)
  | fixed ε =>
    have εpos := valid.1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Ccast (by positivity)) (by positivity)
  | quasi => exact mul_le_mul_of_nonneg_right Ccast (by positivity)

private theorem exponent_mono {c : Clause} (valid : c.valid) {n C C' : ℕ}
    (hn : 0 < n) (constant : C ≤ C') : c.exponent C n ≤ c.exponent C' n := by
  have Ccast : (C : ℝ) ≤ C' := by exact_mod_cast constant
  cases c with
  | uniform b => exact mul_le_mul_of_nonneg_right Ccast (by positivity)
  | fixed ε => exact div_le_div_of_nonneg_right Ccast valid.1.le
  | quasi =>
    have logTwo_nonneg : 0 ≤ lg (2 * (n : ℝ)) := by linarith [(roundsLog_bounds hn).1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right Ccast logTwo_nonneg)
      (zero_le_one.trans (le_max_left _ _))

private theorem bound_mono {c : Clause} (valid : c.valid) {n size C C' d d' : ℕ}
    (hn : 0 < n) (constant : C ≤ C') (degree : d ≤ d') :
    c.bound C d n size ≤ c.bound C' d' n size := by
  unfold Clause.bound
  exact mul_le_mul
    (mul_le_mul (by exact_mod_cast constant)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (exponent_mono valid hn constant))
      (by positivity) (by positivity))
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) size]) degree) (by positivity) (by positivity)

private theorem oracleGuarantee_mono {P : OracleProgram} {c : Clause} (valid : c.valid)
    {C C' d d' : ℕ} (constant : C ≤ C') (degree : d ≤ d')
    (old : c.oracleGuarantee P C d) : c.oracleGuarantee P C' d' := by
  intro I
  obtain ⟨a, q, queries, run, approximate⟩ := old I
  have score_nonneg : (0 : ℝ) ≤ smScore I a := by
    exact_mod_cast (le_smScore_iff I a 0).mpr (fun i => (I.valuation i).nonneg _)
  exact ⟨a, q, queries.trans (bound_mono valid I.hn constant degree),
    run.mono (bound_mono valid I.hn constant degree),
    approximate.trans (mul_le_mul_of_nonneg_right (factor_mono valid I.hn constant) score_nonneg)⟩

private theorem tableSimulation_mono {P : OracleProgram} {M : Machine}
    {C C' d d' : ℕ} (constant : C ≤ C') (degree : d ≤ d')
    (old : TableSimulation P M C d) : TableSimulation P M C' d' := by
  intro I c valid
  obtain ⟨a, q, queries, oracleRuns, tableRuns, approximate⟩ := old I c valid
  have score_nonneg : (0 : ℝ) ≤ score I a := by exact_mod_cast score_nonnegative I a
  exact ⟨a, q, queries.trans (bound_mono valid I.hn constant degree),
    oracleRuns.mono (bound_mono valid I.hn constant degree),
    tableRuns.mono (bound_mono valid I.hn constant degree),
    approximate.trans (mul_le_mul_of_nonneg_right (factor_mono valid I.hn constant) score_nonneg)⟩

/-- The same machines can use one coefficient and one degree for all four
clauses. -/
theorem combineClauses {P : OracleProgram} {M : Machine} {Cu du Cf df Cq dq Cs ds : ℕ}
    (uniform : Uniform P Cu du) (fixed : Fixed P Cf df)
    (quasi : Quasi P Cq dq) (simulation : TableSimulation P M Cs ds) :
    ∃ C d : ℕ, 0 < C ∧ Uniform P C d ∧ Fixed P C d ∧ Quasi P C d ∧ TableSimulation P M C d := by
  let C := Cu + Cf + Cq + Cs + 1
  let d := du + df + dq + ds
  refine ⟨C, d, by positivity, ?_, ?_, ?_, ?_⟩
  · intro b valid
    exact oracleGuarantee_mono (c := .uniform b) valid (by dsimp [C]; omega)
      (by dsimp [d]; omega) (uniform b valid)
  · intro ε εpos εle
    exact oracleGuarantee_mono (c := .fixed ε) ⟨εpos, εle⟩ (by dsimp [C]; omega)
      (by dsimp [d]; omega) (fixed ε εpos εle)
  · exact oracleGuarantee_mono (c := .quasi) trivial (by dsimp [C]; omega)
      (by dsimp [d]; omega) quasi
  · exact tableSimulation_mono (by dsimp [C]; omega) (by dsimp [d]; omega) simulation


/-- Construct the explicit-table simulation for the same supplied oracle
program and choose common resource constants. -/
theorem combineOracleCore (P : OracleProgram) (C d : ℕ)
    (core : OracleCore P C d) (fast : SingleAgentFast P C d) :
    ∃ (M : Machine) (K k : ℕ), 0 < K ∧ Uniform P K k ∧ Fixed P K k ∧
      Quasi P K k ∧ TableSimulation P M K k := by
  obtain ⟨Cu, du, _, u⟩ := oracleUniform P C d core
  obtain ⟨Cf, df, _, f⟩ := oracleFixed P C d core
  obtain ⟨Cq, dq, _, q⟩ := oracleQuasi P C d core
  let K := Cu + Cf + Cq + C + 1
  let k := du + df + dq + d
  have uniform : Uniform P K k := by
    intro b valid
    exact oracleGuarantee_mono (c := .uniform b) valid (by dsimp [K]; omega)
      (by dsimp [k]; omega) (u b valid)
  have fixed : Fixed P K k := by
    intro ε pos le
    exact oracleGuarantee_mono (c := .fixed ε) ⟨pos, le⟩ (by dsimp [K]; omega)
      (by dsimp [k]; omega) (f ε pos le)
  have quasi : Quasi P K k :=
    oracleGuarantee_mono (c := .quasi) trivial (by dsimp [K]; omega)
      (by dsimp [k]; omega) q
  have fast' : SingleAgentFast P K k := by
    intro I one suffix
    apply (fast I one suffix).mono
    have hK : (C : ℝ) ≤ K := by exact_mod_cast (show C ≤ K by dsimp [K]; omega)
    have hk : d ≤ k := by dsimp [k]; omega
    have base : (1 : ℝ) ≤ (I.m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) I.m]
    exact mul_le_mul hK (pow_le_pow_right₀ base hk) (by positivity) (by positivity)
  obtain ⟨M, Cs, ds, _, simulation⟩ := simulateTable P K k uniform fixed quasi fast'
  obtain ⟨G, e, positive, Hu, Hf, Hq, Hs⟩ := combineClauses uniform fixed quasi simulation
  exact ⟨M, G, e, positive, Hu, Hf, Hq, Hs⟩

end Submodular

-- endpoint
-- uses: Submodular.oracleAlgorithm Submodular.oracleUniform Submodular.oracleFixed Submodular.oracleQuasi Submodular.simulateTable
theorem submodularApproximation :
    ∃ (P : OracleProgram) (M : Machine) (C d : ℕ), 0 < C ∧
      Submodular.Uniform P C d ∧ Submodular.Fixed P C d ∧ Submodular.Quasi P C d ∧
      Submodular.TableSimulation P M C d := by
  obtain ⟨P,C,d,_,core,fast⟩ := Submodular.oracleAlgorithm
  obtain ⟨M,K,k,positive,uniform,fixed,quasi,table⟩ := Submodular.combineOracleCore P C d core fast
  exact ⟨P,M,K,k,positive,uniform,fixed,quasi,table⟩

end SantaClaus
