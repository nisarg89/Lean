import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ArrangementFaceBound

/-!
# Incremental traversal of ternary arrangement patterns

A finite face search should extend only already-feasible oldSignes. The Boolean
oracle is kept explicit: the construction and its combinatorial cost are
computable, while a later exact rational feasibility procedure must implement
and certify the oracle.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Extend retained prefixes by all three possible signs, retaining only
extensions accepted by the supplied Boolean feasibility test. -/
def ternaryPrefixScan
    (feasible : ∀ k : ℕ, (Fin k → Ordering) → Bool) :
    (k : ℕ) → Finset (Fin k → Ordering)
  | 0 => (Finset.univ : Finset (Fin 0 → Ordering)).filter
      (fun s => feasible 0 s = true)
  | k + 1 =>
      (ternaryPrefixScan feasible k).biUnion fun oldSign =>
        ((Finset.univ : Finset Ordering).filter fun sign =>
          feasible (k + 1) (Fin.snoc oldSign sign) = true).image
            (Fin.snoc oldSign)

/-- A retained extension has exactly a retained old prefix and passes the
new feasibility test. -/
theorem mem_ternaryPrefixScan_succ
    (feasible : ∀ k : ℕ, (Fin k → Ordering) → Bool)
    (k : ℕ) (s : Fin (k + 1) → Ordering) :
    s ∈ ternaryPrefixScan feasible (k + 1) ↔
      Fin.init s ∈ ternaryPrefixScan feasible k ∧
        feasible (k + 1) s = true := by
  constructor
  · intro hs
    obtain ⟨oldSign, holdSign, hmem⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨sign, hsign, rfl⟩ := Finset.mem_image.mp hmem
    refine ⟨?_, ?_⟩
    · simpa using holdSign
    · simpa using (Finset.mem_filter.mp hsign).2
  · intro hs
    have hdecomp :
        Fin.snoc (Fin.init s) (s (Fin.last k)) = s :=
      Fin.snoc_init_self s
    apply Finset.mem_biUnion.mpr
    refine ⟨Fin.init s, hs.1, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨s (Fin.last k), ?_, hdecomp⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [hdecomp] using hs.2

/-- When feasibility is hereditary under taking a prefix, the incremental
scan returns exactly the accepted full sign patterns. -/
theorem mem_ternaryPrefixScan_iff
    (feasible : ∀ k : ℕ, (Fin k → Ordering) → Bool)
    (holdSign : ∀ (k : ℕ) (s : Fin (k + 1) → Ordering),
      feasible (k + 1) s = true →
        feasible k (Fin.init s) = true) :
    ∀ (k : ℕ) (s : Fin k → Ordering),
      s ∈ ternaryPrefixScan feasible k ↔ feasible k s = true := by
  intro k
  induction k with
  | zero =>
      intro s
      change s ∈ (Finset.univ : Finset (Fin 0 → Ordering)).filter
        (fun t => feasible 0 t = true) ↔ feasible 0 s = true
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  | succ k ih =>
      intro s
      rw [mem_ternaryPrefixScan_succ]
      constructor
      · exact And.right
      · intro hs
        exact ⟨(ih (Fin.init s)).mpr (holdSign k s hs), hs⟩

/-- A correct feasibility oracle makes the incremental scan enumerate
precisely the real arrangement faces. This is a correctness theorem for
any future exact rational implementation of the oracle. -/
theorem ternaryPrefixScan_eq_affineSignPatterns
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : Set V) (forms : ℕ → V →ᵃ[ℝ] ℝ)
    (feasible : ∀ k : ℕ, (Fin k → Ordering) → Bool)
    (hfeasible : ∀ (k : ℕ) (s : Fin k → Ordering),
      feasible k s = true ↔
        s ∈ affineSignPatterns C (fun i : Fin k => forms i))
    (k : ℕ) :
    ternaryPrefixScan feasible k =
      affineSignPatterns C (fun i : Fin k => forms i) := by
  classical
  have holdSign : ∀ (j : ℕ) (s : Fin (j + 1) → Ordering),
      feasible (j + 1) s = true →
        feasible j (Fin.init s) = true := by
    intro j s hs
    apply (hfeasible j (Fin.init s)).2
    obtain ⟨x, hxC, hx⟩ :=
      (Finset.mem_filter.mp ((hfeasible (j + 1) s).1 hs)).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, x, hxC, ?_⟩
    intro i
    simpa [Fin.init] using hx i.castSucc
  ext s
  exact (mem_ternaryPrefixScan_iff feasible holdSign k s).trans
    (hfeasible k s)

/-- The number of Boolean feasibility tests performed by the incremental
scan through `H` forms: three extensions per retained prefix. -/
def ternaryPrefixTestCount
    (feasible : ∀ k : ℕ, (Fin k → Ordering) → Bool)
    (H : ℕ) : ℕ :=
  ∑ k ∈ Finset.range H, 3 * (ternaryPrefixScan feasible k).card

/-- Under an exact feasibility oracle, the number of tests is polynomial
in the number of forms for a fixed ambient dimension. The coefficient and
exponent are explicit; this does not yet bound the oracle's bit cost. -/
theorem ternaryPrefixTestCount_le
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V]
    (C : Set V) (hC : Convex ℝ C)
    (forms : ℕ → V →ᵃ[ℝ] ℝ)
    (feasible : ∀ k : ℕ, (Fin k → Ordering) → Bool)
    (hfeasible : ∀ (k : ℕ) (s : Fin k → Ordering),
      feasible k s = true ↔
        s ∈ affineSignPatterns C (fun i : Fin k => forms i))
    (H d : ℕ) (hdim : Module.finrank ℝ V ≤ d) :
    ternaryPrefixTestCount feasible H ≤
      H * (3 * (2 ^ d * (H + 1) ^ d)) := by
  classical
  unfold ternaryPrefixTestCount
  calc
    (∑ k ∈ Finset.range H, 3 * (ternaryPrefixScan feasible k).card) ≤
        ∑ k ∈ Finset.range H, 3 * (2 ^ d * (H + 1) ^ d) := by
      apply Finset.sum_le_sum
      intro k hk
      have hcard : (ternaryPrefixScan feasible k).card ≤
          2 ^ d * (k + 1) ^ d := by
        rw [ternaryPrefixScan_eq_affineSignPatterns C forms
          feasible hfeasible k]
        exact card_affineSignPatterns_le_pow k d C hC
          (fun i : Fin k => forms i) hdim
      have hklt : k < H := Finset.mem_range.mp hk
      have hpow : (k + 1) ^ d ≤ (H + 1) ^ d :=
        pow_le_pow_left' (by omega) d
      have hbound :
          2 ^ d * (k + 1) ^ d ≤ 2 ^ d * (H + 1) ^ d :=
        Nat.mul_le_mul_left _ hpow
      exact Nat.mul_le_mul_left 3 (hcard.trans hbound)
    _ = H * (3 * (2 ^ d * (H + 1) ^ d)) := by simp

end FairDivision.FE
