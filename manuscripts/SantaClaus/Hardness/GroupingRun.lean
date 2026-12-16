import Algorithms.SC.Sources
import SantaClaus.Gap.Output

/-! Observable construction and approximation-test guarantees. -/
noncomputable section
namespace SantaClaus

def GroupingRun (M : Machine) (C : ℕ) (s : Source) (t H : ℕ) (scale : ℝ) : Prop :=
  ∃ w, Runs M (pack [s.bits, natBits t, natBits H]) w ((2 : ℝ) ^ (C * scale)) ∧
    ((w = [] ∧ ¬s.yes) ∨ ∃ (I : Inst) (A : ℕ),
      w = pack [encode I, natBits A] ∧ Restricted I ∧ I.n ≤ I.m ∧
      1 ≤ A ∧ A ≤ I.n ∧ (∀ u, scale ≤ C * lg (sizeOfSC u I) ∧ lg (sizeOfSC u I) ≤ C * scale) ∧
      scale ≤ C * lg A * (t : ℝ) ^ s.a ∧
      (s.yes → opt I = 1) ∧ (¬s.yes → opt I < 1 / (A : ℚ)))

/-- The decision test used by each deterministic reduction. -/
-- uses:
theorem gapThreshold {P : Prop} {I : Inst} {A : ℕ} (hA : 1 ≤ A)
    (hy : P → opt I = 1) (hn : ¬ P → opt I < 1 / (A : ℚ))
    {f : ℝ} (hf : 1 ≤ f) (hg : 2*f ≤ A) (a : Alloc I)
    (ha : (opt I : ℝ) ≤ f * (score I a : ℝ)) :
    1 / (A : ℚ) ≤ score I a ↔ P := by
  constructor
  · intro h
    by_contra hnot
    have hs : score I a ≤ opt I := Finset.le_sup' (score I) (Finset.mem_univ a)
    exact (not_le_of_gt (hn hnot)) (h.trans hs)
  · intro h
    have ha' : (1 : ℝ) ≤ f * (score I a : ℝ) := by simpa [hy h] using ha
    have hs : 0 < (score I a : ℝ) := by
      by_contra! hn'
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ f) hn'))
        (zero_lt_one.trans_le ha')
    have hA' : 0 < (A : ℝ) := by positivity
    have hh : (1 : ℝ) / A ≤ (score I a : ℝ) := by
      rw [div_le_iff₀ hA', mul_comm]
      exact ha'.trans (mul_le_mul_of_nonneg_right (by linarith) hs.le)
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hh

-- uses:
theorem sizeOfSC_pos (u : SizeMode) (I : Inst) : 1 ≤ sizeOfSC u I := by
  cases u with
  | agents => exact I.hn
  | goods => exact le_max_left _ _
  | length =>
    unfold sizeOfSC bits encode
    simp [pack, frame]
    omega

/-- A successful grouped construction and a sufficiently small approximation factor
produce a testable output. The immediate empty-list rejection is retained. -/
-- uses: gapThreshold sizeOfSC_pos Runs.mono Runs.length_le
theorem groupedApproximationTest {u : SizeMode} {α : ℕ → ℝ} (hap : Approx u α) :
    ∃ (M : Machine) (D d : ℕ), ∀ {G : Machine} {C t H : ℕ} {s : Source} {scale : ℝ},
    GroupingRun G C s t H scale →
    (∀ n A : ℕ, 1 ≤ n → 1 ≤ A →
      scale ≤ C * lg n → lg n ≤ C * scale → scale ≤ C * lg A * (t : ℝ)^s.a →
      2 * α n ≤ A) →
    ∃ w, Runs G (pack [s.bits, natBits t, natBits H]) w ((2 : ℝ) ^ (C * scale)) ∧
      ((w = [] ∧ ¬s.yes) ∨ ∃ (I : Inst) (A : ℕ) (a : Alloc I),
        w = pack [encode I, natBits A] ∧ Restricted I ∧ 1 ≤ A ∧
        Runs M (encode I) (out I a) (D * ((2 : ℝ) ^ (C * scale) + 1)^d) ∧
        (1 / (A : ℚ) ≤ score I a ↔ s.yes)) := by
  obtain ⟨hf, M, D, d, hM⟩ := hap
  refine ⟨M, D, d, ?_⟩
  intro G C t H s scale hG hfactor
  obtain ⟨w, hw, he | hdata⟩ := hG
  · exact ⟨w, hw, Or.inl he⟩
  obtain ⟨I, A, rfl, hI, _, hA, _, hsize, hgap, hy, hn⟩ := hdata
  obtain ⟨w, hr, a, rfl, ha⟩ := hM ⟨I, hI⟩
  have hpos := sizeOfSC_pos u I
  have hsmall := hfactor (sizeOfSC u I) A hpos hA (hsize u).1 (hsize u).2 hgap
  refine ⟨_, hw, Or.inr ⟨I, A, a, rfl, hI, hA, hr.mono ?_,
    gapThreshold hA hy hn (hf _ hpos) hsmall a ha⟩⟩
  have hlen : (encode I).length ≤ (pack [encode I, natBits A]).length := by
    simp [pack, frame]
  have hb : ((encode I).length : ℝ) ≤ (2 : ℝ) ^ (C * scale) :=
    (Nat.cast_le.mpr hlen).trans hw.length_le
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_left hb 1) _) (by positivity)

end SantaClaus
