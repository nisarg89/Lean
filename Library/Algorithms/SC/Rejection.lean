import Algorithms.SC.Output

/-! Fair-bit rejection for uniform integers and its clocked output and runtime laws. -/
noncomputable section
namespace SantaClaus
open scoped ENNReal

def blockSize (d : ℕ) := 2 ^ Nat.clog 2 d

/-- Fair input bits decode as a little-endian integer. -/
def blockIndex (d : ℕ) : (Fin (Nat.clog 2 d) → Bool) ≃ Fin (blockSize d) :=
  (Equiv.piCongrRight fun _ => finTwoEquiv.symm).trans finFunctionFinEquiv

def rejectProb (d : ℕ) : ℝ≥0∞ := 1 - (d : ℝ≥0∞) / blockSize d

def trialHit (d k : ℕ) : ℝ≥0∞ := rejectProb d ^ k * (blockSize d : ℝ≥0∞)⁻¹

theorem blockSize_bounds {d : ℕ} (hd : 0 < d) : d ≤ blockSize d ∧ blockSize d < 2*d := by
  unfold blockSize
  refine ⟨Nat.le_pow_clog Nat.one_lt_two _, ?_⟩
  by_cases h : d = 1
  · subst d
    decide
  have h' : 1 < d := by omega
  have hs := Nat.pow_pred_clog_lt_self Nat.one_lt_two h'
  have hp := Nat.clog_pos Nat.one_lt_two h'
  calc
    _ = 2 ^ (Nat.clog 2 d).pred * 2 := by
      rw [← pow_succ, Nat.pred_eq_sub_one, Nat.sub_add_cancel hp]
    _ < 2 * d := by omega

theorem fairBlockIndex (d : ℕ) (i : Fin (blockSize d)) :
    (∑ b : Fin (Nat.clog 2 d) → Bool,
      if blockIndex d b = i then (1 : ℝ≥0∞) else 0) / (2 : ℝ≥0∞) ^ (Nat.clog 2 d) =
    (blockSize d : ℝ≥0∞)⁻¹ := by
  rw [Equiv.sum_comp (blockIndex d) (fun j => if j = i then (1 : ℝ≥0∞) else 0)]
  rw [Finset.sum_ite_eq' _ i (fun _ => (1 : ℝ≥0∞))]
  simp only [Finset.mem_univ, ↓reduceIte]
  simp [blockSize]

theorem fairBlockRejection (d : ℕ) :
    (∑ b : Fin (Nat.clog 2 d) → Bool,
      if d ≤ (blockIndex d b).val then (1 : ℝ≥0∞) else 0) / (2 : ℝ≥0∞) ^ (Nat.clog 2 d) =
    rejectProb d := by
  let q := blockSize d
  have hq : d ≤ q := Nat.le_pow_clog Nat.one_lt_two _
  have hqp : 0 < q := by unfold q blockSize; positivity
  have hcard : (Finset.univ.filter fun j : Fin q => j.val < d).card = d := by
    rcases lt_or_eq_of_le hq with h|h
    · have eq : (Finset.univ.filter fun j : Fin q => j.val < d) = Finset.Iio (⟨d,h⟩ : Fin q) := by
        ext j
        simp [Fin.lt_def]
      rw [eq, Fin.card_Iio]
    · rw [h]
      simp
  have hcard' : (Finset.univ.filter fun j : Fin q => d ≤ j.val).card = q - d := by
    have eq : (Finset.univ.filter fun j : Fin q => d ≤ j.val) =
        Finset.univ \ (Finset.univ.filter fun j : Fin q => j.val < d) := by
      ext j
      simp
    rw [eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard]
    simp
  have hne : (q : ℝ≥0∞) ≠ 0 := by positivity
  rw [Equiv.sum_comp (blockIndex d) (fun j => if d ≤ j.val then (1 : ℝ≥0∞) else 0),
    Finset.sum_boole, hcard']
  have hc : ((q-d : ℕ) : ℝ≥0∞) = (q : ℝ≥0∞) - d := by
    rw [← ENNReal.add_right_inj (ENNReal.natCast_ne_top d)]
    have hl : (d : ℝ≥0∞) ≤ q := by exact_mod_cast hq
    simp only [add_tsub_cancel_of_le hl, ← Nat.cast_add,
      Nat.add_sub_of_le hq]
  rw [hc]
  have hcast : (2 : ℝ≥0∞) ^ Nat.clog 2 d = (q : ℝ≥0∞) := by simp [q, blockSize]
  rw [hcast, ENNReal.sub_div (fun _ _ => hne), ENNReal.div_self hne (ENNReal.natCast_ne_top _)]
  rfl

-- uses: blockSize_bounds
theorem trialMean {d : ℕ} (hd : 0 < d) :
    (∑' k : ℕ, rejectProb d ^ k) = (blockSize d : ℝ≥0∞) / d ∧
    (∑' k : ℕ, rejectProb d ^ k) < 2 := by
  obtain ⟨hle, hlt⟩ := blockSize_bounds hd
  have hp := lt_of_lt_of_le hd hle
  have hne : (blockSize d : ℝ≥0∞) ≠ 0 := by positivity
  have hdne : (d : ℝ≥0∞) ≠ 0 := by positivity
  have ha : (d : ℝ≥0∞) / blockSize d ≤ 1 :=
    (ENNReal.div_le_iff hne (ENNReal.natCast_ne_top _)).2 (by rw [one_mul]; exact_mod_cast hle)
  rw [ENNReal.tsum_geometric, rejectProb, ENNReal.sub_sub_cancel ENNReal.one_ne_top ha,
    ENNReal.inv_div (.inr (ENNReal.natCast_ne_top _)) (.inl hne)]
  refine ⟨rfl, (ENNReal.div_lt_iff (.inl hdne) (.inl (ENNReal.natCast_ne_top _))).2 ?_⟩
  exact_mod_cast hlt

-- uses: trialMean
theorem uniformRejection {d : ℕ} (hd : 0 < d) :
    (∑' k : ℕ, trialHit d k) = (d : ℝ≥0∞)⁻¹ := by
  have hp : 0 < blockSize d := by unfold blockSize; positivity
  unfold trialHit
  rw [ENNReal.tsum_mul_right, (trialMean hd).1, ENNReal.div_eq_inv_mul, mul_assoc,
    ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _), mul_one]

/-- Any real machine meeting the finite block bounds inherits this expected-time bound.
The time charged per block includes the cost of the comparison and output. -/
-- uses: trialMean
theorem meanTime_rejection {d T : ℕ} (hd : 0 < d) (hT : 0 < T) (M : RandomMachine)
    (w : Word) (h : ∀ k, ∀ r : Fin T,
      coinMass M w (T*k + r.val) (fun c => c.state ≠ none) ≤ rejectProb d ^ k) :
    MeanTime M w < 2 * (T : ℝ≥0∞) := by
  let _ : NeZero T := ⟨hT.ne'⟩
  let cost := fun t => coinMass M w t (fun c => c.state ≠ none)
  change ∑' t : ℕ, cost t < _
  rw [← (Nat.divModEquiv T).symm.tsum_eq cost]
  simp_rw [Nat.divModEquiv_symm_apply]
  rw [ENNReal.tsum_prod (f := fun k (r : Fin T) => cost (k*T + r.val))]
  have hblock (k : ℕ) : (∑' r : Fin T, cost (k*T + r.val)) ≤ rejectProb d ^ k * (T : ℝ≥0∞) := by
    rw [Nat.mul_comm k T]
    refine (ENNReal.tsum_le_tsum (h k)).trans ?_
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  refine (ENNReal.tsum_le_tsum hblock).trans_lt ?_
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_lt_mul_left (by positivity) (ENNReal.natCast_ne_top _) (trialMean hd).2

/-- The exact output law follows from the finite deadlines for a single accepted index. -/
-- uses: outputBy_mono uniformRejection
theorem mass_rejection {d T : ℕ} (hd : 0 < d) (hT : 0 < T) (M : RandomMachine)
    (w : Word) (P : Word → Prop)
    (h : ∀ k, outputBy M w P (T*k) = ∑ j ∈ Finset.range k, trialHit d j) :
    Mass M w P = (d : ℝ)⁻¹ := by
  have cofinal : (⨆ t, outputBy M w P t) = ⨆ k, outputBy M w P (T*k) := by
    refine le_antisymm (iSup_le fun t => ?_) (iSup_le fun k => le_iSup (outputBy M w P) (T*k))
    exact (outputBy_mono M w P (Nat.le_mul_of_pos_left t hT)).trans
      (le_iSup (fun k => outputBy M w P (T*k)) t)
  change (⨆ t, outputBy M w P t).toReal = _
  rw [cofinal]
  simp_rw [h]
  rw [← ENNReal.tsum_eq_iSup_nat, uniformRejection hd, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

end SantaClaus
