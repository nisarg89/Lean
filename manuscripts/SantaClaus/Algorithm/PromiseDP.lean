import SantaClaus.Algorithm.PromiseArithmetic

/-! Rounded utility vectors for the small-agent branch of the XP algorithm.
The table stores lower bounds that can be met by the goods processed so far. -/
noncomputable section
namespace SantaClaus

abbrev UtilityState (I : Inst) (D : ℕ) := Fin I.n → Fin (D+1)

def demandMet (I : Inst) (D : ℕ) (s : Finset (Fin I.m)) (v : UtilityState I D) : Prop :=
  ∃ a : Alloc I, ∀ i, (v i).val ≤
    ∑ g ∈ s, roundedUnits D (if a g = some i then I.v i g else 0)

def residualDemand (I : Inst) (D : ℕ) (v : UtilityState I D) (g : Fin I.m)
    (owner : Option (Fin I.n)) : UtilityState I D :=
  fun i => ⟨(v i).val - roundedUnits D (if owner = some i then I.v i g else 0),
    lt_of_le_of_lt (Nat.sub_le _ _) (v i).isLt⟩

def gridWidth (m b : ℕ) : ℕ := 2*b*max 1 m

def demandTarget (I : Inst) (b : ℕ) : UtilityState I (gridWidth I.m b) :=
  fun _ => ⟨gridWidth I.m b - max 1 I.m, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

theorem utilityState_count (I : Inst) (D : ℕ) :
    Fintype.card (UtilityState I D) = (D+1)^I.n := by
  simp only [UtilityState, Fintype.card_fun, Fintype.card_fin]

theorem demandMet_start (I : Inst) (D : ℕ) (v : UtilityState I D) :
    demandMet I D ∅ v ↔ ∀ i, (v i).val = 0 := by
  constructor
  · rintro ⟨a, ha⟩ i
    simpa using ha i
  · exact fun h => ⟨fun _ => none, fun i => by simp [h i]⟩

theorem demandMet_step (I : Inst) (D : ℕ) (s : Finset (Fin I.m)) (g : Fin I.m)
    (hg : g ∉ s) (v : UtilityState I D) :
    demandMet I D (insert g s) v ↔
      ∃ owner, demandMet I D s (residualDemand I D v g owner) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a g, a, fun i => ?_⟩
    have hi := ha i
    rw [Finset.sum_insert hg, add_comm (roundedUnits _ _)] at hi
    exact Nat.sub_le_iff_le_add.2 hi
  · rintro ⟨owner, a, ha⟩
    refine ⟨Function.update a g owner, fun i => ?_⟩
    rw [Finset.sum_insert hg, Function.update_self, add_comm (roundedUnits _ _)]
    have he :
        (∑ j ∈ s, roundedUnits D (if Function.update a g owner j = some i then I.v i j else 0)) =
        (∑ j ∈ s, roundedUnits D (if a j = some i then I.v i j else 0)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (show j ≠ g from fun e => hg (e ▸ hj))]
    rw [he]
    exact Nat.sub_le_iff_le_add.1 (ha i)

theorem demandMet_yes (I : Inst) (b : ℕ) (h : 1 ≤ opt I) :
    demandMet I (gridWidth I.m b) Finset.univ (demandTarget I b) := by
  obtain ⟨a, _, _, ha⟩ := (Capped.optimum I).2
  refine ⟨a, fun i => Nat.sub_le_iff_le_add.mpr ?_⟩
  exact (roundedUnits_lower (D := gridWidth I.m b)
    (fun g => if a g = some i then I.v i g else 0) (h.trans (ha i))).trans
    (Nat.add_le_add_left (le_max_right _ _) _)

theorem demandMet_sound (I : Inst) (hn : 2 ≤ I.n) {b : ℕ} (hb : 0 < b)
    (h : demandMet I (gridWidth I.m b) Finset.univ (demandTarget I b)) :
    (I.n : ℝ)^(-(1 / (b : ℝ))) ≤ opt I := by
  obtain ⟨a, ha⟩ := h
  let k := max 1 I.m
  have hk : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hd : k ≤ gridWidth I.m b := by
    unfold gridWidth
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hd' : (0 : ℚ) < gridWidth I.m b := by exact_mod_cast hk.trans_le hd
  have hi (i : Fin I.n) : (1 : ℚ) - 1 / (2 * (b : ℚ)) ≤ util I a i := by
    have hu := roundedUnits_upper (D := gridWidth I.m b)
      (fun g => if a g = some i then I.v i g else 0)
      (fun g => by split <;> [exact I.nonneg i g; exact le_rfl])
    have hl : (gridWidth I.m b : ℚ) - k ≤ gridWidth I.m b * util I a i := by
      rw [← Nat.cast_sub hd]
      exact le_trans (Nat.cast_le.mpr (ha i)) hu
    apply le_of_mul_le_mul_left _ hd'
    refine le_trans ?_ hl
    change ((↑(2 * b * k) : ℚ) * _) ≤ (↑(2 * b * k) : ℚ) - k
    push_cast
    field_simp
    linarith
  have hs : (1 : ℚ) - 1 / (2 * (b : ℚ)) ≤ score I a :=
    (Finset.le_inf'_iff _ _).2 fun i _ => hi i
  have hopt : score I a ≤ opt I := Finset.le_sup' (score I) (Finset.mem_univ a)
  have hs' : (((1 : ℚ) - 1 / (2 * (b : ℚ)) : ℚ) : ℝ) ≤ (opt I : ℝ) :=
    Rat.cast_le.mpr (hs.trans hopt)
  push_cast at hs'
  exact (gap_bernoulli hn hb).trans hs'

end SantaClaus
