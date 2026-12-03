import CutEvalTradeoff.Lower.Compression
import CutEvalTradeoff.Lower.Tree
import RandomizedProportionalCake.Lower.DeterministicHardRun

/-! Replay the affine tree adversary and charge the output's relevant leaves. -/

set_option autoImplicit false

noncomputable section

namespace CutEvalTradeoff.Lower

open FairDivision.Cake FairDivision.Cake.PieceMass MeasureTheory Set
open RandomizedProportionalCake.ValueTree
open RandomizedProportionalCake.ValueTreeReplay (Ledger)
open RandomizedProportionalCake.DeterministicHardRun
open scoped ENNReal

variable {n : ℕ} {P : Parameters} {s : ℝ}

/-- The native trace is followed by the arbitrary controller, and every
completion of the partial ledger validates it. -/
structure ShiftedTrace (p : DetProtocol n) (P : Parameters) (s : ℝ) where
  ledger : Ledger P n
  history : DetHistory n
  follows : DetFollows p history
  success : SuccessfulHistory history
  compatible : ∀ C : ShiftedCompletion ledger s, TraceCompatible C.profile history
  charge : ledger.total ≤ 2 * history.length

private def restrictCompletion {L L' : Ledger P n}
    (C : ShiftedCompletion L' s) (hR : L.Refines L') : ShiftedCompletion L s :=
  { C with agrees := fun i => (hR i).agrees (C.agrees i) }

private theorem shifted_count {L L' : Ledger P n} (i : Fin n)
    (hCount : ∀ j, L'.counts j = L.counts j + if j = i then 1 else 0) :
    L'.total = L.total + 1 := by
  classical
  simp [Ledger.total, hCount, Finset.sum_add_distrib]

private theorem ShiftedTrace.append {p : DetProtocol n} (S : ShiftedTrace p P s)
    (L : Ledger P n) (hR : S.ledger.Refines L) (hC : L.total ≤ S.ledger.total + 2)
    (q : RobertsonWebb.Query (Fin n)) (r : q.Reply) (hAsk : p S.history = .inl q)
    (hSuccess : SuccessfulHistory [⟨q, r⟩])
    (hValid : ∀ C : ShiftedCompletion L s, q.Valid C.profile r) :
    ∃ S' : ShiftedTrace p P s, S'.history = ⟨q, r⟩ :: S.history := by
  refine ⟨⟨L, ⟨q, r⟩ :: S.history, .cons r S.follows hAsk, ?_, ?_, ?_⟩, rfl⟩
  · intro i a amount hmem
    rcases List.mem_cons.mp hmem with hFirst | hOld
    · exact hSuccess i a amount (List.mem_singleton.mpr hFirst)
    · exact S.success i a amount hOld
  · intro C e he
    rcases List.mem_cons.mp he with rfl | hOld
    · exact hValid C
    · exact S.compatible (restrictCompletion C hR) e hOld
  · simp only [List.length_cons]
    have := S.charge
    omega

private theorem shifted_advance {p : DetProtocol n} (S : ShiftedTrace p P s)
    (hs : ScaleAdmissible P s) (domain : NormalizedProfile n → Prop) (kind : Kind) (ε : ℝ)
    (admitted : ∀ (L : Ledger P n) (C : ShiftedCompletion L s), domain C.profile)
    (solves : DetSolves p domain kind ε (fun _ _ => True))
    (q : RobertsonWebb.Query (Fin n)) (hAsk : p S.history = .inl q) :
    ∃ S' : ShiftedTrace p P s, S'.history.length = S.history.length + 1 := by
  cases q with
  | eval i x y hxy =>
    obtain ⟨L₁, _, a, hRef₁, hCount₁, _, _, hReply₁⟩ :=
      shiftedProbe S.ledger s hs i (.prefix x)
    obtain ⟨L₂, _, b, hRef₂, hCount₂, _, _, hReply₂⟩ := shiftedProbe L₁ s hs i (.prefix y)
    have hValid (C : ShiftedCompletion L₂ s) :
        (RobertsonWebb.Query.eval i x y hxy).Valid C.profile (b.val - a.val) := by
      have ha : C.rank i x = a := hReply₁ (restrictCompletion C hRef₂)
      have hb : C.rank i y = b := hReply₂ C
      change b.val - a.val = (C.profile i).value x y
      rw [Valuation.value_coe_eq_eval]
      change b.val - a.val = (cakeProfile C.profile i).eval x y
      rw [C.eval_eq i _ _ hxy, ha, hb]
    obtain ⟨S', hS'⟩ := S.append L₂ (hRef₁.trans hRef₂)
      (by rw [shifted_count i hCount₂, shifted_count i hCount₁])
      (.eval i x y hxy) (b.val - a.val) hAsk (by
        intro j z u h
        have he := congrArg Sigma.fst (List.mem_singleton.mp h)
        cases he) hValid
    exact ⟨S', by rw [hS', List.length_cons]⟩
  | cut i x amount =>
    obtain ⟨L₁, _, a, hRef₁, hCount₁, _, _, hReply₁⟩ :=
      shiftedProbe S.ledger s hs i (.prefix x)
    obtain ⟨C₁⟩ := shiftedCompletion_exists L₁ s hs
    obtain ⟨policy, hLegal, hRun⟩ := exists_det_replay p C₁.profile S.history S.follows
      (S.compatible (restrictCompletion C₁ hRef₁)) S.success
    have hf := (solves C₁.profile (admitted L₁ C₁) policy hLegal).1 _ hRun _ _ _ hAsk
    have ha : C₁.rank i x = a := hReply₁ C₁
    have hTop : C₁.rank i 1 = 1 := (C₁.rank i).map_top
    have hUpper : amount ≤ 1 - a.val := by
      have h := hf.2
      change amount ≤ (cakeProfile C₁.profile i).eval x 1 at h
      rwa [C₁.eval_eq i x 1 le_top, ha, hTop] at h
    let target : Point := ⟨a.val + amount,
      add_nonneg a.property.1 hf.1, by linarith only [hUpper]⟩
    obtain ⟨L₂, _, y, hRef₂, hCount₂, _, _, hReply₂⟩ :=
      shiftedProbe L₁ s hs i (.inverse target)
    have hValid (C : ShiftedCompletion L₂ s) :
        (RobertsonWebb.Query.cut i x amount).Valid C.profile (some y) := by
      have hA : C.rank i x = a := hReply₁ (restrictCompletion C hRef₂)
      have hB' : (C.rank i).symm target = y := hReply₂ C
      have hB : C.rank i y = target := (C.rank i).apply_symm_apply target ▸
        (congrArg (C.rank i) hB').symm
      have hxy : x ≤ y := (C.rank i).le_iff_le.mp (by
        rw [hA, hB]
        exact le_add_of_nonneg_right hf.1)
      change x ≤ y ∧ (C.profile i).value x y = amount
      refine ⟨hxy, ?_⟩
      rw [Valuation.value_coe_eq_eval]
      change (cakeProfile C.profile i).eval x y = amount
      rw [C.eval_eq i _ _ hxy, hA, hB]
      dsimp [target]
      ring
    obtain ⟨S', hS'⟩ := S.append L₂ (hRef₁.trans hRef₂)
      (by rw [shifted_count i hCount₂, shifted_count i hCount₁])
      (.cut i x amount) (some y) hAsk (by
        intro j z u h
        have he := List.mem_singleton.mp h
        obtain ⟨hq, hr⟩ := Sigma.mk.inj_iff.mp he
        cases hq
        have heq : (none : Option Point) = some y := eq_of_heq hr
        contradiction) hValid
    exact ⟨S', by rw [hS', List.length_cons]⟩

theorem shifted_prefix (p : DetProtocol n) (P : Parameters) (s : ℝ)
    (hs : ScaleAdmissible P s) (domain : NormalizedProfile n → Prop) (kind : Kind) (ε : ℝ)
    (admitted : ∀ (L : Ledger P n) (C : ShiftedCompletion L s), domain C.profile)
    (solves : DetSolves p domain kind ε (fun _ _ => True)) (budget : ℕ) :
    ∃ S : ShiftedTrace p P s, S.history.length ≤ budget ∧
      (S.history.length = budget ∨ ∃ D : Division n, p S.history = .inr D) := by
  induction budget with
  | zero =>
    obtain ⟨L, hL⟩ := Ledger.empty P n
    refine ⟨⟨L, [], .nil, by simp [SuccessfulHistory], ?_, by simp [hL]⟩, by simp, Or.inl rfl⟩
    intro C e he
    simp at he
  | succ budget ih =>
    obtain ⟨S, hCount, hEarly | hRet⟩ := ih
    · cases hStep : p S.history with
      | inl q =>
        obtain ⟨S', hS'⟩ := shifted_advance S hs domain kind ε admitted solves q hStep
        exact ⟨S', by omega, Or.inl (by omega)⟩
      | inr D => exact ⟨S, by omega, Or.inr ⟨D, hStep⟩⟩
    · exact ⟨S, by omega, Or.inr hRet⟩

theorem packing_candidates {n : ℕ} (x : Fin n → ℝ) (a b : ℝ)
    (hLower : ∀ i, -a ≤ x i) (hSum : (∑ i, x i) = 0) :
    b * n ≤ (a + b) * ((Finset.univ.filter fun i => x i ≤ b).card : ℝ) := by
  classical
  let S := Finset.univ.filter (fun i => x i ≤ b)
  let T := Finset.univ.filter (fun i => ¬ x i ≤ b)
  have hCard : S.card + T.card = n := by
    simpa only [S, T, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun i => x i ≤ b)
  have hCardR : (S.card : ℝ) + T.card = n := by exact_mod_cast hCard
  have hSigned : (∑ i ∈ S, x i) + ∑ i ∈ T, x i = 0 :=
    (Finset.sum_filter_add_sum_filter_not _ (fun i => x i ≤ b) _).trans hSum
  have hLo : -a * (S.card : ℝ) ≤ ∑ i ∈ S, x i := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ => hLower i
  have hHi : b * (T.card : ℝ) ≤ ∑ i ∈ T, x i := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi => (lt_of_not_ge (Finset.mem_filter.mp hi).2).le
  change b * n ≤ (a + b) * (S.card : ℝ)
  rw [← hCardR]
  linarith only [hSigned, hLo, hHi]

/-- A low-base-density leaf tilts in the direction that makes proportionality
harder. The candidate length threshold makes the resulting share impossible. -/
def CandidateLength (n : ℕ) (kind : Kind) (ε a width : ℝ) : Prop :=
  match kind with
  | .cake => a * width < (1 - ε) / n
  | .burntCake => (1 + ε) / n < a * width

theorem grid_depth_ge (m k d : ℕ) (hm : 0 < m) (h : m * 4 * 3 ^ d ≤ k) :
    d ≤ hardTreeDepth (k / m) := by
  unfold hardTreeDepth
  rw [Nat.div_div_eq_div_mul]
  apply Nat.le_log_of_pow_le (by norm_num)
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < m * 4)).mpr
  simpa only [Nat.mul_comm] using h

theorem grid_log_growth (m : ℕ) (hm : 0 < m) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      c * Real.log k ≤ hardTreeDepth (k / m) := by
  let A : ℕ := m * 4
  let L := Real.log (A : ℝ) + 2 * Real.log 3
  have hA : 0 < A := by dsimp [A]; positivity
  have hAR : (1 : ℝ) < A := by
    exact_mod_cast (show 1 < A by dsimp [A]; omega)
  have hlogA := Real.log_pos hAR
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨1 / L, by positivity, 3 * A, fun k hk => ?_⟩
  let d := hardTreeDepth (k / m)
  have hd : 1 ≤ d := grid_depth_ge m k 1 hm (by
    change A * 3 ^ 1 ≤ k
    simpa [Nat.mul_comm] using hk)
  have hkpos : 0 < k := (Nat.mul_pos (by norm_num) hA).trans_le hk
  have hdeq : d = Nat.log 3 (k / A) := by
    dsimp [d, hardTreeDepth, A]
    exact congrArg (Nat.log 3) (Nat.div_div_eq_div_mul k m 4)
  have hpow : k < 3 ^ (d + 1) * A :=
    (Nat.div_lt_iff_lt_mul hA).mp (by rw [hdeq]; exact Nat.lt_pow_succ_log_self (by norm_num) _)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hpowR : (k : ℝ) ≤ (3 : ℝ) ^ (d + 1) * A := by exact_mod_cast hpow.le
  have hlog := Real.log_le_log hkR hpowR
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
  have hbound : Real.log k ≤ L * (d : ℝ) := by
    dsimp [L]
    linarith only [hlog, mul_le_mul_of_nonneg_right hdR hlogA.le,
      mul_le_mul_of_nonneg_right hdR hlog3.le]
  rw [one_div, inv_mul_eq_div]
  exact (div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hbound)

/-- The integral cutoff still has order n log n. -/
theorem hard_cutoff_growth (m C κ : ℕ) (hm : 0 < m) (hC : 0 < C) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      c * nLogN n ≤ (n * hardTreeDepth (n / m) / (192 * C * κ) : ℕ) := by
  obtain ⟨a, ha, N₀, hGrowth⟩ := grid_log_growth m hm
  let k := 192 * C * κ
  have hk : 0 < k := by dsimp [k]; positivity
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let N := max N₀ (max (2 * k) (12 * m))
  have h₂N : 2 ≤ N :=
    (show 2 ≤ 2 * k by omega).trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨a / (2 * (k : ℝ)), by positivity, N, h₂N, fun n hn => ?_⟩
  let d := hardTreeDepth (n / m)
  let q := n * d / k
  have hlevel : 1 ≤ d := grid_depth_ge m n 1 hm (by
    have hl : 12 * m ≤ n := ((le_max_right (2 * k) _).trans (le_max_right N₀ _)).trans hn
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hl)
  have hhalf : 2 * k ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hlarge : 2 * k ≤ n * d :=
    hhalf.trans (by simpa only [mul_one] using Nat.mul_le_mul_left n hlevel)
  have hFloor : n * d < (q + 1) * k :=
    (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self q)
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have hBound : (n : ℝ) * d ≤ 2 * (k : ℝ) * q := by
    have h₁ : (n : ℝ) * d < ((q : ℝ) + 1) * k := by exact_mod_cast hFloor
    have h₂ : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have h₃ := mul_le_mul_of_nonneg_right h₂ hkR.le
    linarith only [h₁, h₃]
  have hLog : a * Real.log n ≤ (d : ℝ) := hGrowth n ((le_max_left _ _).trans hn)
  have hscale : 0 < 2 * (k : ℝ) := by positivity
  change a / (2 * (k : ℝ)) * nLogN n ≤ (q : ℝ)
  unfold nLogN
  rw [show a / (2 * (k : ℝ)) * ((n : ℝ) * Real.log n) =
    ((n : ℝ) * (a * Real.log n)) / (2 * (k : ℝ)) by ring]
  apply (div_le_iff₀ hscale).mpr
  have hScaled := mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg n)
  linarith only [hBound, hScaled]

private def ExposedMidpoint {grid : ℕ} (L : Ledger P n) (i : Fin n) (g : HardLeaf grid) : Prop :=
  ∃ p : Path, (L.trees i).Exposed p ∧ hardLeafMidpoint grid g ∈ physicalCell p

private theorem ExposedMidpoint.refines {grid : ℕ} {L L' : Ledger P n} {i : Fin n}
    {g : HardLeaf grid} (h : ExposedMidpoint L i g) (hRef : L.Refines L') :
    ExposedMidpoint L' i g := by
  obtain ⟨q, hEx, hMem⟩ := h
  exact ⟨q, (hRef i).exposed hEx, hMem⟩

private theorem cover_midpoints {grid : ℕ} (L : Ledger P n) (i : Fin n)
    (leaves : Finset (HardLeaf grid)) :
    ∃ L' : Ledger P n, L.Refines L' ∧ L'.total ≤ L.total + leaves.card ∧
      ∀ g ∈ leaves, ExposedMidpoint L' i g := by
  classical
  induction leaves using Finset.induction_on generalizing L with
  | empty => exact ⟨L, Ledger.Refines.refl L, by simp, by simp⟩
  | insert g leaves hmem ih =>
    obtain ⟨A, q, _, hA, hcostA, hExp, hMid, _⟩ :=
      L.probe i (.prefix (hardLeafMidpoint grid g))
    obtain ⟨B, hB, hcostB, hDone⟩ := ih A
    refine ⟨B, hA.trans hB, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hmem]
      omega
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨q, (hB i).exposed hExp, hMid⟩
      · exact hDone j hj

private theorem cover_output_entries {grid : ℕ} (hgrid : 4 ≤ grid)
    (L : Ledger P n) (D : Division n) (candidates : Finset (Fin n))
    (hWidth : ∀ i ∈ candidates, pieceWidth D i ≤ 2 / (grid : ℝ))
    (entries : Finset (Fin D.1)) :
    ∃ L' : Ledger P n, L.Refines L' ∧ L'.total ≤ L.total + 2 * entries.card ∧
      ∀ j ∈ entries, (D.2 j).1 ∈ candidates →
        ∀ g ∈ touchedLeaves grid (D.2 j).2.1 (D.2 j).2.2.1,
          ExposedMidpoint L' (D.2 j).1 g := by
  classical
  induction entries using Finset.induction_on generalizing L with
  | empty => exact ⟨L, Ledger.Refines.refl L, by simp, by simp⟩
  | insert j entries hmem ih =>
    obtain ⟨A, hA, hcostA, hCovered⟩ := ih L
    by_cases hOwner : (D.2 j).1 ∈ candidates
    · let left := (D.2 j).2.1
      let right := (D.2 j).2.2.1
      obtain ⟨B, hB, hcostB, hDone⟩ :=
        cover_midpoints A (D.2 j).1 (touchedLeaves grid left right)
      have hspan : right.val - left.val ≤ 2 / (grid : ℝ) :=
        (entry_span_width D j).trans (hWidth (D.2 j).1 hOwner)
      have hcard := touchedLeaves_card_le_two hgrid left right hspan
      refine ⟨B, hA.trans hB, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hmem]
        omega
      · intro j' hj' hOwner' g hg
        rcases Finset.mem_insert.mp hj' with rfl | hj'
        · exact hDone g hg
        · exact (hCovered j' hj' hOwner' g hg).refines hB
    · refine ⟨A, hA, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hmem]
        omega
      · intro j' hj' hOwner' g hg
        rcases Finset.mem_insert.mp hj' with rfl | hj'
        · exact (hOwner hOwner').elim
        · exact hCovered j' hj' hOwner' g hg

private theorem low_exposure_owner (n d C κ q : ℕ) (hC : 0 < C) (hκ : 0 < κ)
    (hn : 32 * κ ≤ n) (hd : 4 * C ≤ d)
    (hq : q < n * d / (192 * C * κ)) (candidates : Finset (Fin n))
    (hmany : n ≤ κ * candidates.card) (counts : Fin n → ℕ)
    (hTotal : (∑ i, counts i) ≤ 6 * q + 2) :
    ∃ i ∈ candidates, counts i ≤ d / (16 * C) := by
  by_contra! hAll
  have hpos : 0 < 16 * C := by positivity
  have heach (i : Fin n) (hi : i ∈ candidates) : d ≤ (16 * C) * counts i :=
    (by simpa only [Nat.mul_comm] using ((Nat.div_lt_iff_lt_mul hpos).mp (hAll i hi)).le)
  have hSum : candidates.card * d ≤ (16 * C) * ∑ i, counts i := calc
    _ = ∑ _ ∈ candidates, d := by simp
    _ ≤ ∑ i ∈ candidates, (16 * C) * counts i := Finset.sum_le_sum heach
    _ ≤ ∑ i, (16 * C) * counts i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := (Finset.mul_sum ..).symm
  have hLeft : n * d ≤ (16 * C * κ) * (6 * q + 2) := calc
    _ ≤ κ * candidates.card * d := Nat.mul_le_mul_right _ hmany
    _ = κ * (candidates.card * d) := by ring
    _ ≤ κ * ((16 * C) * ∑ i, counts i) := Nat.mul_le_mul_left _ hSum
    _ = (16 * C * κ) * ∑ i, counts i := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hTotal
  have hLead : (192 * C * κ) * q < n * d := by
    have h := (Nat.le_div_iff_mul_le (by positivity : 0 < 192 * C * κ)).mp
      (Nat.succ_le_iff.mpr hq)
    have hstep := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self q)
      (by positivity : 0 < 192 * C * κ)
    simpa only [Nat.mul_comm q] using hstep.trans_le h
  have hbase : 128 * C * κ ≤ n * d := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul hn hd
  nlinarith only [hLeft, hLead, hbase]

private theorem piece_density_from_entries (D : Division n) (hD : D.Complete)
    (μ : CakeMeasure) (i : Fin n) (lo hi : ℝ)
    (hEntry : ∀ j : Fin D.1, (D.2 j).1 = i →
      lo * entryWidth D j ≤ μ.measure.real (D.2 j).2.points ∧
      μ.measure.real (D.2 j).2.points ≤ hi * entryWidth D j) :
    lo * pieceWidth D i ≤ μ.measure.real (D.piece i) ∧
      μ.measure.real (D.piece i) ≤ hi * pieceWidth D i := by
  classical
  rw [piece_mass_eq_entry_sum D hD μ i, pieceWidth_eq_entry_sum D hD i,
    Finset.mul_sum, Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro j _
  · by_cases he : (D.2 j).1 = i
    · simpa [he] using (hEntry j he).1
    · simp [he]
  · by_cases he : (D.2 j).1 = i
    · simpa [he] using (hEntry j he).2
    · simp [he]

/-- A packing of narrow agent pieces forces a legal run that reaches the
cutoff. The grid size controls leaf widths independently of the agent count. -/
theorem shifted_hard_run (p : DetProtocol n) (P : Parameters) (s : ℝ)
    (hs : ScaleAdmissible P s) (kind : Kind) (ε : ℝ)
    (hSign : match kind with | .cake => 0 ≤ s | .burntCake => s ≤ 0)
    (domain : NormalizedProfile n → Prop)
    (admitted : ∀ (L : Ledger P n) (C : ShiftedCompletion L s), domain C.profile)
    (solves : DetSolves p domain kind ε (fun _ _ => True))
    (compress : ∀ (h : DetHistory n) (D : Division n), p h = .inr D →
      DetFollows p h → SuccessfulHistory h →
      (∃ profile, domain profile ∧ TraceCompatible profile h) →
      ∃ D' : Division n, D'.Complete ∧ D'.1 ≤ 2 * h.length + 1 ∧
        ∀ profile, domain profile → TraceCompatible profile h →
          ApproxProportional ε D' kind profile)
    (grid C κ : ℕ) (hgrid : 4 ≤ grid) (hC : 0 < C) (hκ : 0 < κ)
    (hd : P.depth = hardTreeDepth grid) (hPC : P.C = C)
    (hn : 32 * κ ≤ n) (ρ : ℝ)
    (hsmall : Real.exp (1 / 16 - 15 * P.C / 32) < ρ / 4)
    (packing : ∀ profile, DensityBand (1 - |s|) (1 + |s|) profile →
      ∀ D : Division n, D.Complete → ApproxProportional ε D kind profile →
        ∃ candidates : Finset (Fin n), n ≤ κ * candidates.card ∧
          ∀ i ∈ candidates, pieceWidth D i ≤ 2 / (grid : ℝ) ∧
            CandidateLength n kind ε (tilt s (ρ / 4)) (pieceWidth D i)) :
    ∃ profile policy h D, domain profile ∧ policy.Legal (cakeProfile profile) ∧
      DetReturns p profile policy h D ∧ n * P.depth / (192 * C * κ) ≤ h.length := by
  classical
  let budget := n * P.depth / (192 * C * κ)
  have hn' : 0 < n := (by positivity : 0 < 32 * κ).trans_le hn
  obtain ⟨S, hLen, hStop⟩ := shifted_prefix p P s hs domain kind ε admitted solves budget
  obtain ⟨E⟩ := shiftedCompletion_exists S.ledger s hs
  by_cases hCutoff : S.history.length = budget
  · obtain ⟨policy, hLegal, hLive⟩ := exists_det_replay p E.profile S.history S.follows
      (S.compatible E) S.success
    have hDom := admitted S.ledger E
    obtain ⟨h, D, hRet, _, _, _⟩ := (solves E.profile hDom policy hLegal).2
    exact ⟨E.profile, policy, h, D, hDom, hLegal, hRet,
      by change budget ≤ h.length; rw [← hCutoff]; exact hRet.le_length hLive⟩
  have hBefore : S.history.length < budget := lt_of_le_of_ne hLen hCutoff
  obtain ⟨D, hD⟩ := hStop.resolve_left hCutoff
  obtain ⟨D', hD', hCount, hCorrect⟩ :=
    compress S.history D hD S.follows S.success ⟨E.profile, admitted S.ledger E, S.compatible E⟩
  have hInitial := hCorrect E.profile (admitted S.ledger E) (S.compatible E)
  obtain ⟨candidates, hMany, hCandidate⟩ := packing E.profile E.density_band D' hD' hInitial
  obtain ⟨B, hRef, hChargeB, hExposed⟩ := cover_output_entries hgrid S.ledger D' candidates
    (fun i hi => (hCandidate i hi).1) Finset.univ
  have hCharge : B.total ≤ 6 * S.history.length + 2 := by
    have h0 := S.charge
    simp only [Finset.card_univ, Fintype.card_fin] at hChargeB
    omega
  have hdCast : (4 * (C : ℝ)) ≤ P.depth := by rw [← hPC]; exact P.four_C_le_depth
  have hdNat : 4 * C ≤ P.depth := by exact_mod_cast hdCast
  obtain ⟨i, hi, hFew⟩ := low_exposure_owner n P.depth C κ S.history.length hC hκ hn hdNat
    hBefore candidates hMany B.counts hCharge
  have hFewR : (B.counts i : ℝ) ≤ (P.depth : ℝ) / (16 * P.C) := by
    rw [hPC]
    apply (le_div_iff₀ (by positivity : 0 < 16 * (C : ℝ))).mpr
    exact_mod_cast (Nat.le_div_iff_mul_le (by positivity : 0 < 16 * C)).mp hFew
  obtain ⟨F⟩ := shiftedCompletion_exists B s hs
  let a := tilt s (ρ / 4)
  let lo : ℝ := match kind with | .cake => 0 | .burntCake => a
  let up : ℝ := match kind with | .cake => a | .burntCake => 1 + |s|
  let μ := cakeProfile F.profile i
  have hEntry (j : Fin D'.1) (hOwner : (D'.2 j).1 = i) :
      lo * entryWidth D' j ≤ μ.measure.real (D'.2 j).2.points ∧
      μ.measure.real (D'.2 j).2.points ≤ up * entryWidth D' j := by
    let J := (D'.2 j).2
    apply span_density_bounds_of_leaves μ.measure P.depth hd lo up J.1 J.2.1 J.points
      (DivisionGeometry.measurableSet_interval J) (interval_bounds J).2
    intro g hg
    have hI : (D'.2 j).1 ∈ candidates := hOwner ▸ hi
    obtain ⟨r, hr, hRM⟩ := hExposed j (Finset.mem_univ _) hI g hg
    have hr' : (B.trees i).Exposed r := hOwner ▸ hr
    have hBase := (exposedLowDensity (B.trees i) (B.counts i) ρ hsmall hFewR
      (B.heavyBound i) (F.selectors i) (F.agrees i) r hr').2
    refine ⟨r, hr'.1, hRM, fun V hV hSub => ?_⟩
    have hLocal := F.local_density i r hr'.1 V hV hSub
    cases kind with
    | cake =>
      refine ⟨by simp [lo], ?_⟩
      change μ.measure.real V ≤ a * (volume : Measure Point).real V
      change (cakeProfile F.profile i).measure.real V ≤ _
      rw [hLocal]
      apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
      have hSlope := mul_le_mul_of_nonneg_left hBase.le hSign
      unfold a tilt
      linarith only [hSlope]
    | burntCake =>
      refine ⟨?_, (F.density_band i V hV).2⟩
      change a * (volume : Measure Point).real V ≤ (cakeProfile F.profile i).measure.real V
      rw [hLocal]
      apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
      have hSlope := mul_le_mul_of_nonpos_left hBase.le hSign
      unfold a tilt
      linarith only [hSlope]
  have hMass := piece_density_from_entries D' hD' μ i lo up hEntry
  have hFinal := hCorrect F.profile (admitted B F) (S.compatible (restrictCompletion F hRef)) i
  have hBad := (hCandidate i hi).2
  cases kind with
  | cake =>
    have hLow : (1 - ε) / (n : ℝ) ≤ μ.measure.real (D'.piece i) := hFinal
    exact ((not_lt_of_ge (hLow.trans hMass.2)) hBad).elim
  | burntCake =>
    have hUp : μ.measure.real (D'.piece i) ≤ (1 + ε) / (n : ℝ) := hFinal
    exact ((not_lt_of_ge (hMass.1.trans hUp)) hBad).elim

end CutEvalTradeoff.Lower
