import Voting.ParticipatoryBudgeting.Payments

/-! Finite redistribution of reserves among candidates subject to individual row and column caps. -/

namespace AdditamentPB

open Finset

variable {n m : ℕ} {E : Election n m} {W : Finset (Fin m)} {q : ℝ} {t : Fin n → ℝ}

private def ReserveDomain (W : Finset (Fin m)) (u p : Fin n → Fin m → ℝ)
    (rowCap : Fin n → ℝ) (colCap : Fin m → ℝ) (a : Fin n → Fin m → ℝ) : Prop :=
  (∀ i c, p i c ≤ a i c) ∧
  (∀ i c, c ∉ W ∨ u i c = 0 → a i c = p i c) ∧
  (∀ i, ∑ c ∈ W, a i c ≤ rowCap i) ∧
  (∀ c ∈ W, ∑ i, a i c ≤ colCap c)

private theorem reserveDomain_isCompact (u p : Fin n → Fin m → ℝ)
    (rowCap : Fin n → ℝ) (colCap : Fin m → ℝ)
    (hp : ∀ i c, 0 ≤ p i c) (hpout : ∀ i c, c ∉ W → p i c = 0)
    (hr : ∀ i, rowCap i ≤ 1) :
    IsCompact {a | ReserveDomain W u p rowCap colCap a} := by
  have hclosed : IsClosed {a | ReserveDomain W u p rowCap colCap a} := by
    simp only [ReserveDomain, Set.ofPred_and, Set.ofPred_forall]
    have hcont (i : Fin n) (c : Fin m) :
        Continuous (fun a : Fin n → Fin m → ℝ => a i c) :=
      (continuous_apply c).comp (continuous_apply i)
    exact (isClosed_iInter (fun i => isClosed_iInter (fun c =>
      isClosed_le continuous_const (hcont i c)))).inter
      ((isClosed_iInter (fun i => isClosed_iInter (fun c => isClosed_iInter (fun _ =>
        isClosed_eq (hcont i c) continuous_const)))).inter
        ((isClosed_iInter (fun i => isClosed_le
          (continuous_finsetSum W (fun c _ => hcont i c)) continuous_const)).inter
          (isClosed_iInter (fun c => isClosed_iInter (fun _ => isClosed_le
            (continuous_finsetSum univ (fun i _ => hcont i c)) continuous_const)))))
  let row : Set (Fin m → ℝ) := {v | ∀ c, v c ∈ Set.Icc 0 1}
  let box : Set (Fin n → Fin m → ℝ) := {a | ∀ i, a i ∈ row}
  have hrows : IsCompact row := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hbox : IsCompact box := isCompact_pi_infinite (fun _ => hrows)
  refine hbox.of_isClosed_subset hclosed ?_
  intro a ha i c
  refine ⟨(hp i c).trans (ha.1 i c), ?_⟩
  by_cases hc : c ∈ W
  · exact (single_le_sum (fun e he => (hp i e).trans (ha.1 i e)) hc).trans
      ((ha.2.2.1 i).trans (hr i))
  · rw [ha.2.1 i c (Or.inl hc), hpout i c hc]
    exact zero_le_one

private def reserveAdjust (a : Fin n → Fin m → ℝ) (i : Fin n) (d c : Fin m)
    (incr decr : ℝ) (j : Fin n) (k : Fin m) : ℝ :=
  a j k + (if j = i ∧ k = d then incr else 0) - (if j = i ∧ k = c then decr else 0)

private theorem reserveAdjust_row (a : Fin n → Fin m → ℝ) (i j : Fin n) {d c : Fin m}
    (hd : d ∈ W) (hc : c ∈ W) (x y : ℝ) :
    ∑ k ∈ W, reserveAdjust a i d c x y j k =
      (∑ k ∈ W, a j k) + (if j = i then x else 0) - (if j = i then y else 0) := by
  classical
  by_cases hj : j = i <;>
    simp [reserveAdjust, sum_add_distrib, sum_sub_distrib, hj, hc, hd]

private theorem reserveAdjust_col (a : Fin n → Fin m → ℝ) (i : Fin n) (d c k : Fin m)
    (x y : ℝ) :
    ∑ j, reserveAdjust a i d c x y j k =
      (∑ j, a j k) + (if k = d then x else 0) - (if k = c then y else 0) := by
  classical
  have hs (e : Fin m) (r : ℝ) :
      (∑ j : Fin n, if j = i ∧ k = e then r else 0) = if k = e then r else 0 := by
    by_cases he : k = e <;>
      simp only [he, and_true, and_false, ite_true, ite_false, sum_ite_eq', mem_univ, sum_const_zero]
  simp only [reserveAdjust, sum_add_distrib, sum_sub_distrib, hs]

/-- Amounts can be enlarged until, for each column still below its cap, every participating
voter with positive utility for that column has exhausted her row cap and the column offers
her a highest amount-to-utility ratio. The original payments can be recovered by clipping. -/
theorem reserveExtension (P : PaymentSystem E q W t) (rowCap : Fin n → ℝ)
    (colCap : Fin m → ℝ)
    (hrow : ∀ i, ∑ c ∈ W, P.payment i c ≤ rowCap i)
    (hrow_one : ∀ i, rowCap i ≤ 1)
    (hcol : ∀ c ∈ W, ∑ i, P.payment i c ≤ colCap c)
    (hbalanced : ∀ c ∈ W, (∑ i, P.payment i c) < colCap c →
      ∀ i, P.payment i c = P.rate i * E.utility i c) :
    ∃ a : Fin n → Fin m → ℝ,
      (∀ i c, P.payment i c ≤ a i c) ∧
      (∀ i c, E.utility i c = 0 → a i c = 0) ∧
      (∀ i, ∑ c ∈ W, a i c ≤ rowCap i) ∧
      (∀ c ∈ W, ∑ i, a i c ≤ colCap c) ∧
      (∀ i c, c ∈ W → min (a i c) (P.rate i * E.utility i c) = P.payment i c) ∧
      (∀ d ∈ W, (∑ i, a i d) < colCap d → ∀ i, 0 < E.utility i d →
        (∑ c ∈ W, a i c) = rowCap i ∧
        ∀ c ∈ W, 0 < E.utility i c → a i c / E.utility i c ≤ a i d / E.utility i d) := by
  classical
  let domain : Set (Fin n → Fin m → ℝ) :=
    {a | ReserveDomain W E.utility P.payment rowCap colCap a}
  let mass : (Fin n → Fin m → ℝ) → ℝ := fun a => ∑ i, ∑ c ∈ W, a i c
  let potential : (Fin n → Fin m → ℝ) → ℝ := fun a =>
    ∑ i, ∑ c ∈ W, (a i c)^2 / E.utility i c
  have hcont (i : Fin n) (c : Fin m) :
      Continuous (fun a : Fin n → Fin m → ℝ => a i c) :=
    (continuous_apply c).comp (continuous_apply i)
  have hmCont : Continuous mass :=
    continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun c _ => hcont i c))
  have hpCont : Continuous potential := continuous_finsetSum _ (fun i _ =>
    continuous_finsetSum _ (fun c _ => ((hcont i c).pow 2).div_const _))
  have hCompact : IsCompact domain :=
    reserveDomain_isCompact _ _ _ _ P.payment_nonneg P.payment_outside hrow_one
  have hp : P.payment ∈ domain := ⟨fun _ _ => le_rfl, fun _ _ _ => rfl, hrow, hcol⟩
  obtain ⟨a₀, ha₀, hmax⟩ := hCompact.exists_isMaxOn ⟨P.payment, hp⟩ hmCont.continuousOn
  let level := domain ∩ {a | mass a = mass a₀}
  have hlCompact : IsCompact level :=
    hCompact.inter_right (isClosed_eq hmCont continuous_const)
  obtain ⟨a, ha, hmin⟩ := hlCompact.exists_isMinOn
    ⟨a₀, ha₀, rfl⟩ hpCont.continuousOn
  have haDomain : ReserveDomain W E.utility P.payment rowCap colCap a := ha.1
  obtain ⟨hbase, hz, hr, hc⟩ := haDomain
  have htotal : ∀ b ∈ domain, mass b ≤ mass a := by
    intro b hb
    have hea : mass a = mass a₀ := ha.2
    rw [hea]
    exact hmax hb
  have hinitSlack (i : Fin n) (c : Fin m) (hci : c ∈ W) (hstrict : P.payment i c < a i c) :
      (∑ j, P.payment j c) < colCap c :=
    (sum_lt_sum (fun j _ => hbase j c) ⟨i, mem_univ _, hstrict⟩).trans_le (hc c hci)
  refine ⟨a, hbase, ?_, hr, hc, ?_, ?_⟩
  · intro i c hzero
    rw [hz i c (Or.inr hzero)]
    by_cases hci : c ∈ W
    · exact le_antisymm (by simpa [hzero] using P.payment_le i c hci) (P.payment_nonneg _ _)
    · exact P.payment_outside _ _ hci
  · intro i c hci
    rcases (hbase i c).eq_or_lt with heq | hlt
    · rw [← heq]
      exact min_eq_left (P.payment_le i c hci)
    · rw [← hbalanced c hci (hinitSlack i c hci hlt) i, min_eq_right (hbase i c)]
  · intro d hd hdef i hi
    have hcolD : (∑ j, P.payment j d) < colCap d :=
      (sum_le_sum (fun j _ => hbase j d)).trans_lt hdef
    have hfull : ∑ k ∈ W, a i k = rowCap i := by
      by_contra hne
      have hslack := lt_of_le_of_ne (hr i) hne
      let δ := min (rowCap i - ∑ k ∈ W, a i k) (colCap d - ∑ j, a j d)
      have hδ : 0 < δ := lt_min (sub_pos.mpr hslack) (sub_pos.mpr hdef)
      let b := reserveAdjust a i d d δ 0
      have hb : b ∈ domain := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro j k
          change P.payment j k ≤ a j k + (if j = i ∧ k = d then δ else 0) - _
          simp only [ite_self, sub_zero]
          exact (hbase j k).trans (le_add_of_nonneg_right (by split <;> positivity))
        · intro j k hfixed
          have hne' : ¬ (j = i ∧ k = d) := by
            rintro ⟨rfl, rfl⟩
            exact hfixed.elim (fun h => h hd) hi.ne'
          simp [b, reserveAdjust, hne', hz j k hfixed]
        · intro j
          rw [reserveAdjust_row _ _ _ hd hd]
          by_cases hj : j = i
          · subst j
            simp only [ite_true, sub_zero]
            exact (le_sub_iff_add_le'.mp (min_le_left _ _))
          · simpa [hj] using hr j
        · intro k hk
          rw [reserveAdjust_col]
          by_cases hk' : k = d
          · subst k
            simp only [ite_true, sub_zero]
            exact (le_sub_iff_add_le'.mp (min_le_right _ _))
          · simpa [hk'] using hc k hk
      have hmass : mass b = mass a + δ := by
        simp only [mass, b, reserveAdjust_row a i _ hd hd, ite_self, sub_zero,
          sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
      linarith only [htotal b hb, hmass, hδ]
    refine ⟨hfull, ?_⟩
    intro c hcw huc
    by_contra! hlt
    have hcd : c ≠ d := by
      intro h
      subst c
      exact (lt_irrefl _) hlt
    have hstrict : P.payment i c < a i c := by
      by_contra! hrev
      have hleft : a i c / E.utility i c ≤ P.rate i :=
        (div_le_iff₀ huc).mpr (hrev.trans (P.payment_le i c hcw))
      have hright : P.rate i ≤ a i d / E.utility i d :=
        (le_div_iff₀ hi).mpr (by
          rw [← hbalanced d hd hcolD i]
          exact hbase i d)
      exact (not_lt_of_ge (hleft.trans hright)) hlt
    let gap := a i c / E.utility i c - a i d / E.utility i d
    let inv := (1 / E.utility i c + 1 / E.utility i d)
    have hgap : 0 < gap := sub_pos.mpr hlt
    have hinv : 0 < inv := by dsimp [inv]; positivity
    let δ := min (a i c - P.payment i c) (min (colCap d - ∑ j, a j d) (gap / inv))
    have hδ : 0 < δ := lt_min (sub_pos.mpr hstrict)
      (lt_min (sub_pos.mpr hdef) (div_pos hgap hinv))
    let b := reserveAdjust a i d c δ δ
    have hb : b ∈ domain := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j k
        by_cases hj : j = i
        · subst j
          by_cases hk : k = c
          · subst k
            simpa [b, reserveAdjust, hcd] using
              (le_sub_comm.mp (min_le_left (a i c - P.payment i c) _))
          · simp only [b, reserveAdjust, true_and, hk, ite_false, sub_zero]
            exact (hbase i k).trans (le_add_of_nonneg_right (by split <;> positivity))
        · simpa [b, reserveAdjust, hj] using hbase j k
      · intro j k hfixed
        have hfixedD : ¬ (j = i ∧ k = d) := by
          rintro ⟨rfl, rfl⟩
          exact hfixed.elim (fun h => h hd) hi.ne'
        have hfixedC : ¬ (j = i ∧ k = c) := by
          rintro ⟨rfl, rfl⟩
          exact hfixed.elim (fun h => h hcw) huc.ne'
        simp [b, reserveAdjust, hfixedD, hfixedC, hz j k hfixed]
      · intro j
        rw [reserveAdjust_row _ _ _ hd hcw, add_sub_cancel_right]
        exact hr j
      · intro k hk
        rw [reserveAdjust_col]
        by_cases hkd : k = d
        · subst k
          simp only [ite_true, hcd.symm, ite_false, sub_zero]
          exact le_sub_iff_add_le'.mp ((min_le_right _ _).trans (min_le_left _ _))
        · simp only [hkd, ite_false, add_zero]
          exact (sub_le_self _ (by split <;> positivity)).trans (hc _ hk)
    have hmass : mass b = mass a := by
      simp only [mass, b, reserveAdjust_row _ _ _ hd hcw, add_sub_cancel_right]
    have hpotential : potential b =
        potential a + ((a i d + δ)^2 - (a i d)^2) / E.utility i d +
          ((a i c - δ)^2 - (a i c)^2) / E.utility i c := by
      let Δd := ((a i d + δ)^2 - (a i d)^2) / E.utility i d
      let Δc := ((a i c - δ)^2 - (a i c)^2) / E.utility i c
      have he (j : Fin n) (k : Fin m) :
          (b j k)^2 / E.utility j k =
            (a j k)^2 / E.utility j k +
              (if j = i ∧ k = d then Δd else 0) +
              (if j = i ∧ k = c then Δc else 0) := by
        by_cases hj : j = i
        · subst j
          by_cases hkd : k = d
          · subst k
            simp only [b, reserveAdjust, true_and, ite_true, hcd.symm, ite_false, sub_zero, add_zero]
            dsimp [Δd]
            simp only [div_eq_mul_inv]
            ring
          · by_cases hkc : k = c
            · subst k
              simp only [b, reserveAdjust, true_and, hcd, ite_false, ite_true, add_zero]
              dsimp [Δc]
              simp only [div_eq_mul_inv]
              ring
            · simp [b, reserveAdjust, hkd, hkc]
        · simp [b, reserveAdjust, hj]
      have hs (e : Fin m) (heW : e ∈ W) (r : ℝ) (j : Fin n) :
          (∑ k ∈ W, if j = i ∧ k = e then r else 0) = if j = i then r else 0 := by
        by_cases hj : j = i <;>
          simp only [hj, true_and, false_and, ite_true, ite_false, sum_ite_eq', heW, sum_const_zero]
      simp only [potential, he, sum_add_distrib, hs d hd, hs c hcw, sum_ite_eq', mem_univ,
        ite_true, Δd, Δc]
    have hδmax : δ * inv ≤ gap := (le_div_iff₀ hinv).mp
      ((min_le_right _ _).trans (min_le_right _ _))
    have hdpoly : ((a i d + δ)^2 - (a i d)^2) / E.utility i d =
        δ * (2 * (a i d / E.utility i d) + δ * (1 / E.utility i d)) := by ring
    have hcpoly : ((a i c - δ)^2 - (a i c)^2) / E.utility i c =
        δ * (-2 * (a i c / E.utility i c) + δ * (1 / E.utility i c)) := by ring
    have hstrictPot : potential b < potential a := by
      rw [hpotential, hdpoly, hcpoly]
      have hδprod := mul_pos hδ hgap
      have hx := mul_le_mul_of_nonneg_left hδmax hδ.le
      dsimp [gap, inv] at hδprod hx
      nlinarith only [hδprod, hx]
    exact (not_lt_of_ge (hmin (show b ∈ level from ⟨hb, hmass.trans ha.2⟩))) hstrictPot

/-- A maximum column deficit is bounded below by the average deficit. -/
theorem reserveDeficit (a : Fin n → Fin m → ℝ) (colCap : Fin m → ℝ)
    (hrow : ∀ i, ∑ c ∈ W, a i c ≤ 1) (hover : (n : ℝ) < ∑ c ∈ W, colCap c) :
    ∃ d ∈ W, ((∑ c ∈ W, colCap c) - n) / W.card ≤ colCap d - ∑ i, a i d := by
  have hne : W.Nonempty := by
    by_contra! hW
    rw [hW, sum_empty] at hover
    exact (not_lt_of_ge (Nat.cast_nonneg _)) hover
  obtain ⟨d, hd, hmax⟩ := W.exists_max_image (fun c => colCap c - ∑ i, a i c) hne
  have hbudget : (∑ c ∈ W, ∑ i, a i c) ≤ n := by
    rw [sum_comm]
    calc
      (∑ i : Fin n, ∑ c ∈ W, a i c) ≤ ∑ _ : Fin n, (1 : ℝ) := sum_le_sum (fun i _ => hrow i)
      _ = n := by simp
  have hsum := sum_le_sum hmax
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at hsum
  have hcard : (0 : ℝ) < W.card := by exact_mod_cast hne.card_pos
  refine ⟨d, hd, (div_le_iff₀ hcard).mpr ?_⟩
  linarith only [hbudget, hsum]

end AdditamentPB
