import Analysis.SortedPrefixMass
import Voting.ParticipatoryBudgeting.Clipping

/-! Ordered harmonic entropy, attainment, and the addition argument of Section 3.4. -/

namespace AdditamentPB

open Finset

variable {n m : ℕ} {E : Election n m} {q φ : ℝ} {W : Finset (Fin m)} {c : Fin m}

namespace Election

/-- Sorted phantom and positive outside utilities, each retaining its own occurrence. -/
noncomputable def orderedList (E : Election n m) (φ : ℝ) (W : Finset (Fin m))
    (i : Fin n) : List ℝ := by
  classical
  exact (φ :: ((univ \ W).toList.map (E.utility i)).filter (0 < ·)).mergeSort (· ≥ ·)

end Election

/-- The negative sum of weighted heights at right endpoints of a utility list. -/
noncomputable def rectangleScore (vs : List ℝ) (g : ℝ → ℝ) : ℝ :=
  -∑ j : Fin vs.length, vs[j] * g ((vs.take (j.val + 1)).sum)

private noncomputable def rectangleFrom (g : ℝ → ℝ) (s : ℝ) : List ℝ → ℝ
  | [] => 0
  | v :: vs => -(v * g (s + v)) + rectangleFrom g (s + v) vs

private theorem rectangleFrom_formula (g : ℝ → ℝ) (s : ℝ) (vs : List ℝ) :
    rectangleFrom g s vs = -∑ j : Fin vs.length, vs[j] * g (s + (vs.take (j.val + 1)).sum) := by
  induction vs generalizing s with
  | nil => simp [rectangleFrom]
  | cons v vs ih =>
    simp [rectangleFrom, ih, Fin.sum_univ_succ, List.take_succ_cons, add_assoc, add_comm, add_left_comm]

private theorem rectangleFrom_shift (g : ℝ → ℝ) (x s : ℝ) (vs : List ℝ) :
    rectangleFrom (fun t => g (t + x)) s vs = rectangleFrom g (s + x) vs := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    simp only [rectangleFrom, ih]
    rw [show s + v + x = s + x + v by ring]

private theorem rectangleFrom_remove_formula (g : ℝ → ℝ) (x s : ℝ)
    (before after : List ℝ) :
    rectangleFrom (fun t => g (t + x)) s (before ++ after) -
      rectangleFrom g s (before ++ x :: after) =
      x * g (s + before.sum + x) +
        ∑ j : Fin before.length, before[j] *
          (g (s + (before.take (j.val + 1)).sum) -
            g (s + (before.take (j.val + 1)).sum + x)) := by
  induction before generalizing s with
  | nil =>
    simp [rectangleFrom_shift, rectangleFrom]
  | cons v vs ih =>
    have h := ih (s + v)
    simp only [List.cons_append, rectangleFrom] at h ⊢
    simp only [List.sum_cons, List.length_cons, Fin.sum_univ_succ, Fin.getElem_fin, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, List.take_succ_cons,
      List.take_zero, List.sum_nil, add_zero, ← add_assoc]
    simp only [Fin.getElem_fin] at h
    generalize rectangleFrom (fun t => g (t + x)) (s + v) (vs ++ after) = A at h ⊢
    generalize rectangleFrom g (s + v) (vs ++ x :: after) = B at h ⊢
    rw [show -(v * g (s + v + x)) + A - (-(v * g (s + v)) + B) =
      v * (g (s + v) - g (s + v + x)) + (A - B) by ring, h]
    ring

private theorem rectangleFrom_append (g : ℝ → ℝ) (s : ℝ) (before after : List ℝ) :
    rectangleFrom g s (before ++ after) =
      rectangleFrom g s before + rectangleFrom g (s + before.sum) after := by
  induction before generalizing s with
  | nil => simp [rectangleFrom]
  | cons v vs ih =>
    simp only [List.cons_append, rectangleFrom, List.sum_cons]
    rw [ih]
    simp only [← add_assoc]

/-- Prefix heights for an appended list are shifted by the sum of its first part. -/
theorem rectangleScore_append (g : ℝ → ℝ) (before after : List ℝ) :
    rectangleScore (before ++ after) g =
      rectangleScore before g + rectangleScore after (fun t => g (t + before.sum)) := by
  have hzero (f : ℝ → ℝ) (l : List ℝ) : rectangleFrom f 0 l = rectangleScore l f := by
    simp only [rectangleFrom_formula, rectangleScore, zero_add]
  have h := rectangleFrom_append g 0 before after
  have hs := rectangleFrom_shift g before.sum 0 after
  rw [zero_add, hzero] at hs
  rw [hzero, hzero, zero_add, ← hs] at h
  exact h

theorem rectangleScore_remove_formula (g : ℝ → ℝ) (x : ℝ)
    (before after : List ℝ) :
    rectangleScore (before ++ after) (fun t => g (t + x)) -
      rectangleScore (before ++ x :: after) g =
      x * g (before.sum + x) +
        ∑ j : Fin before.length, before[j] *
          (g ((before.take (j.val + 1)).sum) - g ((before.take (j.val + 1)).sum + x)) := by
  simpa only [rectangleFrom_formula, rectangleScore, zero_add] using
    rectangleFrom_remove_formula g x 0 before after

/-- Deleting a single entry from a sorted list pays at least its value at the first prefix. -/
theorem rectangleScore_remove_gain {g : ℝ → ℝ} {x : ℝ} {before after : List ℝ}
    (hs : (before ++ x :: after).Pairwise (· ≥ ·))
    (hpos : ∀ v ∈ before ++ x :: after, 0 < v)
    (hg : AntitoneOn g (Set.Ici ((before ++ x :: after).headD 0)))
    (hconv : ConvexOn ℝ (Set.Ici ((before ++ x :: after).headD 0)) g) :
    x * g ((before ++ x :: after).headD 0) ≤
      rectangleScore (before ++ after) (fun t => g (t + x)) -
        rectangleScore (before ++ x :: after) g := by
  let xs := before ++ x :: after
  let j : Fin xs.length := ⟨before.length, by simp [xs]⟩
  have hjval : xs[j] = x := by
    simp only [Fin.getElem_fin, j, xs]
    rw [List.getElem_append_right (by omega)]
    simp
  have hjprefix : (xs.take (j.val + 1)).sum = before.sum + x := by
    simp [j, xs, List.take_length_add_append]
  let e : Fin before.length ↪ Fin xs.length :=
    ⟨fun h => ⟨h.val, by have hh := h.isLt; simp only [xs, List.length_append, List.length_cons]; omega⟩,
      fun a b hab => Fin.ext (congrArg (fun h : Fin xs.length => h.val) hab)⟩
  have he : (univ : Finset (Fin before.length)).map e =
      (univ : Finset (Fin xs.length)).filter (· < j) := by
    ext h
    simp only [mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact k.isLt
    · intro hh
      exact ⟨⟨h.val, hh⟩, Fin.ext rfl⟩
  have h := ordered_list_addition_take (xs := xs) (by simp [xs]) hs hpos hg hconv j
  rw [hjval, hjprefix, ← he, sum_map] at h
  have hsum : (∑ h : Fin before.length, xs[e h] *
      (g ((xs.take ((e h).val + 1)).sum) - g ((xs.take ((e h).val + 1)).sum + x))) =
      ∑ h : Fin before.length, before[h] *
        (g ((before.take (h.val + 1)).sum) - g ((before.take (h.val + 1)).sum + x)) := by
    apply sum_congr rfl
    intro h _
    have hmem : ((e h).val) < before.length := h.isLt
    simp only [Fin.getElem_fin, xs, List.getElem_append_left hmem,
      List.take_append_of_le_length (Nat.succ_le_of_lt hmem)]
    rfl
  rw [hsum] at h
  rw [rectangleScore_remove_formula]
  exact h

namespace Election

noncomputable def orderedUtility (E : Election n m) (φ : ℝ) (W : Finset (Fin m))
    (p : Fin n → Fin m → ℝ) (i : Fin n) : ℝ :=
  rectangleScore (E.orderedList φ W i) (clipRate W (E.utility i) (p i))

noncomputable def orderedScore (E : Election n m) (q φ : ℝ) (W : Finset (Fin m))
    (p : Fin n → Fin m → ℝ) : ℝ :=
  (∑ i, E.orderedUtility φ W p i) - q * E.costOf W

/-- The maximization is over weakly stable systems on all committees, with ties decided
by maximum total candidate cost. -/
def OrderedWinner (E : Election n m) (q φ : ℝ) (W : Finset (Fin m))
    (P : PaymentSystem E q W (E.phantomReserve φ W)) : Prop :=
  P.WeaklyStable (fun _ => 1) ∧
  ∀ X (P' : PaymentSystem E q X (E.phantomReserve φ X)),
    P'.WeaklyStable (fun _ => 1) →
      E.orderedScore q φ X P'.payment ≤ E.orderedScore q φ W P.payment ∧
      (E.orderedScore q φ X P'.payment = E.orderedScore q φ W P.payment →
        E.costOf X ≤ E.costOf W)

end Election

private theorem orderedList_mem {i : Fin n} {v : ℝ} :
    v ∈ E.orderedList φ W i ↔ v = φ ∨ ∃ c ∉ W, v = E.utility i c ∧ 0 < E.utility i c := by
  classical
  simp only [Election.orderedList, List.mem_mergeSort, List.mem_cons, List.mem_filter,
    List.mem_map, mem_toList, mem_sdiff, mem_univ, true_and, decide_eq_true_eq]
  aesop

theorem orderedList_pairwise (i : Fin n) :
    (E.orderedList φ W i).Pairwise (· ≥ ·) := by
  classical
  have h := List.pairwise_mergeSort (le := fun a b : ℝ => decide (b ≤ a))
    (fun a b c hab hbc => decide_eq_true ((of_decide_eq_true hbc).trans (of_decide_eq_true hab)))
    (fun a b => by simpa using (le_total b a))
    (φ :: ((univ \ W).toList.map (E.utility i)).filter (0 < ·))
  simpa [Election.orderedList] using h

theorem orderedList_pos (hφ : E.IsPhantom φ) {i : Fin n} {v : ℝ}
    (hv : v ∈ E.orderedList φ W i) : 0 < v := by
  rcases orderedList_mem.mp hv with rfl | ⟨_, _, rfl, h⟩
  · exact hφ.1
  · exact h

theorem orderedList_permutation (i : Fin n) (hc : c ∉ W) :
    (E.orderedList φ W i).Perm
      (if 0 < E.utility i c then E.utility i c :: E.orderedList φ (insert c W) i
        else E.orderedList φ (insert c W) i) := by
  classical
  let outside := (univ : Finset (Fin m)) \ insert c W
  have hs : (univ : Finset (Fin m)) \ W = insert c outside := by
    ext d
    by_cases hd : d = c
    · subst d
      simp [hc]
    · simp [outside, hd]
  have hnot : c ∉ outside := by simp [outside]
  have hlist : ((univ : Finset (Fin m)) \ W).toList.Perm (c :: outside.toList) := by
    rw [hs]
    exact toList_insert hnot
  have h : (((univ : Finset (Fin m)) \ W).toList.map (E.utility i)).Perm
      (E.utility i c :: (outside.toList.map (E.utility i))) := hlist.map _
  have hpos := h.filter (fun v => decide (0 < v))
  unfold Election.orderedList
  change ((φ :: (((univ : Finset (Fin m)) \ W).toList.map (E.utility i)).filter _).mergeSort _).Perm _
  refine (List.mergeSort_perm ..).trans ?_
  by_cases hv : 0 < E.utility i c
  · simp only [List.filter_cons, hv, decide_true] at hpos
    simp only [hv, ite_true]
    exact (hpos.cons φ).trans ((List.Perm.swap (E.utility i c) φ _).trans
      ((List.mergeSort_perm ..).symm.cons (E.utility i c)))
  · simp only [List.filter_cons, hv, decide_false, Bool.false_eq_true, ↓reduceIte] at hpos
    simp only [hv, ite_false]
    exact (hpos.cons φ).trans (List.mergeSort_perm ..).symm

theorem orderedList_ne_nil (i : Fin n) : E.orderedList φ W i ≠ [] := by
  exact List.ne_nil_of_mem (orderedList_mem.mpr (Or.inl rfl) :
    φ ∈ E.orderedList φ W i)

theorem orderedList_insert_zero (i : Fin n) (hc : c ∉ W) (hv : E.utility i c = 0) :
    E.orderedList φ (insert c W) i = E.orderedList φ W i := by
  have hp : (E.orderedList φ W i).Perm (E.orderedList φ (insert c W) i) := by
    simpa only [hv, lt_self_iff_false, ite_false] using orderedList_permutation (E := E) (φ := φ) i hc
  exact (hp.eq_of_pairwise (fun x y _ _ hxy hyx => le_antisymm hyx hxy)
    (orderedList_pairwise i) (orderedList_pairwise i)).symm

/-- Removing the utility of the added candidate preserves the remaining sorted multiset,
including tied entries. -/
theorem orderedList_split_insert (i : Fin n) (hc : c ∉ W) (hv : 0 < E.utility i c) :
    ∃ before after : List ℝ,
      E.orderedList φ W i = before ++ E.utility i c :: after ∧
      E.orderedList φ (insert c W) i = before ++ after := by
  let v := E.utility i c
  let old := E.orderedList φ W i
  let new := E.orderedList φ (insert c W) i
  have hperm : old.Perm (v :: new) := by
    simpa only [hv, ite_true] using orderedList_permutation (E := E) (φ := φ) i hc
  obtain ⟨before, after, hbefore⟩ := List.append_of_mem (hperm.mem_iff.mpr (List.mem_cons_self ..))
  have hmain : (before ++ v :: after).Perm (v :: new) := hbefore ▸ hperm
  have hperm' : (before ++ after).Perm new := (List.perm_middle.symm.trans hmain).cons_inv
  have hsort : (before ++ v :: after).Pairwise (· ≥ ·) :=
    hbefore ▸ orderedList_pairwise (E := E) (W := W) (φ := φ) i
  have hsub : List.Sublist (before ++ after) (before ++ v :: after) :=
    (List.sublist_cons_self ..).append_left before
  have heq := hperm'.eq_of_pairwise (fun x y _ _ hxy hyx => le_antisymm hyx hxy)
    (hsort.sublist hsub) (orderedList_pairwise i)
  exact ⟨before, after, hbefore, heq.symm⟩

theorem orderedList_head (hφ : E.IsPhantom φ) (i : Fin n) :
    (E.orderedList φ W i).headD 0 = E.phantomReserve φ W i := by
  have hmem : φ ∈ E.orderedList φ W i := orderedList_mem.mpr (Or.inl rfl)
  have hpair := orderedList_pairwise (E := E) (φ := φ) (W := W) i
  cases hxs : E.orderedList φ W i with
  | nil => simp [hxs] at hmem
  | cons a xs =>
    simp only [List.headD_cons]
    have hhead (v : ℝ) (hv : v ∈ E.orderedList φ W i) : v ≤ a := by
      rw [hxs, List.mem_cons] at hv
      exact hv.elim (fun e => e.le) ((List.pairwise_cons.mp (hxs ▸ hpair)).1 v)
    have ha : a ∈ E.orderedList φ W i := by simp [hxs]
    unfold Election.phantomReserve
    apply le_antisymm
    · rcases orderedList_mem.mp ha with rfl | ⟨c, hc, rfl, hu⟩
      · exact le_max_right ..
      · exact (E.utility_le_favoriteIn i (W := W) (X := univ) (c := c)
          (by simp [hc])).trans (le_max_left ..)
    · apply max_le _ (hhead φ hmem)
      apply E.favoriteIn_le_of_forall i (W := W) (X := univ) ((orderedList_pos hφ ha).le)
      intro c hc
      rcases eq_or_lt_of_le (E.utility_nonneg i c) with hz | hz
      · rw [← hz]
        exact (orderedList_pos hφ ha).le
      · exact hhead _ (orderedList_mem.mpr (Or.inr ⟨c, (mem_sdiff.mp hc).2, rfl, hz⟩))

private theorem phantomReserve_pos (hφ : E.IsPhantom φ) (i : Fin n) :
    0 < E.phantomReserve φ W i :=
  hφ.1.trans_le (le_max_right ..)

private theorem headD_le_prefix {xs : List ℝ} (hpos : ∀ v ∈ xs, 0 ≤ v)
    (j : Fin xs.length) : xs.headD 0 ≤ (xs.take (j.val + 1)).sum := by
  cases xs with
  | nil => exact Fin.elim0 j
  | cons x xs =>
    simp only [List.headD_cons, List.take_succ_cons, List.sum_cons]
    exact le_add_of_nonneg_right (List.sum_nonneg (fun v hv =>
      hpos v (List.mem_cons_of_mem _ (List.mem_of_mem_take hv))))

private theorem orderedPrefix_ge_reserve (hφ : E.IsPhantom φ) (i : Fin n)
    (j : Fin (E.orderedList φ W i).length) :
    E.phantomReserve φ W i ≤ ((E.orderedList φ W i).take (j.val + 1)).sum := by
  rw [← orderedList_head hφ i]
  exact headD_le_prefix (fun _ hv => (orderedList_pos hφ hv).le) j

private theorem continuous_orderedScore (hφ : E.IsPhantom φ) :
    Continuous (E.orderedScore q φ W) := by
  unfold Election.orderedScore
  apply Continuous.sub _ continuous_const
  apply continuous_finsetSum
  intro i _
  unfold Election.orderedUtility rectangleScore
  apply Continuous.neg
  apply continuous_finsetSum
  intro j _
  apply Continuous.mul continuous_const
  exact (clipRate_continuous_amounts (fun c _ => E.utility_nonneg i c)
    ((phantomReserve_pos hφ i).trans_le (orderedPrefix_ge_reserve hφ i j))).comp
      (continuous_apply i)

theorem exists_orderedWinner (E : Election n m) (hq : 0 ≤ q) (hφ : E.IsPhantom φ) :
    ∃ (W : Finset (Fin m)) (P : PaymentSystem E q W (E.phantomReserve φ W)),
      E.OrderedWinner q φ W P := by
  classical
  let weak (X : Finset (Fin m)) : Set (Fin n → Fin m → ℝ) :=
    {p | ∀ c ∉ X, ∑ i, (paymentReserve X p i / E.phantomReserve φ X i) * E.utility i c
      ≤ q * E.cost c}
  have hwiff (X : Finset (Fin m)) (P : PaymentSystem E q X (E.phantomReserve φ X)) :
      P.payment ∈ weak X ↔ P.WeaklyStable (fun _ => 1) := by
    simp only [weak, Set.mem_ofPred_eq, PaymentSystem.WeaklyStable, PaymentSystem.offer,
      PaymentSystem.rate, one_mul, P.reserve_eq_paymentReserve]
  let eligible := (univ : Finset (Finset (Fin m))).filter (fun X =>
    ∃ P : PaymentSystem E q X (E.phantomReserve φ X), P.WeaklyStable (fun _ => 1))
  have hlocal (X : Finset (Fin m)) (hx : X ∈ eligible) :
      ∃ P : PaymentSystem E q X (E.phantomReserve φ X), P.WeaklyStable (fun _ => 1) ∧
        ∀ P' : PaymentSystem E q X (E.phantomReserve φ X),
          P'.WeaklyStable (fun _ => 1) →
          E.orderedScore q φ X P'.payment ≤ E.orderedScore q φ X P.payment := by
    obtain ⟨Q, hQ⟩ := (mem_filter.mp hx).2
    have hclosed : IsClosed (weak X) := by
      simp only [weak, Set.ofPred_forall]
      exact isClosed_iInter (fun c => isClosed_iInter (fun _ =>
        isClosed_le (continuous_finsetSum _ (fun i _ =>
          (((continuous_paymentReserve X i).div_const
            (E.phantomReserve φ X i)).mul continuous_const))) continuous_const))
    have hcompact : IsCompact (paymentDomain E q X (E.phantomReserve φ X) ∩ weak X) :=
      isCompact_paymentDomain.inter_right hclosed
    obtain ⟨p, ⟨hp, hpweak⟩, hmax⟩ := hcompact.exists_isMaxOn
      ⟨Q.payment, Q.payment_mem_domain, (hwiff X Q).2 hQ⟩ (continuous_orderedScore hφ).continuousOn
    let P : PaymentSystem E q X (E.phantomReserve φ X) :=
      PaymentSystem.ofPaymentDomain (phantomReserve_pos hφ) hp
    exact ⟨P, (hwiff X P).1 hpweak, fun P' hP' =>
      hmax ⟨P'.payment_mem_domain, (hwiff X P').2 hP'⟩⟩
  choose P hstable hscore using hlocal
  let all := (univ : Finset (Fin m))
  let Q : PaymentSystem E q all (E.phantomReserve φ all) :=
    PaymentSystem.zero hq (phantomReserve_pos hφ)
  have hQ : Q.WeaklyStable (fun _ => 1) := fun c hc => (hc (mem_univ c)).elim
  have hall : all ∈ eligible := mem_filter.mpr ⟨mem_univ _, ⟨Q, hQ⟩⟩
  let objective := fun X : {X // X ∈ eligible} =>
    toLex (E.orderedScore q φ X.1 (P X.1 X.2).payment, E.costOf X.1)
  obtain ⟨X, _, hmax⟩ := eligible.attach.exists_max_image objective
    ⟨⟨all, hall⟩, mem_attach ..⟩
  refine ⟨X.1, P X.1 X.2, hstable X.1 X.2, ?_⟩
  intro Y P' hP'
  have hY : Y ∈ eligible := mem_filter.mpr ⟨mem_univ _, ⟨P', hP'⟩⟩
  have hlex := Prod.Lex.toLex_le_toLex'.mp (hmax ⟨Y, hY⟩ (mem_attach ..))
  change E.orderedScore q φ Y (P Y hY).payment ≤ E.orderedScore q φ X.1 (P X.1 X.2).payment ∧
    (E.orderedScore q φ Y (P Y hY).payment = E.orderedScore q φ X.1 (P X.1 X.2).payment →
      E.costOf Y ≤ E.costOf X.1) at hlex
  have hbest := hscore Y hY P' hP'
  exact ⟨hbest.trans hlex.1, fun heq => hlex.2 (le_antisymm hlex.1 (heq ▸ hbest))⟩

private theorem phantomReserve_insert_add (hφ : E.IsPhantom φ) (i : Fin n) :
    E.phantomReserve φ W i ≤ E.phantomReserve φ (insert c W) i + E.utility i c := by
  unfold Election.phantomReserve
  have huz := E.utility_nonneg i c
  have hφbound : φ ≤ max (E.favorite i (insert c W)) φ + E.utility i c :=
    (le_max_right ..).trans (le_add_of_nonneg_right huz)
  apply max_le _ hφbound
  apply E.favoriteIn_le_of_forall i (W := W) (X := univ)
  · exact hφ.1.le.trans hφbound
  · intro d hd
    by_cases heq : d = c
    · subst d
      exact le_add_of_nonneg_left (hφ.1.le.trans (le_max_right ..))
    · have hmem : d ∈ (univ : Finset (Fin m)) \ insert c W := by
        simp [heq, (mem_sdiff.mp hd).2]
      exact ((E.utility_le_favoriteIn i hmem).trans (le_max_left ..)).trans
        (le_add_of_nonneg_right huz)

noncomputable def orderedAdd (hφ : E.IsPhantom φ)
    (P : PaymentSystem E q W (E.phantomReserve φ W)) (_hc : c ∉ W)
    (hcap : (∑ i, P.offer (fun _ => 1) i c) ≤ q * E.cost c) :
    PaymentSystem E q (insert c W) (E.phantomReserve φ (insert c W)) :=
  clipSystem (fun i d => if d = c then P.offer (fun _ => 1) i c else P.payment i d)
    (phantomReserve_pos hφ)
    (by
      intro i d _
      by_cases hd : d = c
      · subst d
        simpa [PaymentSystem.offer] using mul_nonneg
          ((P.rate_lower i).1.le.trans (P.rate_lower i).2) (E.utility_nonneg i c)
      · simpa [hd] using P.payment_nonneg i d)
    (by
      intro d hd
      by_cases heq : d = c
      · subst d
        simpa using hcap
      · simpa [heq] using P.cap d ((mem_insert.mp hd).resolve_left heq))

theorem orderedAdd_rate_shift (hφ : E.IsPhantom φ)
    (P : PaymentSystem E q W (E.phantomReserve φ W)) (hc : c ∉ W)
    (hcap : (∑ i, P.offer (fun _ => 1) i c) ≤ q * E.cost c)
    (i : Fin n) {s : ℝ} (hs : E.phantomReserve φ (insert c W) i ≤ s) :
    clipRate (insert c W) (E.utility i) ((orderedAdd hφ P hc hcap).payment i) s =
      clipRate W (E.utility i) (P.payment i) (s + E.utility i c) := by
  let u := E.utility i
  let p := P.payment i
  let a := fun d => if d = c then P.offer (fun _ => 1) i c else p d
  let t₀ := E.phantomReserve φ (insert c W) i
  let t₁ := E.phantomReserve φ W i
  let r := clipRate W u p (s + u c)
  have hu (d : Fin m) : 0 ≤ u d := E.utility_nonneg i d
  have ht₀ : 0 < t₀ := phantomReserve_pos hφ i
  have ht₁ : 0 < t₁ := phantomReserve_pos hφ i
  have hle : t₁ ≤ s + u c :=
    (phantomReserve_insert_add (c := c) hφ i).trans (add_le_add hs le_rfl)
  have hru : r ≤ P.rate i := by
    rw [← clipRate_paymentSystem P i]
    exact (clipRate_strictAnti (fun d _ => hu d)).antitoneOn ht₁ (ht₁.trans_le hle) hle
  change clipRate (insert c W) u (clipPayment (insert c W) u a t₀) s = r
  rw [clipRate_clipPayment (fun d _ => hu d) ht₀ hs]
  apply clipRate_eq_of_load (fun d _ => hu d) (ht₀.trans_le hs)
  have hsum : (∑ d ∈ W, min (a d) (u d * r)) = ∑ d ∈ W, min (p d) (u d * r) := by
    exact sum_congr rfl (fun d hd => by simp [a, ne_of_mem_of_not_mem hd hc])
  have ha : min (a c) (u c * r) = u c * r := by
    apply min_eq_right
    simp only [a, ite_true, PaymentSystem.offer, one_mul]
    rw [mul_comm (P.rate i)]
    exact mul_le_mul_of_nonneg_left hru (hu c)
  rw [clipLoad, sum_insert hc, ha, hsum]
  have heq := clipRate_spec (p := p) (W := W) (fun d _ => hu d) (ht₁.trans_le hle)
  change (s + u c) * r + ∑ d ∈ W, min (p d) (u d * r) = 1 at heq
  linarith [add_mul s (u c) r]

/-- In the ordered objective, adding an entry shifts every surviving prefix height. -/
theorem orderedAdd_score_shift (hφ : E.IsPhantom φ)
    (P : PaymentSystem E q W (E.phantomReserve φ W)) (hc : c ∉ W)
    (hcap : (∑ i, P.offer (fun _ => 1) i c) ≤ q * E.cost c) (i : Fin n) :
    E.orderedUtility φ (insert c W) (orderedAdd hφ P hc hcap).payment i =
      rectangleScore (E.orderedList φ (insert c W) i)
        (fun t => clipRate W (E.utility i) (P.payment i) (t + E.utility i c)) := by
  unfold Election.orderedUtility rectangleScore
  congr 1
  apply sum_congr rfl
  intro j _
  rw [orderedAdd_rate_shift hφ P hc hcap i (orderedPrefix_ge_reserve hφ i j)]

/-- The exact gain formula separates the removed utility from prefixes preceding it. -/
theorem orderedAdd_gain_formula (hφ : E.IsPhantom φ)
    (P : PaymentSystem E q W (E.phantomReserve φ W)) (hc : c ∉ W)
    (hcap : (∑ i, P.offer (fun _ => 1) i c) ≤ q * E.cost c) (i : Fin n)
    (hv : 0 < E.utility i c) :
    let v := E.utility i c
    let g := clipRate W (E.utility i) (P.payment i)
    ∃ before after : List ℝ,
      E.orderedList φ W i = before ++ v :: after ∧
      E.orderedList φ (insert c W) i = before ++ after ∧
      E.orderedUtility φ (insert c W) (orderedAdd hφ P hc hcap).payment i -
        E.orderedUtility φ W P.payment i =
      v * g (before.sum + v) + ∑ j : Fin before.length, before[j] *
        (g ((before.take (j.val + 1)).sum) - g ((before.take (j.val + 1)).sum + v)) := by
  obtain ⟨before, after, hold, hnew⟩ := orderedList_split_insert (φ := φ) i hc hv
  refine ⟨before, after, hold, hnew, ?_⟩
  rw [orderedAdd_score_shift hφ P hc hcap i, hnew]
  unfold Election.orderedUtility
  rw [hold, rectangleScore_remove_formula]

theorem orderedAdd_gain (hφ : E.IsPhantom φ)
    (P : PaymentSystem E q W (E.phantomReserve φ W)) (hc : c ∉ W)
    (hcap : (∑ i, P.offer (fun _ => 1) i c) ≤ q * E.cost c) (i : Fin n) :
    P.offer (fun _ => 1) i c ≤
      E.orderedUtility φ (insert c W) (orderedAdd hφ P hc hcap).payment i -
        E.orderedUtility φ W P.payment i := by
  rw [orderedAdd_score_shift hφ P hc hcap i]
  unfold Election.orderedUtility
  by_cases hv : 0 < E.utility i c
  · obtain ⟨before, after, hbefore, hafter⟩ := orderedList_split_insert (E := E) (φ := φ) i hc hv
    rw [hbefore, hafter]
    have hpos (v) (hv : v ∈ before ++ E.utility i c :: after) : 0 < v :=
      orderedList_pos hφ (hbefore.symm ▸ hv)
    have hpair : (before ++ E.utility i c :: after).Pairwise (· ≥ ·) :=
      hbefore ▸ orderedList_pairwise (E := E) (W := W) (φ := φ) i
    have hhead : (before ++ E.utility i c :: after).headD 0 = E.phantomReserve φ W i :=
      hbefore ▸ orderedList_head hφ i
    have hsubset : Set.Ici ((before ++ E.utility i c :: after).headD 0) ⊆ Set.Ioi (0 : ℝ) := by
      intro t ht
      rw [Set.mem_Ici, hhead] at ht
      exact Set.mem_Ioi.mpr ((phantomReserve_pos hφ i).trans_le ht)
    have hu (d : Fin m) (_ : d ∈ W) := E.utility_nonneg i d
    have hconv : ConvexOn ℝ (Set.Ici ((before ++ E.utility i c :: after).headD 0))
        (clipRate W (E.utility i) (P.payment i)) := by
      refine ⟨convex_Ici _, ?_⟩
      intro x hx y hy a b ha hb hab
      exact (clipRate_convex (p := P.payment i) hu).2 (hsubset hx) (hsubset hy) ha hb hab
    have hgain := rectangleScore_remove_gain hpair hpos
      ((clipRate_strictAnti (p := P.payment i) hu).antitoneOn.mono hsubset) hconv
    rw [hhead, clipRate_paymentSystem P i] at hgain
    simpa only [PaymentSystem.offer, one_mul, mul_comm (P.rate i)] using hgain
  · have hv' : E.utility i c = 0 := le_antisymm (le_of_not_gt hv) (E.utility_nonneg i c)
    have hp : (E.orderedList φ W i).Perm (E.orderedList φ (insert c W) i) := by
      simpa only [hv, ite_false] using orderedList_permutation (E := E) (φ := φ) i hc
    have heq := hp.eq_of_pairwise (fun x y _ _ hxy hyx => le_antisymm hyx hxy)
      (orderedList_pairwise i) (orderedList_pairwise i)
    simp [heq, hv', PaymentSystem.offer]

theorem orderedAdd_rate_le (hφ : E.IsPhantom φ)
    (P : PaymentSystem E q W (E.phantomReserve φ W)) (hc : c ∉ W)
    (hcap : (∑ i, P.offer (fun _ => 1) i c) ≤ q * E.cost c) (i : Fin n) :
    (orderedAdd hφ P hc hcap).rate i ≤ P.rate i := by
  rw [← clipRate_paymentSystem (orderedAdd hφ P hc hcap) i,
    orderedAdd_rate_shift hφ P hc hcap i le_rfl, ← clipRate_paymentSystem P i]
  have hu (d : Fin m) (_ : d ∈ W) : 0 ≤ E.utility i d := E.utility_nonneg i d
  have ht := phantomReserve_pos (W := W) hφ i
  have hshift := phantomReserve_insert_add (W := W) (c := c) hφ i
  exact (clipRate_strictAnti hu).antitoneOn ht (ht.trans_le hshift) hshift

theorem orderedAdd_weaklyStable (hφ : E.IsPhantom φ)
    (P : PaymentSystem E q W (E.phantomReserve φ W)) (hc : c ∉ W)
    (hcap : (∑ i, P.offer (fun _ => 1) i c) ≤ q * E.cost c)
    (hweak : P.WeaklyStable (fun _ => 1)) :
    (orderedAdd hφ P hc hcap).WeaklyStable (fun _ => 1) := by
  intro d hd
  have hdW : d ∉ W := fun h => hd (mem_insert_of_mem h)
  apply le_trans _ (hweak d hdW)
  apply sum_le_sum
  intro i _
  simp only [PaymentSystem.offer, one_mul]
  exact mul_le_mul_of_nonneg_right (orderedAdd_rate_le hφ P hc hcap i) (E.utility_nonneg i d)

theorem orderedWinner_stable (hφ : E.IsPhantom φ)
    {P : PaymentSystem E q W (E.phantomReserve φ W)} (h : E.OrderedWinner q φ W P) :
    P.Stable (fun _ => 1) := by
  intro c hc
  by_contra! hge
  have hcap := h.1 c hc
  have hfull := le_antisymm hcap hge
  let Q := orderedAdd hφ P hc hcap
  have hweak := orderedAdd_weaklyStable hφ P hc hcap h.1
  have hmax := h.2 (insert c W) Q hweak
  have hgain := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ =>
    orderedAdd_gain hφ P hc hcap i)
  rw [sum_sub_distrib, hfull] at hgain
  have hcost : E.costOf (insert c W) = E.costOf W + E.cost c := by
    simp [Election.costOf, sum_insert hc, add_comm]
  have hscore : E.orderedScore q φ W P.payment ≤ E.orderedScore q φ (insert c W) Q.payment := by
    unfold Election.orderedScore
    rw [hcost, mul_add]
    change q * E.cost c ≤ (∑ i, E.orderedUtility φ (insert c W) Q.payment i) -
      ∑ i, E.orderedUtility φ W P.payment i at hgain
    linarith only [hgain]
  have hcost_le := hmax.2 (le_antisymm hmax.1 hscore)
  linarith [E.cost_pos c]

theorem orderedWinner_underfunded_payment (hφ : E.IsPhantom φ)
    {P : PaymentSystem E q W (E.phantomReserve φ W)} (h : E.OrderedWinner q φ W P)
    (hc : c ∈ W) (hunder : (∑ i, P.payment i c) < q * E.cost c) (i : Fin n) :
    P.payment i c = P.rate i * E.utility i c := by
  by_contra hne
  have hpay : P.payment i c < P.rate i * E.utility i c := lt_of_le_of_ne (P.payment_le i c hc) hne
  obtain ⟨Q, hmono, hstrict⟩ := clipping_unsaturated_payment P hc hunder hpay
  have hweak : Q.WeaklyStable (fun _ => 1) := by
    intro d hd
    apply le_trans _ (h.1 d hd)
    apply sum_le_sum
    intro j _
    have hr : Q.rate j ≤ P.rate j := by
      rw [← clipRate_paymentSystem Q j, ← clipRate_paymentSystem P j]
      exact hmono j _ le_rfl
    simp only [PaymentSystem.offer, one_mul]
    exact mul_le_mul_of_nonneg_right hr (E.utility_nonneg j d)
  let xs := fun j => E.orderedList φ W j
  let height := fun (j : Fin n) (k : Fin (xs j).length) => ((xs j).take (k.val + 1)).sum
  let term := fun (R : PaymentSystem E q W (E.phantomReserve φ W))
    (j : Fin n) (k : Fin (xs j).length) =>
      (xs j)[k] * clipRate W (E.utility j) (R.payment j) (height j k)
  have hterm (j : Fin n) (k : Fin (xs j).length) : term Q j k ≤ term P j k :=
    mul_le_mul_of_nonneg_left (hmono j _ (orderedPrefix_ge_reserve hφ j k))
      (orderedList_pos hφ (List.getElem_mem k.isLt)).le
  have hrow (j : Fin n) : E.orderedUtility φ W P.payment j ≤ E.orderedUtility φ W Q.payment j :=
    neg_le_neg (sum_le_sum (fun k _ => hterm j k))
  have hne : xs i ≠ [] := fun hnil => by
    have hm : φ ∈ xs i := orderedList_mem.mpr (Or.inl rfl)
    simp [hnil] at hm
  let k₀ : Fin (xs i).length := ⟨0, List.length_pos_iff.mpr hne⟩
  have htake (ys : List ℝ) : (ys.take 1).sum = ys.headD 0 := by
    cases ys <;> simp
  have hbase : height i k₀ = E.phantomReserve φ W i := by
    change ((xs i).take 1).sum = _
    rw [htake, orderedList_head hφ i]
  have hfirst : term Q i k₀ < term P i k₀ := by
    unfold term
    rw [hbase, clipRate_paymentSystem Q i, clipRate_paymentSystem P i]
    exact mul_lt_mul_of_pos_left hstrict (orderedList_pos hφ (List.getElem_mem k₀.isLt))
  have hrow_strict : E.orderedUtility φ W P.payment i < E.orderedUtility φ W Q.payment i :=
    neg_lt_neg (sum_lt_sum (fun k _ => hterm i k) ⟨k₀, mem_univ _, hfirst⟩)
  have hstrictScore : E.orderedScore q φ W P.payment < E.orderedScore q φ W Q.payment :=
    sub_lt_sub_right (sum_lt_sum (fun j _ => hrow j) ⟨i, mem_univ _, hrow_strict⟩) _
  exact (not_lt_of_ge (h.2 W Q hweak).1) hstrictScore

end AdditamentPB
