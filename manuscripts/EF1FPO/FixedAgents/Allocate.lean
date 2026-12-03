import EF1FPO.FixedAgents.Preparation
import EF1FPO.Core.Weights

/-! With fixed agent count the verified forest injection bounds the number of
contested goods by the number of agents. Enumerate the owners of those goods and
test spending bands. Original-column recovery is a single traversal. -/

set_option autoImplicit false

namespace EF1FPO.FixedAgents

open ArithmeticPrograms
open scoped BigOperators

private def columnRecord {R : Type} {M : Type → Type} [Monad M] {n m : ℕ}
    (ops : Arithmetic R M) (hn : 0 < n) (v : Fin n → Fin m → R) (w : Fin n → R)
    (g : Fin m) : M (R × List (Fin n)) := do
  let bids ← Arithmetic.tabulate (fun i => ops.mul (w i) (v i g))
  let wins ← Arithmetic.tabulate fun i => do
    let row ← Arithmetic.tabulate fun j => ops.le (bids j) (bids i)
    return (List.finRange n).all row
  let highest := (List.finRange n).filter wins
  return (bids (highest.headD ⟨0, hn⟩), highest)

private def contested {R : Type} {n m : ℕ} (cols : Fin m → R × List (Fin n)) : List (Fin m) :=
  (List.finRange m).filter (fun g => decide (1 < (cols g).2.length))

private def ownerOptions (n : ℕ) : (r : ℕ) → List (Fin r → Fin n)
  | 0 => [Fin.elim0]
  | r + 1 => (List.finRange n).flatMap (fun i => (ownerOptions n r).map (Fin.cons i))

private def chooseOwner {R : Type} {n m : ℕ} (hn : 0 < n)
    (cols : Fin m → R × List (Fin n)) (shared : List (Fin m))
    (selection : Fin n → Fin n) (g : Fin m) : Fin n :=
  if h : g ∈ shared ∧ shared.idxOf g < n then selection ⟨shared.idxOf g, h.2⟩
  else (cols g).2.headD ⟨0, hn⟩

private def budgetOK {R : Type} {M : Type → Type} [Monad M]
    (ops : Arithmetic R M) (prices : List R) : M Bool := do
  let total ← ops.sumList prices
  let maxPrice ← ops.maxList prices
  let remaining ← ops.sub total maxPrice
  let covers ← ops.le ops.one total
  let trims ← ops.le remaining ops.one
  return covers && trims

private def testOwners {R : Type} {M : Type → Type} [Monad M] {n m : ℕ}
    (ops : Arithmetic R M) (cols : Fin m → R × List (Fin n))
    (owners : Fin m → Fin n) : M Bool := do
  if (List.finRange m).all (fun g => (cols g).2.contains (owners g)) then
    let checks ← Arithmetic.tabulate (fun i : Fin n =>
      budgetOK ops (((List.finRange m).filter (fun g => owners g == i)).map (fun g => (cols g).1)))
    return (List.finRange n).all checks
  else return false

def roundAlg {R : Type} {M : Type → Type} [Monad M] {n m : ℕ} (ops : Arithmetic R M)
    (hn : 0 < n) (v : Fin n → Fin m → R) (w : Fin n → R) : M (Fin m → Fin n) := do
  let cols ← Arithmetic.tabulate (columnRecord ops hn v w)
  let shared := contested cols
  let selection ← (ownerOptions n n).findM? (fun selection =>
    testOwners ops cols (chooseOwner hn cols shared selection))
  return chooseOwner hn cols shared (selection.getD (fun _ => ⟨0, hn⟩))

private theorem columnRecord_highest (I : Instance) (w : I.Agent → ℚ) (g : I.Good) :
    let c := (columnRecord Arithmetic.counted I.hn I.v w g).value
    c.2.Nodup ∧ (∀ i, i ∈ c.2 ↔ I.IsHighestBidder (fun j => (w j : ℝ)) i g) := by
  let win (i : I.Agent) := (List.finRange I.n).all
    (fun j => decide (w j * I.v j g ≤ w i * I.v i g))
  have bidders : (columnRecord Arithmetic.counted I.hn I.v w g).value.2 =
      (List.finRange I.n).filter win := by
    simp only [columnRecord, Counted.value_bind, Counted.value_pure,
      Arithmetic.tabulate_value, Arithmetic.counted, win]
    congr 1
    funext i
    rw [Arithmetic.tabulate_value, Counted.value_bind, Counted.value_pure]
    congr 1
    funext j
    rw [Arithmetic.tabulate_value]
  change _ ∧ ∀ i, i ∈ (columnRecord Arithmetic.counted I.hn I.v w g).value.2 ↔ _
  rw [bidders]
  refine ⟨(List.nodup_finRange I.n).filter _, ?_⟩
  intro i
  simp only [List.mem_filter, List.mem_finRange, true_and, win, List.all_eq_true, decide_eq_true_eq,
    true_implies, Instance.IsHighestBidder, Instance.bid]
  constructor
  · intro h j
    exact_mod_cast h j
  · intro h j
    exact_mod_cast h j

private theorem headD_mem_of_nonempty {α : Type} {xs : List α} (d : α) (h : xs ≠ []) :
    xs.headD d ∈ xs := by
  cases xs <;> simp_all

private theorem columnRecord_price (I : Instance) (w : I.Agent → ℚ) (g : I.Good) :
    (((columnRecord Arithmetic.counted I.hn I.v w g).value.1 : ℚ) : ℝ) =
      I.price (fun j => (w j : ℝ)) g := by
  let c := (columnRecord Arithmetic.counted I.hn I.v w g).value
  let default : I.Agent := ⟨0, I.hn⟩
  have hHighest : ∀ i, i ∈ c.2 ↔ I.IsHighestBidder (fun j => (w j : ℝ)) i g :=
    (columnRecord_highest I w g).2
  obtain ⟨i, hi⟩ := I.exists_highest_bidder (fun j => (w j : ℝ)) g
  have hne := List.ne_nil_of_mem ((hHighest i).2 hi)
  have howner := (hHighest (c.2.headD default)).1 (headD_mem_of_nonempty default hne)
  have hvalue : c.1 = w (c.2.headD default) * I.v (c.2.headD default) g := by
    simp [c, default, columnRecord, Arithmetic.tabulate_value, Arithmetic.counted]
  rw [show (columnRecord Arithmetic.counted I.hn I.v w g).value.1 = c.1 from rfl,
    hvalue, Rat.cast_mul]
  exact (I.highest_bidder_iff_bid_eq_price _ _ _).1 howner

private theorem columnRecord_cost {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ) (g : Fin m) :
    (columnRecord Arithmetic.counted hn v w g).cost = n + n * n := by
  simp [columnRecord, Arithmetic.tabulate_cost, Arithmetic.counted]

private theorem two_members_iff_length {α : Type} {xs : List α} (hx : xs.Nodup) :
    1 < xs.length ↔ ∃ a b, a ≠ b ∧ a ∈ xs ∧ b ∈ xs := by
  cases xs with
  | nil => simp
  | cons a xs =>
    cases xs with
    | nil => simp
    | cons b ys =>
      have hne : a ≠ b := fun h => (List.nodup_cons.mp hx).1 (by simp [h])
      exact ⟨fun _ => ⟨a, b, hne, by simp, by simp⟩, fun _ => by simp⟩

private theorem contested_spec (I : Instance) (w : I.Agent → ℚ)
    (cols : I.Good → ℚ × List I.Agent)
    (hc : ∀ g, cols g = (columnRecord Arithmetic.counted I.hn I.v w g).value)
    (g : I.Good) :
    g ∈ contested cols ↔ ∃ i j, i ≠ j ∧
      I.IsHighestBidder (fun k => (w k : ℝ)) i g ∧
      I.IsHighestBidder (fun k => (w k : ℝ)) j g := by
  have hh := columnRecord_highest I w g
  have hnd : (cols g).2.Nodup := by rw [hc]; exact hh.1
  have hm (i : I.Agent) : i ∈ (cols g).2 ↔ I.IsHighestBidder (fun k => (w k : ℝ)) i g := by
    rw [hc]
    exact hh.2 i
  simp [contested, two_members_iff_length hnd, hm]

private theorem contested_bound (I : Instance) (w : I.Agent → ℚ)
    (cols : I.Good → ℚ × List I.Agent)
    (hc : ∀ g, cols g = (columnRecord Arithmetic.counted I.hn I.v w g).value)
    (hforest : I.IsForest (fun i => (w i : ℝ))) :
    (contested cols).length ≤ I.n := by
  let shared := contested cols
  have hnd : shared.Nodup := (List.nodup_finRange I.m).filter _
  obtain ⟨f, hfi, _⟩ := I.exists_distinct_shared_owners _ hforest
  let e (k : Fin shared.length) : I.Agent :=
    f ⟨shared.get k, (contested_spec I w cols hc _).1 (List.get_mem _ _)⟩
  have he : Function.Injective e := by
    intro i j h
    exact hnd.injective_get (congrArg Subtype.val (hfi h))
  simpa using Fintype.card_le_of_injective e he

private theorem ownerOptions_complete (n r : ℕ) (f : Fin r → Fin n) :
    f ∈ ownerOptions n r := by
  induction r with
  | zero =>
    have : f = Fin.elim0 := funext fun i => i.elim0
    simp [ownerOptions, this]
  | succ r ih =>
    simp only [ownerOptions, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    exact ⟨f 0, Fin.tail f, ih _, Fin.cons_self_tail f⟩

private theorem ownerOptions_length (n r : ℕ) :
    (ownerOptions n r).length = n ^ r := by
  induction r with
  | zero => simp [ownerOptions]
  | succ r ih =>
    simp [ownerOptions, List.length_flatMap, ih, pow_succ, mul_comm]

private theorem selection_for_supported (I : Instance) (w : I.Agent → ℚ)
    (cols : I.Good → ℚ × List I.Agent)
    (hc : ∀ g, cols g = (columnRecord Arithmetic.counted I.hn I.v w g).value)
    (hlen : (contested cols).length ≤ I.n) (A : I.Allocation)
    (hA : I.IsSupported (fun i => (w i : ℝ)) A) :
    ∃ selection, chooseOwner I.hn cols (contested cols) selection = A := by
  let shared := contested cols
  let selection (j : Fin I.n) : I.Agent :=
    if h : j.val < shared.length then A (shared[j.val]'h) else ⟨0, I.hn⟩
  refine ⟨selection, funext fun g => ?_⟩
  by_cases hg : g ∈ shared
  · have hidx := List.idxOf_lt_length_of_mem hg
    have hnidx := hidx.trans_le hlen
    unfold chooseOwner
    rw [dite_eq_left ⟨hg, hnidx⟩]
    change selection ⟨shared.idxOf g, hnidx⟩ = A g
    simp only [selection, dite_eq_left hidx, List.getElem_idxOf hidx]
  · have hHighest (i : I.Agent) :
        i ∈ (cols g).2 ↔ I.IsHighestBidder (fun j => (w j : ℝ)) i g := by
      rw [hc]
      exact (columnRecord_highest I w g).2 i
    have howner := (hHighest (A g)).2 (hA g)
    have hfirst := headD_mem_of_nonempty (⟨0, I.hn⟩ : I.Agent) (List.ne_nil_of_mem howner)
    have hhead : (cols g).2.headD ⟨0, I.hn⟩ = A g := by
      by_contra hne
      exact hg ((contested_spec I w cols hc g).2
        ⟨_, _, hne, (hHighest _).1 hfirst, hA g⟩)
    unfold chooseOwner
    rw [dite_eq_right (fun h => hg h.1)]
    exact hhead

private theorem foldCountedValue {α β : Type} (step : β → α → Counted β)
    (xs : List α) (start : β) :
    (xs.foldlM step start).value = xs.foldl (fun v x => (step v x).value) start := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih => simp [List.foldlM_cons, ih]

private theorem countedMaxStep (x y : ℚ) :
    Arithmetic.counted.maximum x y = ⟨max x y, 1⟩ := by
  by_cases h : x ≤ y <;> simp [Arithmetic.maximum, Arithmetic.counted, h, max_def, Counted.ext_iff]

private theorem countedSumValue (xs : List ℚ) :
    (Arithmetic.counted.sumList xs).value = xs.sum := by
  rw [Arithmetic.sumList, foldCountedValue, List.sum_eq_foldl]
  rfl

private theorem countedMaxValue (xs : List ℚ) :
    (Arithmetic.counted.maxList xs).value = xs.foldl max 0 := by
  rw [Arithmetic.maxList, foldCountedValue]
  simp only [countedMaxStep]
  rfl

private theorem budgetOK_value (xs : List ℚ) :
    (budgetOK Arithmetic.counted xs).value = true ↔
      1 ≤ xs.sum ∧ xs.sum - xs.foldl max 0 ≤ 1 := by
  simp only [budgetOK, Counted.value_bind, Counted.value_pure, countedSumValue, countedMaxValue]
  simp [Arithmetic.counted]

private theorem budgetOK_cost (xs : List ℚ) :
    (budgetOK Arithmetic.counted xs).cost ≤ 2 * xs.length + 3 := by
  have hSum : (Arithmetic.counted.sumList xs).cost ≤ xs.length := by
    unfold Arithmetic.sumList
    simpa using Counted.foldlM_cost_le (xs := xs) (f := Arithmetic.counted.add)
      (C := 1) (fun _ _ _ => le_rfl) Arithmetic.counted.zero
  have hMax : (Arithmetic.counted.maxList xs).cost ≤ xs.length := by
    unfold Arithmetic.maxList
    simpa using Counted.foldlM_cost_le (xs := xs) (f := Arithmetic.counted.maximum)
      (C := 1) (fun _ _ _ => by rw [countedMaxStep]) Arithmetic.counted.zero
  simp only [budgetOK, Counted.cost_bind, Counted.cost_pure]
  change (Arithmetic.counted.sumList xs).cost + ((Arithmetic.counted.maxList xs).cost + 3) ≤ _
  omega

private def assignedGoods {n m : ℕ} (owners : Fin m → Fin n) (i : Fin n) : List (Fin m) :=
  (List.finRange m).filter (fun g => owners g == i)

private theorem assignedGoods_finset {n m : ℕ} (owners : Fin m → Fin n) (i : Fin n) :
    (assignedGoods owners i).toFinset = FairDivision.bundle owners i := by
  ext g
  simp [assignedGoods, FairDivision.bundle]

private theorem budgetOK_bands (I : Instance) (w : I.Agent → ℚ)
    (hw : I.Positive (fun i => (w i : ℝ))) (cols : I.Good → ℚ × List I.Agent)
    (hc : ∀ g, cols g = (columnRecord Arithmetic.counted I.hn I.v w g).value)
    (A : I.Allocation) (i : I.Agent) :
    let wr : I.Weights := fun j => (w j : ℝ)
    let B := FairDivision.bundle A i
    (budgetOK Arithmetic.counted ((assignedGoods A i).map (fun g => (cols g).1))).value =
      true ↔ 1 ≤ I.bundlePrice wr B ∧ I.trim wr B ≤ 1 := by
  let wr : I.Weights := fun j => (w j : ℝ)
  let B := FairDivision.bundle A i
  let gs := assignedGoods A i
  let xs := gs.map (fun g => (cols g).1)
  have hPrice (g : I.Good) : (((cols g).1 : ℚ) : ℝ) = I.price wr g := by
    rw [hc]
    exact columnRecord_price I w g
  have hMem (g : I.Good) : g ∈ gs ↔ g ∈ B := by
    change g ∈ assignedGoods A i ↔ g ∈ FairDivision.bundle A i
    rw [← assignedGoods_finset A i, List.mem_toFinset]
  have hnd : gs.Nodup := (List.nodup_finRange I.m).filter _
  have hSum : (xs.sum : ℝ) = I.bundlePrice wr B := by
    rw [Rat.cast_list_sum]
    change ((gs.map _).map _).sum = _
    simp only [List.map_map, Function.comp_def, hPrice, Instance.bundlePrice]
    rw [← List.sum_toFinset _ hnd, assignedGoods_finset A i]
  have hTrim : ((xs.sum - xs.foldl max 0 : ℚ) : ℝ) = I.trim wr B := by
    unfold Instance.trim
    by_cases hB : B.Nonempty
    · rw [dite_eq_left hB, Rat.cast_sub, hSum]
      have hxs : xs ≠ [] := by
        obtain ⟨g, hg⟩ := hB
        exact List.ne_nil_of_mem (List.mem_map.mpr ⟨g, (hMem g).2 hg, rfl⟩)
      have hmaxMem := List.max_mem hxs
      obtain ⟨gMax, hgMax, hMaxEq⟩ := List.mem_map.mp hmaxMem
      have hNonneg : 0 ≤ xs.max hxs := by
        have hPriceNonneg : 0 ≤ (cols gMax).1 := by
          exact_mod_cast (show (0 : ℝ) ≤ (((cols gMax).1 : ℚ) : ℝ) by
            rw [hPrice]
            exact I.price_nonneg wr hw gMax)
        exact hMaxEq ▸ hPriceNonneg
      rw [List.foldl_max_eq_max hxs, max_eq_right hNonneg]
      congr 1
      apply le_antisymm
      · rw [← hMaxEq, hPrice]
        exact Finset.le_sup' (I.price wr) ((hMem gMax).1 hgMax)
      · refine Finset.sup'_le hB _ ?_
        intro g hg
        rw [← hPrice]
        have hle := List.le_max_of_mem
          (show (cols g).1 ∈ xs from List.mem_map.mpr ⟨g, (hMem g).2 hg, rfl⟩)
        exact_mod_cast hle
    · rw [dite_eq_right hB]
      have hgs : gs = [] := by
        cases hList : gs with
        | nil => rfl
        | cons g _ => exact (hB ⟨g, (hMem g).1 (by simp [hList])⟩).elim
      simp [xs, hgs]
  change (budgetOK Arithmetic.counted xs).value = true ↔ _
  rw [budgetOK_value, ← hSum, ← hTrim]
  constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> assumption_mod_cast

private theorem testOwners_success (I : Instance) (w : I.Agent → ℚ)
    (hw : I.Positive (fun i => (w i : ℝ))) (cols : I.Good → ℚ × List I.Agent)
    (hc : ∀ g, cols g = (columnRecord Arithmetic.counted I.hn I.v w g).value)
    (A : I.Allocation) :
    let wr : I.Weights := fun j => (w j : ℝ)
    (testOwners Arithmetic.counted cols A).value = true ↔ I.IsSupported wr A ∧ I.Bands wr A 1 := by
  have support (g : I.Good) :
      (cols g).2.contains (A g) = true ↔ I.IsHighestBidder (fun j => (w j : ℝ)) (A g) g := by
    rw [hc, List.contains_iff_mem]
    exact (columnRecord_highest I w g).2 _
  have guard : (List.finRange I.m).all (fun g => (cols g).2.contains (A g)) = true ↔
      I.IsSupported (fun j => (w j : ℝ)) A := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, support, Instance.IsSupported]
  have budget (i : I.Agent) :
      (budgetOK Arithmetic.counted ((assignedGoods A i).map (fun g => (cols g).1))).value =
        true ↔ 1 ≤ I.bundlePrice (fun j => (w j : ℝ)) (FairDivision.bundle A i) ∧
          I.trim (fun j => (w j : ℝ)) (FairDivision.bundle A i) ≤ 1 :=
    budgetOK_bands I w hw cols hc A i
  by_cases h : (List.finRange I.m).all (fun g => (cols g).2.contains (A g)) = true
  · simp only [testOwners, h, ite_true, Counted.value_bind, Counted.value_pure,
      List.all_eq_true, Arithmetic.tabulate_value, List.mem_finRange, true_implies]
    change (∀ i, (budgetOK Arithmetic.counted ((assignedGoods A i).map
      (fun g => (cols g).1))).value = true) ↔ _
    simp only [budget, Instance.Bands, Instance.UpperBand, Instance.LowerBand, forall_and,
      guard.1 h, true_and]
  · simp only [testOwners, ite_eq_right h, Counted.value_pure, mt guard.2 h,
      false_and, Bool.false_eq_true]

set_option maxHeartbeats 1000000 in
private theorem testOwners_cost {n m : ℕ} (cols : Fin m → ℚ × List (Fin n))
    (A : Fin m → Fin n) :
    (testOwners Arithmetic.counted cols A).cost ≤ n * (2 * m + 3) := by
  have step (i : Fin n) :
      (budgetOK Arithmetic.counted ((assignedGoods A i).map (fun g => (cols g).1))).cost ≤
        2 * m + 3 := by
    have hlen : (assignedGoods A i).length ≤ m := by
      simpa [assignedGoods] using
        List.length_filter_le (fun g => A g == i) (List.finRange m)
    have hb := budgetOK_cost ((assignedGoods A i).map (fun g => (cols g).1))
    rw [List.length_map] at hb
    omega
  unfold testOwners
  split
  · simp only [Counted.cost_bind, Counted.cost_pure, Nat.add_zero, Arithmetic.tabulate_cost]
    calc
      _ ≤ (∑ _ : Fin n, (2 * m + 3)) := Finset.sum_le_sum fun i _ => step i
      _ = _ := by simp
  · simp

private theorem findCounted_value {α : Type} (test : α → Counted Bool) (xs : List α) :
    (xs.findM? test).value = xs.find? (fun a => (test a).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : (test x).value <;> simp [List.findM?, h, ih]

private theorem findCounted_cost {α : Type} (test : α → Counted Bool) (xs : List α)
    (C : ℕ) (hTest : ∀ a, (test a).cost ≤ C) :
    (xs.findM? test).cost ≤ xs.length * C := by
  induction xs with
  | nil => simp [List.findM?]
  | cons x xs ih =>
    simp only [List.findM?, Counted.cost_bind, List.length_cons, Nat.succ_mul]
    cases h : (test x).value
    · change (test x).cost + (xs.findM? test).cost ≤ _
      have hbound := hTest x
      omega
    · change (test x).cost + 0 ≤ _
      have hbound := hTest x
      omega

set_option maxHeartbeats 2000000 in
theorem round_certified (n : ℕ) : ∃ C : ℕ, ∀ (I : Instance) (_ : I.n = n)
    (w : I.Agent → ℚ), let wr : I.Weights := fun i => (w i : ℝ)
    I.Positive wr → I.IsForest wr → I.Covers wr → I.ForcedFeasible wr →
    let run := roundAlg Arithmetic.counted I.hn I.v w
    run.cost ≤ C * (I.m + 1) ∧ I.IsSupported wr run.value ∧ I.IsEF1 run.value := by
  refine ⟨n + n * n + n ^ n * n * 5, ?_⟩
  intro I hn w wr hw hforest hcover hforced
  subst n
  let cols := (Arithmetic.tabulate (columnRecord Arithmetic.counted I.hn I.v w)).value
  have hc (g : I.Good) : cols g = (columnRecord Arithmetic.counted I.hn I.v w g).value :=
    Arithmetic.tabulate_value _ _
  let shared := contested cols
  let test (selection : I.Agent → I.Agent) :=
    testOwners Arithmetic.counted cols (chooseOwner I.hn cols shared selection)
  let options := ownerOptions I.n I.n
  have hColsCost : (Arithmetic.tabulate (columnRecord Arithmetic.counted I.hn I.v w)).cost =
      I.m * (I.n + I.n * I.n) := by
    simp [Arithmetic.tabulate_cost, columnRecord_cost]
  have hOptionsCost : (options.findM? test).cost ≤ I.n ^ I.n * (I.n * (2 * I.m + 3)) := by
    simpa [options, ownerOptions_length] using
      findCounted_cost test options (I.n * (2 * I.m + 3))
        (fun a => testOwners_cost cols (chooseOwner I.hn cols shared a))
  have hbudget : I.n ^ I.n * (I.n * (2 * I.m + 3)) ≤ I.n ^ I.n * I.n * 5 * (I.m + 1) := by
    calc
      _ = (I.n ^ I.n * I.n) * (2 * I.m + 3) := by ac_rfl
      _ ≤ (I.n ^ I.n * I.n) * (5 * (I.m + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ac_rfl
  have hCost : (roundAlg Arithmetic.counted I.hn I.v w).cost ≤
      (I.n + I.n * I.n + I.n ^ I.n * I.n * 5) * (I.m + 1) := by
    simp only [roundAlg, Counted.cost_bind, Counted.cost_pure, Nat.add_zero]
    rw [hColsCost]
    change I.m * (I.n + I.n * I.n) + (options.findM? test).cost ≤ _
    calc
      _ ≤ (I.n + I.n * I.n) * (I.m + 1) + I.n ^ I.n * I.n * 5 * (I.m + 1) :=
        Nat.add_le_add
          (by rw [Nat.mul_comm I.m]; exact Nat.mul_le_mul_left _ (Nat.le_succ _))
          (hOptionsCost.trans hbudget)
      _ = _ := by simp only [Nat.add_mul]
  have hlen := contested_bound I w cols hc hforest
  obtain ⟨A, hSupport, hBands⟩ := I.round_on_forest wr hw hforest hcover hforced
  obtain ⟨selection, hSelection⟩ := selection_for_supported I w cols hc hlen A hSupport
  have hTest : (test selection).value = true := by
    unfold test
    rw [hSelection]
    exact (testOwners_success I w hw cols hc A).2 ⟨hSupport, hBands⟩
  have hSome : ∃ s, options.find? (fun a => (test a).value) = some s := by
    cases h : options.find? (fun a => (test a).value) with
    | none =>
      exact False.elim ((List.find?_eq_none.mp h selection (ownerOptions_complete _ _ _)) hTest)
    | some s => exact ⟨s, rfl⟩
  obtain ⟨s, hs⟩ := hSome
  have hSelected : (test s).value = true := List.find?_some (p := fun a => (test a).value) hs
  have hChosen := (testOwners_success I w hw cols hc (chooseOwner I.hn cols shared s)).1
    hSelected
  have hRun : (roundAlg Arithmetic.counted I.hn I.v w).value =
      chooseOwner I.hn cols shared s := by
    simp only [roundAlg, Counted.value_bind, Counted.value_pure]
    change chooseOwner I.hn cols shared ((options.findM? test).value.getD _) = _
    rw [findCounted_value, hs]
    rfl
  refine ⟨hCost, ?_⟩
  rw [hRun]
  exact ⟨hChosen.1, I.ef1_of_bands wr _ 1 hw hChosen.1 hChosen.2⟩

private def MatchColumn {n : ℕ} (s : Script.Memory)
    (r : Register × List (Fin n)) (q : ℚ × List (Fin n)) : Prop :=
  r.2 = q.2 ∧ s.HasValue r.1 q.1

private theorem roundZero (s : Script.Memory) : s.HasValue .zero 0 := ⟨rfl, by simp⟩
private theorem roundOne (s : Script.Memory) : s.HasValue .one 1 := ⟨rfl, by simp⟩

private theorem columnRecord_refines {n m : ℕ} (hn : 0 < n) {s : Script.Memory}
    {vr : Fin n → Fin m → Register} {vq : Fin n → Fin m → ℚ}
    {wr : Fin n → Register} {wq : Fin n → ℚ}
    (hv : ∀ i g, s.HasValue (vr i g) (vq i g)) (hw : ∀ i, s.HasValue (wr i) (wq i))
    (g : Fin m) :
    Script.Refines MatchColumn s (columnRecord Script.operations hn vr wr g)
      (columnRecord Arithmetic.counted hn vq wq g) := by
  unfold columnRecord
  have bids :
      Script.Refines (fun s r q => ∀ i, s.HasValue (r i) (q i)) s
        (Arithmetic.tabulate (fun i => Script.operations.mul (wr i) (vr i g)))
        (Arithmetic.tabulate (fun i => Arithmetic.counted.mul (wq i) (vq i g))) := by
    refine Script.tabulate_refines (P := Script.Memory.HasValue)
      (fun _ _ _ _ hu h => h.of_extends hu) ?_
    intro u hu i
    exact Script.arithmetic_refines .mul ((hw i).of_extends hu) ((hv i g).of_extends hu)
  refine bids.bind ?_
  intro s₁ rBids qBids h₀₁ hBids
  refine (Script.tabulate_refines (P := fun _ (r q : Bool) => r = q)
    (fun _ _ _ _ _ h => h) ?_).bind ?_
  · intro t ht i
    refine (Script.tabulate_refines (P := fun _ (r q : Bool) => r = q)
      (fun _ _ _ _ _ h => h) ?_).bind ?_
    · intro u hu j
      exact Script.compare_refines .le ((hBids j).of_extends (ht.trans hu))
        ((hBids i).of_extends (ht.trans hu))
    · intro u rs qs hu he
      rw [funext he]
      exact Script.Refines.pure rfl
  · intro t rWins qWins ht he
    rw [funext he]
    exact Script.Refines.pure ⟨rfl, (hBids _).of_extends ht⟩

private theorem priceFold_refines {s : Script.Memory}
    {runR : Register → Register → Script Register} {runQ : ℚ → ℚ → Counted ℚ}
    (step : ∀ u r q x y, u.HasValue r q → u.HasValue x y →
      Script.Refines Script.Memory.HasValue u (runR r x) (runQ q y))
    {rs : List Register} {qs : List ℚ} (hPrices : List.Forall₂ s.HasValue rs qs)
    {r : Register} {q : ℚ} (h : s.HasValue r q) :
    Script.Refines Script.Memory.HasValue s (rs.foldlM runR r) (qs.foldlM runQ q) := by
  induction rs generalizing s qs r q with
  | nil =>
    cases hPrices
    exact Script.Refines.pure h
  | cons rHead rs ih =>
    cases hPrices with
    | @cons _ qHead _ qs hHead hTail =>
      simp only [List.foldlM_cons]
      refine (step s r q rHead qHead h hHead).bind ?_
      intro u ur uq hu hNext
      exact ih (hTail.imp (fun _ _ hc => hc.of_extends hu)) hNext

private theorem priceMax_refines {s : Script.Memory} {r₁ r₂ : Register} {q₁ q₂ : ℚ}
    (h₁ : s.HasValue r₁ q₁) (h₂ : s.HasValue r₂ q₂) :
    Script.Refines Script.Memory.HasValue s (Script.operations.maximum r₁ r₂)
      (Arithmetic.counted.maximum q₁ q₂) := by
  unfold Arithmetic.maximum
  refine (Script.compare_refines .le h₁ h₂).bind ?_
  intro u r q hu he
  subst q
  cases r
  · exact Script.Refines.pure (h₁.of_extends hu)
  · exact Script.Refines.pure (h₂.of_extends hu)

private theorem budgetOK_refines {s : Script.Memory} {rs : List Register} {qs : List ℚ}
    (hPrices : List.Forall₂ s.HasValue rs qs) :
    Script.Refines (fun _ r q => r = q) s (budgetOK Script.operations rs)
      (budgetOK Arithmetic.counted qs) := by
  unfold budgetOK Arithmetic.sumList Arithmetic.maxList
  refine (priceFold_refines (fun _ _ _ _ _ h₁ h₂ => Script.arithmetic_refines .add h₁ h₂)
    hPrices (roundZero s)).bind ?_
  intro s₁ totalR totalQ h₀₁ hTotal
  refine (priceFold_refines (fun _ _ _ _ _ h₁ h₂ => priceMax_refines h₁ h₂)
    (hPrices.imp (fun _ _ h => h.of_extends h₀₁)) (roundZero s₁)).bind ?_
  intro s₂ maxR maxQ h₁₂ hMax
  refine (Script.arithmetic_refines .sub (hTotal.of_extends h₁₂) hMax).bind ?_
  intro s₃ trimR trimQ h₂₃ hTrim
  refine (Script.compare_refines .le (roundOne s₃) (hTotal.of_extends (h₁₂.trans h₂₃))).bind ?_
  intro s₄ cR cQ h₃₄ hCovered
  refine (Script.compare_refines .le (hTrim.of_extends h₃₄) (roundOne s₄)).bind ?_
  intro _ tR tQ _ hTrimmed
  exact Script.Refines.pure (congrArg₂ (· && ·) hCovered hTrimmed)

private theorem priceLists_match {γ : Type} {s : Script.Memory}
    {r : γ → Register} {q : γ → ℚ} (xs : List γ) (h : ∀ g, s.HasValue (r g) (q g)) :
    List.Forall₂ s.HasValue (xs.map r) (xs.map q) := by
  induction xs with
  | nil => exact .nil
  | cons g xs ih => exact .cons (h g) ih

private theorem testOwners_refines {n m : ℕ} {s : Script.Memory}
    {colsR : Fin m → Register × List (Fin n)} {colsQ : Fin m → ℚ × List (Fin n)}
    (h : ∀ g, MatchColumn s (colsR g) (colsQ g)) (A : Fin m → Fin n) :
    Script.Refines (fun _ ar aq => ar = aq) s (testOwners Script.operations colsR A)
      (testOwners Arithmetic.counted colsQ A) := by
  unfold testOwners
  have hGuard : (fun g => (colsR g).2.contains (A g)) = fun g => (colsQ g).2.contains (A g) :=
    funext fun g => congrArg (fun lst : List (Fin n) => lst.contains (A g)) (h g).1
  rw [hGuard]
  split
  · refine (Script.tabulate_refines (P := fun _ (r q : Bool) => r = q)
      (fun _ _ _ _ _ he => he) ?_).bind ?_
    · intro u hu i
      exact budgetOK_refines (priceLists_match (assignedGoods A i) (fun g => (h g).2.of_extends hu))
    · intro _ rs qs _ he
      rw [funext he]
      exact Script.Refines.pure rfl
  · exact Script.Refines.pure rfl

private theorem findOptions_refines {α : Type} {s : Script.Memory}
    {testR : α → Script Bool} {testQ : α → Counted Bool} (xs : List α)
    (test : ∀ u, s.Extends u → ∀ a,
      Script.Refines (fun _ r q => r = q) u (testR a) (testQ a)) :
    Script.Refines (fun _ a b => a = b) s (xs.findM? testR) (xs.findM? testQ) := by
  induction xs generalizing s with
  | nil => exact Script.Refines.pure rfl
  | cons a tail ih =>
    simp only [List.findM?]
    refine (test s (Script.Memory.Extends.refl s) a).bind ?_
    intro u r q hu h
    subst q
    cases r
    · exact ih (fun v hv x => test v (hu.trans hv) x)
    · exact Script.Refines.pure rfl

set_option maxHeartbeats 2000000 in
theorem round_refines {n m : ℕ} (hn : 0 < n) (s : Script.Memory)
    (vr : Fin n → Fin m → Register) (vq : Fin n → Fin m → ℚ)
    (wr : Fin n → Register) (wq : Fin n → ℚ)
    (hv : ∀ i g, s.HasValue (vr i g) (vq i g)) (hw : ∀ i, s.HasValue (wr i) (wq i)) :
    Script.Refines (fun _ ar aq => ar = aq) s (roundAlg Script.operations hn vr wr)
      (roundAlg Arithmetic.counted hn vq wq) := by
  unfold roundAlg
  refine (Script.tabulate_refines (P := MatchColumn)
    (fun _ _ _ _ hu h => ⟨h.1, h.2.of_extends hu⟩) ?_).bind ?_
  · intro u hu g
    exact columnRecord_refines hn (fun i j => (hv i j).of_extends hu)
      (fun i => (hw i).of_extends hu) g
  · intro u colsR colsQ hu hc
    have hShared : contested colsR = contested colsQ := by
      unfold contested
      congr 1
      funext g
      rw [(hc g).1]
    have hOwner (choice : Fin n → Fin n) :
        chooseOwner hn colsR (contested colsR) choice = chooseOwner hn colsQ (contested colsQ) choice := by
      rw [hShared]
      funext g
      unfold chooseOwner
      split
      · rfl
      · rw [(hc g).1]
    refine (findOptions_refines (ownerOptions n n) ?_).bind ?_
    · intro t ht choice
      rw [hOwner]
      exact testOwners_refines (fun g => ⟨(hc g).1, (hc g).2.of_extends ht⟩) _
    · intro _ rs qs _ he
      rw [he]
      exact Script.Refines.pure (hOwner _)

private def writeOwners {α : Type} {n m : ℕ} (key : α → Fin m) (value : α → Fin n)
    (items : List α) (initial : Vector (Fin n) m) : Vector (Fin n) m :=
  items.foldl (fun acc i => acc.set (key i).val (value i) (key i).isLt) initial

private theorem writeOwners_skip {α : Type} {n m : ℕ} (key : α → Fin m) (value : α → Fin n)
    {items : List α} (initial : Vector (Fin n) m) (g : Fin m)
    (hskip : ∀ i ∈ items, key i ≠ g) :
    (writeOwners key value items initial)[g.val] = initial[g.val] := by
  induction items generalizing initial with
  | nil => rfl
  | cons i items ih =>
    unfold writeOwners at *
    simp only [List.foldl_cons]
    rw [ih _ (fun j hj => hskip j (List.mem_cons_of_mem _ hj))]
    exact Vector.getElem_set_ne _ _ (fun h => hskip i (by simp) (Fin.ext h))

private theorem writeOwners_hit {α : Type} {n m : ℕ} (key : α → Fin m) (value : α → Fin n)
    (hk : Function.Injective key) {items : List α} (initial : Vector (Fin n) m)
    {i : α} (hi : i ∈ items) :
    (writeOwners key value items initial)[(key i).val] = value i := by
  classical
  induction items generalizing initial with
  | nil => simp at hi
  | cons j items ih =>
    change (writeOwners key value items (initial.set (key j).val (value j) (key j).isLt))[(key i).val] = value i
    by_cases hit : i ∈ items
    · exact ih _ hit
    · have he : i = j := (List.mem_cons.mp hi).resolve_right hit
      subst j
      rw [writeOwners_skip key value _ (key i) (fun x hx h => hit ((hk h) ▸ hx))]
      exact Vector.getElem_set_self _

private def retainedKey {m : ℕ} (kept : List (Fin m)) : Fin kept.length → Fin m :=
  let arr := kept.toArray
  fun j => arr[j.val]'(by simp [arr])

private theorem retainedKey_eq {m : ℕ} (kept : List (Fin m)) :
    retainedKey kept = kept.get := by
  funext j
  simp [retainedKey]

def restoreOwners {R : Type} {n m : ℕ} (hn : 0 < n) (packet : PreparedPacket R n m)
    (owners : Fin (packet.kept.length + n) → Fin n) : Fin m → Fin n :=
  let initial := Vector.replicate m (⟨0, hn⟩ : Fin n)
  let result := writeOwners (retainedKey packet.kept) (fun j => owners (Fin.castAdd n j))
    (List.finRange packet.kept.length) initial
  fun g => result[g.val]

theorem restore_certified {n m : ℕ} (hn : 0 < n) (a b : V5Preparation.Table n m)
    (packet : PreparedPacket ℚ n m) (h : ∀ i g, 0 ≤ packet.values i g)
    (hp : (packet.asPreparation hn a b h).IsPreparation)
    (owners : Fin (packet.kept.length + n) → Fin n) :
    (packet.asPreparation hn a b h).IsRecoveredAllocation owners (restoreOwners hn packet owners) := by
  constructor
  · intro j
    simp only [restoreOwners, retainedKey_eq]
    exact writeOwners_hit packet.kept.get (fun k => owners (Fin.castAdd n k)) hp.1.injective
      _ (List.mem_finRange _)
  · intro g hg
    have hskip : ∀ j ∈ List.finRange packet.kept.length, packet.kept.get j ≠ g := by
      intro j _ he
      obtain ⟨i, hpos⟩ := (hp.2.1 g).mp ⟨j, he⟩
      exact hpos.ne' (hg i)
    simp only [restoreOwners, retainedKey_eq]
    rw [writeOwners_skip _ _ _ _ hskip]
    simp

end EF1FPO.FixedAgents
