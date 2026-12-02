import BalancedFairDivision.Addendum.ItemsThreePackingConnectivity
import BalancedFairDivision.Addendum.ItemsThreeFixedCreditSpec
import BalancedFairDivision.Addendum.ItemsThreeCreditShelling

/-! The lower credit fiber retracts to the packing complex with the selected credits. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeLowerCredit

open ItemsThreeModel ItemsThreePackingSpec ItemsThreePackingBase ItemsThreePackingConnectivity
open ItemsThreeFixedCreditSpec ItemsThreeCreditShelling ItemsThreeOrderHomotopy
open ItemsThreePoolRealization FairDivision.Topology FairDivision.Topology.NerveConnectivity
open scoped BigOperators

theorem stock_relations {n m : ℕ} (hn : 2 ≤ n) (hm : n < m) :
    let q := upperSize n m
    let d := n * q - m
    1 ≤ q - 1 ∧ d < n ∧ m = n * (q - 1) + (n - d) := by
  dsimp only
  have positive : 0 < n := by omega
  have division := Nat.div_add_mod m n
  have rem := Nat.mod_lt m positive
  have floor_pos : 1 ≤ m / n := (Nat.le_div_iff_mul_le positive).mpr (by simpa using hm.le)
  have enough : m ≤ n * upperSize n m ∧ n * upperSize n m < m + n := by
    by_cases zero : m % n = 0
    · simp only [upperSize, zero, ite_true, add_zero]
      omega
    · simp only [upperSize, zero, ite_false, Nat.mul_add, Nat.mul_one]
      omega
  have q_large : 1 < upperSize n m := by
    by_cases zero : m % n = 0
    · have floor_large : 1 < m / n := by
        by_contra! not_large
        have one : m / n = 1 := by omega
        rw [one, zero] at division
        simp at division
        omega
      simpa [upperSize, zero] using floor_large
    · simp [upperSize, zero]
      omega
  have stock : n * upperSize n m = n * (upperSize n m - 1) + n := by
    calc
      n * upperSize n m = n * ((upperSize n m - 1) + 1) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ upperSize n m)]
      _ = _ := by simp [Nat.mul_add]
  omega

private theorem order_realize_comp {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]
    [Preorder A] [Preorder B] [Preorder D] (f : A →o B) (g : B →o D) :
    (realizeOrderMap g).comp (realizeOrderMap f) = realizeOrderMap (g.comp f) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact stdSimplex.map_comp_apply f g x.val

private theorem order_realize_id (A : Type*) [Fintype A] [Preorder A] :
    realizeOrderMap (OrderHom.id : A →o A) = ContinuousMap.id (PoolPoint A) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact stdSimplex.map_id_apply x.val

theorem lowerCreditComplex_nullConnected {n m columns : ℕ} (hn : 2 ≤ n) (hm : n < m)
    (label : Fin columns → Fin n)
    (hlabel : ∀ s, 1 ≤ (Finset.univ.filter (fun c => label c = s)).card ∧
      (Finset.univ.filter (fun c => label c = s)).card ≤ 2)
    (T : Finset (Fin n)) (hT : T.card ≤ n * upperSize n m - m) :
    NullConnectedSet (n - (n * upperSize n m - m) + T.card - 1)
      (simplicialRealization (lowerCreditComplex (m := m) (short := upperSize n m - 1)
        (dummy := n * upperSize n m - m) label T)) := by
  classical
  let short := upperSize n m - 1
  let dummy := n * upperSize n m - m
  let degree := n - dummy + T.card - 1
  obtain ⟨short_pos, dummy_lt, decomposition⟩ := stock_relations hn hm
  let code (s : Fin n) : Fin 2 := if s ∈ T then 1 else 0
  have code_val (s : Fin n) : (code s : ℕ) = if s ∈ T then 1 else 0 := by
    by_cases hs : s ∈ T <;> simp [code, hs]
  have code_sum : (∑ s, (code s : ℕ)) = T.card := by
    simp_rw [code_val]
    rw [Finset.sum_boole]
    simp
  obtain ⟨problem, total, hSpec⟩ := exists_fixedCreditSpec (m := m) label hlabel short T
  have budget : totalMinimum problem + T.card = n * short := by
    rw [total, ← code_sum, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Fin n, short := by
        apply Finset.sum_congr rfl
        intro s _
        have enough : (code s : ℕ) ≤ short := by
          have bound := (code s).isLt
          change 1 ≤ short at short_pos
          omega
        simpa only [code_val] using (Nat.sub_add_cancel enough)
      _ = _ := by simp
  have enough : totalMinimum problem + degree + 1 ≤ m := by
    change dummy < n at dummy_lt
    change m = n * short + (n - dummy) at decomposition
    dsimp only [degree]
    omega
  have packed_connected := packingComplex_nullConnected m degree problem enough
  let good (x : OrderedColumns m columns) : Prop :=
    (∀ c, problem.minimum c ≤ (x.val c).card) ∧
    ∀ p ∈ problem.pairs, problem.quota p ≤ (x.val p.1).card + (x.val p.2).card
  have packed_iff (x : OrderedColumns m columns) :
      good x ↔ ∀ s : Fin n, short ≤
        (∑ c, if label c = s then (x.val c).card else 0) + (code s : ℕ) := by
    simp_rw [code_val]
    rw [← hSpec x]
    change good x ↔ ({x} : Finset (OrderedColumns m columns)) ∈ constrainedComplex good
    change good x ↔
      (({x} : Finset (OrderedColumns m columns)) ∈ poolOrderComplex _) ∧
        ∀ y ∈ ({x} : Finset (OrderedColumns m columns)), good y
    simp [mem_poolOrderComplex_iff]
  let Pack := {x : OrderedColumns m columns // good x}
  let R := OrderedRounding m short dummy label
  let Low := {x : R // roundingCredits x ⊆ T}
  letI : Fintype Pack := Fintype.ofFinite _
  letI : Fintype Low := Fintype.ofFinite _
  obtain ⟨w⟩ := packed_connected.1
  obtain ⟨x, hx⟩ := finiteSimplexSupport_nonempty w.val
  letI : Nonempty Pack := ⟨⟨x, w.property.2 x hx⟩⟩
  have code_larger (x : Low) (s : Fin n) : x.val.val.2 s ≤ code s := by
    change (x.val.val.2 s).val ≤ (code s).val
    rw [code_val]
    have bound := (x.val.val.2 s).isLt
    by_cases hs : s ∈ T
    · simp [hs]
      omega
    · have bit_ne : (x.val.val.2 s).val ≠ 1 := by
        intro value
        have credit : s ∈ roundingCredits x.val := by
          change s ∈ Finset.univ.filter (fun t => x.val.val.2 t = 1)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
          exact value
        exact hs (x.property credit)
      simp [hs]
      omega
  let forget (x : Low) : Pack := by
    let cols : OrderedColumns m columns := ⟨x.val.val.1, x.val.property.1, x.val.property.2.1⟩
    refine ⟨cols, (packed_iff cols).mpr ?_⟩
    intro s
    have quota := x.val.property.2.2.1 s
    have larger : (x.val.val.2 s : ℕ) ≤ (code s : ℕ) := code_larger x s
    dsimp [cols]
    exact quota.trans (Nat.add_le_add_left larger _)
  let insert (x : Pack) : Low := by
    let data : R :=
      ⟨(x.val.val, code), x.val.property.1, x.val.property.2,
        (packed_iff x.val).mp x.property, code_sum.trans_le hT⟩
    refine ⟨data, ?_⟩
    intro s hs
    have value : code s = 1 := (Finset.mem_filter.mp hs).2
    by_contra absent
    simp [code, absent] at value
  let drop : Low →o Pack := ⟨forget, fun _ _ h => h.1⟩
  let raise : Pack →o Low := ⟨insert, fun _ _ h => ⟨h, fun _ => le_rfl⟩⟩
  have section_eq : drop.comp raise = (OrderHom.id : Pack →o Pack) := by
    ext x
    rfl
  have above (x : Low) : x ≤ raise.comp drop x := ⟨fun _ => le_rfl, code_larger x⟩
  have pack_through : NullConnectedSpace degree (PoolPoint Pack) :=
    NullConnectedSpace.ofHomotopyEquiv (restrictedOrderHomeomorph good).toHomotopyEquiv.symm
      packed_connected
  have low_through : NullConnectedSpace degree (PoolPoint Low) := by
    apply NullConnectedSpace.ofRetraction (realizeOrderMap drop) (realizeOrderMap raise) _ _ pack_through
    · rw [order_realize_comp, section_eq, order_realize_id]
    · rw [order_realize_comp, ← order_realize_id Low]
      exact (orderMap_homotopic_of_le _ _ above).symm
  letI : Nonempty Low := ⟨raise (Classical.choice (inferInstance : Nonempty Pack))⟩
  exact NullConnectedSpace.ofHomotopyEquiv
    (restrictedOrderHomeomorph (fun x : R => roundingCredits x ⊆ T)).toHomotopyEquiv low_through

end FairDivision.BF.Addendum.ItemsThreeLowerCredit
