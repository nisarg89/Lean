import EF1FPO.Core.RoundKernel
import EF1FPO.Core.RecoveryWire
import EF1FPO.Core.Weights
import EF1FPO.Core.RationalBounds

/-! Exact forest rounding and owner recovery given the rational ceiling weights. -/

set_option autoImplicit false

namespace EF1FPO.V5Round

variable {I : Instance} {mode : Bool}

def packet (P : Preparation I mode) (q : P.prepared.Agent → ℚ) : RoundData.Packet :=
  ⟨P.prepared, q⟩

def preparedOwners (P : Preparation I mode) (q : P.prepared.Agent → ℚ) : List ℕ :=
  RoundKernel.roundOwners (packet P q).pack

def keptKeys (P : Preparation I mode) : List ℕ := List.ofFn fun k => (P.keptGood k).val

def owners (P : Preparation I mode) (q : P.prepared.Agent → ℚ) : List ℕ :=
  (List.range I.m).map (RecoveryWire.ownerAt (keptKeys P) (preparedOwners P q))

/-- Scan slots in the abstract indexed-table model. Here `n` is the number of agents, `b`
the prepared goods, `m` the original goods, and `k` the retained original goods.
* Packing emits `b` columns, each with `n` bid products and `n` bidder tests. It allows
  `n + 1` maximum folds per column, even without caching the price across tests.
* Initializing each roster scans up to `n` bidders per good.
* Each of the two `n + b` leaf iterations checks both sets of leaves by nested scans. It
  may repeat the chosen bidder/neighbor scan and sum up to `b` prices.
* Each of `b` repair iterations tests `b` candidates, with up to `b` prices per spending scan.
* Recovery checks `k` keys for each original good.
A slot charges constant scalar arithmetic, comparisons and indexed accesses. This is not a
small-step scalar RAM trace or the manuscript's linear rooted traversal bound. -/
def scanSlots (n b m k : ℕ) : ℕ :=
  b * (n * (n + 1) + 3 * n + 1) +
  2 * (n + b * (n + 1)) +
  2 * (n + b) * (2 * n * b + 3 * n + 4 * b + 1) +
  b * (b * (b + 1) + 1) + m * (k + 1)

def Height (B : ℕ) (x : ℚ) : Prop := x.num.natAbs ≤ 2 ^ B ∧ x.den ≤ 2 ^ B

open scoped BigOperators
open OAI.Optimization.LinearProgramming.OracleSpec

theorem ready (P : Preparation I mode) (hP : P.IsPreparation) (q : P.prepared.Agent → ℚ)
    (hq : P.prepared.IsGreatestFeasible P.prepared.cap (fun i => (q i : ℝ))) :
    let w : P.prepared.Weights := fun i => (q i : ℝ)
    P.prepared.Positive w ∧ P.prepared.IsForest w ∧ P.prepared.Covers w ∧
      P.prepared.ForcedFeasible w := by
  let w : P.prepared.Weights := fun i => (q i : ℝ)
  have hw : P.prepared.Positive w := hq.1.1
  have hCap : P.prepared.Positive P.prepared.cap := by intro i; norm_num [Instance.cap]
  obtain ⟨u, hu, hCover, _⟩ :=
    P.prepared.greatest_weights P.prepared.cap hCap (P.prepared_cap_covers hP)
  have hEq : u = w := le_antisymm (hq.2 hu.1) (hu.2 hq.1)
  have hCoverW : P.prepared.Covers w := Eq.mp (congrArg P.prepared.Covers hEq) hCover
  exact ⟨hw, P.prepared_forest hP w hw, hCoverW, hq.1.2.2⟩

private theorem owner_fields_injective : Function.Injective (List.flatMap encodeNat) := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons b ys =>
      have hLen := congrArg List.length h
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
        encodeNat_length] at hLen
      omega
  | cons a xs ih =>
    intro ys h
    cases ys with
    | nil =>
      have hLen := congrArg List.length h
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
        encodeNat_length] at hLen
      omega
    | cons b ys =>
      obtain ⟨rfl, hTail⟩ := (encodeNat_prefix _ _ _ _).mp h
      rw [ih hTail]

theorem preparedOwners_correct (P : Preparation I mode) (hP : P.IsPreparation)
    (q : P.prepared.Agent → ℚ)
    (hq : P.prepared.IsGreatestFeasible P.prepared.cap (fun i => (q i : ℝ))) :
    ∃ A : P.prepared.Allocation,
      preparedOwners P q = List.ofFn (fun g => (A g).val) ∧
      P.prepared.IsSupported (fun i => (q i : ℝ)) A ∧
      P.prepared.Bands (fun i => (q i : ℝ)) A 1 := by
  obtain ⟨hw, hForest, hCover, hForced⟩ := ready P hP q hq
  obtain ⟨A, hSupported, hBands, hEmit⟩ :=
    RoundKernel.round_correct (packet P q) hw hForest hCover hForced
  change (encodeNat P.prepared.n ++ encodeNat P.prepared.m) ++
      (preparedOwners P q).flatMap encodeNat =
    (encodeNat P.prepared.n ++ encodeNat P.prepared.m) ++
      (List.ofFn (fun g => (A g).val)).flatMap encodeNat at hEmit
  exact ⟨A, owner_fields_injective (List.append_cancel_left hEmit), hSupported, hBands⟩

theorem recoverOwners_correct (P : Preparation I mode) (hP : P.IsPreparation)
    (raw : List ℕ) (A : P.prepared.Allocation) (B : I.Allocation)
    (hRaw : raw = List.ofFn (fun g => (A g).val)) (hB : P.IsRecoveredAllocation A B) :
    (List.range I.m).map (RecoveryWire.ownerAt (keptKeys P) raw) =
      List.ofFn (fun g => (B g).val) := by
  have hNodup : (keptKeys P).Nodup := by
    apply List.nodup_ofFn_ofInjective
    intro a b hEq
    exact hP.1.injective (Fin.ext hEq)
  have hMatch (g : I.Good) : RecoveryWire.ownerAt (keptKeys P) raw g.val = (B g).val := by
    by_cases hg : ∃ k, P.keptGood k = g
    · obtain ⟨k, rfl⟩ := hg
      have hk : k.val < (keptKeys P).length := by simp [keptKeys]
      have hKey : (keptKeys P)[k.val] = (P.keptGood k).val := by simp [keptKeys]
      have hIndex : k.val < raw.length := by
        rw [hRaw, List.length_ofFn]
        exact (P.originalColumn k).isLt
      calc
        _ = RecoveryWire.ownerAt (keptKeys P) raw (keptKeys P)[k.val] := by rw [hKey]
        _ = raw[k.val]?.getD 0 := RecoveryWire.ownerAt_of_getElem hk hNodup
        _ = (A (P.originalColumn k)).val := by
          rw [List.getElem?_eq_getElem hIndex]
          simp only [Option.getD_some]
          subst raw
          simp only [List.getElem_ofFn]
          rfl
        _ = _ := congrArg Fin.val (hB.1 k).symm
    · have hAbsent : g.val ∉ keptKeys P := by
        intro hMem
        obtain ⟨k, he⟩ := List.mem_ofFn.mp hMem
        exact hg ⟨k, Fin.ext he⟩
      have hZero (i : I.Agent) : I.v i g = 0 :=
        le_antisymm (le_of_not_gt (fun hi => hg ((hP.2.1 g).2 ⟨i, hi⟩))) (I.nonneg i g)
      rw [RecoveryWire.ownerAt_of_not_mem hAbsent, hB.2 g hZero]
  apply List.ext_getElem
  · simp
  · intro j _ hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact hMatch ⟨j, by simpa only [List.length_ofFn] using hj⟩

theorem owners_correct (P : Preparation I mode) (hP : P.IsPreparation) (q : P.prepared.Agent → ℚ)
    (hq : P.prepared.IsGreatestFeasible P.prepared.cap (fun i => (q i : ℝ))) :
    ∃ (A : P.prepared.Allocation) (B : I.Allocation) (r : I.Agent → ℚ),
      P.prepared.IsSupported (fun i => (q i : ℝ)) A ∧
      P.prepared.Bands (fun i => (q i : ℝ)) A 1 ∧
      P.IsRecoveredAllocation A B ∧ owners P q = List.ofFn (fun g => (B g).val) ∧
      I.IsEF1 B ∧ I.IsFPO B ∧ I.Positive (fun i => (r i : ℝ)) ∧
      I.IsSupported (fun i => (r i : ℝ)) B := by
  obtain ⟨A, hRaw, hSupported, hBands⟩ := preparedOwners_correct P hP q hq
  have hPos : P.prepared.Positive (fun i => (q i : ℝ)) := hq.1.1
  have hFair := P.prepared.ef1_of_bands _ A 1 hPos hSupported hBands
  obtain ⟨B, r, hRecovered, hEF1, hPositive, hSupport⟩ :=
    P.recover_allocation hP A hFair _ hPos hSupported
  exact ⟨A, B, r, hSupported, hBands, hRecovered,
    recoverOwners_correct P hP (preparedOwners P q) A B hRaw hRecovered,
    hEF1, I.fpo_of_supported _ B hPositive hSupport, hPositive, hSupport⟩

theorem scanSlots_bound (P : Preparation I mode) (hP : P.IsPreparation) :
    scanSlots I.n P.prepared.m I.m P.keptCount ≤ 40 * (I.n + I.m + 1) ^ 3 := by
  let s := I.n + I.m + 1
  have hk : P.keptCount ≤ I.m := by
    simpa using Fintype.card_le_of_injective P.keptGood hP.1.injective
  have hn : I.n ≤ s := by dsimp [s]; omega
  have hb : P.prepared.m ≤ s := by change P.keptCount + I.n ≤ s; dsimp [s]; omega
  have hm : I.m ≤ s := by dsimp [s]; omega
  have hks : P.keptCount ≤ s := hk.trans hm
  have hs : 2 ≤ s := by have := I.hn; dsimp [s]; omega
  have hSq : 2 * s ^ 2 ≤ s ^ 3 := calc
    2 * s ^ 2 = s ^ 2 * 2 := Nat.mul_comm _ _
    _ ≤ s ^ 2 * s := Nat.mul_le_mul_left _ hs
    _ = s ^ 3 := (pow_succ s 2).symm
  have hLin : 4 * s ≤ s ^ 3 := by
    calc
      4 * s = (2 * s) * 2 := by ring
      _ ≤ (2 * s) * s := Nat.mul_le_mul_left _ hs
      _ = 2 * s ^ 2 := by ring
      _ ≤ _ := hSq
  calc
    _ ≤ scanSlots s s s s := by unfold scanSlots; gcongr
    _ = 10 * s ^ 3 + 36 * s ^ 2 + 11 * s := by unfold scanSlots; ring
    _ ≤ 40 * s ^ 3 := by omega

private theorem height_mul {B : ℕ} {x y : ℚ} (hx : Height B x) (hy : Height B y) :
    Height (2 * B) (x * y) := by
  have hPow : (2 : ℕ) ^ B * 2 ^ B = 2 ^ (2 * B) := by rw [← pow_add, two_mul]
  constructor
  · calc
      (x * y).num.natAbs ≤ (x.num * y.num).natAbs := by
        rw [Rat.mul_num]
        exact Int.natAbs_ediv_le_natAbs ..
      _ = x.num.natAbs * y.num.natAbs := Int.natAbs_mul _ _
      _ ≤ _ := hPow ▸ Nat.mul_le_mul hx.1 hy.1
  · exact hPow ▸ (Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos)
      (Rat.mul_den_dvd x y)).trans (Nat.mul_le_mul hx.2 hy.2)

theorem price_height (P : Preparation I mode) (q : P.prepared.Agent → ℚ) (B : ℕ)
    (hq : P.prepared.Positive (fun i => (q i : ℝ))) (hqB : ∀ i, Height B (q i))
    (hvB : ∀ i g, Height B (P.prepared.v i g)) (g : P.prepared.Good) :
    Height (2 * B) (RoundData.price (packet P q).pack g.val) := by
  let w : P.prepared.Weights := fun i => (q i : ℝ)
  obtain ⟨i, hi⟩ := P.prepared.exists_highest_bidder w g
  have hBid := (P.prepared.highest_bidder_iff_bid_eq_price w i g).mp hi
  have hReal : (RoundData.price (packet P q).pack g.val : ℝ) =
      ((q i * P.prepared.v i g : ℚ) : ℝ) := by
    calc
      _ = P.prepared.price w g := (RoundData.packet_agrees (packet P q) hq).1 g
      _ = P.prepared.bid w i g := hBid.symm
      _ = _ := (Rat.cast_mul _ _).symm
  have hRat : RoundData.price (packet P q).pack g.val = q i * P.prepared.v i g := by
    exact_mod_cast hReal
  rw [hRat]
  exact height_mul (hqB i) (hvB i g)

theorem priceSum_height (P : Preparation I mode) (q : P.prepared.Agent → ℚ) (B : ℕ)
    (hq : P.prepared.Positive (fun i => (q i : ℝ))) (hqB : ∀ i, Height B (q i))
    (hvB : ∀ i g, Height B (P.prepared.v i g)) (goods : Finset P.prepared.Good) :
    Height ((2 * B + 1) * (P.prepared.m + 1))
      (∑ g ∈ goods, RoundData.price (packet P q).pack g.val) := by
  let w : P.prepared.Weights := fun i => (q i : ℝ)
  have hPrice (g : P.prepared.Good) : 0 ≤ RoundData.price (packet P q).pack g.val := by
    have hReal := (RoundData.packet_agrees (packet P q) hq).1 g
    have hNonneg : (0 : ℝ) ≤ (RoundData.price (packet P q).pack g.val : ℝ) := by
      rw [hReal]
      exact P.prepared.price_nonneg w hq g
    exact_mod_cast hNonneg
  obtain ⟨hNum, hDen⟩ := RationalBounds.sum_num_den_bound goods
    (fun g => RoundData.price (packet P q).pack g.val) (2 * B)
    (fun g _ => ⟨hPrice g, price_height P q B hq hqB hvB g⟩)
  have hCard : goods.card ≤ P.prepared.m := by simpa using Finset.card_le_univ goods
  have hExp : (2 * B + 1) * (goods.card + 1) ≤ (2 * B + 1) * (P.prepared.m + 1) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ hCard)
  constructor
  · refine hNum.trans ?_
    calc
      goods.card * 2 ^ (2 * B * (goods.card + 1)) ≤
          2 ^ (2 * B * (goods.card + 1)) * 2 ^ (goods.card + 1) := by
        rw [Nat.mul_comm (goods.card)]
        have hPow : goods.card ≤ 2 ^ (goods.card + 1) :=
          (Nat.lt_two_pow_self (n := goods.card)).le.trans
            (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
        exact Nat.mul_le_mul_left _ hPow
      _ = 2 ^ ((2 * B + 1) * (goods.card + 1)) := by rw [← pow_add, Nat.add_mul, one_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hExp
  · refine hDen.trans (Nat.pow_le_pow_right (by decide) ?_)
    calc
      2 * B * goods.card ≤ (2 * B + 1) * (goods.card + 1) :=
        Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
      _ ≤ _ := hExp

end EF1FPO.V5Round
