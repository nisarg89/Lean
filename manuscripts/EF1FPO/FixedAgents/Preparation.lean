import ArithmeticPrograms.Arithmetic
import EF1FPO.StronglyPolynomial.PrepareTableRAM

/-! The linear-cost preparation for a fixed number of agents. The packet records the
retained columns in their original order and the complete perturbed table. Its
specification is the preparation already used by the strongly polynomial certificate. -/

set_option autoImplicit false

namespace EF1FPO.FixedAgents

open ArithmeticPrograms
open scoped BigOperators

structure PreparedPacket (R : Type) (n m : ℕ) where
  kept : List (Fin m)
  values : Fin n → Fin (kept.length + n) → R

def PreparedPacket.Matches {n m : ℕ} (s : Script.Memory)
    (p : PreparedPacket Register n m) (q : PreparedPacket ℚ n m) : Prop :=
  ∃ h : p.kept = q.kept, ∀ i g,
    s.HasValue (p.values i g)
      (q.values i (Fin.cast (congrArg (fun kept : List (Fin m) => kept.length + n) h) g))

def PreparedPacket.asPreparation {n m : ℕ} (hn : 0 < n) (a b : V5Preparation.Table n m)
    (packet : PreparedPacket ℚ n m) (h : ∀ i g, 0 ≤ packet.values i g) :
    EF1FPO.Preparation (V5Preparation.integral hn a b) true where
  keptCount := packet.kept.length
  keptGood := packet.kept.get
  v := packet.values
  nonneg := h

private def incrementScalar {R : Type} {M : Type → Type} [Monad M]
    (ops : Arithmetic R M) (k : ℕ) : M R :=
  (List.replicate k ()).foldlM (fun x _ => ops.add x ops.one) ops.zero

private def productList {R : Type} {M : Type → Type} [Monad M]
    (ops : Arithmetic R M) (entries : List R) : M R :=
  entries.foldlM ops.mul ops.one

private def inputFlags {R : Type} {M : Type → Type} [Monad M] {n m : ℕ}
    (ops : Arithmetic R M) (a : Fin n → Fin m → R) : M (Fin n → Fin m → Bool) :=
  Arithmetic.tabulate fun i =>
    Arithmetic.tabulate fun g => ops.lt ops.zero (a i g)

private def keptColumns {n m : ℕ} (flags : Fin n → Fin m → Bool) : List (Fin m) :=
  (List.finRange m).filter (fun g => (List.finRange n).any (fun i => flags i g))

private def rowProducts {R : Type} {M : Type → Type} [Monad M] {n m : ℕ}
    (ops : Arithmetic R M) (b : Fin n → Fin m → R) : M (Fin n → R) :=
  Arithmetic.tabulate fun i => productList ops (List.ofFn (b i))

private def keptLookup {m : ℕ} (kept : List (Fin m)) : Fin kept.length → Fin m :=
  let keys := kept.toArray
  fun g => keys[g.val]'(by simp [keys])

private def scaledTable {R : Type} {M : Type → Type} [Monad M] {n m : ℕ}
    (ops : Arithmetic R M) (a b : Fin n → Fin m → R) (rows : Fin n → R)
    (kept : List (Fin m)) : M (Fin (n * kept.length) → R) :=
  let key := keptLookup kept
  Arithmetic.tabulate fun t => do
    let (i, g) := finProdFinEquiv.symm t
    let quotient ← ops.div (rows i) (b i (key g))
    ops.mul (a i (key g)) quotient

private def rankedFlags {n m : ℕ} (flags : Fin n → Fin m → Bool)
    (kept : List (Fin m)) : List Bool :=
  let key := keptLookup kept
  List.ofFn (fun t : Fin (n * kept.length) =>
    let (i, g) := finProdFinEquiv.symm t
    flags i (key g))

/-- Entry zero is one. Each subsequent entry doubles precisely when the
corresponding cell is positive. -/
private def prefixPowers {R : Type} {M : Type → Type} [Monad M]
    (ops : Arithmetic R M) (two : R) (flags : List Bool) : M (List R) :=
  flags.scanlM (fun x flag => if flag then ops.mul x two else pure x) ops.one

/-- The denominator is one plus the three-term bound used by the accepted preparation. -/
private def perturbationDenominator {R : Type} {M : Type → Type} [Monad M]
    (ops : Arithmetic R M) (n k : ℕ) (D V eight : R) : M R := do
  let nScalar ← incrementScalar ops n
  let kNext ← incrementScalar ops (k + 1)
  let Vn ← productList ops (List.replicate n V)
  let first ← ops.mul (← ops.mul (← ops.mul eight kNext) V) D
  let second ← ops.mul (← ops.mul (← ops.mul eight nScalar) Vn) D
  let third ← ops.mul (← ops.mul eight (← ops.mul nScalar nScalar)) (← ops.mul D D)
  let bound ← ops.maximum first (← ops.maximum second third)
  ops.add bound ops.one

private def preparedTable {R : Type} {M : Type → Type} [Monad M] {n k : ℕ}
    (ops : Arithmetic R M) (raw : Fin (n * k) → R) (powers : Array R)
    (δ privateValue : R) : M (Fin n → Fin (k + n) → R) :=
  Arithmetic.tabulate fun i =>
    Arithmetic.tabulate (Fin.addCases
      (fun g => do
        let t := finProdFinEquiv (i, g)
        let adjustment ← ops.mul (powers[t.val + 1]?.getD ops.one) δ
        let scale ← ops.add ops.one adjustment
        ops.mul (raw t) scale)
      (fun j => pure (if i = j then privateValue else ops.zero)))

/-- Scan input rows and retained columns, compute the reciprocal perturbation,
and insert the existing private goods at the end of the table. -/
def prepareAlg {R : Type} {M : Type → Type} [Monad M] {n m : ℕ}
    (ops : Arithmetic R M) (a b : Fin n → Fin m → R) : M (PreparedPacket R n m) := do
  let flags ← inputFlags ops a
  let kept := keptColumns flags
  let rows ← rowProducts ops b
  let raw ← scaledTable ops a b rows kept
  let V ← (List.ofFn raw).foldlM ops.maximum ops.one
  let two ← ops.add ops.one ops.one
  let four ← ops.add two two
  let eight ← ops.add four four
  let powers := (← prefixPowers ops two (rankedFlags flags kept)).toArray
  let D := powers[n * kept.length]?.getD ops.one
  let denominator ← perturbationDenominator ops n kept.length D V eight
  let δ ← ops.div ops.one denominator
  let privateValue ← ops.div ops.one four
  let values ← preparedTable ops raw powers δ privateValue
  return ⟨kept, values⟩

private theorem foldValue {α β : Type} (step : β → α → Counted β) (xs : List α) (init : β) :
    (xs.foldlM step init).value = xs.foldl (fun a x => (step a x).value) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x tail ih => simp [List.foldlM_cons, ih]

private theorem countedOne : Arithmetic.counted.one = 1 := rfl
private theorem countedZero : Arithmetic.counted.zero = 0 := rfl
private theorem countedAdd (x y : ℚ) :
    Arithmetic.counted.add x y = ⟨x + y, 1⟩ := rfl
private theorem countedMul (x y : ℚ) :
    Arithmetic.counted.mul x y = ⟨x * y, 1⟩ := rfl
private theorem countedDiv (x y : ℚ) :
    Arithmetic.counted.div x y = ⟨x / y, 1⟩ := rfl

private theorem maxStep (x y : ℚ) :
    Arithmetic.counted.maximum x y = ⟨max x y, 1⟩ := by
  by_cases h : x ≤ y <;> simp [Arithmetic.maximum, Arithmetic.counted, h, max_def, Counted.ext_iff]

private theorem incrementScalar_spec (k : ℕ) :
    incrementScalar Arithmetic.counted k = ⟨(k : ℚ), k⟩ := by
  have hc (start : ℚ) :
      ((List.replicate k ()).foldlM (fun x _ => Arithmetic.counted.add x 1) start) =
        ⟨start + (k : ℚ), k⟩ := by
    induction k generalizing start with
    | zero => simp [List.foldlM_nil, Counted.ext_iff]
    | succ k ih =>
      simp only [List.replicate_succ, List.foldlM_cons, Counted.ext_iff,
        Counted.value_bind, Counted.cost_bind]
      change (List.foldlM (fun x _ => Arithmetic.counted.add x 1) (start + 1)
          (List.replicate k ())).value =
          start + ((k + 1 : ℕ) : ℚ) ∧
        1 + (List.foldlM (fun x _ => Arithmetic.counted.add x 1) (start + 1)
          (List.replicate k ())).cost = k + 1
      rw [ih]
      simp [Nat.cast_succ, add_left_comm, add_comm]
  simpa [incrementScalar, Arithmetic.counted] using hc 0

private theorem productList_value (xs : List ℚ) :
    (productList Arithmetic.counted xs).value = xs.prod := by
  rw [productList, foldValue, List.prod_eq_foldl]
  rfl

private theorem productList_cost (xs : List ℚ) :
    (productList Arithmetic.counted xs).cost ≤ xs.length := by
  simpa [productList] using
    (Counted.foldlM_cost_le (xs := xs) (f := Arithmetic.counted.mul)
      (C := 1) (h := fun _ _ _ => le_rfl) Arithmetic.counted.one)

private theorem inputFlags_value {n m : ℕ} (a : Fin n → Fin m → ℚ) (i : Fin n) (g : Fin m) :
    (inputFlags Arithmetic.counted a).value i g = decide (0 < a i g) := by
  simp [inputFlags, Arithmetic.tabulate_value, Arithmetic.counted]

private theorem inputFlags_cost {n m : ℕ} (a : Fin n → Fin m → ℚ) :
    (inputFlags Arithmetic.counted a).cost = n * m := by
  simp [inputFlags, Arithmetic.tabulate_cost, Arithmetic.counted]

private theorem rowProducts_value {n m : ℕ} (b : V5Preparation.Table n m) (i : Fin n) :
    (rowProducts Arithmetic.counted (fun j g => (b j g : ℚ))).value i =
      (V5Preparation.rowDen b i : ℚ) := by
  simp [rowProducts, Arithmetic.tabulate_value, productList_value, List.prod_ofFn,
    V5Preparation.rowDen, Nat.cast_prod]

private theorem rowProducts_cost {n m : ℕ} (b : Fin n → Fin m → ℚ) :
    (rowProducts Arithmetic.counted b).cost ≤ n * m := by
  rw [rowProducts, Arithmetic.tabulate_cost]
  calc
    _ ≤ ∑ _ : Fin n, m := Finset.sum_le_sum (fun i _ => by
      simpa using productList_cost (List.ofFn (b i)))
    _ = _ := by simp

private theorem keptLookup_eq {m : ℕ} (kept : List (Fin m)) (g : Fin kept.length) :
    keptLookup kept g = kept.get g := by
  simp [keptLookup]

private theorem scaledTable_value {n m : ℕ} (a b : Fin n → Fin m → ℚ)
    (rows : Fin n → ℚ) (kept : List (Fin m)) (i : Fin n) (g : Fin kept.length) :
    (scaledTable Arithmetic.counted a b rows kept).value (finProdFinEquiv (i, g)) =
      a i (kept.get g) * (rows i / b i (kept.get g)) := by
  simp only [scaledTable, Arithmetic.tabulate_value, Equiv.symm_apply_apply, keptLookup_eq,
    Counted.value_bind, Arithmetic.counted]

private theorem scaledTable_cost {n m : ℕ} (a b : Fin n → Fin m → ℚ)
    (rows : Fin n → ℚ) (kept : List (Fin m)) :
    (scaledTable Arithmetic.counted a b rows kept).cost = n * kept.length * 2 := by
  simp [scaledTable, Arithmetic.tabulate_cost, Arithmetic.counted]

private theorem maximumFold_le {xs : List ℚ} {z upper : ℚ}
    (hz : z ≤ upper) (h : ∀ x ∈ xs, x ≤ upper) :
    xs.foldl max z ≤ upper := by
  induction xs generalizing z with
  | nil => exact hz
  | cons x xs ih =>
    exact ih (max_le hz (h x (by simp))) (fun w hw => h w (by simp [hw]))

private theorem le_maximumFold {xs : List ℚ} {z x : ℚ} (h : x = z ∨ x ∈ xs) :
    x ≤ xs.foldl max z := by
  induction xs generalizing z x with
  | nil =>
    rcases h with rfl | h
    · exact le_rfl
    · simp at h
  | cons a tail ih =>
    rw [List.foldl_cons]
    rcases h with rfl | h
    · exact (le_max_left x a).trans (ih (z := max x a) (x := max x a) (Or.inl rfl))
    · rcases List.mem_cons.mp h with rfl | h
      · exact (le_max_right z x).trans (ih (z := max z x) (x := max z x) (Or.inl rfl))
      · exact ih (Or.inr h)

private theorem maximumList_value (xs : List ℚ) (z : ℚ) :
    (xs.foldlM Arithmetic.counted.maximum z).value = xs.foldl max z := by
  rw [foldValue]
  simp [maxStep]

private theorem maximumList_cost (xs : List ℚ) (z : ℚ) :
    (xs.foldlM Arithmetic.counted.maximum z).cost ≤ xs.length := by
  simpa using (Counted.foldlM_cost_le (xs := xs) (f := Arithmetic.counted.maximum)
    (C := 1) (h := fun _ _ _ => by rw [maxStep]) z)

private theorem prefixPowers_value (flags : List Bool) :
    (prefixPowers Arithmetic.counted 2 flags).value =
      flags.scanl (fun x flag => if flag then x * 2 else x) 1 := by
  unfold prefixPowers
  have h (start : ℚ) :
      (flags.scanlM (fun x (flag : Bool) => if flag then Arithmetic.counted.mul x 2 else pure x)
        start).value = flags.scanl (fun x flag => if flag then x * 2 else x) start := by
    induction flags generalizing start with
    | nil => simp
    | cons flag tail ih =>
      cases flag <;>
        simp only [List.scanl_cons, List.scanlM_cons, Bool.false_eq_true, ite_false, ite_true,
          Counted.value_bind, Counted.value_pure] <;>
        (rw [ih] <;> rfl)
  simpa [Arithmetic.counted] using h 1

private theorem prefixPowers_cost (flags : List Bool) :
    (prefixPowers Arithmetic.counted 2 flags).cost ≤ flags.length := by
  have h (start : ℚ) :
      (flags.scanlM (fun x (flag : Bool) => if flag then Arithmetic.counted.mul x 2 else pure x)
        start).cost ≤ flags.length := by
    induction flags generalizing start with
    | nil => simp
    | cons flag tail ih =>
      cases flag
      · simpa [List.scanlM_cons, Nat.zero_add] using (ih start).trans (Nat.le_succ _)
      · simp only [List.scanlM_cons, ite_true, Counted.cost_bind,
          Counted.cost_pure, Nat.add_zero, List.length_cons]
        change 1 + (List.scanlM (fun x (flag : Bool) =>
          if flag then Arithmetic.counted.mul x 2 else pure x) (start * 2) tail).cost ≤ tail.length + 1
        have hs := ih (start * 2)
        omega
  simpa [prefixPowers, Arithmetic.counted] using h 1

private theorem prefixPowers_get (flags : List Bool) (k : ℕ) (hk : k ≤ flags.length) :
    (prefixPowers Arithmetic.counted 2 flags).value.toArray[k]?.getD 1 =
      (2 : ℚ) ^ ((flags.take k).count true) := by
  rw [prefixPowers_value]
  simp only [List.getElem?_toArray, List.getElem?_scanl, ite_eq_left hk, Option.getD_some]
  have foldPower (xs : List Bool) (z : ℚ) :
      xs.foldl (fun x flag => if flag then x * 2 else x) z = z * 2 ^ (xs.count true) := by
    induction xs generalizing z with
    | nil => simp
    | cons flag xs ih =>
      cases flag <;> simp [ih, pow_succ, mul_assoc, mul_comm]
  rw [foldPower, one_mul]

private theorem perturbationDenominator_value (n k : ℕ) (D V : ℚ) :
    (perturbationDenominator Arithmetic.counted n k D V 8).value =
      max (8 * ((k : ℚ) + 1) * V * D)
        (max (8 * (n : ℚ) * V ^ n * D) (8 * (n : ℚ) ^ 2 * D ^ 2)) + 1 := by
  simp only [perturbationDenominator, Counted.value_bind, incrementScalar_spec, productList_value,
    List.prod_replicate, countedMul, countedAdd, countedOne, maxStep, pow_two, Nat.cast_succ]

private theorem perturbationDenominator_cost (n k : ℕ) (D V : ℚ) :
    (perturbationDenominator Arithmetic.counted n k D V 8).cost ≤ 2 * n + k + 14 := by
  have h := productList_cost (List.replicate n V)
  simp only [List.length_replicate] at h
  simp only [perturbationDenominator, Counted.cost_bind,
    incrementScalar_spec, maxStep, countedMul, countedAdd, countedOne]
  change n + (k + 1 + ((productList Arithmetic.counted (List.replicate n V)).cost + 13)) ≤ _
  omega

private theorem preparedTable_left {n k : ℕ} (raw : Fin (n * k) → ℚ) (powers : Array ℚ)
    (δ privateValue : ℚ) (i : Fin n) (g : Fin k) :
    let t := finProdFinEquiv (i, g)
    (preparedTable Arithmetic.counted raw powers δ privateValue).value i (Fin.castAdd n g) =
      raw t * (1 + powers[t.val + 1]?.getD 1 * δ) := by
  simp [preparedTable, Arithmetic.tabulate_value, Arithmetic.counted]

private theorem preparedTable_right {n k : ℕ} (raw : Fin (n * k) → ℚ) (powers : Array ℚ)
    (δ privateValue : ℚ) (i j : Fin n) :
    (preparedTable Arithmetic.counted raw powers δ privateValue).value i (Fin.natAdd k j) =
      if i = j then privateValue else 0 := by
  simp [preparedTable, Arithmetic.tabulate_value, Arithmetic.counted]

private theorem preparedTable_cost {n k : ℕ} (raw : Fin (n * k) → ℚ) (powers : Array ℚ)
    (δ privateValue : ℚ) :
    (preparedTable Arithmetic.counted raw powers δ privateValue).cost ≤ 3 * n * (k + n) := by
  simp only [preparedTable, Arithmetic.tabulate_cost]
  calc
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin (k + n), 3 :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun t _ => by
        refine Fin.addCases (fun _ => ?_) (fun _ => ?_) t <;> simp [Arithmetic.counted]
    _ = _ := by simp [Nat.mul_comm, Nat.mul_left_comm]

private def skeleton (I : Instance) (kept : List I.Good) : EF1FPO.Preparation I true :=
  ⟨kept.length, kept.get, fun _ _ => 0, fun _ _ => le_rfl⟩

private theorem rankedFlags_rank {I : Instance} (kept : List I.Good)
    (flags : I.Agent → I.Good → Bool) (hf : ∀ i g, flags i g = decide (0 < I.v i g))
    (j : ℕ) (hj : j ≤ I.n * kept.length) :
    ((rankedFlags flags kept).take j).count true =
      V5PrepareTableRAM.rank (skeleton I kept) j := by
  induction j with
  | zero => simp [V5PrepareTableRAM.rank]
  | succ j ih =>
    let t : Fin (I.n * kept.length) := ⟨j, by omega⟩
    let i := (finProdFinEquiv.symm t).1
    let g := (finProdFinEquiv.symm t).2
    have ht : finProdFinEquiv (i, g) = t := by
      simp only [i, g, Prod.eta, Equiv.apply_symm_apply]
    have index : i.val * kept.length + g.val = j := by
      have hval : g.val + kept.length * i.val = j := congrArg Fin.val ht
      calc
        i.val * kept.length + g.val = g.val + kept.length * i.val := by ac_rfl
        _ = j := hval
    have hflag : (rankedFlags flags kept)[j]? = some (flags i (kept.get g)) := by
      have hlt : j < (rankedFlags flags kept).length := by
        simpa only [rankedFlags, List.length_ofFn] using (Nat.lt_of_succ_le hj)
      rw [List.getElem?_eq_getElem hlt]
      simp only [rankedFlags, List.getElem_ofFn]
      change some (flags i (keptLookup kept g)) = _
      rw [keptLookup_eq]
    have hstep := V5PrepareTableRAM.rank_step (skeleton I kept) i g
    change V5PrepareTableRAM.rank (skeleton I kept) (i.val * kept.length + g.val + 1) =
      V5PrepareTableRAM.rank (skeleton I kept) (i.val * kept.length + g.val) +
        if 0 < I.v i (kept.get g) then 1 else 0 at hstep
    rw [index] at hstep
    rw [List.take_add_one, hflag, List.count_append, ih (by omega), hstep, hf]
    by_cases h : 0 < I.v i (kept.get g)
    · rw [decide_eq_true h, ite_eq_left h]
      rfl
    · rw [decide_eq_false h, ite_eq_right h]
      rfl

private theorem maximumScaled {I : Instance} (kept : List I.Good)
    (raw : Fin (I.n * kept.length) → ℚ)
    (hraw : ∀ i g, raw (finProdFinEquiv (i, g)) = ((skeleton I kept).scaled i g : ℚ))
    (hzero : ∀ i g, ¬ 0 < I.v i (kept.get g) → (skeleton I kept).scaled i g = 0) :
    (List.ofFn raw).foldl max 1 = ((skeleton I kept).maxValue : ℚ) := by
  let Q := skeleton I kept
  let peak := (List.ofFn raw).foldl max 1
  have hone : 1 ≤ peak := le_maximumFold (Or.inl rfl)
  apply le_antisymm
  · apply maximumFold_le
    · exact_mod_cast le_max_left 1 _
    · intro x hx
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hx
      obtain ⟨⟨i, g⟩, rfl⟩ := finProdFinEquiv.surjective t
      rw [hraw]
      by_cases hpos : 0 < I.v i (kept.get g)
      · have hc : (i, g) ∈ Q.positiveEntries :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
        have hSup : Q.scaled i g ≤ Q.positiveEntries.sup
            (fun c : Q.Cell => Q.scaled c.1 c.2) :=
          Finset.le_sup (f := fun c : Q.Cell => Q.scaled c.1 c.2) hc
        exact_mod_cast hSup.trans (le_max_right 1 _)
      · rw [hzero i g hpos]
        exact_mod_cast Nat.zero_le Q.maxValue
  · rw [show (skeleton I kept).maxValue = max 1 (Q.positiveEntries.sup (fun c => Q.scaled c.1 c.2)) from rfl,
      Nat.cast_max, Nat.cast_one]
    refine max_le hone ?_
    by_cases hs : Q.positiveEntries.Nonempty
    · obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_sup Q.positiveEntries hs
        (fun c => Q.scaled c.1 c.2)
      rw [hc]
      rw [← hraw c.1 c.2]
      exact le_maximumFold (Or.inr (List.mem_ofFn.mpr ⟨_, rfl⟩))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sup_empty]
      exact (by norm_num : (0 : ℚ) ≤ 1).trans hone

set_option maxHeartbeats 2000000 in
theorem prepare_certified (n : ℕ) : ∃ C : ℕ, ∀ (m : ℕ) (hn : 0 < n)
    (a b : V5Preparation.Table n m) (hb : ∀ i g, 0 < b i g),
    let run := prepareAlg Arithmetic.counted (fun i g => (a i g : ℚ)) (fun i g => (b i g : ℚ))
    run.cost ≤ C * (m + 1) ∧ run.value.kept.length ≤ m ∧
      ∃ h : ∀ i g, 0 ≤ run.value.values i g,
        (run.value.asPreparation hn a b h).IsPreparation := by
  refine ⟨10 * n + 3 * n * n + 25, ?_⟩
  intro m hn a b hb
  let I := V5Preparation.integral hn a b
  let aQ (i : Fin n) (g : Fin m) : ℚ := a i g
  let bQ (i : Fin n) (g : Fin m) : ℚ := b i g
  let flags := (inputFlags Arithmetic.counted aQ).value
  let kept := keptColumns flags
  let rows := (rowProducts Arithmetic.counted bQ).value
  let raw := (scaledTable Arithmetic.counted aQ bQ rows kept).value
  let V := ((List.ofFn raw).foldlM Arithmetic.counted.maximum 1).value
  let bits := rankedFlags flags kept
  let powers := (prefixPowers Arithmetic.counted 2 bits).value.toArray
  let D := powers[n * kept.length]?.getD 1
  let denominator := (perturbationDenominator Arithmetic.counted n kept.length D V 8).value
  let δ := 1 / denominator
  let values := (preparedTable Arithmetic.counted raw powers δ (1 / 4)).value
  let run := prepareAlg Arithmetic.counted aQ bQ
  change run.cost ≤ (10 * n + 3 * n * n + 25) * (m + 1) ∧
    run.value.kept.length ≤ m ∧ ∃ h : ∀ i g, 0 ≤ run.value.values i g,
      (run.value.asPreparation hn a b h).IsPreparation
  have runValue : run.value = ⟨kept, values⟩ := by
    simp only [run, prepareAlg, Counted.value_bind, Counted.value_pure, countedOne, countedAdd,
      countedDiv, show (1 + 1 : ℚ) = 2 by norm_num, show (2 + 2 : ℚ) = 4 by norm_num,
      show (4 + 4 : ℚ) = 8 by norm_num]
    rfl
  have hk : kept.length ≤ m := (List.length_filter_le ..).trans (by simp)
  have hcost : run.cost ≤ (10 * n + 3 * n * n + 25) * (m + 1) := by
    have hcFlags := inputFlags_cost aQ
    have hcRows := rowProducts_cost bQ
    have hcRaw := scaledTable_cost aQ bQ rows kept
    have hcMax := maximumList_cost (List.ofFn raw) 1
    have hcPowers := prefixPowers_cost bits
    have hcDen := perturbationDenominator_cost n kept.length D V
    have hcPrepared := preparedTable_cost raw powers δ (1 / 4)
    have hNk := Nat.mul_le_mul_left n hk
    have hmnn : 0 ≤ m * n * n := Nat.zero_le _
    simp only [List.length_ofFn] at hcMax
    have hbits : bits.length = n * kept.length := by simp [bits, rankedFlags]
    rw [hbits] at hcPowers
    simp only [run, prepareAlg, Counted.cost_bind, Counted.cost_pure, countedOne, countedAdd, countedDiv,
      show (1 + 1 : ℚ) = 2 by norm_num, show (2 + 2 : ℚ) = 4 by norm_num,
      show (4 + 4 : ℚ) = 8 by norm_num]
    change (inputFlags Arithmetic.counted aQ).cost +
      ((rowProducts Arithmetic.counted bQ).cost +
        ((scaledTable Arithmetic.counted aQ bQ rows kept).cost +
          (((List.ofFn raw).foldlM Arithmetic.counted.maximum 1).cost +
            (1 + (1 + (1 + ((prefixPowers Arithmetic.counted 2 bits).cost +
              ((perturbationDenominator Arithmetic.counted n kept.length D V 8).cost +
                (1 + (1 + ((preparedTable Arithmetic.counted raw powers δ (1 / 4)).cost + 0))))))))))) ≤ _
    rw [hcFlags, hcRaw]
    nlinarith
  refine ⟨hcost, ?_⟩
  rw [runValue]
  refine ⟨hk, ?_⟩
  let Q := skeleton I kept
  have hval (i : Fin n) (g : Fin m) :
      I.v i g = (V5Preparation.rowDen b i : ℚ) * (aQ i g / bQ i g) :=
    V5Preparation.integral_eq hb i g
  have hden (i : Fin n) (g : Fin m) : 0 < bQ i g := by
    change (0 : ℚ) < (b i g : ℚ)
    exact_mod_cast hb i g
  have hrow (i : Fin n) : (0 : ℚ) < V5Preparation.rowDen b i := by
    exact_mod_cast V5Preparation.rowDen_pos hb i
  have flags_spec (i : Fin n) (g : Fin m) : flags i g = decide (0 < I.v i g) := by
    unfold flags
    simp only [inputFlags_value, hval, mul_pos_iff_of_pos_left (hrow i),
      div_pos_iff_of_pos_right (hden i g)]
  have kept_spec (g : Fin m) : (∃ k : Fin kept.length, kept.get k = g) ↔ ∃ i, 0 < I.v i g := by
    rw [← List.mem_iff_get]
    simp [kept, keptColumns, List.any_eq_true, flags_spec]
    rfl
  have raw_spec (i : Fin n) (g : Fin kept.length) :
      raw (finProdFinEquiv (i, g)) = (Q.scaled i g : ℚ) := by
    have hr := scaledTable_value aQ bQ rows kept i g
    have hs := V5Preparation.scaled_eq Q i g
    have hrowQ : rows i = (V5Preparation.rowDen b i : ℚ) := rowProducts_value b i
    rw [show raw (finProdFinEquiv (i, g)) = _ from hr, hrowQ, hs]
    change aQ i (kept.get g) * ((V5Preparation.rowDen b i : ℚ) / bQ i (kept.get g)) =
      I.v i (kept.get g)
    rw [hval, ← mul_div_assoc, ← mul_div_assoc, mul_comm (aQ i (kept.get g))]
  have scaled_zero (i : Fin n) (g : Fin kept.length) (hg : ¬ 0 < I.v i (kept.get g)) :
      Q.scaled i g = 0 := by
    rw [V5Preparation.scaled_eq Q i g]
    change ¬ (0 : ℚ) < (V5Preparation.integerValue a b i (kept.get g) : ℚ) at hg
    exact Nat.eq_zero_of_not_pos (by exact_mod_cast hg)
  have hV : V = (Q.maxValue : ℚ) := by
    unfold V
    rw [maximumList_value]
    exact maximumScaled (I := I) kept raw raw_spec scaled_zero
  have powers_spec (t : ℕ) (ht : t ≤ n * kept.length) :
      powers[t]?.getD 1 = (2 : ℚ) ^ V5PrepareTableRAM.rank Q t := by
    rw [show powers = (prefixPowers Arithmetic.counted 2 bits).value.toArray from rfl]
    rw [prefixPowers_get _ _ (by simpa [bits, rankedFlags] using ht)]
    exact congrArg ((2 : ℚ) ^ ·) (rankedFlags_rank (I := I) kept flags flags_spec t ht)
  have hD : D = (2 : ℚ) ^ Q.positiveEntries.card := by
    rw [show D = powers[n * kept.length]?.getD 1 from rfl, powers_spec _ le_rfl]
    exact congrArg ((2 : ℚ) ^ ·) (V5PrepareTableRAM.rank_end Q)
  have hδ : δ = Q.perturbation := by
    unfold δ denominator
    rw [perturbationDenominator_value, hD, hV, EF1FPO.Preparation.perturbation_reciprocal]
    simp [EF1FPO.Preparation.perturbationBound, Nat.cast_max, Nat.cast_add,
      Nat.cast_mul, Nat.cast_pow]
    rfl
  have original_value (i : Fin n) (g : Fin kept.length) :
      values i (Fin.castAdd n g) =
        (Q.scaled i g : ℚ) * (1 + 2 ^ Q.entryIndex i g * Q.perturbation) := by
    unfold values
    rw [preparedTable_left, raw_spec, hδ]
    by_cases hpos : 0 < I.v i (kept.get g)
    · let t := finProdFinEquiv (i, g)
      have ht : t.val + 1 ≤ n * kept.length := t.isLt
      rw [powers_spec _ ht]
      have hindex : t.val = i.val * kept.length + g.val := by
        simp [t, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
      have hstep := V5PrepareTableRAM.rank_step Q i g
      change V5PrepareTableRAM.rank Q (i.val * kept.length + g.val + 1) =
        V5PrepareTableRAM.rank Q (i.val * kept.length + g.val) +
          if 0 < I.v i (kept.get g) then 1 else 0 at hstep
      have hentry := V5PrepareTableRAM.rank_entry Q i g
      change Q.entryIndex i g = 1 + V5PrepareTableRAM.rank Q (i.val * kept.length + g.val) at hentry
      rw [hindex, hstep, ite_eq_left hpos, hentry]
      rw [Nat.add_comm 1]
    · rw [scaled_zero i g hpos]
      simp
  have private_value (i j : Fin n) :
      values i (Fin.natAdd kept.length j) = if i = j then 1 / 4 else 0 :=
    preparedTable_right raw powers δ (1 / 4) i j
  have nonnegative (i : Fin n) (g : Fin (kept.length + n)) : 0 ≤ values i g := by
    refine Fin.addCases ?_ ?_ g
    · intro k
      rw [original_value]
      have hp := Q.perturbation_pos
      positivity
    · intro j
      rw [private_value]
      split <;> norm_num
  refine ⟨nonnegative, ?_, kept_spec, original_value, private_value⟩
  exact ((List.sortedLT_finRange m).pairwise.filter _).sortedLT.strictMono_get

private theorem hasZero (s : Script.Memory) : s.HasValue .zero 0 :=
  ⟨rfl, by simp⟩

private theorem hasOne (s : Script.Memory) : s.HasValue .one 1 :=
  ⟨rfl, by simp⟩

private theorem scalarMaximum_refines {s : Script.Memory} {xr yr : Register} {xq yq : ℚ}
    (hx : s.HasValue xr xq) (hy : s.HasValue yr yq) :
    Script.Refines Script.Memory.HasValue s (Script.operations.maximum xr yr)
      (Arithmetic.counted.maximum xq yq) := by
  unfold Arithmetic.maximum
  refine (Script.compare_refines .le hx hy).bind ?_
  intro t rb qb ht he
  subst qb
  cases rb
  · exact Script.Refines.pure (hx.of_extends ht)
  · exact Script.Refines.pure (hy.of_extends ht)

private theorem scalarFold_refines {s : Script.Memory}
    {rstep : Register → Register → Script Register} {qstep : ℚ → ℚ → Counted ℚ}
    (step : ∀ t xr yr xq yq, t.HasValue xr xq → t.HasValue yr yq →
      Script.Refines Script.Memory.HasValue t (rstep xr yr) (qstep xq yq))
    {rs : List Register} {qs : List ℚ} (hxs : List.Forall₂ s.HasValue rs qs)
    {xr : Register} {xq : ℚ} (hx : s.HasValue xr xq) :
    Script.Refines Script.Memory.HasValue s (rs.foldlM rstep xr) (qs.foldlM qstep xq) := by
  induction rs generalizing qs s xr xq with
  | nil =>
    cases hxs
    exact Script.Refines.pure hx
  | cons yr rs ih =>
    cases hxs with
    | @cons _ yq _ qs hy htail =>
      simp only [List.foldlM_cons]
      refine (step s xr yr xq yq hx hy).bind ?_
      intro t vr vq ht hv
      exact ih (htail.imp (fun _ _ h => h.of_extends ht)) hv

private theorem matchingOfFn {s : Script.Memory} {n : ℕ} {rs : Fin n → Register}
    {qs : Fin n → ℚ} (h : ∀ i, s.HasValue (rs i) (qs i)) :
    List.Forall₂ s.HasValue (List.ofFn rs) (List.ofFn qs) := by
  refine List.forall₂_of_length_eq_of_get (by simp) fun i hr _ => ?_
  simpa using h ⟨i, by simpa using hr⟩

private theorem matchingReplicate {s : Script.Memory} {r : Register} {q : ℚ}
    (h : s.HasValue r q) (n : ℕ) :
    List.Forall₂ s.HasValue (List.replicate n r) (List.replicate n q) := by
  induction n with
  | zero => simp
  | succ n ih => simpa [List.replicate_succ] using List.Forall₂.cons h ih

private theorem matchingLookup {s : Script.Memory} {rs : List Register} {qs : List ℚ}
    (h : List.Forall₂ s.HasValue rs qs) (j : ℕ) :
    s.HasValue (rs.toArray[j]?.getD .one) (qs.toArray[j]?.getD 1) := by
  by_cases hr : j < rs.length
  · have hq : j < qs.length := h.length_eq ▸ hr
    simp only [List.getElem?_toArray, List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hq,
      Option.getD_some]
    exact h.get hr hq
  · have hq : ¬ j < qs.length := h.length_eq ▸ hr
    simp only [List.getElem?_toArray, List.getElem?_eq_none (Nat.le_of_not_gt hr),
      List.getElem?_eq_none (Nat.le_of_not_gt hq), Option.getD_none]
    exact hasOne s

private theorem productList_refines {s : Script.Memory} {rs : List Register} {qs : List ℚ}
    (h : List.Forall₂ s.HasValue rs qs) :
    Script.Refines Script.Memory.HasValue s (productList Script.operations rs)
      (productList Arithmetic.counted qs) :=
  scalarFold_refines (fun _ _ _ _ _ hx hy => Script.arithmetic_refines .mul hx hy) h (hasOne s)

private theorem incrementScalar_refines (s : Script.Memory) (n : ℕ) :
    Script.Refines Script.Memory.HasValue s (incrementScalar Script.operations n)
      (incrementScalar Arithmetic.counted n) := by
  unfold incrementScalar
  refine Script.foldlM_refines (hasZero s) ?_
  intro t _ _ _ _ _ hx
  exact Script.arithmetic_refines .add hx (hasOne t)

private theorem inputFlags_refines {s : Script.Memory} {n m : ℕ}
    {ar : Fin n → Fin m → Register} {aq : Fin n → Fin m → ℚ}
    (ha : ∀ i g, s.HasValue (ar i g) (aq i g)) :
    Script.Refines (fun _ r q => r = q) s (inputFlags Script.operations ar)
      (inputFlags Arithmetic.counted aq) := by
  unfold inputFlags
  refine (Script.tabulate_refines (P := fun _ r q => r = q)
    (fun _ _ _ _ _ h => h) ?_).mono ?_
  · intro t ht i
    refine (Script.tabulate_refines (P := fun _ r q => r = q)
      (fun _ _ _ _ _ h => h) ?_).mono ?_
    · intro u hu g
      exact Script.compare_refines .lt (hasZero u) ((ha i g).of_extends (ht.trans hu))
    · intro _ _ _ h
      exact funext h
  · intro _ _ _ h
    exact funext h

private theorem rowProducts_refines {s : Script.Memory} {n m : ℕ}
    {br : Fin n → Fin m → Register} {bq : Fin n → Fin m → ℚ}
    (hb : ∀ i g, s.HasValue (br i g) (bq i g)) :
    Script.Refines (fun s r q => ∀ i, s.HasValue (r i) (q i)) s (rowProducts Script.operations br)
      (rowProducts Arithmetic.counted bq) := by
  unfold rowProducts
  refine Script.tabulate_refines (fun _ _ _ _ hs h => h.of_extends hs) ?_
  intro t ht i
  exact productList_refines (matchingOfFn fun g => (hb i g).of_extends ht)

private theorem scaledTable_refines {s : Script.Memory} {n m : ℕ}
    {ar br : Fin n → Fin m → Register} {aq bq : Fin n → Fin m → ℚ}
    {rr : Fin n → Register} {rq : Fin n → ℚ} (kept : List (Fin m))
    (ha : ∀ i g, s.HasValue (ar i g) (aq i g)) (hb : ∀ i g, s.HasValue (br i g) (bq i g))
    (hr : ∀ i, s.HasValue (rr i) (rq i)) :
    Script.Refines (fun s r q => ∀ i, s.HasValue (r i) (q i)) s
      (scaledTable Script.operations ar br rr kept) (scaledTable Arithmetic.counted aq bq rq kept) := by
  unfold scaledTable
  refine Script.tabulate_refines (fun _ _ _ _ hs h => h.of_extends hs) ?_
  intro t ht p
  let (i, g) := finProdFinEquiv.symm p
  let key := keptLookup kept g
  refine (Script.arithmetic_refines .div ((hr i).of_extends ht)
    ((hb i key).of_extends ht)).bind ?_
  intro u vr vq hu hv
  exact Script.arithmetic_refines .mul ((ha i key).of_extends (ht.trans hu)) hv

private theorem prefixPowers_refines {s : Script.Memory} {twoR : Register} {twoQ : ℚ}
    (hTwo : s.HasValue twoR twoQ) (flags : List Bool) :
    Script.Refines (fun s rs qs => List.Forall₂ s.HasValue rs qs) s
      (prefixPowers Script.operations twoR flags) (prefixPowers Arithmetic.counted twoQ flags) := by
  unfold prefixPowers
  have h (s : Script.Memory) (hr : s.HasValue twoR twoQ)
      (r : Register) (q : ℚ) (hs : s.HasValue r q) :
      Script.Refines (fun s rs qs => List.Forall₂ s.HasValue rs qs) s
        (flags.scanlM (fun x (flag : Bool) => if flag then Script.operations.mul x twoR else pure x) r)
        (flags.scanlM (fun x (flag : Bool) => if flag then Arithmetic.counted.mul x twoQ else pure x) q) := by
    induction flags generalizing s r q with
    | nil =>
      simp only [List.scanlM_nil]
      exact Script.Refines.pure (.cons hs .nil)
    | cons flag rest ih =>
      simp only [List.scanlM_cons]
      have step : Script.Refines Script.Memory.HasValue s
          (if flag then Script.operations.mul r twoR else pure r)
          (if flag then Arithmetic.counted.mul q twoQ else pure q) := by
        cases flag
        · exact Script.Refines.pure hs
        · exact Script.arithmetic_refines .mul hs hr
      refine step.bind ?_
      intro t vr vq ht hv
      refine (ih t (hr.of_extends ht) vr vq hv).bind ?_
      intro u rs qs hu hl
      exact Script.Refines.pure (.cons (hs.of_extends (ht.trans hu)) hl)
  exact h s hTwo .one 1 (hasOne s)

private theorem denominator_refines {s : Script.Memory} (n k : ℕ)
    {dr vr er : Register} {dq vq eq : ℚ}
    (hd : s.HasValue dr dq) (hv : s.HasValue vr vq) (he : s.HasValue er eq) :
    Script.Refines Script.Memory.HasValue s (perturbationDenominator Script.operations n k dr vr er)
      (perturbationDenominator Arithmetic.counted n k dq vq eq) := by
  unfold perturbationDenominator
  refine (incrementScalar_refines s n).bind ?_
  intro s₁ nr nq h₀₁ hn
  refine (incrementScalar_refines s₁ (k + 1)).bind ?_
  intro s₂ kr kq h₁₂ hk
  have h₀₂ := h₀₁.trans h₁₂
  refine (productList_refines (matchingReplicate (hv.of_extends h₀₂) n)).bind ?_
  intro s₃ pr pq h₂₃ hp
  have h₀₃ := h₀₂.trans h₂₃
  refine (Script.arithmetic_refines .mul (he.of_extends h₀₃) (hk.of_extends h₂₃)).bind ?_
  intro s₄ ar aq h₃₄ ha
  refine (Script.arithmetic_refines .mul ha (hv.of_extends (h₀₃.trans h₃₄))).bind ?_
  intro s₅ br bq h₄₅ hb
  have h₀₅ := h₀₃.trans (h₃₄.trans h₄₅)
  refine (Script.arithmetic_refines .mul hb (hd.of_extends h₀₅)).bind ?_
  intro s₆ fr fq h₅₆ hf
  have h₀₆ := h₀₅.trans h₅₆
  have h₁₆ := h₁₂.trans (h₂₃.trans (h₃₄.trans (h₄₅.trans h₅₆)))
  refine (Script.arithmetic_refines .mul (he.of_extends h₀₆) (hn.of_extends h₁₆)).bind ?_
  intro s₇ cr cq h₆₇ hc
  have h₃₇ := h₃₄.trans (h₄₅.trans (h₅₆.trans h₆₇))
  refine (Script.arithmetic_refines .mul hc (hp.of_extends h₃₇)).bind ?_
  intro s₈ xr xq h₇₈ hx
  have h₀₈ := h₀₆.trans (h₆₇.trans h₇₈)
  refine (Script.arithmetic_refines .mul hx (hd.of_extends h₀₈)).bind ?_
  intro s₉ gr gq h₈₉ hg
  have h₆₉ := h₆₇.trans (h₇₈.trans h₈₉)
  have h₀₉ := h₀₈.trans h₈₉
  have hn' := hn.of_extends (h₁₆.trans h₆₉)
  refine (Script.arithmetic_refines .mul hn' hn').bind ?_
  intro s₁₀ jr jq h₉₁₀ hj
  have h₀₁₀ := h₀₉.trans h₉₁₀
  refine (Script.arithmetic_refines .mul (he.of_extends h₀₁₀) hj).bind ?_
  intro s₁₁ tr tq h₁₀₁₁ ht
  have hd' := hd.of_extends (h₀₁₀.trans h₁₀₁₁)
  refine (Script.arithmetic_refines .mul hd' hd').bind ?_
  intro s₁₂ ur uq h₁₁₁₂ hu
  refine (Script.arithmetic_refines .mul (ht.of_extends h₁₁₁₂) hu).bind ?_
  intro s₁₃ wr wq h₁₂₁₃ hw
  have h₉₁₃ := h₉₁₀.trans (h₁₀₁₁.trans (h₁₁₁₂.trans h₁₂₁₃))
  refine (scalarMaximum_refines (hg.of_extends h₉₁₃) hw).bind ?_
  intro s₁₄ sr sq h₁₃₁₄ hs
  refine (scalarMaximum_refines (hf.of_extends (h₆₉.trans (h₉₁₃.trans h₁₃₁₄))) hs).bind ?_
  intro s₁₅ _ _ _ hbound
  exact Script.arithmetic_refines .add hbound (hasOne s₁₅)

private theorem preparedTable_refines {n k : ℕ} {s : Script.Memory}
    {rawR : Fin (n * k) → Register} {rawQ : Fin (n * k) → ℚ}
    {powersR : List Register} {powersQ : List ℚ} {δR privateR : Register} {δQ privateQ : ℚ}
    (hRaw : ∀ j, s.HasValue (rawR j) (rawQ j)) (hPowers : List.Forall₂ s.HasValue powersR powersQ)
    (hδ : s.HasValue δR δQ) (hPrivate : s.HasValue privateR privateQ) :
    Script.Refines (fun s r q => ∀ i g, s.HasValue (r i g) (q i g)) s
      (preparedTable Script.operations rawR powersR.toArray δR privateR)
      (preparedTable Arithmetic.counted rawQ powersQ.toArray δQ privateQ) := by
  unfold preparedTable
  refine Script.tabulate_refines (P := fun s (r : Fin (k + n) → Register)
    (q : Fin (k + n) → ℚ) => ∀ g, s.HasValue (r g) (q g))
    (fun _ _ _ _ hu h g => (h g).of_extends hu) ?_
  intro u hu i
  refine Script.tabulate_refines (P := Script.Memory.HasValue)
    (fun _ _ _ _ ht h => h.of_extends ht) ?_
  intro t ht g
  have hst := hu.trans ht
  refine Fin.addCases (fun j => ?_) (fun j => ?_) g
  · simp only [Fin.addCases_left]
    let ix := finProdFinEquiv (i, j)
    have hPower := (matchingLookup hPowers (ix.val + 1)).of_extends hst
    refine (Script.arithmetic_refines .mul hPower (hδ.of_extends hst)).bind ?_
    intro v _ _ hv hAdjustment
    refine (Script.arithmetic_refines .add (hasOne v) hAdjustment).bind ?_
    intro w _ _ hw hScale
    exact Script.arithmetic_refines .mul ((hRaw ix).of_extends (hst.trans (hv.trans hw))) hScale
  · simp only [Fin.addCases_right]
    by_cases hij : i = j
    · simpa [hij] using Script.Refines.pure (hPrivate.of_extends hst)
    · simpa [hij, Script.operations, Arithmetic.counted] using Script.Refines.pure (hasZero t)

set_option maxHeartbeats 2000000 in
theorem prepare_refines {n m : ℕ} (s : Script.Memory)
    (ar br : Fin n → Fin m → Register) (aq bq : Fin n → Fin m → ℚ)
    (ha : ∀ i g, s.HasValue (ar i g) (aq i g)) (hb : ∀ i g, s.HasValue (br i g) (bq i g)) :
    Script.Refines PreparedPacket.Matches s (prepareAlg Script.operations ar br)
      (prepareAlg Arithmetic.counted aq bq) := by
  unfold prepareAlg
  refine (inputFlags_refines ha).bind ?_
  intro s₁ flagsR flagsQ h₀₁ hFlags
  subst flagsQ
  refine (rowProducts_refines (fun i g => (hb i g).of_extends h₀₁)).bind ?_
  intro s₂ rowsR rowsQ h₁₂ hRows
  let kept := keptColumns flagsR
  have h₀₂ := h₀₁.trans h₁₂
  refine (scaledTable_refines kept (fun i g => (ha i g).of_extends h₀₂)
    (fun i g => (hb i g).of_extends h₀₂) hRows).bind ?_
  intro s₃ rawR rawQ h₂₃ hRaw
  refine (scalarFold_refines (fun _ _ _ _ _ h₁ h₂ => scalarMaximum_refines h₁ h₂)
    (matchingOfFn hRaw) (hasOne s₃)).bind ?_
  intro s₄ vR vQ h₃₄ hV
  refine (Script.arithmetic_refines .add (hasOne s₄) (hasOne s₄)).bind ?_
  intro s₅ twoR twoQ h₄₅ hTwo
  refine (Script.arithmetic_refines .add hTwo hTwo).bind ?_
  intro s₆ fourR fourQ h₅₆ hFour
  refine (Script.arithmetic_refines .add hFour hFour).bind ?_
  intro s₇ eightR eightQ h₆₇ hEight
  refine (prefixPowers_refines (hTwo.of_extends (h₅₆.trans h₆₇))
    (rankedFlags flagsR kept)).bind ?_
  intro s₈ powersR powersQ h₇₈ hPowers
  have h₆₈ := h₆₇.trans h₇₈
  have h₄₈ := h₄₅.trans (h₅₆.trans h₆₈)
  refine (denominator_refines n kept.length (matchingLookup hPowers (n * kept.length))
    (hV.of_extends h₄₈) (hEight.of_extends h₇₈)).bind ?_
  intro s₉ denR denQ h₈₉ hDen
  refine (Script.arithmetic_refines .div (hasOne s₉) hDen).bind ?_
  intro s₁₀ δR δQ h₉₁₀ hδ
  have h₈₁₀ := h₈₉.trans h₉₁₀
  refine (Script.arithmetic_refines .div (hasOne s₁₀)
    (hFour.of_extends (h₆₈.trans h₈₁₀))).bind ?_
  intro s₁₁ privateR privateQ h₁₀₁₁ hPrivate
  have h₈₁₁ := h₈₁₀.trans h₁₀₁₁
  have h₃₁₁ := h₃₄.trans (h₄₈.trans h₈₁₁)
  refine (preparedTable_refines (fun j => (hRaw j).of_extends h₃₁₁)
    (hPowers.imp (fun _ _ h => h.of_extends h₈₁₁)) (hδ.of_extends h₁₀₁₁) hPrivate).bind ?_
  intro u valsR valsQ hu hVals
  exact Script.Refines.pure ⟨rfl, hVals⟩

end EF1FPO.FixedAgents
