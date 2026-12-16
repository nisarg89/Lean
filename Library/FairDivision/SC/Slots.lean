import FairDivision.LinearAlgebra.CountedBirkhoff
import FairDivision.SC.Model

/-! Marginal-preserving sorted slots and integral flow for mandatory and optional recipients. -/
noncomputable section
namespace SantaClaus

abbrev SharesSC (I : Inst) := Fin I.n → Fin I.m → ℚ
def fractionalSC (I : Inst) (x : SharesSC I) : Prop :=
  (∀ i g, 0 ≤ x i g) ∧ ∀ g, ∑ i, x i g ≤ 1

def sharesBits (I : Inst) (x : SharesSC I) : Word :=
  tab fun i => tab fun g => ratBits (x i g)

abbrev Mix (I : Inst) := List (ℚ × Alloc I)
def mixBits (I : Inst) (p : Mix I) : Word :=
  pack (p.map fun t => pack [ratBits t.1, out I t.2])

def distributionSC (I : Inst) (p : Mix I) : Prop :=
  (∀ t ∈ p, 0 < t.1) ∧ (p.map Prod.fst).sum = 1

def cappedUtility (I : Inst) (T : ℚ) (a : Alloc I) (i : Fin I.n) : ℚ :=
  ∑ g, if a g = some i then min T (I.v i g) else 0

structure SlotInput where
  I : Inst
  x : SharesSC I
  feasible : fractionalSC I x
  T : ℚ
  nonneg : 0 ≤ T
  positive : 0 < I.m

namespace SlotInput

/-- Mass of the prefix of length q lying in the j-th unit slot. -/
def portion (j : ℕ) (q : ℚ) : ℚ := min q (↑j + 1) - min q ↑j

theorem portion_properties (j : ℕ) :
    Monotone (portion j) ∧
    (∀ q, 0 ≤ portion j q ∧ portion j q ≤ 1) ∧
    (∀ q, q ≤ (j : ℚ) → portion j q = 0) ∧
    (∀ q, (j : ℚ) + 1 ≤ q → portion j q = 1) := by
  unfold portion
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q h
    simp only [min_def]
    split_ifs <;> linarith
  · intro q
    simp only [min_def]
    split_ifs <;> constructor <;> linarith
  · intro q h
    rw [min_eq_left (by linarith : q ≤ (j : ℚ) + 1), min_eq_left h, sub_self]
  · intro q h
    rw [min_eq_right h, min_eq_right (by linarith : (j : ℚ) ≤ q)]
    ring

theorem sum_portions {k : ℕ} {q : ℚ} (hq : 0 ≤ q) (hle : q ≤ (k : ℚ)) :
    ∑ j : Fin k, portion j.val q = q := by
  rw [Fin.sum_univ_eq_sum_range (fun j => portion j q)]
  simpa [portion, min_eq_left hle, min_eq_right hq] using
    Finset.sum_range_sub (fun j => min q (j : ℚ)) k

variable (s : SlotInput) (i : Fin s.I.n)

def ranking : Equiv.Perm (Fin s.I.m) :=
  Tuple.sort fun g => -min s.T (s.I.v i g)

theorem ranking_antitone {g h : Fin s.I.m} (hle : g ≤ h) :
    min s.T (s.I.v i (s.ranking i h)) ≤ min s.T (s.I.v i (s.ranking i g)) :=
  neg_le_neg_iff.mp (Tuple.monotone_sort (fun g => -min s.T (s.I.v i g)) hle)

def mass : ℚ := ∑ g, s.x i g

def cumulative (k : ℕ) : ℚ :=
  ∑ r ∈ Finset.range k, if h : r < s.I.m then s.x i (s.ranking i ⟨r, h⟩) else 0

theorem cumulative_properties :
    s.cumulative i 0 = 0 ∧ s.cumulative i s.I.m = s.mass i ∧
    Monotone (s.cumulative i) ∧
    ∀ g : Fin s.I.m, s.cumulative i (g.val + 1) =
      s.cumulative i g.val + s.x i (s.ranking i g) := by
  refine ⟨by simp [cumulative], ?_, ?_, ?_⟩
  · unfold mass
    rw [← Equiv.sum_comp (s.ranking i) (s.x i), Finset.sum_fin_eq_sum_range]
    rfl
  · intro k l h
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    intro r _ _
    split
    · exact s.feasible.1 _ _
    · exact le_rfl
  · intro g
    simp [cumulative, Finset.sum_range_succ, g.isLt]

end SlotInput

namespace SlotInput

open FairDivision.LinearAlgebra.CountedBirkhoff

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]

omit [Fintype β] in
/-- Read off the marginal of a single edge directly from a trace. -/
theorem trace_marginal {M : Matrix β β ℚ} {terms : List (ℚ × Equiv.Perm β)}
    (h : GreedyTrace M terms) (i j : β) :
    (terms.map fun t => if t.2 i = j then t.1 else 0).sum = M i j := by
  induction h with
  | zero => simp
  | @subtract M σ k hpos hmin rest tail ih =>
    simp only [List.map_cons, List.sum_cons, ih, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq]
    split <;> simp

/-- Add uniform dummy rows to a rectangular matching matrix and index the
result by its columns. The residual is zero when there are no dummy rows. -/
theorem complete_matrix (A : α → β → ℚ) (hA : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i, ∑ j, A i j = 1) (hc : ∀ j, ∑ i, A i j ≤ 1) :
    ∃ (e : α ↪ β) (M : Matrix β β ℚ), M ∈ doublyStochastic ℚ β ∧
      ∀ i j, M (e i) j = A i j := by
  let d := Fintype.card β - Fintype.card α
  let slack (j : β) : ℚ := 1 - ∑ i, A i j
  have hn (j : β) : 0 ≤ slack j := sub_nonneg.mpr (hc j)
  have hsum : ∑ j, slack j = (Fintype.card β : ℚ) - Fintype.card α := by
    unfold slack
    rw [Finset.sum_sub_distrib, Finset.sum_comm (f := fun j i => A i j)]
    simp [hr]
  have hle : Fintype.card α ≤ Fintype.card β := by
    have h : 0 ≤ (Fintype.card β : ℚ) - Fintype.card α :=
      hsum ▸ Finset.sum_nonneg (fun j _ => hn j)
    exact_mod_cast sub_nonneg.mp h
  have hd : ∑ j, slack j = (d : ℚ) := by rw [hsum, Nat.cast_sub hle]
  let f : α ⊕ Fin d ≃ β := Fintype.equivOfCardEq (by simp [d, Nat.add_sub_of_le hle])
  let B (i : α ⊕ Fin d) (j : β) : ℚ :=
    Sum.elim (fun a => A a j) (fun _ => slack j / d) i
  let M : Matrix β β ℚ := Matrix.of fun i => B (f.symm i)
  refine ⟨⟨fun i => f (.inl i), f.injective.comp Sum.inl_injective⟩, M, ?_, ?_⟩
  · rw [mem_doublyStochastic_iff_sum]
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      change 0 ≤ B (f.symm i) j
      cases f.symm i with
      | inl a => exact hA a j
      | inr k => exact div_nonneg (hn j) (by positivity)
    · intro i
      change ∑ j, B (f.symm i) j = 1
      cases f.symm i with
      | inl a => exact hr a
      | inr k =>
        change ∑ j, slack j / d = 1
        rw [← Finset.sum_div, hd, div_self]
        exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt))
    · intro j
      change ∑ i, B (f.symm i) j = 1
      rw [f.symm.sum_comp (fun i => B i j), Fintype.sum_sum_type]
      change (∑ i, A i j) + (∑ _k : Fin d, slack j / d) = 1
      have ed : (d : ℚ) * (slack j / d) = slack j := by
        by_cases h : (d : ℚ) = 0
        · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp
            (hd.trans h) j (Finset.mem_univ _)
          rw [hz, zero_div, mul_zero]
        · field_simp
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ed]
      simp [slack]
  · intro i j
    change B (f.symm (f (.inl i))) j = A i j
    rw [f.symm_apply_apply]
    rfl

end SlotInput

namespace SlotInput

theorem sum_over_list {α β : Type} [Fintype β] (l : List α) (f : α → β → ℚ) :
    (l.map fun a => ∑ b, f a b).sum = ∑ b, (l.map fun a => f a b).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

end SlotInput

namespace SlotInput

open FairDivision.LinearAlgebra.CountedBirkhoff

/-- A rectangular fractional matching with saturated rows is a lottery of
supported injections. The list length counts terms before merging. -/
theorem injection_lottery {α β : Type} [Fintype α] [Nonempty α] [Fintype β]
    [Nonempty β] [DecidableEq β]
    (A : α → β → ℚ) (hA : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i, ∑ j, A i j = 1) (hc : ∀ j, ∑ i, A i j ≤ 1) :
    ∃ p : List (ℚ × (α ↪ β)), (∀ t ∈ p, 0 < t.1) ∧ (p.map Prod.fst).sum = 1 ∧
      p.length ≤ (Fintype.card β)^2 ∧
      (∀ i j, (p.map fun t => if t.2 i = j then t.1 else 0).sum = A i j) ∧
      (∀ t ∈ p, ∀ i, 0 < A i (t.2 i)) := by
  obtain ⟨e, M, hM, he⟩ := complete_matrix A hA hr hc
  obtain ⟨l, htrace, hlen, _⟩ := exists_greedy_decomposition hM
  let p : List (ℚ × (α ↪ β)) := l.map fun t => (t.1, e.trans t.2.toEmbedding)
  have pos : ∀ t ∈ p, 0 < t.1 := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact htrace.coefficients_pos u hu
  have marg (i : α) (j : β) :
      (p.map fun t => if t.2 i = j then t.1 else 0).sum = A i j := by
    rw [← he]
    simp only [p, List.map_map, Function.comp_def, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding]
    exact trace_marginal htrace _ _
  refine ⟨p, pos, ?_, by simpa [p] using hlen, marg, ?_⟩
  · obtain ⟨i⟩ := ‹Nonempty α›
    rw [← hr i, ← Finset.sum_congr rfl (fun j _ => marg i j),
      ← sum_over_list p (fun t j => if t.2 i = j then t.1 else 0)]
    simp
  · intro t ht i
    rw [← marg]
    refine (pos t ht).trans_le (List.single_le_sum ?_ _ ?_)
    · intro a ha
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      split
      · exact (pos u hu).le
      · exact le_rfl
    · exact List.mem_map.mpr ⟨t, ht, ite_eq_left rfl⟩

end SlotInput

namespace SlotInput

/-- Compare two realizations by charging all but the first slot of one
to the preceding slots of the other. -/
theorem width_of_shift {n : ℕ} (u v : Fin (n + 1) → ℚ) (T : ℚ)
    (hu : u 0 ≤ T) (hv : 0 ≤ v (Fin.last n))
    (h : ∀ j : Fin n, u j.succ ≤ v j.castSucc) :
    ∑ j, u j ≤ (∑ j, v j) + T := by
  rw [Fin.sum_univ_succ u, Fin.sum_univ_castSucc v]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  linarith

end SlotInput

namespace SlotInput

variable (s : SlotInput)

/-- A fully dummy final slot is allowed, including for an empty row. -/
abbrev Slot (i : Fin s.I.n) := Fin (⌊s.mass i⌋₊ + 1)
abbrev Row := Σ i, s.Slot i
abbrev Column := Fin s.I.m ⊕ Fin s.I.n

variable (i : Fin s.I.n)

def leftEnd (g : Fin s.I.m) : ℚ := s.cumulative i ((s.ranking i).symm g).val
def rightEnd (g : Fin s.I.m) : ℚ := s.cumulative i (((s.ranking i).symm g).val + 1)

def piece (j : s.Slot i) (g : Fin s.I.m) : ℚ :=
  portion j.val (s.rightEnd i g) - portion j.val (s.leftEnd i g)

def entry (r : s.Row) (c : s.Column) : ℚ :=
  Sum.elim (fun g => s.piece r.1 r.2 g)
    (fun k => if r.1 = k then 1 - portion r.2.val (s.mass r.1) else 0) c

def slotValue (c : s.Column) : ℚ :=
  Sum.elim (fun g => min s.T (s.I.v i g)) (fun _ => 0) c

def realize (f : s.Row ↪ s.Column) : Alloc s.I :=
  fun g => (Function.partialInv f (.inl g)).map Sigma.fst

theorem piece_nonneg (j : s.Slot i) (g : Fin s.I.m) : 0 ≤ s.piece i j g := by
  apply sub_nonneg.mpr
  apply (portion_properties _).1
  exact (s.cumulative_properties i).2.2.1 (Nat.le_succ _)

theorem piece_column (g : Fin s.I.m) : ∑ j, s.piece i j g = s.x i g := by
  obtain ⟨hz, he, hm, hs⟩ := s.cumulative_properties i
  have h (n : ℕ) (hn : n ≤ s.I.m) :
      ∑ j : s.Slot i, portion j.val (s.cumulative i n) = s.cumulative i n := by
    apply sum_portions
    · rw [← hz]
      exact hm (Nat.zero_le _)
    · rw [Nat.cast_add, Nat.cast_one]
      exact (hm hn).trans (he.le.trans (Nat.lt_floor_add_one _).le)
  let r := (s.ranking i).symm g
  have eq := hs r
  simp only [r, Equiv.apply_symm_apply] at eq
  unfold piece rightEnd leftEnd
  rw [Finset.sum_sub_distrib, h _ r.isLt, h _ (Nat.le_of_lt r.isLt), eq]
  ring

theorem piece_row (j : s.Slot i) : ∑ g, s.piece i j g = portion j.val (s.mass i) := by
  obtain ⟨hz, he, _, _⟩ := s.cumulative_properties i
  rw [← Equiv.sum_comp (s.ranking i) (s.piece i j)]
  simp only [piece, rightEnd, leftEnd, Equiv.symm_apply_apply]
  let u (k : ℕ) := portion j.val (s.cumulative i k)
  rw [Fin.sum_univ_eq_sum_range (fun r => u (r + 1) - u r), Finset.sum_range_sub]
  simp only [u, hz, he, (portion_properties _).2.2.1 0 (Nat.cast_nonneg _), sub_zero]

theorem piece_crosses (j : s.Slot i) (g : Fin s.I.m) (h : 0 < s.piece i j g) :
    s.leftEnd i g < (j.val : ℚ) + 1 ∧ (j.val : ℚ) < s.rightEnd i g := by
  obtain ⟨_, hb, hzero, hone⟩ := portion_properties j.val
  unfold piece at h
  constructor
  · by_contra! hle
    rw [hone _ hle] at h
    exact (not_lt_of_ge (hb _).2) (sub_pos.mp h)
  · by_contra! hle
    rw [hzero _ hle] at h
    exact (not_lt_of_ge (hb _).1) (sub_pos.mp h)

theorem realize_edge (f : s.Row ↪ s.Column) (g : Fin s.I.m) (q : ℚ) :
    (if s.realize f g = some i then q else 0) =
      ∑ j : s.Slot i, if f ⟨i, j⟩ = Sum.inl g then q else 0 := by
  have he (j : s.Slot i) : f ⟨i, j⟩ = .inl g ↔
      Function.partialInv f (.inl g) = some ⟨i, j⟩ :=
    (f.injective.isPartialInv _ _).symm
  simp_rw [he]
  unfold realize
  cases h : Function.partialInv f (.inl g) with
  | none => simp
  | some r =>
    rcases r with ⟨k, l⟩
    by_cases hki : k = i
    · subst k
      simp
    · simp [hki]

end SlotInput

namespace SlotInput

variable (s : SlotInput)

theorem entry_nonneg (r : s.Row) (c : s.Column) : 0 ≤ s.entry r c := by
  cases c with
  | inl g => exact s.piece_nonneg r.1 r.2 g
  | inr k =>
    simp only [entry, Sum.elim_inr]
    split
    · exact sub_nonneg.mpr ((portion_properties _).2.1 _).2
    · exact le_rfl

theorem entry_row (r : s.Row) : ∑ c, s.entry r c = 1 := by
  rw [Fintype.sum_sum_type]
  simp [entry, s.piece_row]

theorem entry_column (c : s.Column) : ∑ r, s.entry r c ≤ 1 := by
  rw [Fintype.sum_sigma]
  cases c with
  | inl g =>
    simpa [entry, s.piece_column] using s.feasible.2 g
  | inr k =>
    change (∑ i, ∑ j : s.Slot i, if i = k then
      1 - portion j.val (s.mass i) else 0) ≤ 1
    rw [Finset.sum_eq_single k]
    · rw [Fin.sum_univ_castSucc]
      have hz (j : Fin ⌊s.mass k⌋₊) :
          portion j.val (s.mass k) = 1 := by
        apply (portion_properties _).2.2.2
        have hf : (⌊s.mass k⌋₊ : ℚ) ≤ s.mass k :=
          Nat.floor_le (Finset.sum_nonneg (fun g _ => s.feasible.1 k g))
        exact le_trans (by exact_mod_cast j.isLt : (j.val : ℚ) + 1 ≤ ⌊s.mass k⌋₊) hf
      simp [hz, ((portion_properties ⌊s.mass k⌋₊).2.1 (s.mass k)).1]
    · intro i _ h
      simp [h]
    · simp

variable (i : Fin s.I.n)

theorem slotValue_bounds (c : s.Column) : 0 ≤ s.slotValue i c ∧ s.slotValue i c ≤ s.T := by
  cases c with
  | inl g => exact ⟨le_min s.nonneg (s.I.nonneg i g), min_le_left _ _⟩
  | inr k => exact ⟨le_rfl, s.nonneg⟩

theorem adjacent (j : Fin ⌊s.mass i⌋₊) (a b : s.Column)
    (ha : 0 < s.entry ⟨i, j.castSucc⟩ a) (hb : 0 < s.entry ⟨i, j.succ⟩ b) :
    s.slotValue i b ≤ s.slotValue i a := by
  cases a with
  | inr k =>
    have hf : (⌊s.mass i⌋₊ : ℚ) ≤ s.mass i :=
      Nat.floor_le (Finset.sum_nonneg (fun g _ => s.feasible.1 i g))
    have hz := (portion_properties j.val).2.2.2 (s.mass i)
      (le_trans (by exact_mod_cast j.isLt : (j.val : ℚ) + 1 ≤ ⌊s.mass i⌋₊) hf)
    simp [entry, hz] at ha
  | inl g =>
    cases b with
    | inr k => exact (s.slotValue_bounds i (.inl g)).1
    | inl h =>
      have h1 := (s.piece_crosses i j.castSucc g ha).1
      have h2 := (s.piece_crosses i j.succ h hb).2
      have hle : (s.ranking i).symm g ≤ (s.ranking i).symm h := by
        by_contra! hgt
        have he : s.rightEnd i h ≤ s.leftEnd i g :=
          (s.cumulative_properties i).2.2.1 hgt
        simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h1 h2
        linarith
      simpa [slotValue] using s.ranking_antitone i hle

theorem realized_utility (f : s.Row ↪ s.Column) :
    cappedUtility s.I s.T (s.realize f) i =
      ∑ j : s.Slot i, s.slotValue i (f ⟨i, j⟩) := by
  unfold cappedUtility
  simp_rw [s.realize_edge i f]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases h : f ⟨i, j⟩ <;> simp [slotValue]

end SlotInput

namespace SlotInput

variable (s : SlotInput)

def decode (p : List (ℚ × (s.Row ↪ s.Column))) : Mix s.I :=
  p.map fun t => (t.1, s.realize t.2)

theorem decoded_lottery (p : List (ℚ × (s.Row ↪ s.Column)))
    (hpos : ∀ t ∈ p, 0 < t.1) (hsum : (p.map Prod.fst).sum = 1)
    (hlen : p.length ≤ (Fintype.card s.Column)^2)
    (hmarg : ∀ r c, (p.map fun t => if t.2 r = c then t.1 else 0).sum = s.entry r c)
    (hsupp : ∀ t ∈ p, ∀ r, 0 < s.entry r (t.2 r)) :
    distributionSC s.I (s.decode p) ∧
    (s.decode p).length ≤ (s.I.m + s.I.n)^2 ∧
    (∀ i g, ((s.decode p).map fun t => if t.2 g = some i then t.1 else 0).sum = s.x i g) ∧
    ∀ t ∈ s.decode p, ∀ u ∈ s.decode p, ∀ i, cappedUtility s.I s.T t.2 i ≤
      cappedUtility s.I s.T u.2 i + s.T := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact hpos a ha
  · simpa [decode, Function.comp_def] using hsum
  · simpa [decode, Column] using hlen
  · intro i g
    simp only [decode, List.map_map, Function.comp_def]
    simp_rw [s.realize_edge i]
    rw [sum_over_list]
    simp only [hmarg]
    exact s.piece_column i g
  · intro t ht u hu i
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hu
    change cappedUtility _ _ (s.realize a.2) i ≤ cappedUtility _ _ (s.realize b.2) i + s.T
    rw [s.realized_utility, s.realized_utility]
    apply width_of_shift
    · exact (s.slotValue_bounds i _).2
    · exact (s.slotValue_bounds i _).1
    · intro j
      exact s.adjacent i j _ _ (hsupp b hb _) (hsupp a ha _)

/-- Small recipients can discard their final slot. Each supported choice in
the preceding full slots covers the next slot's fractional utility. -/
theorem full_slot_loss (i : Fin s.I.n) (f : Fin ⌊s.mass i⌋₊ → Fin s.I.m)
    (hf : ∀ j, 0 < s.piece i j.castSucc (f j)) :
    (∑ g, s.x i g * min s.T (s.I.v i g)) ≤
      (∑ j, min s.T (s.I.v i (f j))) + s.T := by
  let u (j : s.Slot i) : ℚ := ∑ g, s.piece i j g * min s.T (s.I.v i g)
  have eu : ∑ g, s.x i g * min s.T (s.I.v i g) = ∑ j, u j := by
    unfold u
    rw [Finset.sum_comm (f := fun j g => s.piece i j g * min s.T (s.I.v i g))]
    simp_rw [← Finset.sum_mul, s.piece_column]
  have ub (j : s.Slot i) (v : ℚ) (hv : 0 ≤ v)
      (h : ∀ g, 0 < s.piece i j g → min s.T (s.I.v i g) ≤ v) : u j ≤ v := by
    calc
      u j ≤ ∑ g, s.piece i j g * v := by
        refine Finset.sum_le_sum fun g _ => ?_
        rcases (s.piece_nonneg i j g).eq_or_lt with he | hp
        · simp [← he]
        · exact mul_le_mul_of_nonneg_left (h g hp) hp.le
      _ = portion j.val (s.mass i) * v := by rw [← Finset.sum_mul, s.piece_row]
      _ ≤ v := mul_le_of_le_one_left hv ((portion_properties _).2.1 _).2
  rw [eu, Fin.sum_univ_succ]
  have first := ub 0 s.T s.nonneg (fun g _ => min_le_left _ _)
  have tail (j : Fin ⌊s.mass i⌋₊) : u j.succ ≤ min s.T (s.I.v i (f j)) := by
    apply ub _ _ (le_min s.nonneg (s.I.nonneg _ _))
    intro g hg
    exact s.adjacent i j (.inl (f j)) (.inl g) (hf j) hg
  rw [add_comm]
  exact add_le_add (Finset.sum_le_sum fun j _ => tail j) first

end SlotInput

namespace SlotInput

/-- The combinatorial guarantee of sorted-slot rounding. This supplies the
same marginals and width simultaneously for all agents. -/
theorem exists_lottery (s : SlotInput) :
    ∃ p : Mix s.I, distributionSC s.I p ∧ p.length ≤ (s.I.m + s.I.n)^2 ∧
      (∀ i g, (p.map fun t => if t.2 g = some i then t.1 else 0).sum = s.x i g) ∧
      ∀ t ∈ p, ∀ u ∈ p, ∀ i, cappedUtility s.I s.T t.2 i ≤
        cappedUtility s.I s.T u.2 i + s.T := by
  let : Nonempty s.Row := ⟨⟨⟨0, s.I.hn⟩, ⟨0, Nat.succ_pos _⟩⟩⟩
  let : Nonempty s.Column := ⟨Sum.inl ⟨0, s.positive⟩⟩
  obtain ⟨p, hp, hsum, hl, hm, hs⟩ :=
    injection_lottery s.entry s.entry_nonneg s.entry_row s.entry_column
  exact ⟨s.decode p, s.decoded_lottery p hp hsum hl hm hs⟩

end SlotInput

/-- Saturate mandatory unit rows and maximize the number of optional matches.
Apply Hall after padding optional rows by the floor of the aggregate deficit. -/
-- uses:
theorem roundUnitRows (I : Inst) (x : SharesSC I) (hx : fractionalSC I x)
    (hrow : ∀ i, ∑ g, x i g ≤ 1) (required : Finset (Fin I.n))
    (hsat : ∀ i ∈ required, ∑ g, x i g = 1) :
    ∃ a : Alloc I, (∀ i g, a g = some i → 0 < x i g) ∧
      (∀ i, (Finset.univ.filter fun g => a g = some i).card ≤ 1) ∧
      (∀ i ∈ required, ∃ g, a g = some i) ∧
      (∑ i, ∑ g, x i g) ≤ ((Finset.univ.filter fun g => (a g).isSome).card : ℚ) := by
  classical
  -- Only optional rows may use dummy goods. Rounding the total deficit down
  -- leaves enough dummy goods for Hall and forces enough real matches.
  let deficit : ℚ := ∑ i, (1 - ∑ g, x i g)
  let k := ⌊deficit⌋₊
  let N (i : Fin I.n) : Finset (Fin I.m ⊕ Fin k) :=
    (Finset.univ.filter fun g => 0 < x i g).disjSum
      (if i ∈ required then ∅ else Finset.univ)
  have hall : ∀ A : Finset (Fin I.n), A.card ≤ (A.biUnion N).card := by
    intro A
    let S := A.biUnion N
    have bound : (∑ i ∈ A, ∑ g, x i g) ≤ (S.toLeft.card : ℚ) := by
      calc
        _ = ∑ g ∈ S.toLeft, ∑ i ∈ A, x i g := by
          rw [Finset.sum_comm]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) ?_
          intro g _ hg
          refine Finset.sum_eq_zero fun i hi => le_antisymm (le_of_not_gt ?_) (hx.1 i g)
          intro h
          exact hg (Finset.mem_toLeft.mpr (Finset.mem_biUnion.mpr
            ⟨i, hi, Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩))
        _ ≤ ∑ _g ∈ S.toLeft, (1 : ℚ) := by
          refine Finset.sum_le_sum fun g _ => le_trans ?_ (hx.2 g)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => hx.1 i g)
        _ = _ := by simp
    by_cases all : A ⊆ required
    · have eq : (∑ i ∈ A, ∑ g, x i g) = (A.card : ℚ) := by
        rw [Finset.sum_congr rfl (fun i hi => hsat i (all hi))]
        simp
      rw [eq] at bound
      exact le_trans (by exact_mod_cast bound : A.card ≤ S.toLeft.card) Finset.card_toLeft_le
    · obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp all
      have dummy : S.toRight = Finset.univ := by
        refine Finset.eq_univ_of_forall fun j => Finset.mem_toRight.mpr ?_
        exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.inr_mem_disjSum.mpr (by simp [hn])⟩
      have sub : (∑ i ∈ A, (1 - ∑ g, x i g)) ≤ deficit :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => sub_nonneg.mpr (hrow i))
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sub
      have strict : (A.card : ℚ) < (S.toLeft.card : ℚ) + k + 1 := by
        have gap : deficit < (k : ℚ) + 1 := Nat.lt_floor_add_one deficit
        linarith
      have nat : A.card < S.toLeft.card + k + 1 := by exact_mod_cast strict
      change A.card ≤ S.card
      rw [← Finset.card_toLeft_add_card_toRight, dummy, Finset.card_univ, Fintype.card_fin]
      exact Nat.le_of_lt_succ nat
  obtain ⟨f, inj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hall
  let a : Alloc I := fun g => if h : ∃ i, f i = Sum.inl g then some h.choose else none
  have owner (i : Fin I.n) (g : Fin I.m) : a g = some i ↔ f i = Sum.inl g := by
    dsimp [a]
    split
    · next h =>
        rw [Option.some.injEq]
        exact ⟨fun h' => h' ▸ h.choose_spec, fun hi => inj (h.choose_spec.trans hi.symm)⟩
    · next h => exact iff_of_false (by simp) (fun hi => h ⟨i, hi⟩)
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · intro i g h
    have mem := hf i
    rw [(owner i g).mp h] at mem
    exact (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp mem)).2
  · intro i
    refine Finset.card_le_one.mpr ?_
    intro g hg g' hg'
    exact Sum.inl.inj (((owner i g).mp (Finset.mem_filter.mp hg).2).symm.trans
      ((owner i g').mp (Finset.mem_filter.mp hg').2))
  · intro i hi
    have mem := hf i
    cases h : f i with
    | inl g => exact ⟨g, (owner i g).mpr h⟩
    | inr j => simp [h, N, hi] at mem
  · let S := Finset.univ.image f
    have realGoods : (Finset.univ.filter fun g => (a g).isSome) = S.toLeft := by
      ext g
      simp [S, Option.isSome_iff_exists, owner]
    rw [realGoods]
    have count : S.toLeft.card + S.toRight.card = I.n := by
      rw [Finset.card_toLeft_add_card_toRight, Finset.card_image_of_injective _ inj,
        Finset.card_univ, Fintype.card_fin]
    have lim : S.toRight.card ≤ k := by simpa using Finset.card_le_univ S.toRight
    have eq : deficit = (I.n : ℚ) - ∑ i, ∑ g, x i g := by
      simp [deficit, Finset.sum_sub_distrib]
    have le : (k : ℚ) ≤ deficit :=
      Nat.floor_le (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hrow i))
    have c : (I.n : ℚ) ≤ (S.toLeft.card : ℚ) + k := by
      exact_mod_cast (show I.n ≤ S.toLeft.card + k by omega)
    linarith


end SantaClaus
