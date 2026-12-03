import EF1FPO.StronglyPolynomial.Grid
import EF1FPO.StronglyPolynomial.RivalLevelsRAM

/-! Native weak-grid descriptor setup, finite level loop and exact commit. -/

set_option autoImplicit false
open scoped BigOperators
namespace EF1FPO.V5GridRowsRAM
open OAI.Optimization.LinearProgramming RAM RAM.Callable

abbrev Mem := Memory ℚ
abbrev Key := V5CutoffRAM.Key
abbrev Extended := V5Cutoff.Extended Key

def key (q : ℚ) : Key := toLex (q, 0)
def embed (q : ℚ) : Extended := ↑((↑(key q)) : WithBot Key)

def shortLevel (I : Instance) (c : V5Grid.Solver.Primitive I → ℚ) (x : I.Agent → ℚ)
    (i : I.Agent) (g : I.Good) : WithBot Key :=
  Finset.univ.sup fun j : I.Agent => if j ≠ i ∧ 0 < I.v j g then
    ↑(key (x j + c (V5Grid.Solver.Primitive.gain I i j g))) else ⊥

structure BundleRoster (I : Instance) (b : I.Agent → ℚ) (p : ℚ)
    (c : V5Grid.Solver.Primitive I → ℚ) (x : I.Agent → ℚ) (i : I.Agent)
    (a : V5Grid.Index I.n) (m : Mem) : Prop where
  native : ∀ S : Finset ℕ, S ⊆ (List.range (m.index 50)).toFinset → S.Nonempty →
    V5CutoffRAM.bundle 2 false m S →
    ∃ T : Finset I.Good, T ⊆ I.positiveGoods i ∧ T.Nonempty ∧ V5Grid.accept I (b i) p i a T ∧
      ∀ g ∈ T, ∃ j ∈ S, V5RivalLevelsRAM.level false m j = shortLevel I c x i g
  grid : ∀ T : Finset I.Good, T ⊆ I.positiveGoods i → T.Nonempty → V5Grid.accept I (b i) p i a T →
    ∃ S : Finset ℕ, S ⊆ (List.range (m.index 50)).toFinset ∧ S.Nonempty ∧
      V5CutoffRAM.bundle 2 false m S ∧
      ∀ j ∈ S, ∃ g ∈ T, V5RivalLevelsRAM.level false m j = shortLevel I c x i g

/-- The dense native scan includes zero-valued goods without affecting any
qualifying bundle. Their weights are removed before interpreting a bundle. -/
theorem dense_roster (I : Instance) (b : I.Agent → ℚ) (p : ℚ)
    (c : V5Grid.Solver.Primitive I → ℚ) (x : I.Agent → ℚ) (i : I.Agent)
    (a : V5Grid.Index I.n) (m : Mem)
    (goods : m.index 50 = I.m) (exponent : m.index 58 = I.n+1)
    (factor : m.data 50 = V5Grid.level I.n (b i) p a)
    (weight : ∀ g : I.Good, V5CutoffRAM.weight 2 m g.val = I.v i g)
    (levels : ∀ g : I.Good, 0 < I.v i g → V5RivalLevelsRAM.level false m g.val = shortLevel I c x i g) :
    BundleRoster I b p c x i a m := by
  classical
  have positive (g : I.Good) : g ∈ I.positiveGoods i ↔ 0 < I.v i g := by simp [Instance.positiveGoods]
  have accepted (T : Finset I.Good) :
      V5CutoffRAM.bundle 2 false m (T.map Fin.valEmbedding) ↔ V5Grid.accept I (b i) p i a T := by
    simp [V5CutoffRAM.bundle, V5CutoffRAM.accepts, V5CutoffRAM.score, V5CutoffRAM.power,
      factor, exponent, weight, V5Grid.accept]
  constructor
  · intro S hS _ hA
    let T : Finset I.Good := Finset.univ.filter fun g => g.val ∈ S ∧ 0 < I.v i g
    have mem (g : I.Good) : g ∈ T ↔ g.val ∈ S ∧ 0 < I.v i g := by simp [T]
    have sub : T.map Fin.valEmbedding ⊆ S := by
      intro j hj
      obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hj
      exact ((mem g).mp hg).1
    have total : (∑ j ∈ T.map Fin.valEmbedding, V5CutoffRAM.weight 2 m j) =
        ∑ j ∈ S, V5CutoffRAM.weight 2 m j := by
      apply Finset.sum_subset sub
      intro j hj hNotMapped
      let g : I.Good := ⟨j, by simpa [goods] using hS hj⟩
      rw [show j = g.val from rfl, weight]
      apply le_antisymm _ (I.nonneg i g)
      exact le_of_not_gt fun h => hNotMapped (Finset.mem_map.mpr ⟨g, (mem g).mpr ⟨hj,h⟩,rfl⟩)
    have hb : V5CutoffRAM.bundle 2 false m (T.map Fin.valEmbedding) := by
      simpa only [V5CutoffRAM.bundle, total] using hA
    have ha := (accepted T).mp hb
    have hn : T.Nonempty := by
      by_contra he
      have Tempty := Finset.not_nonempty_iff_eq_empty.mp he
      norm_num [V5Grid.accept, Tempty, V5Grid.exponent, pow_succ] at ha
    exact ⟨T, fun g hg => (positive g).mpr ((mem g).mp hg).2, hn, ha,
      fun g hg => ⟨g.val, ((mem g).mp hg).1, levels g ((mem g).mp hg).2⟩⟩
  · intro T hT hn ha
    refine ⟨T.map Fin.valEmbedding, ?_, hn.map, (accepted T).mpr ha, ?_⟩
    · intro j hj
      obtain ⟨g, _, rfl⟩ := Finset.mem_map.mp hj
      simpa [goods] using g.isLt
    · intro j hj
      obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hj
      exact ⟨g, hg, levels g ((positive g).mp (hT hg))⟩

def lower (I : Instance) (c : V5Grid.Solver.Primitive I → ℚ) (i : I.Agent) : ℚ :=
  c (V5Grid.Solver.Primitive.level I i 0)
def upper (I : Instance) (c : V5Grid.Solver.Primitive I → ℚ) (i : I.Agent) : ℚ :=
  c (V5Grid.Solver.Primitive.level I i (V5Grid.last I.n))

inductive Write where
  | addr (dst src : ℕ)
  | data (dst src : ℕ)
  | reset (dst : ℕ)

def Write.emit : Write → Instr
  | .addr dst src => .addrCopy dst src
  | .data dst src => .copy dst src
  | .reset dst => .const dst 0

def Write.effect (m : Mem) : Write → Mem
  | .addr dst src => m.putIndex dst (m.index src)
  | .data dst src => m.putData dst (m.data src)
  | .reset dst => m.putData dst 0

def setupWrites : List Write :=
  [.addr 50 410, .addr 52 412, .addr 54 414, .addr 56 416,
   .addr 58 418, .addr 60 420, .addr 62 422, .addr 120 122, .addr 134 136,
   .data 52 7, .data 56 9, .data 60 11, .reset 54, .reset 58, .data 3 9]

def setup : Block := .straight (setupWrites.map Write.emit)

def setArgs : Block := .seq (.op (.load 50 120)) (.op (.load 5 134))
def combine : Block := .seq (.branch (.scalarLT 0 5) (.op (.copy 0 5)) .skip)
  (.branch (.scalarLT 0 3) (.op (.copy 3 0)) .skip)
def advance : Block := .seq (.op (.incr 120 120)) (.op (.incr 134 134))
def levelStep : Fragment := .seq (.ofBlock setArgs)
  (.seq (V5RivalLevelsRAM.fragment false false) (.ofBlock (.seq combine advance)))
def fragment : Fragment := .seq (.ofBlock setup)
  (.seq (.forRange 126 138 levelStep) (.ofBlock (.op (.copy 0 3))))
def count (n r e k : ℕ) : ℕ := 18+k*(V5RivalLevelsRAM.cost n r e false+13)

def setupState (m : Mem) : Mem := setupWrites.foldl Write.effect m

def argsState (m : Mem) : Mem :=
  (m.putData 50 (m.data (m.index 120))).putData 5 (m.data (m.index 134))

def DataHeld (ref : Mem) (j : ℕ) : Prop := V5RivalLevelsRAM.Protected ref j ∧ j ≠ 50 ∧ j ≠ 3 ∧ j ≠ 5

def IndexHeld (j : ℕ) : Prop := 26 ≤ j ∧ j ≠ 120 ∧ j ≠ 134 ∧ j ≠ 126

instance (j : ℕ) : Decidable (IndexHeld j) := by unfold IndexHeld; infer_instance

structure Stable (ref m : Mem) : Prop where
  data : ∀ j, DataHeld ref j → m.data j = ref.data j
  index : ∀ j, IndexHeld j → m.index j = ref.index j

structure Site (I : Instance) (b : I.Agent → ℚ) (p : ℚ)
    (c : V5Grid.Solver.Primitive I → ℚ) (x : I.Agent → ℚ) (i : I.Agent)
    (a : V5Grid.Index I.n) (m : Mem) : Prop where
  layout : V5RivalLevelsRAM.Layout m
  factor : m.data 50 = V5Grid.level I.n (b i) p a
  nonneg : 0 ≤ m.data 50
  termCost : m.data 5 = c (V5Grid.Solver.Primitive.level I i a)
  accumulator : V5RivalLevelsRAM.Protected m 3
  termResident : V5RivalLevelsRAM.Protected m 5
  lo : V5CutoffRAM.ReadKey m 52 54 = key (lower I c i)
  hi : V5CutoffRAM.ReadKey m 56 58 = key (upper I c i)
  floor : V5RivalLevelsRAM.floor m ≤ V5CutoffRAM.ReadKey m 52 54
  separation : ∀ k < m.index 50*m.index 62, V5RivalLevelsRAM.flag m k →
    V5RivalLevelsRAM.floor m < V5RivalLevelsRAM.leaf false m k
  weights : ∀ j < m.index 50, 0 ≤ V5CutoffRAM.weight 2 m j
  roster : BundleRoster I b p c x i a m

structure Input (I : Instance) (b : I.Agent → ℚ) (p : ℚ)
    (c : V5Grid.Solver.Primitive I → ℚ) (x : I.Agent → ℚ) (i : I.Agent) (m : Mem) : Prop where
  size : (setupState m).index 138 = Fintype.card (V5Grid.Index I.n)
  initialUpper : m.data 9 = upper I c i
  sites : ∀ (a : V5Grid.Index I.n) t,
    Stable (setupState m) t → t.index 120 = m.index 122+a.val → t.index 134 = m.index 136+a.val →
    Site I b p c x i a (argsState t)

instance fragment_fixedAccess : fragment.FixedAccess := by
  unfold fragment setup levelStep setArgs combine advance
  infer_instance

private theorem key_le (x y : ℚ) : key x ≤ key y ↔ x ≤ y := by
  simp only [key, Prod.Lex.toLex_le_toLex, le_refl, and_true]
  exact ⟨fun h => h.elim le_of_lt le_of_eq, lt_or_eq_of_le⟩

private theorem embed_le (x y : ℚ) : embed x ≤ embed y ↔ x ≤ y := by
  simp only [embed, WithTop.coe_le_coe, WithBot.coe_le_coe, key_le]

private theorem embed_min (x y : ℚ) : min (embed x) (embed y) = embed (min x y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left ((embed_le x y).mpr h), min_eq_left h]
  · rw [min_eq_right ((embed_le y x).mpr h), min_eq_right h]

private theorem embed_max (x y : ℚ) : max (embed x) (embed y) = embed (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right ((embed_le x y).mpr h), max_eq_right h]
  · rw [max_eq_left ((embed_le y x).mpr h), max_eq_left h]

private theorem nativeLevel (m : Mem) (g : ℕ) : V5RivalLevelsRAM.level false m g = ⊥ ∨
    ∃ q : ℚ, V5RivalLevelsRAM.level false m g = ↑(key q) := by
  classical
  unfold V5RivalLevelsRAM.level
  split
  · let s : Set (WithBot Key) := {a | a = ⊥ ∨ ∃ q : ℚ, a = ↑(key q)}
    apply Finset.sup_mem s (Or.inl rfl)
    · intro a ha b hb
      rcases max_choice a b with he | he
      · exact he.symm ▸ ha
      · exact he.symm ▸ hb
    · intro r hr
      dsimp only
      split
      · exact Or.inr ⟨V5RivalLevelsRAM.leafValue m (g * m.index 62 + r), rfl⟩
      · exact Or.inl rfl
  · exact Or.inl rfl

private theorem row_finite (m : Mem) (lo hi : ℚ)
    (hlo : V5CutoffRAM.ReadKey m 52 54 = key lo) (hhi : V5CutoffRAM.ReadKey m 56 58 = key hi) :
    ∃ q : ℚ, V5RivalLevelsRAM.rowValue false false m = embed q := by
  let s : Extended := V5Cutoff.search (List.range (m.index 50)) (V5CutoffRAM.bundle 2 false m)
    (V5RivalLevelsRAM.level false m)
  have alternatives : s = ⊤ ∨ s = ⊥ ∨ ∃ q : ℚ, s = embed q := by
    dsimp only [s]
    unfold V5Cutoff.search
    cases V5Cutoff.select (List.range (m.index 50)) (V5CutoffRAM.bundle 2 false m) (V5RivalLevelsRAM.level false m) with
    | none => exact Or.inl rfl
    | some g =>
      simp only [Option.elim_some, WithTop.coe_ne_top, false_or]
      rcases nativeLevel m g with h | ⟨q,h⟩
      · exact Or.inl (by simp [h])
      · exact Or.inr ⟨q, by simp [h, embed]⟩
  unfold V5RivalLevelsRAM.rowValue
  rw [hlo, hhi]
  change ∃ q, min (embed hi) (max (embed lo) s) = embed q
  rcases alternatives with h | h | ⟨q,h⟩
  · exact ⟨hi, by simp [h]⟩
  · exact ⟨min hi lo, by rw [h, max_eq_left bot_le, embed_min]⟩
  · exact ⟨min hi (max lo q), by rw [h, embed_max, embed_min]⟩

private theorem reached {α β : Type*} [LinearOrder α] [OrderBot α] {s : Finset β}
    {v : β → α} {x : α} (hbot : ⊥ < x) : x ≤ s.sup v ↔ ∃ j ∈ s, x ≤ v j := by
  classical
  constructor
  · intro h
    by_contra! hn
    exact (not_lt_of_ge h) ((Finset.sup_lt_iff hbot).mpr hn)
  · rintro ⟨j, hj, hj'⟩
    exact hj'.trans (Finset.le_sup hj)

private theorem shortLevel_test (I : Instance) (c : V5Grid.Solver.Primitive I → ℚ)
    (x : I.Agent → ℚ) (i : I.Agent) (g : I.Good) (z : ℚ) :
    (↑(key z) : WithBot Key) ≤ shortLevel I c x i g ↔
      ∃ j, j ≠ i ∧ 0 < I.v j g ∧ z ≤ x j + c (V5Grid.Solver.Primitive.gain I i j g) := by
  classical
  unfold shortLevel
  rw [reached (by simp)]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j,hj⟩
    by_cases he : j ≠ i ∧ 0 < I.v j g
    · rw [if_pos he] at hj
      exact ⟨j, he.1, he.2, (key_le _ _).mp (WithBot.coe_le_coe.mp hj)⟩
    · simp [he] at hj
  · rintro ⟨j, hd, hv, h⟩
    refine ⟨j, ?_⟩
    rw [if_pos ⟨hd, hv⟩]
    exact WithBot.coe_le_coe.mpr ((key_le _ _).mpr h)

private def Gate (I : Instance) (b : I.Agent → ℚ) (p : ℚ) (c : V5Grid.Solver.Primitive I → ℚ)
    (x : I.Agent → ℚ) (i : I.Agent) (a : V5Grid.Index I.n) (z : ℚ) : Prop :=
  ∀ S : Finset I.Good, S ⊆ I.positiveGoods i → S.Nonempty → V5Grid.accept I (b i) p i a S →
    ∃ g ∈ S, ∃ j, j ≠ i ∧ 0 < I.v j g ∧ z ≤ x j + c (V5Grid.Solver.Primitive.gain I i j g)

private theorem search_test (m : Mem) (hfactor : 0 ≤ m.data 50)
    (weights : ∀ j < m.index 50, 0 ≤ V5CutoffRAM.weight 2 m j) (z : ℚ) :
    embed z ≤ V5Cutoff.search (List.range (m.index 50)) (V5CutoffRAM.bundle 2 false m)
        (V5RivalLevelsRAM.level false m) ↔
      ∀ S : Finset ℕ, S ⊆ (List.range (m.index 50)).toFinset → S.Nonempty →
        V5CutoffRAM.bundle 2 false m S → ∃ j ∈ S, (↑(key z) : WithBot Key) ≤ V5RivalLevelsRAM.level false m j := by
  classical
  have up : V5Cutoff.Upward (List.range (m.index 50)).toFinset (V5CutoffRAM.bundle 2 false m) := by
    intro A B hAB hB ha
    have hn (j : ℕ) (hj : j ∈ B) : 0 ≤ V5CutoffRAM.weight 2 m j :=
      weights j (List.mem_range.mp (List.mem_toFinset.mp (hB hj)))
    have positive : 0 ≤ ∑ j ∈ A, V5CutoffRAM.weight 2 m j := Finset.sum_nonneg (fun j hj => hn j (hAB hj))
    have mono := Finset.sum_le_sum_of_subset_of_nonneg hAB (fun j hj _ => hn j hj)
    exact ha.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ positive mono _) hfactor)
  rw [V5Cutoff.search_eq_spec _ _ _ up, V5Cutoff.spec, Finset.le_inf_iff]
  have bot : (⊥ : Extended) < embed z := WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe (key z))
  constructor
  · intro h S hs hn accept
    have mem : S ∈ ((List.range (m.index 50)).toFinset.powerset.erase ∅) :=
      Finset.mem_erase.mpr ⟨hn.ne_empty, Finset.mem_powerset.mpr hs⟩
    have below := h S mem
    rw [ite_eq_left accept] at below
    obtain ⟨j, hj, lev⟩ := (reached bot).mp below
    exact ⟨j, hj, WithTop.coe_le_coe.mp lev⟩
  · intro h
    intro S mem
    by_cases accept : V5CutoffRAM.bundle 2 false m S
    · rw [ite_eq_left accept]
      have hm := Finset.mem_erase.mp mem
      obtain ⟨j, hj, lev⟩ := h S (Finset.mem_powerset.mp hm.2) (Finset.nonempty_iff_ne_empty.mpr hm.1) accept
      exact (reached bot).mpr ⟨j, hj, WithTop.coe_le_coe.mpr lev⟩
    · simp [accept]

private theorem cutoff_test {I : Instance} {b : I.Agent → ℚ} {p : ℚ}
    {c : V5Grid.Solver.Primitive I → ℚ} {x : I.Agent → ℚ} {i : I.Agent}
    {a : V5Grid.Index I.n} {m : Mem} (site : Site I b p c x i a m)
    {q : ℚ} (row : V5RivalLevelsRAM.rowValue false false m = embed q) (z : ℚ) :
    z ≤ q ↔ z ≤ upper I c i ∧ (z ≤ lower I c i ∨ Gate I b p c x i a z) := by
  rw [← embed_le z q, ← row, V5RivalLevelsRAM.rowValue, site.lo, site.hi]
  change embed z ≤ min (embed (upper I c i)) (max (embed (lower I c i)) _) ↔ _
  rw [le_min_iff, le_max_iff, embed_le, embed_le, search_test m site.nonneg site.weights z]
  apply and_congr Iff.rfl
  apply or_congr Iff.rfl
  constructor
  · intro h T hT hn ha
    obtain ⟨S, hs, hsn, hac, decode⟩ := site.roster.grid T hT hn ha
    obtain ⟨j,hj,lev⟩ := h S hs hsn hac
    obtain ⟨g,hg,he⟩ := decode j hj
    exact ⟨g, hg, (shortLevel_test I c x i g z).mp (he ▸ lev)⟩
  · intro h S hs hn ha
    obtain ⟨T, ht, htn, hac, decode⟩ := site.roster.native S hs hn ha
    obtain ⟨g, hg, lev⟩ := h T ht htn hac
    obtain ⟨j, hj, he⟩ := decode g hg
    exact ⟨j, hj, he.symm ▸ (shortLevel_test I c x i g z).mpr lev⟩

private theorem write_eval (w : Write) (m : Mem) (P : ℚ → Prop) (hs : m.AllData P) (hz : P 0) :
    Block.Eval (Memory.AllData P) (.op w.emit) m 1 (w.effect m) := by
  cases w with
  | addr d s => exact Block.Eval.op_addrCopy m d s hs (hs.putIndex _ _)
  | data d s => exact Block.Eval.op_copy m d s hs (hs.putData _ (hs s))
  | reset d => exact Block.Eval.op_const m d 0 hs (hs.putData _ hz)

private theorem writes_eval (ws : List Write) (m : Mem) (P : ℚ → Prop) (hs : m.AllData P) (hz : P 0) :
    Block.Eval (Memory.AllData P) (.straight (ws.map Write.emit)) m ws.length (ws.foldl Write.effect m) := by
  induction ws generalizing m with
  | nil => exact .skip hs
  | cons w ws ih =>
    have step := write_eval w m P hs hz
    simpa [Block.straight, Nat.one_add] using step.seq (ih _ step.safe_end)

private theorem args_eval (m : Mem) (P : ℚ → Prop) (hs : m.AllData P) (term : m.index 134 ≠ 50) :
    Block.Eval (Memory.AllData P) setArgs m 2 (argsState m) := by
  let s := m.putData 50 (m.data (m.index 120))
  have ss : s.AllData P := hs.putData _ (hs _)
  have a := Block.Eval.op_load m 50 120 hs ss
  simpa [setArgs, argsState, s, Memory.putData_ne _ term] using
    a.seq (Block.Eval.op_load s 5 134 ss (ss.putData _ (ss _)))

private theorem combine_eval (m : Mem) (P : ℚ → Prop) (hs : m.AllData P) :
    ∃ t k, k ≤ 6 ∧ Block.Eval (Memory.AllData P) combine m k t ∧
      t.data 3 = min (m.data 3) (max (m.data 5) (m.data 0)) ∧
      t.index = m.index ∧ ∀ j, j ≠ 0 → j ≠ 3 → t.data j = m.data j := by
  have first : ∃ a k, k ≤ 3 ∧ Block.Eval (Memory.AllData P)
      (.branch (.scalarLT 0 5) (.op (.copy 0 5)) .skip) m k a ∧
      a.data 0 = max (m.data 5) (m.data 0) ∧ a.index = m.index ∧
      ∀ j, j ≠ 0 → a.data j = m.data j := by
    by_cases h : m.data 0 < m.data 5
    · let a := m.putData 0 (m.data 5)
      have ev := Block.Eval.op_copy m 0 5 hs (hs.putData 0 (hs 5))
      exact ⟨a, 3, le_rfl, .branchTrue (by simp [Cond.test, h]) ev,
        by simp [a, max_eq_left h.le], rfl, fun _ hj => Memory.putData_ne m hj _⟩
    · exact ⟨m, 1, by decide, .branchFalse (by simp [Cond.test, h]) (.skip hs),
        (max_eq_right (le_of_not_gt h)).symm, rfl, fun _ _ => rfl⟩
  obtain ⟨a, k, hk, firstRun, av, ai, af⟩ := first
  have sa : a.AllData P := firstRun.safe_end
  have old : a.data 3 = m.data 3 := af 3 (by decide)
  by_cases h : a.data 0 < a.data 3
  · let t := a.putData 3 (a.data 0)
    have second := Block.Eval.op_copy a 3 0 sa (sa.putData 3 (sa 0))
    refine ⟨t, k+3, by omega, firstRun.seq (.branchTrue (by simp [Cond.test, h]) second), ?_, ai, ?_⟩
    · rw [← old, ← av, min_eq_right h.le]
      exact Memory.putData_same _ _ _
    · intro j h0 h124
      exact (Memory.putData_ne a h124 _).trans (af j h0)
  · refine ⟨a, k+1, by omega, firstRun.seq (.branchFalse (by simp [Cond.test, h]) (.skip sa)), ?_, ai, ?_⟩
    · rw [← old, ← av, min_eq_left (le_of_not_gt h)]
    · exact fun j h0 _ => af j h0

private def advanced (m : Mem) : Mem :=
  (m.putIndex 120 (m.index 120 + 1)).putIndex 134 (m.index 134 + 1)

private theorem advance_eval (m : Mem) (P : ℚ → Prop) (hs : m.AllData P) :
    Block.Eval (Memory.AllData P) advance m 2 (advanced m) := by
  let u := m.putIndex 120 (m.index 120+1)
  have hu : u.AllData P := hs.putIndex _ _
  exact (Block.Eval.op_incr m 120 120 hs hu).seq (Block.Eval.op_incr u 134 134 hu (hu.putIndex _ _))

private structure RowInv (I : Instance) (b : I.Agent → ℚ) (p : ℚ)
    (c : V5Grid.Solver.Primitive I → ℚ) (x : I.Agent → ℚ) (i : I.Agent)
    (m : Mem) (P : ℚ → Prop) (k : ℕ) (t : Mem) : Prop where
  safe : t.AllData P
  cursor : t.index 126 = k
  factorPtr : t.index 120 = m.index 122+k
  termPtr : t.index 134 = m.index 136+k
  stable : Stable (setupState m) t
  test : ∀ z : ℚ, z ≤ t.data 3 ↔ z ≤ upper I c i ∧
    (z ≤ lower I c i ∨ ∀ a : V5Grid.Index I.n, a.val < k →
      z ≤ c (V5Grid.Solver.Primitive.level I i a) ∨ Gate I b p c x i a z)

theorem row_run (I : Instance) (b : I.Agent → ℚ) (p : ℚ) (c : V5Grid.Solver.Primitive I → ℚ)
    (x : I.Agent → ℚ) (i : I.Agent) (m : Mem) (P : ℚ → Prop)
    (input : Input I b p c x i m) (safe : m.AllData P) (zero : P 0)
    (termReadable : ∀ a : V5Grid.Index I.n, m.index 136 + a.val ≠ 50)
    (sites : ∀ (a : V5Grid.Index I.n) t,
      Stable (setupState m) t → t.index 120 = m.index 122 + a.val →
      t.index 134 = m.index 136 + a.val →
      (∀ k < (argsState t).index 50 * (argsState t).index 62,
        V5RivalLevelsRAM.flag (argsState t) k → P (V5RivalLevelsRAM.leafValue (argsState t) k)) ∧
      V5RivalLevelsRAM.Operands P false (argsState t)) :
    ∃ t, fragment.Run P m
      (count ((setupState m).index 50) ((setupState m).index 62) ((setupState m).index 58)
        (Fintype.card (V5Grid.Index I.n))) t ∧
      t.data 0 = (V5Grid.Solver.system I b p).eval c x i ∧ Stable (setupState m) t := by
  let u := setupState m
  let K := Fintype.card (V5Grid.Index I.n)
  let C := V5RivalLevelsRAM.cost (u.index 50) (u.index 62) (u.index 58) false
  have initialRun : Block.Eval (Memory.AllData P) setup m 15 u := writes_eval _ m P safe zero
  have initial : RowInv I b p c x i m P 0 (u.putIndex 126 0) := by
    have acc : u.data 3 = m.data 9 := by
      simp [u, setupState, setupWrites, Write.effect, Memory.putData, Memory.putIndex]
    refine ⟨initialRun.safe_end.putIndex _ _, by simp, ?_, ?_, ⟨fun _ _ => rfl, ?_⟩, ?_⟩
    · simp [u, setupState, setupWrites, Write.effect, Memory.putIndex, Memory.putData]
    · simp [u, setupState, setupWrites, Write.effect, Memory.putIndex, Memory.putData]
    · intro j hj
      exact Memory.putIndex_ne _ hj.2.2.2 _
    · intro z
      simp [acc, input.initialUpper]
  have size : (u.index 138) = K := input.size
  obtain ⟨v, loop, done⟩ := Fragment.Run.forRange_invariant 126 138 K (C+10) levelStep
    (RowInv I b p c x i m P) u initialRun.safe_end initial
    (fun _ t h => ⟨h.safe, h.cursor, (h.stable.index 138 (by decide)).trans size⟩) (by
      intro k hk t h
      let a : V5Grid.Index I.n := ⟨k, by simpa [K] using hk⟩
      let start := argsState t
      have apart : t.index 134 ≠ 50 := by
        rw [h.termPtr]
        exact termReadable a
      have hargs : (Fragment.ofBlock setArgs).Run P t 2 start :=
        Fragment.Run.ofBlock (args_eval t P h.safe apart)
      have site := input.sites a t h.stable h.factorPtr h.termPtr
      obtain ⟨leaves, operands⟩ := sites a t h.stable h.factorPtr h.termPtr
      have idx (j : ℕ) (hj : IndexHeld j) : start.index j = u.index j := h.stable.index j hj
      have hN := idx 50 (by decide : IndexHeld 50)
      have hE := idx 58 (by decide : IndexHeld 58)
      have hR := idx 62 (by decide : IndexHeld 62)
      obtain ⟨w, cutoffRun, cutoff, frame⟩ := V5RivalLevelsRAM.row_correct_of_operands false false start P
        site.layout ⟨hargs.safe_end, zero, leaves⟩ operands site.nonneg site.weights site.floor site.separation
      have cutoffRun' : (V5RivalLevelsRAM.fragment false false).Run P start C w := by
        simpa only [hN, hE, hR, C] using cutoffRun
      obtain ⟨q, hq⟩ := row_finite start (lower I c i) (upper I c i) site.lo site.hi
      have value : w.data 0 = q := by
        have eq := cutoff.trans hq
        exact congrArg (fun z : Key => (ofLex z).1) (WithBot.coe_inj.mp (WithTop.coe_inj.mp eq))
      have keep124 : w.data 3 = t.data 3 := (frame.1 _ site.accumulator).trans
        (by simp [start, argsState, Memory.putData])
      have keep128 : w.data 5 = c (V5Grid.Solver.Primitive.level I i a) :=
        (frame.1 _ site.termResident).trans site.termCost
      obtain ⟨y, c₀, hc₀, cRun, cy, iy, dy⟩ := combine_eval w P cutoffRun'.safe_end
      have acc : y.data 3 = min (t.data 3) (max (c (V5Grid.Solver.Primitive.level I i a)) q) :=
        by simpa only [keep124, keep128, value] using cy
      let z := advanced y
      have advanceRun := advance_eval y P cRun.safe_end
      have ix (j : ℕ) (hj : 26 ≤ j) : y.index j = t.index j := by
        rw [iy, frame.2 j (.inr hj)]
        rfl
      have stable : Stable u (z.putIndex 126 (z.index 126+1)) := by
        constructor
        · intro j hj
          have prot : V5RivalLevelsRAM.Protected start j := by
            simpa only [V5RivalLevelsRAM.Protected, V5RivalLevelsRAM.valueCell,
              V5RivalLevelsRAM.markCell, V5CutoffRAM.cell, hN, idx 52 (by decide : IndexHeld 52),
              idx 54 (by decide : IndexHeld 54)] using hj.1
          have h0 : j ≠ 0 := by
            rintro rfl
            simpa [V5RivalLevelsRAM.Protected, V5CutoffRAM.Kept] using prot
          have out := dy j h0 hj.2.2.1
          change y.data j = u.data j
          rw [out, frame.1 _ prot]
          simpa [start, argsState, Memory.putData, hj.2.1, hj.2.2.2] using h.stable.data j hj
        · intro j hj
          change ((z.putIndex 126 _).index j) = u.index j
          simp only [z, advanced, Memory.putIndex_ne _ hj.2.2.2, Memory.putIndex_ne _ hj.2.1,
            Memory.putIndex_ne _ hj.2.2.1, ix j hj.1, h.stable.index j hj] <;> rfl
      have hi120 : z.index 120 = m.index 122 + (k+1) := by
        simp [z, advanced, ix 120 (by decide : 26 ≤ 120), h.factorPtr, a, Nat.add_assoc]
      have hi121 : z.index 134 = m.index 136 + (k+1) := by
        simp [z, advanced, ix 134 (by decide : 26 ≤ 134), h.termPtr, a, Nat.add_assoc]
      have hi126 : z.index 126 = k := by
        simp [z, advanced, ix 126 (by decide : 26 ≤ 126), h.cursor]
      refine ⟨z, (hargs.seq (cutoffRun'.seq (Fragment.Run.ofBlock (cRun.seq advanceRun)))).mono
        (by omega), ⟨advanceRun.safe_end.putIndex _ _, by simp [hi126], ?_, ?_, stable, ?_⟩⟩
      · simpa only [Memory.putIndex_ne _ (by decide : 120 ≠ 126)] using hi120
      · simpa only [Memory.putIndex_ne _ (by decide : 134 ≠ 126)] using hi121
      · intro l
        change l ≤ y.data 3 ↔ _
        rw [acc, le_min_iff, le_max_iff, h.test, cutoff_test site hq]
        constructor
        · rintro ⟨⟨hi, hprev⟩, hnext⟩
          by_cases hlo : l ≤ lower I c i
          · exact ⟨hi, Or.inl hlo⟩
          refine ⟨hi, Or.inr (fun v hv => ?_)⟩
          by_cases hvl : v.val < k
          · exact hprev.resolve_left hlo v hvl
          · have eq : v = a := Fin.ext (by dsimp [a]; omega)
            subst v
            exact hnext.imp_right (fun h => h.2.resolve_left hlo)
        · rintro ⟨hi, hlo | hall⟩
          · exact ⟨⟨hi, Or.inl hlo⟩, Or.inr ⟨hi, Or.inl hlo⟩⟩
          · exact ⟨⟨hi, Or.inr fun j hj => hall j (by omega)⟩,
              (hall a (by simp [a])).imp_right (fun hg => ⟨hi, Or.inr hg⟩)⟩)
  have result : v.data 3 = (V5Grid.Solver.system I b p).eval c x i := by
    have eq (z : ℚ) : z ≤ v.data 3 ↔ z ≤ (V5Grid.Solver.system I b p).eval c x i := by
      rw [done.test, V5Grid.Solver.le_eval_short_iff]
      apply and_congr Iff.rfl
      apply or_congr Iff.rfl
      constructor
      · intro h a S hS hn ha
        exact (h a (by simpa [K] using a.isLt)).imp_right (fun hG => hG S hS hn ha)
      · intro h a _
        by_cases hlevel : z ≤ c (V5Grid.Solver.Primitive.level I i a)
        · exact Or.inl hlevel
        · exact Or.inr fun S hS hn ha => (h a S hS hn ha).resolve_left hlevel
    exact le_antisymm ((eq _).mp le_rfl) ((eq _).mpr le_rfl)
  let t := v.putData 0 (v.data 3)
  have final := Block.Eval.op_copy v 0 3 done.safe (done.safe.putData 0 (done.safe 3))
  refine ⟨t, ((Fragment.Run.ofBlock initialRun).seq
    (loop.seq (Fragment.Run.ofBlock final))).mono ?_, ?_, ?_⟩
  · unfold count
    change 15 + (K * (C+10+3) + 2 + 1) ≤ 18 + K * (C+13)
    rw [show C+10+3 = C+13 by omega]
    omega
  · simpa [t] using result
  · refine ⟨?_, done.stable.index⟩
    intro j hj
    have h0 : j ≠ 0 := by
      rintro rfl
      simpa [DataHeld, V5RivalLevelsRAM.Protected, V5CutoffRAM.Kept] using hj
    exact (Memory.putData_ne v h0 _).trans (done.stable.data j hj)

end EF1FPO.V5GridRowsRAM
