import EF1FPO.StronglyPolynomial.DecisionInputsRAM
import EF1FPO.StronglyPolynomial.RivalLevelsRAM

/-! Ordinary strict decision rows on exact rational costs and coordinates.
The valuation and gate inputs are separate from the short-cost roster. -/

set_option autoImplicit false

namespace EF1FPO.V5DecisionRowsRAM

open OAI.Optimization.LinearProgramming.RAM
open OAI.Optimization.LinearProgramming.RAM.Callable
open V5DecisionSystem (Primitive)
open V5DecisionAlgorithm (Input)
open Prod.Lex

abbrev Mem := Memory ℚ
variable {I : Instance}

structure Layout where
  xBase : ℕ
  costBase : ℕ
  valBase : ℕ
  rhoBase : ℕ
  parameter : ℕ
  sentinel : ℕ
  outBase : ℕ
  scratch : ℕ

def Layout.x (L : Layout) (j : ℕ) : ℕ := L.xBase + j
def Layout.c (L : Layout) (pad : ℕ) (p : Primitive I) : ℕ :=
  L.costBase + (V5DecisionInputsRAM.index pad p).val
def Layout.v (L : Layout) (I : Instance) (a g : ℕ) : ℕ := L.valBase + a * I.m + g
def Layout.rho (L : Layout) (a : ℕ) : ℕ := L.rhoBase + a
def Layout.out (L : Layout) (a : ℕ) : ℕ := L.outBase + a

def Layout.markBase (L : Layout) (I : Instance) : ℕ := L.scratch + 2 * I.m
def Layout.weightBase (L : Layout) (I : Instance) : ℕ := L.scratch + 4 * I.m
def Layout.recordBase (L : Layout) (I : Instance) : ℕ := L.scratch + 6 * I.m
def Layout.stop (L : Layout) (I : Instance) : ℕ := L.recordBase I + 6 * (I.m * I.n)
def Layout.record (L : Layout) (I : Instance) (g j : ℕ) : ℕ :=
  L.recordBase I + 6 * (g * I.n + j)

def Layout.temporary (L : Layout) (I : Instance) (q : ℕ) : Prop :=
  (q % 2 = 0 ∧ q < 26) ∨ q ∈ ([50, 52, 54, 56, 58, 60] : List ℕ) ∨
    L.scratch ≤ q ∧ q < L.stop I

def Layout.result (L : Layout) (I : Instance) (q : ℕ) : Prop :=
  L.outBase ≤ q ∧ q < L.outBase + I.n

def Layout.external (L : Layout) (I : Instance) (q : ℕ) : Prop :=
  ¬ L.temporary I q ∧ ¬ L.result I q

structure Placement (L : Layout) (I : Instance) (pad : ℕ) : Prop where
  scratch : 108 ≤ L.scratch
  coordinate : ∀ j : I.Agent, L.external I (L.x j.val)
  cost : ∀ p : Primitive I, L.external I (L.c pad p)
  valuation : ∀ (a : I.Agent) (g : I.Good), L.external I (L.v I a.val g.val)
  scale : ∀ a : I.Agent, L.external I (L.rho a.val)
  parameter : L.external I L.parameter
  sentinel : L.external I L.sentinel
  output : ∀ a : I.Agent, ¬ L.temporary I (L.out a.val)

structure InputData (L : Layout) (pad : ℕ) (d : Input I) (t : ℚ)
    (c : Primitive I → ℚ) (x : I.Agent → ℚ) (f : ℚ) (m : Mem) : Prop where
  coordinate : ∀ j : I.Agent, m.data (L.x j.val) = x j
  cost : ∀ p : Primitive I, m.data (L.c pad p) = c p
  valuation : ∀ (a : I.Agent) (g : I.Good), m.data (L.v I a.val g.val) = I.v a g
  scale : ∀ a : I.Agent, m.data (L.rho a.val) = d.rho a
  parameter : m.data L.parameter = t
  sentinel : m.data L.sentinel = f

private inductive Write where
  | address (dst val : ℕ)
  | zero (dst : ℕ)
  | copy (dst src : ℕ)
  | mul (dst left right : ℕ)

private def Write.instr : Write → Instr
  | .address d a => .addrConst d a
  | .zero d => .const d 0
  | .copy d s => .copy d s
  | .mul d s t => .mul d s t

private def Write.apply : Write → Mem → Mem
  | .address d a, m => m.putIndex d a
  | .zero d, m => m.putData d 0
  | .copy d s, m => m.putData d (m.data s)
  | .mul d s t, m => m.putData d (m.data s * m.data t)

private def Write.Safe (P : ℚ → Prop) (m : Mem) : Write → Prop
  | .zero _ => P 0
  | .mul _ s t => P (m.data s * m.data t)
  | _ => True

private def code (xs : List Write) : Fragment := .ofBlock (.straight (xs.map Write.instr))
private def applyWrites (xs : List Write) (m : Mem) : Mem := xs.foldl (fun m w => w.apply m) m

private theorem write_run (P : ℚ → Prop) (m : Mem) (op : Write) (hm : m.AllData P)
    (hs : op.Safe P m) :
    Block.Eval (Memory.AllData P) (.op op.instr) m 1 (op.apply m) := by
  cases op with
  | address dst val => exact Block.Eval.op_addrConst m dst val hm hm
  | zero dst => exact Block.Eval.op_const m dst 0 hm (hm.putData dst hs)
  | copy dst src => exact Block.Eval.op_copy m dst src hm (hm.putData dst (hm src))
  | mul dst left right => exact Block.Eval.op_mul m dst left right hm (hm.putData dst hs)

private def recordWrites (L : Layout) (pad : ℕ) (a : I.Agent) (g : I.Good) (j : I.Agent) : List Write :=
  let r := L.record I g.val j.val
  [.address r (L.x j.val), .copy r (L.c pad (.gain a j g)),
    if a = j then .zero (r + 2) else
      .mul (r + 2) (L.v I a.val g.val) (L.v I j.val g.val), .zero (r + 4)]

private def goodWrites (L : Layout) (pad : ℕ) (a : I.Agent) (g : I.Good) : List Write :=
  .copy (L.weightBase I + 2*g.val) (L.v I a.val g.val) ::
    (List.finRange I.n).flatMap (recordWrites L pad a g)

private def setupWrites (L : Layout) (pad : ℕ) (a : I.Agent) : List Write :=
  [.address 50 I.m, .address 52 L.scratch, .address 54 (L.markBase I),
    .address 56 (L.weightBase I), .address 58 1, .address 60 (L.recordBase I),
    .address 62 I.n, .mul 50 (L.rho a.val) L.parameter,
    .copy 52 (L.c (I := I) pad .floor), .zero 54, .copy 56 (L.c (I := I) pad .ceiling),
    .zero 58, .copy 60 L.sentinel] ++
    (List.finRange I.m).flatMap (goodWrites L pad a)

private def scrubWrites (L : Layout) (I : Instance) : List Write :=
  (List.range 13).map (fun j => .zero (2*j)) ++
    (List.range I.m).flatMap (fun g => [.zero (L.scratch + 2*g), .zero (L.markBase I + 2*g)])

private def dispatch : ℕ → List Fragment → Fragment
  | _, [] => .ofBlock .skip
  | i, a :: rest =>
    .seq (.ofBlock (.op (.addrConst 106 (i+1))))
      (.branch (.addrLT 80 106) a (dispatch (i+1) rest))

def setup (L : Layout) (I : Instance) (pad : ℕ) : Fragment :=
  dispatch 0 ((List.finRange I.n).map fun a => code (setupWrites L pad a))

def commit (L : Layout) (I : Instance) : Fragment :=
  .seq (dispatch 0 ((List.range I.n).map fun a => code [.copy (L.out a) 0])) (code (scrubWrites L I))

/-- Address-bank 82 is temporarily the native row count; its caller value is restored. -/
def fragment (L : Layout) (I : Instance) (pad : ℕ) : Fragment :=
  .seq (.ofBlock (.straight [.addrCopy 107 82, .addrConst 82 I.n]))
    (.seq (V5RivalLevelsRAM.batch false true (setup L I pad) (commit L I))
      (.ofBlock (.op (.addrCopy 82 107))))

def setupCount (I : Instance) : ℕ := 13 + I.m * (1 + 4 * I.n) + 2*I.n + 1
def commitCount (I : Instance) : ℕ := 1 + 2*I.n + 1 + (13 + 2*I.m)
def rowCount (I : Instance) : ℕ := V5RivalLevelsRAM.cost I.m I.n 1 true
def count (I : Instance) : ℕ := 5 + I.n * (setupCount I + rowCount I + commitCount I + 3)
def width (B : ℕ) (I : Instance) : ℕ := V5CutoffRAM.width (3 + 2 * (B+B+1)) I.m 1

private theorem dispatch_fixedAccess (i : ℕ) (xs : List Fragment)
    (h : ∀ f ∈ xs, f.FixedAccess) : (dispatch i xs).FixedAccess := by
  induction xs generalizing i with
  | nil => change (Fragment.ofBlock .skip).FixedAccess; infer_instance
  | cons f rest ih =>
    let _ := h f (List.mem_cons_self)
    let _ := ih (i+1) (fun k hk => h k (List.mem_cons_of_mem _ hk))
    change (Fragment.seq (.ofBlock (.op (.addrConst 106 (i+1))))
      (.branch (.addrLT 80 106) f (dispatch (i+1) rest))).FixedAccess
    infer_instance

instance fixedAccess (L : Layout) (I : Instance) (pad : ℕ) : (fragment L I pad).FixedAccess := by
  let _ : (setup L I pad).FixedAccess := dispatch_fixedAccess _ _ (by
    intro f hf
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
    unfold code
    infer_instance)
  let _ : (commit L I).FixedAccess := by
    unfold commit
    let _ := dispatch_fixedAccess 0 ((List.range I.n).map fun a => code [.copy (L.out a) 0]) (by
      intro f hf
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
      unfold code
      infer_instance)
    let _ : (code (scrubWrites L I)).FixedAccess := by unfold code; infer_instance
    infer_instance
  unfold fragment
  infer_instance


private abbrev Key := V5CutoffRAM.Key
private def lex (q : ℚ) : Key := toLex (q, 0)
private def ext (q : Key) : V5Cutoff.Extended Key := ↑(q : WithBot Key)

private theorem lex_le {u v : ℚ} : lex u ≤ lex v ↔ u ≤ v := by
  simpa [lex, toLex_le_toLex] using (show u < v ∨ u = v ↔ u ≤ v from le_iff_lt_or_eq.symm)

private theorem lex_eval (c : Primitive I → ℚ) (x : I.Agent → ℚ)
    (e : V5Trial.Expr I.Agent (Primitive I)) :
    e.eval (lex ∘ c) (lex ∘ x) = lex (e.eval c x) := by
  have mon : Monotone lex := fun _ _ h => lex_le.mpr h
  induction e with
  | leaf l =>
    rcases l with ⟨target, p⟩
    cases target <;> simp [V5Trial.Expr.eval, V5Trial.Leaf.eval, lex, ← toLex_add]
  | min a b ha hb =>
    simp only [V5Trial.Expr.eval, ha, hb]
    exact mon.map_min.symm
  | max a b ha hb =>
    simp only [V5Trial.Expr.eval, ha, hb]
    exact mon.map_max.symm

structure Packet (d : Input I) (t : ℚ) (c : Primitive I → ℚ) (x : I.Agent → ℚ)
    (a : I.Agent) (m : Mem) : Prop where
  layout : V5RivalLevelsRAM.Layout m
  goods : m.index 50 = I.m
  rivals : m.index 62 = I.n
  exponent : m.index 58 = 1
  scale : m.data 50 = d.rho a * t
  weight : ∀ g : I.Good, V5CutoffRAM.weight 2 m g.val = I.v a g
  lower : V5CutoffRAM.ReadKey m 52 54 = lex (c .floor)
  upper : V5CutoffRAM.ReadKey m 56 58 = lex (c .ceiling)
  retained : ∀ (g : I.Good) (j : I.Agent), V5RivalLevelsRAM.flag m (g.val*I.n+j.val) ↔
    0 < I.v a g ∧ j ≠ a ∧ 0 < I.v j g
  leaf : ∀ (g : I.Good) (j : I.Agent), V5RivalLevelsRAM.leaf false m (g.val*I.n+j.val) =
    lex (x j + c (.gain a j g))

private theorem fold_level_le (ks : List I.Agent) (v : I.Agent → Key) (b : WithBot Key) :
    ks.foldr (fun j r => max (↑(v j) : WithBot Key) r) ⊥ ≤ b ↔
      ∀ j ∈ ks, (↑(v j) : WithBot Key) ≤ b := by
  induction ks with
  | nil => simp
  | cons j js ih => simp [max_le_iff, ih]

private theorem packet_level_le {d : Input I} {t : ℚ} {c : Primitive I → ℚ}
    {x : I.Agent → ℚ} {a : I.Agent} {m : Mem} (h : Packet d t c x a m)
    (g : I.Good) (hg : 0 < I.v a g) (b : WithBot Key) :
    V5RivalLevelsRAM.level false m g.val ≤ b ↔
      V5DecisionAlgorithm.level (lex ∘ c) (lex ∘ x) a g ≤ b := by
  have gn : g.val < m.index 50 := by rw [h.goods]; exact g.isLt
  unfold V5RivalLevelsRAM.level V5DecisionAlgorithm.level
  rw [ite_eq_left gn, Finset.sup_le_iff, fold_level_le]
  simp only [h.rivals, V5DecisionAlgorithm.rivals, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq, Finset.mem_range, Function.comp_apply]
  constructor
  · intro H j hj
    specialize H j.val j.isLt
    rw [ite_eq_left ((h.retained g j).mpr ⟨hg, hj⟩), h.leaf] at H
    simpa [lex, ← toLex_add] using H
  · intro H j hj
    let k : I.Agent := ⟨j, hj⟩
    by_cases hk : V5RivalLevelsRAM.flag m (g.val*I.n+j)
    · have hx := H k ((h.retained g k).mp hk).2
      rw [ite_eq_left hk, show j = k.val from rfl, h.leaf]
      simpa [lex, ← toLex_add] using hx
    · simp [hk]

private theorem budget_eq {d : Input I} {t : ℚ} {c : Primitive I → ℚ}
    {x : I.Agent → ℚ} {a : I.Agent} {m : Mem} (h : Packet d t c x a m)
    (S : Finset I.Good) :
    V5CutoffRAM.bundle 2 true m (S.map Fin.valEmbedding) ↔ V5DecisionAlgorithm.budget d t a S := by
  simp [V5CutoffRAM.bundle, V5CutoffRAM.accepts, V5CutoffRAM.score, V5CutoffRAM.power,
    h.scale, h.weight, V5DecisionAlgorithm.budget, V5Cutoff.bundleTest, Finset.mul_sum]

private theorem search_agreement {d : Input I} {t : ℚ} {c : Primitive I → ℚ}
    {x : I.Agent → ℚ} {a : I.Agent} {m : Mem} (h : Packet d t c x a m)
    (hs : 0 ≤ d.rho a * t) :
    V5Cutoff.search (List.range (m.index 50)) (V5CutoffRAM.bundle 2 true m)
        (V5RivalLevelsRAM.level false m) =
      V5Cutoff.search (V5DecisionAlgorithm.goods I a) (V5DecisionAlgorithm.budget d t a)
        (V5DecisionAlgorithm.level (lex ∘ c) (lex ∘ x) a) := by
  classical
  let E := (V5DecisionAlgorithm.goods I a).toFinset
  have he (g : I.Good) : g ∈ E ↔ 0 < I.v a g := by simp [E, V5DecisionAlgorithm.goods]
  have hU : V5Cutoff.Upward (List.range (m.index 50)).toFinset (V5CutoffRAM.bundle 2 true m) := by
    intro A B hAB hB hA
    have hh (S : Finset ℕ) : V5CutoffRAM.bundle 2 true m S ↔
        1 < d.rho a * t * ∑ g ∈ S, V5CutoffRAM.weight 2 m g := by
      simp [V5CutoffRAM.bundle, V5CutoffRAM.accepts, V5CutoffRAM.score, V5CutoffRAM.power, h.scale]
    rw [hh] at hA ⊢
    apply hA.trans_le (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hAB ?_) hs)
    intro g hg _
    have gn : g < I.m := by simpa [h.goods] using hB hg
    exact h.weight ⟨g, gn⟩ ▸ I.nonneg a ⟨g, gn⟩
  have hV : V5Cutoff.Upward E (V5DecisionAlgorithm.budget d t a) :=
    V5Cutoff.bundleTest_upward E true _ 1 (fun g _ => mul_nonneg hs (I.nonneg a g))
  have test (b : WithBot Key) :
      V5Cutoff.search (List.range (m.index 50)) (V5CutoffRAM.bundle 2 true m)
          (V5RivalLevelsRAM.level false m) ≤ (b : V5Cutoff.Extended Key) ↔
        V5Cutoff.search (V5DecisionAlgorithm.goods I a) (V5DecisionAlgorithm.budget d t a)
          (V5DecisionAlgorithm.level (lex ∘ c) (lex ∘ x) a) ≤ (b : V5Cutoff.Extended Key) := by
    rw [V5Cutoff.search_le_coe_iff _ _ _ hU, V5Cutoff.search_le_coe_iff _ _ _ hV]
    constructor
    · rintro ⟨S, hS, _, hsS, hL⟩
      let T : Finset I.Good := Finset.univ.filter (fun g : I.Good => g.val ∈ S ∧ 0 < I.v a g)
      have ht (g : I.Good) : g ∈ T ↔ g.val ∈ S ∧ 0 < I.v a g := by simp [T]
      have hsub : T.map Fin.valEmbedding ⊆ S := by
        intro j hj
        obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hj
        exact ((ht g).mp hg).1
      have hsum : (∑ j ∈ T.map Fin.valEmbedding, V5CutoffRAM.weight 2 m j) =
          ∑ j ∈ S, V5CutoffRAM.weight 2 m j := by
        apply Finset.sum_subset hsub
        intro j hj hjT
        have hjm : j < I.m := by simpa [h.goods] using hS hj
        let g : I.Good := ⟨j, hjm⟩
        rw [show j = g.val from rfl, h.weight]
        apply le_antisymm _ (I.nonneg a g)
        exact le_of_not_gt fun hp => hjT (Finset.mem_map.mpr ⟨g, (ht g).mpr ⟨hj, hp⟩, rfl⟩)
      have hb : V5CutoffRAM.bundle 2 true m (T.map Fin.valEmbedding) := by
        simpa only [V5CutoffRAM.bundle, hsum] using hsS
      have hne : T.Nonempty := by
        by_contra hn
        have hz := Finset.not_nonempty_iff_eq_empty.mp hn
        norm_num [hz, V5CutoffRAM.bundle, V5CutoffRAM.accepts, V5CutoffRAM.score, V5CutoffRAM.power] at hb
      exact ⟨T, fun g hg => (he g).mpr ((ht g).mp hg).2, hne, (budget_eq h T).mp hb,
        fun g hg => (packet_level_le h g ((ht g).mp hg).2 b).mp (hL _ ((ht g).mp hg).1)⟩
    · rintro ⟨T, hT, hn, hb, hl⟩
      refine ⟨T.map Fin.valEmbedding, ?_, hn.map, (budget_eq h T).mpr hb, ?_⟩
      · intro j hj
        obtain ⟨g, _, rfl⟩ := Finset.mem_map.mp hj
        simpa [h.goods] using g.isLt
      · intro j hj
        obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hj
        exact (packet_level_le h g ((he g).mp (hT hg)) b).mpr (hl g hg)
  apply le_antisymm
  · generalize hq : V5Cutoff.search (V5DecisionAlgorithm.goods I a) (V5DecisionAlgorithm.budget d t a)
        (V5DecisionAlgorithm.level (lex ∘ c) (lex ∘ x) a) = q
    cases q using WithTop.recTopCoe with
    | top => exact le_top
    | coe b => exact (test b).mpr (hq ▸ le_rfl)
  · generalize hq : V5Cutoff.search (List.range (m.index 50)) (V5CutoffRAM.bundle 2 true m)
        (V5RivalLevelsRAM.level false m) = q
    cases q using WithTop.recTopCoe with
    | top => exact le_top
    | coe b => exact (test b).mp (hq ▸ le_rfl)

/-- The unmarked native result is the exact ordinary row, including no-rival and no-bundle cases. -/
theorem packet_agreement {d : Input I} {t : ℚ} {c : Primitive I → ℚ}
    {x : I.Agent → ℚ} {a : I.Agent} {m : Mem} (h : Packet d t c x a m)
    {f : V5Localize.Factors I} (hd : d.Matches f) (ht : 0 ≤ t) :
    V5RivalLevelsRAM.rowValue false true m = ext (lex (V5DecisionAlgorithm.row d t c x a)) := by
  have hρ : 0 ≤ d.rho a := Rat.cast_nonneg.mp (by rw [hd.1 a]; exact (f.rho_pos a).le)
  rw [V5RivalLevelsRAM.rowValue, h.upper, h.lower, search_agreement h (mul_nonneg hρ ht)]
  let level := V5DecisionAlgorithm.level (lex ∘ c) (lex ∘ x) a
  let gs := V5DecisionAlgorithm.goods I a
  let P := V5DecisionAlgorithm.budget d t a
  let lo : WithBot Key := ↑(lex (c .floor))
  let hi : WithBot Key := ↑(lex (c .ceiling))
  let v := (V5Cutoff.clip level lo hi (V5Cutoff.select gs P level)).value lo hi level
  have hc : (v : V5Cutoff.Extended Key) = min (hi : V5Cutoff.Extended Key)
      (max (lo : V5Cutoff.Extended Key) (V5Cutoff.search gs P level)) :=
    V5Cutoff.clip_correct gs P level lo hi
  rw [← hc]
  have hn : v ≠ ⊥ := by
    intro he
    have hv : (⊥ : V5Cutoff.Extended Key) < (v : V5Cutoff.Extended Key) := by
      rw [hc]
      exact lt_min (WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe _))
        ((WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe _)).trans_le (le_max_left _ _))
    exact (lt_irrefl _ (he ▸ hv))
  obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp hn
  have hr : V5DecisionAlgorithm.row d t (lex ∘ c) (lex ∘ x) a = k := by
    change v.unbotD _ = k
    rw [← hk, WithBot.unbotD_coe]
  have hm : V5DecisionAlgorithm.row d t (lex ∘ c) (lex ∘ x) a =
      lex (V5DecisionAlgorithm.row d t c x a) := by
    rw [V5DecisionAlgorithm.row_correct hd t ht, V5DecisionAlgorithm.row_correct hd t ht]
    exact lex_eval c x _
  rw [← hm, hr, ← hk]
  rfl


private def Write.dataDst : Write → Option ℕ
  | .address .. => none
  | .zero d | .copy d _ | .mul d _ _ => some d

private def Write.indexDst : Write → Option ℕ
  | .address d _ => some d
  | _ => none

private def Write.sources : Write → List ℕ
  | .copy _ s => [s]
  | .mul _ s t => [s,t]
  | _ => []

private theorem Write.data_frame (w : Write) (m : Mem) (q : ℕ) (h : w.dataDst ≠ some q) :
    (w.apply m).data q = m.data q := by
  cases w <;> simp_all [Write.apply, Write.dataDst, Memory.putData, Memory.putIndex,
    Function.update_of_ne, ne_comm]

private theorem Write.index_frame (w : Write) (m : Mem) (q : ℕ) (h : w.indexDst ≠ some q) :
    (w.apply m).index q = m.index q := by
  cases w <;> simp_all [Write.apply, Write.indexDst, Memory.putData, Memory.putIndex,
    Function.update_of_ne, ne_comm]

private theorem writes_data_frame (xs : List Write) (m : Mem) (q : ℕ)
    (h : ∀ w ∈ xs, w.dataDst ≠ some q) : (applyWrites xs m).data q = m.data q := by
  induction xs generalizing m with
  | nil => rfl
  | cons w ys ih =>
    change (applyWrites ys (w.apply m)).data q = m.data q
    rw [ih _ (fun k hk => h k (List.mem_cons_of_mem _ hk)), w.data_frame _ _ (h w List.mem_cons_self)]

private theorem writes_index_frame (xs : List Write) (m : Mem) (q : ℕ)
    (h : ∀ w ∈ xs, w.indexDst ≠ some q) : (applyWrites xs m).index q = m.index q := by
  induction xs generalizing m with
  | nil => rfl
  | cons w ys ih =>
    change (applyWrites ys (w.apply m)).index q = m.index q
    rw [ih _ (fun k hk => h k (List.mem_cons_of_mem _ hk)), w.index_frame _ _ (h w List.mem_cons_self)]

private theorem writes_eval (P : ℚ → Prop) (xs : List Write) (m : Mem) (hm : m.AllData P)
    (safe : ∀ w ∈ xs, w.Safe P m)
    (disjoint : ∀ w ∈ xs, ∀ k ∈ xs, ∀ q ∈ k.sources, w.dataDst ≠ some q) :
    Block.Eval (Memory.AllData P) (.straight (xs.map Write.instr)) m xs.length (applyWrites xs m) := by
  induction xs generalizing m with
  | nil => exact .skip hm
  | cons w ys ih =>
    have wr := write_run P m w hm (safe w List.mem_cons_self)
    have wr' (k : Write) (hk : k ∈ ys) : k.Safe P (w.apply m) := by
      have h := safe k (List.mem_cons_of_mem _ hk)
      have frame := fun q hq => w.data_frame m q
        (disjoint w List.mem_cons_self k (List.mem_cons_of_mem _ hk) q hq)
      cases k with
      | mul d s t =>
        change P ((w.apply m).data s * (w.apply m).data t)
        rw [frame s (by simp [Write.sources]), frame t (by simp [Write.sources])]
        exact h
      | address _ _ => exact h
      | copy _ _ => exact h
      | zero _ => exact h
    have tail := ih _ wr.safe_end wr' (fun a ha b hb q hq =>
      disjoint a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) q hq)
    simpa [List.map, List.length_cons, Nat.one_add, Block.straight, applyWrites, List.foldl] using wr.seq tail

private theorem dispatch_run (P : ℚ → Prop) (i : ℕ) (xs : List Fragment)
    (k : Fin xs.length) (m : Mem) (hidx : m.index 80 = i + k.val) (hm : m.AllData P)
    (fuel : ℕ) (t : Mem)
    (run : xs[k].Run P (m.putIndex 106 (i+k.val+1)) fuel t) :
    (dispatch i xs).Run P m (2*xs.length + fuel + 1) t := by
  induction xs generalizing i m with
  | nil => exact Fin.elim0 k
  | cons a as ih =>
    let s := m.putIndex 106 (i+1)
    have ri := Fragment.Run.ofBlock (Block.Eval.op_addrConst (safe := Memory.AllData P)
      m 106 (i+1) hm hm)
    have hd : s.index 80 = i+k.val := by simpa [s, Memory.putIndex] using hidx
    have hb : s.index 106 = i+1 := by simp [s, Memory.putIndex]
    cases k using Fin.cases with
    | zero =>
      have hc : (Cond.addrLT 80 106).test s = true := by simp [Cond.test, hd, hb]
      have hr : a.Run P s fuel t := by simpa [s] using run
      exact (ri.seq (hr.branchTrue hc _)).mono (by simp; omega)
    | succ k =>
      have hc : (Cond.addrLT 80 106).test s = false := by simp [Cond.test, hd, hb]
      have hsidx : s.index 80 = i+1+k.val := by rw [hd]; simp [Fin.val_succ]; omega
      have hss : s.putIndex 106 (i+1+k.val+1) = m.putIndex 106 (i+k.succ.val+1) := by
        rw [show i+1+k.val+1 = i+k.succ.val+1 by simp; omega]
        simp [s, Memory.putIndex, Function.update_idem]
      have rest := ih (i+1) k s hsidx hm (by rw [hss]; exact run)
      exact (ri.seq (rest.branchFalse hc _)).mono (by simp; omega)

private theorem map_code_size (xs : List Write) : (code xs).size = xs.length := by
  simp [code, Fragment.ofBlock]

private theorem dispatch_size (i : ℕ) (xs : List Fragment) :
    (dispatch i xs).size ≤ xs.length * 3 + (xs.map Fragment.size).sum := by
  induction xs generalizing i with
  | nil => simp [dispatch, Fragment.ofBlock, Block.size]
  | cons a as ih =>
    have h := ih (i+1)
    simp [dispatch, Fragment.seq, Fragment.branch, Fragment.ofBlock, Block.size, Nat.succ_mul]
    omega

private theorem record_length (L : Layout) (pad : ℕ) (a : I.Agent) (g : I.Good) (j : I.Agent) :
    (recordWrites L pad a g j).length = 4 := rfl

private theorem good_length (L : Layout) (pad : ℕ) (a : I.Agent) (g : I.Good) :
    (goodWrites L pad a g).length = 1 + 4*I.n := by
  simp [goodWrites, List.length_flatMap, record_length, Nat.mul_comm, Nat.add_comm]

private theorem setup_length (L : Layout) (pad : ℕ) (a : I.Agent) :
    (setupWrites L pad a).length = 13 + I.m*(1+4*I.n) := by
  simp [setupWrites, List.length_flatMap, good_length, Nat.mul_comm]
  omega

private theorem scrub_length (L : Layout) (I : Instance) :
    (scrubWrites L I).length = 13 + 2*I.m := by
  simp [scrubWrites, List.length_flatMap, Nat.mul_comm]

set_option maxHeartbeats 2000000 in
/-- Static ROM size (including the agent dispatch and a single shared native row kernel). -/
theorem code_size (L : Layout) (I : Instance) (pad : ℕ) :
    (fragment L I pad).size ≤
      I.n*(20 + I.m*(1+4*I.n)) + 13 + 2*I.m +
        (V5RivalLevelsRAM.fragment false true).size + 7 := by
  have hs := dispatch_size 0 ((List.finRange I.n).map fun a => code (setupWrites L pad a))
  have hc := dispatch_size 0 ((List.range I.n).map fun a => code [.copy (L.out a) 0])
  have hsf : Fragment.size ∘ (fun a : I.Agent => code (setupWrites L pad a)) =
      fun _ => 13 + I.m*(1+4*I.n) := funext fun a => (map_code_size _).trans (setup_length L pad a)
  have hcf : Fragment.size ∘ (fun a : ℕ => code [.copy (L.out a) 0]) = fun _ => 1 :=
    funext fun _ => map_code_size _
  simp only [List.length_map, List.length_finRange, List.length_range, List.map_map,
    hsf, hcf, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one] at hs hc
  simp only [fragment, V5RivalLevelsRAM.batch, Fragment.forRange, Fragment.loop,
    Fragment.branch, Fragment.seq, Fragment.ofBlock, Block.size_straight, Block.size,
    List.length_cons, List.length_nil, Nat.zero_add] at ⊢
  have hc' : (commit L I).size ≤ I.n*3 + I.n + (13 + 2*I.m) := by
    simp only [commit, Fragment.seq, map_code_size, scrub_length]
    omega
  have hs' : (setup L I pad).size ≤ I.n*3 + I.n*(13 + I.m*(1 + 4*I.n)) := by
    simpa [setup] using hs
  simp only [Nat.mul_add, Nat.mul_one] at hs' ⊢
  omega


private def Independent (xs : List Write) : Prop :=
  ∀ w ∈ xs, ∀ k ∈ xs, ∀ q ∈ k.sources, w.dataDst ≠ some q

private theorem write_reads (w : Write) (m s : Mem) (q : ℕ) (h : w.dataDst = some q)
    (same : ∀ j ∈ w.sources, s.data j = m.data j) :
    (w.apply s).data q = (w.apply m).data q := by
  cases w with
  | address _ _ => simp [Write.dataDst] at h
  | zero j => cases (Option.some.inj h); simp [Write.apply, Memory.putData]
  | copy j r =>
    cases (Option.some.inj h)
    simpa [Write.apply, Memory.putData] using same r (by simp [Write.sources])
  | mul j r v =>
    cases (Option.some.inj h)
    simp [Write.apply, Memory.putData, same r (by simp [Write.sources]), same v (by simp [Write.sources])]

private theorem writes_data_lookup (xs : List Write) (m : Mem) (q : ℕ) (v : ℚ)
    (hInd : Independent xs)
    (hval : ∀ w ∈ xs, w.dataDst = some q → (w.apply m).data q = v)
    (hit : m.data q = v ∨ ∃ w ∈ xs, w.dataDst = some q) :
    (applyWrites xs m).data q = v := by
  induction xs generalizing m with
  | nil => simpa [applyWrites] using hit
  | cons w ys ih =>
    change (applyWrites ys (w.apply m)).data q = v
    refine ih _ (fun a ha b hb j hj => hInd a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) j hj) ?_ ?_
    · intro a ha hd
      exact (write_reads a m _ q hd (fun j hj => w.data_frame m j
        (hInd w List.mem_cons_self a (List.mem_cons_of_mem _ ha) j hj))).trans
          (hval a (List.mem_cons_of_mem _ ha) hd)
    · by_cases hw : w.dataDst = some q
      · exact Or.inl (hval w List.mem_cons_self hw)
      · rw [w.data_frame _ _ hw]
        rcases hit with h | ⟨a, ha, hd⟩
        · exact Or.inl h
        · rcases List.mem_cons.mp ha with rfl | ha
          · contradiction
          · exact Or.inr ⟨a, ha, hd⟩

private theorem writes_index_lookup (xs : List Write) (m : Mem) (q v : ℕ)
    (hval : ∀ w ∈ xs, w.indexDst = some q → w = .address q v)
    (hit : m.index q = v ∨ ∃ w ∈ xs, w.indexDst = some q) :
    (applyWrites xs m).index q = v := by
  induction xs generalizing m with
  | nil => simpa [applyWrites] using hit
  | cons w ys ih =>
    change (applyWrites ys (w.apply m)).index q = v
    refine ih _ (fun a ha => hval a (List.mem_cons_of_mem _ ha)) ?_
    by_cases hw : w.indexDst = some q
    · rw [hval w List.mem_cons_self hw]
      exact Or.inl (by simp [Write.apply, Memory.putIndex])
    · rw [w.index_frame _ _ hw]
      rcases hit with h | ⟨a, ha, hd⟩
      · exact Or.inl h
      · rcases List.mem_cons.mp ha with rfl | ha
        · contradiction
        · exact Or.inr ⟨a, ha, hd⟩

private theorem position_lt (g : I.Good) (j : I.Agent) : g.val * I.n + j.val < I.m * I.n := by
  calc
    _ < (g.val+1) * I.n := by rw [Nat.add_mul]; simpa using Nat.add_lt_add_left j.isLt (g.val*I.n)
    _ ≤ _ := Nat.mul_le_mul_right _ g.isLt

private theorem position_surj {i : ℕ} (hi : i < I.m * I.n) :
    ∃ (g : I.Good) (j : I.Agent), g.val * I.n + j.val = i := by
  have hn : 0 < I.n := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hi
  refine ⟨⟨i/I.n, (Nat.div_lt_iff_lt_mul hn).mpr hi⟩, ⟨i % I.n, Nat.mod_lt _ hn⟩, ?_⟩
  simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div i I.n

private theorem position_inj (a : I.Agent) (g g' : I.Good) (j j' : I.Agent)
    (h : g.val * I.n + j.val = g'.val * I.n + j'.val) : g = g' ∧ j = j' := by
  have e : Primitive.gain a j g = Primitive.gain a j' g' := by
    apply V5DecisionInputsRAM.index_injective 0
    apply Fin.ext
    rw [V5DecisionInputsRAM.gain_index, V5DecisionInputsRAM.gain_index, h]
  cases e
  exact ⟨rfl, rfl⟩

private def controls (L : Layout) (pad : ℕ) (a : I.Agent) : List Write :=
  [.address 50 I.m, .address 52 L.scratch, .address 54 (L.markBase I),
    .address 56 (L.weightBase I), .address 58 1, .address 60 (L.recordBase I),
    .address 62 I.n, .mul 50 (L.rho a.val) L.parameter,
    .copy 52 (L.c (I := I) pad .floor), .zero 54, .copy 56 (L.c (I := I) pad .ceiling),
    .zero 58, .copy 60 L.sentinel]

private def weightOp (L : Layout) (a : I.Agent) (g : I.Good) :=
  Write.copy (L.weightBase I + 2*g.val) (L.v I a.val g.val)

private theorem setup_mem (L : Layout) (pad : ℕ) (a : I.Agent) (w : Write) :
    w ∈ setupWrites L pad a ↔ w ∈ controls L pad a ∨ (∃ g, w = weightOp L a g) ∨
      ∃ (g : I.Good) (j : I.Agent), w ∈ recordWrites L pad a g j := by
  change w ∈ controls L pad a ++ _ ↔ _
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    goodWrites, List.mem_cons, weightOp]
  simp only [exists_or]

private theorem recordBounds (L : Layout) (g : I.Good) (j : I.Agent) {k : ℕ} (hk : k ≤ 4) :
    L.recordBase I ≤ L.record I g.val j.val + k ∧ L.record I g.val j.val + k < L.stop I := by
  have h := position_lt g j
  unfold Layout.record Layout.stop
  omega

private theorem weightBounds (L : Layout) (g : I.Good) :
    L.weightBase I ≤ L.weightBase I + 2*g.val ∧ L.weightBase I + 2*g.val < L.recordBase I := by
  have h := g.isLt
  unfold Layout.weightBase Layout.recordBase
  omega

private theorem setup_data_temp (L : Layout) (pad : ℕ) (a : I.Agent) {w : Write} {q : ℕ}
    (hw : w ∈ setupWrites L pad a) (hq : w.dataDst = some q) : L.temporary I q := by
  rcases (setup_mem L pad a w).mp hw with hw | ⟨g, rfl⟩ | ⟨g, j, hw⟩
  · simp only [controls, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp_all [Write.dataDst, Layout.temporary]
  · simp only [weightOp, Write.dataDst, Option.some.injEq] at hq
    subst q
    have hb := (weightBounds L g).2
    have hs : L.recordBase I ≤ L.stop I := by unfold Layout.stop; omega
    unfold Layout.temporary
    exact .inr (.inr ⟨by unfold Layout.weightBase; omega, hb.trans_le hs⟩)
  · have hb (k : ℕ) (hk : k ≤ 4) := recordBounds L g j hk
    unfold recordWrites at hw
    split at hw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw <;>
      rcases hw with rfl|rfl|rfl|rfl <;> simp only [Write.dataDst, Option.some.injEq, reduceCtorEq] at hq <;>
      subst q <;> unfold Layout.temporary <;> right <;> right <;>
      first | (have h := hb 0 (by decide); unfold Layout.recordBase at h; omega) |
        (have h := hb 2 (by decide); unfold Layout.recordBase at h; omega) |
        (have h := hb 4 (by decide); unfold Layout.recordBase at h; omega)

private theorem setup_index_away (L : Layout) (pad : ℕ) (a : I.Agent) (pl : Placement L I pad)
    {w : Write} {q : ℕ} (hw : w ∈ setupWrites L pad a)
    (hq : q = 80 ∨ q = 82 ∨ q = 107) : w.indexDst ≠ some q := by
  rcases (setup_mem L pad a w).mp hw with hw | ⟨g, rfl⟩ | ⟨g, j, hw⟩
  · simp only [controls, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hq with rfl|rfl|rfl <;> simp [Write.indexDst]
  · simp [weightOp, Write.indexDst]
  · have hb := (recordBounds L g j (k := 0) (by decide)).1
    have hl := pl.scratch
    unfold Layout.recordBase at hb
    unfold recordWrites at hw
    split at hw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw <;>
      rcases hw with rfl|rfl|rfl|rfl <;> simp [Write.indexDst] <;> omega

private theorem setup_sources (L : Layout) (pad : ℕ) (a : I.Agent) (pl : Placement L I pad)
    {w : Write} {q : ℕ} (hw : w ∈ setupWrites L pad a) (hq : q ∈ w.sources) :
    L.external I q := by
  rcases (setup_mem L pad a w).mp hw with hw | ⟨g, rfl⟩ | ⟨g, j, hw⟩
  · simp only [controls, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [Write.sources, List.mem_cons, List.not_mem_nil, or_false] at hq
    · rcases hq with rfl | rfl
      · exact pl.scale a
      · exact pl.parameter
    · subst q; exact pl.cost .floor
    · subst q; exact pl.cost .ceiling
    · subst q; exact pl.sentinel
  · simp only [weightOp, Write.sources, List.mem_singleton] at hq
    subst q; exact pl.valuation a g
  · unfold recordWrites at hw
    split at hw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw <;>
      rcases hw with rfl|rfl|rfl|rfl <;> simp only [Write.sources, List.mem_cons, List.not_mem_nil, or_false] at hq
    · subst q; exact pl.cost (.gain a j g)
    · subst q; exact pl.cost (.gain a j g)
    · rcases hq with rfl | rfl
      · exact pl.valuation a g
      · exact pl.valuation j g

private theorem setup_independent (L : Layout) (pad : ℕ) (a : I.Agent) (pl : Placement L I pad) :
    Independent (setupWrites L pad a) := by
  intro w hw k hk q hq h
  exact (setup_sources L pad a pl hk hq).1 (setup_data_temp L pad a hw h)

/-- Bounds of actual rational values produced by the installer and retained leaves. -/
structure Arithmetic (B : ℕ) (d : Input I) (t : ℚ) (c : Primitive I → ℚ) (x : I.Agent → ℚ) : Prop where
  zero : ratBits (0 : ℚ) ≤ B
  costs : ∀ p, ratBits (c p) ≤ B
  scale : ∀ a, ratBits (d.rho a * t) ≤ B
  flags : ∀ (a j : I.Agent) (g : I.Good), ratBits (I.v a g * I.v j g) ≤ B
  leaf : ∀ (j : I.Agent) (p : Primitive I), ratBits (x j + c p) ≤ B

private theorem setup_safe {L : Layout} {pad : ℕ} {d : Input I} {t : ℚ} {c : Primitive I → ℚ}
    {x : I.Agent → ℚ} {f : ℚ} {m : Mem} {B : ℕ} (dat : InputData L pad d t c x f m)
    (bound : Arithmetic B d t c x) (a : I.Agent) {w : Write}
    (hw : w ∈ setupWrites L pad a) : w.Safe (fun q => ratBits q ≤ B) m := by
  rcases (setup_mem L pad a w).mp hw with hw | ⟨g, rfl⟩ | ⟨g, j, hw⟩
  · simp only [controls, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Write.Safe, dat.scale, dat.parameter, bound.zero, bound.scale]
  · trivial
  · unfold recordWrites at hw
    split at hw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw <;>
      rcases hw with rfl|rfl|rfl|rfl <;> simp [Write.Safe, dat.valuation, bound.zero, bound.flags]

private theorem width_base (B : ℕ) (I : Instance) : B ≤ width B I := by
  unfold width V5CutoffRAM.width
  omega

private theorem widen {f : Fragment} {m s : Mem} {j B W : ℕ}
    (run : f.Run (fun q => ratBits q ≤ B) m j s) (le : B ≤ W) :
    f.Run (fun q => ratBits q ≤ W) m j s := by
  intro prog pc code
  obtain ⟨k,hk,hr⟩ := run prog pc code
  refine ⟨k,hk,?_⟩
  have lift {a b : State ℚ} {i : ℕ} (h : Execution prog (fun a => ∀ r, ratBits (a.data r) ≤ B) a i b) :
      Execution prog (fun a => ∀ r, ratBits (a.data r) ≤ W) a i b := by
    induction h with
    | done a ha => exact .done a (fun r => (ha r).trans le)
    | next ha step _ ih => exact .next (fun r => (ha r).trans le) step ih
  exact lift hr


private def dataControl (L : Layout) (pad : ℕ) (a : I.Agent) : ℕ → Write
  | 50 => .mul 50 (L.rho a.val) L.parameter
  | 52 => .copy 52 (L.c (I := I) pad .floor)
  | 54 => .zero 54
  | 56 => .copy 56 (L.c (I := I) pad .ceiling)
  | 58 => .zero 58
  | 60 => .copy 60 L.sentinel
  | _ => .zero 0

private def indexControl (L : Layout) (I : Instance) : ℕ → ℕ
  | 50 => I.m
  | 52 => L.scratch
  | 54 => L.markBase I
  | 56 => L.weightBase I
  | 58 => 1
  | 60 => L.recordBase I
  | 62 => I.n
  | _ => 0

private def recordData (L : Layout) (pad : ℕ) (a : I.Agent) (g : I.Good) (j : I.Agent) : ℕ → Write
  | 0 => .copy (L.record I g.val j.val) (L.c pad (.gain a j g))
  | 2 => if a = j then .zero (L.record I g.val j.val + 2) else
      .mul (L.record I g.val j.val + 2) (L.v I a.val g.val) (L.v I j.val g.val)
  | _ => .zero (L.record I g.val j.val + 4)

private theorem controls_data (L : Layout) (pad : ℕ) (a : I.Agent) {w : Write} {q : ℕ}
    (hw : w ∈ controls L pad a) (hq : w.dataDst = some q) : q ≤ 60 ∧ w = dataControl L pad a q := by
  simp only [controls, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Write.dataDst, Option.some.injEq, reduceCtorEq] at hq <;> subst q <;> simp [dataControl]

private theorem controls_index (L : Layout) (pad : ℕ) (a : I.Agent) {w : Write} {q : ℕ}
    (hw : w ∈ controls L pad a) (hq : w.indexDst = some q) :
    q ≤ 62 ∧ w = .address q (indexControl L I q) := by
  simp only [controls, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Write.indexDst, Option.some.injEq, reduceCtorEq] at hq <;> subst q <;> simp [indexControl]

private theorem record_index (L : Layout) (pad : ℕ) (a : I.Agent) (g : I.Good) (j : I.Agent)
    {w : Write} {q : ℕ} (hw : w ∈ recordWrites L pad a g j) (hq : w.indexDst = some q) :
    q = L.record I g.val j.val ∧ w = .address q (L.x j.val) := by
  unfold recordWrites at hw
  split at hw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw <;>
    rcases hw with rfl|rfl|rfl|rfl <;> simp_all [Write.indexDst]

private theorem record_data (L : Layout) (pad : ℕ) (a : I.Agent) (g : I.Good) (j : I.Agent)
    {w : Write} {q : ℕ} (hw : w ∈ recordWrites L pad a g j) (hq : w.dataDst = some q) :
    ∃ k ≤ 4, q = L.record I g.val j.val + k ∧ w = recordData L pad a g j k := by
  unfold recordWrites at hw
  split at hw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw <;>
    rcases hw with rfl|rfl|rfl|rfl <;> simp only [Write.dataDst, Option.some.injEq, reduceCtorEq] at hq <;>
    subst q <;> first | exact ⟨0, by decide, by simp, rfl⟩ |
      exact ⟨2, by decide, rfl, by simp [recordData, *]⟩ | exact ⟨4, by decide, rfl, rfl⟩

private theorem setup_data_form (L : Layout) (pad : ℕ) (a : I.Agent) {w : Write} {q : ℕ}
    (hw : w ∈ setupWrites L pad a) (hq : w.dataDst = some q) :
    (q ≤ 60 ∧ w = dataControl L pad a q) ∨
    (∃ g : I.Good, q = L.weightBase I + 2*g.val ∧ w = weightOp L a g) ∨
    ∃ (g : I.Good) (j : I.Agent) (k : ℕ), k ≤ 4 ∧ q = L.record I g.val j.val + k ∧
      w = recordData L pad a g j k := by
  rcases (setup_mem L pad a w).mp hw with hw | ⟨g, rfl⟩ | ⟨g, j, hw⟩
  · exact .inl (controls_data L pad a hw hq)
  · exact .inr (.inl ⟨g, (Option.some.inj hq).symm, rfl⟩)
  · obtain ⟨k, hk, hq, e⟩ := record_data L pad a g j hw hq
    exact .inr (.inr ⟨g, j, k, hk, hq, e⟩)

private theorem setup_index_form (L : Layout) (pad : ℕ) (a : I.Agent) {w : Write} {q : ℕ}
    (hw : w ∈ setupWrites L pad a) (hq : w.indexDst = some q) :
    (q ≤ 62 ∧ w = .address q (indexControl L I q)) ∨
    ∃ (g : I.Good) (j : I.Agent), q = L.record I g.val j.val ∧ w = .address q (L.x j.val) := by
  rcases (setup_mem L pad a w).mp hw with hw | ⟨g, rfl⟩ | ⟨g, j, hw⟩
  · exact .inl (controls_index L pad a hw hq)
  · simp [weightOp, Write.indexDst] at hq
  · exact .inr ⟨g, j, record_index L pad a g j hw hq⟩

private theorem record_unique (L : Layout) (a : I.Agent) {g g' : I.Good} {j j' : I.Agent}
    {k k' : ℕ} (hk : k ≤ 4) (hk' : k' ≤ 4)
    (h : L.record I g.val j.val + k = L.record I g'.val j'.val + k') :
    g = g' ∧ j = j' ∧ k = k' := by
  unfold Layout.record at h
  have he : g.val * I.n + j.val = g'.val * I.n + j'.val := by omega
  obtain ⟨rfl, rfl⟩ := position_inj a g g' j j' he
  exact ⟨rfl, rfl, by omega⟩

private theorem setup_data_unique {L : Layout} {pad : ℕ} {a : I.Agent} {w v : Write} {q : ℕ}
    (pl : Placement L I pad) (hw : w ∈ setupWrites L pad a) (hv : v ∈ setupWrites L pad a)
    (hq : w.dataDst = some q) (hq' : v.dataDst = some q) : w = v := by
  have big : 108 ≤ L.scratch := pl.scratch
  rcases setup_data_form L pad a hw hq with ⟨h, rfl⟩ | ⟨g, eg, rfl⟩ | ⟨g,j,k,hk,eg,rfl⟩ <;>
    rcases setup_data_form L pad a hv hq' with ⟨h', rfl⟩ | ⟨g', eg', rfl⟩ | ⟨g',j',k',hk',eg',rfl⟩
  · rfl
  · unfold Layout.weightBase at eg'; omega
  · unfold Layout.record Layout.recordBase at eg'; omega
  · unfold Layout.weightBase at eg; omega
  · have ee : g = g' := Fin.ext (by omega)
    subst g'; rfl
  · have hh := (weightBounds L g).2
    have hl := (recordBounds L g' j' hk').1
    omega
  · unfold Layout.record Layout.recordBase at eg; omega
  · have hh := (weightBounds L g').2
    have hl := (recordBounds L g j hk).1
    omega
  · obtain ⟨rfl, rfl, rfl⟩ := record_unique L a hk hk' (eg.symm.trans eg')
    rfl

private theorem setup_index_unique {L : Layout} {pad : ℕ} {a : I.Agent} {w v : Write} {q : ℕ}
    (pl : Placement L I pad) (hw : w ∈ setupWrites L pad a) (hv : v ∈ setupWrites L pad a)
    (hq : w.indexDst = some q) (hq' : v.indexDst = some q) : w = v := by
  have big : 108 ≤ L.scratch := pl.scratch
  rcases setup_index_form L pad a hw hq with ⟨h, rfl⟩ | ⟨g,j,eg,rfl⟩ <;>
    rcases setup_index_form L pad a hv hq' with ⟨h', rfl⟩ | ⟨g',j',eg',rfl⟩
  · rfl
  · unfold Layout.record Layout.recordBase at eg'; omega
  · unfold Layout.record Layout.recordBase at eg; omega
  · obtain ⟨rfl, rfl, _⟩ := record_unique L a (k := 0) (k' := 0) (by decide) (by decide)
      (by simpa using eg.symm.trans eg')
    rfl

private theorem setup_data_at {L : Layout} {pad : ℕ} {a : I.Agent} {w : Write} {q : ℕ}
    (pl : Placement L I pad) (m : Mem) (hw : w ∈ setupWrites L pad a) (hq : w.dataDst = some q) :
    (applyWrites (setupWrites L pad a) m).data q = (w.apply m).data q :=
  writes_data_lookup _ _ _ _ (setup_independent L pad a pl)
    (fun v hv heq => by rw [setup_data_unique pl hv hw heq hq]) (.inr ⟨w, hw, hq⟩)

private theorem setup_index_at {L : Layout} {pad : ℕ} {a : I.Agent} {q v : ℕ}
    (pl : Placement L I pad) (m : Mem) (hw : Write.address q v ∈ setupWrites L pad a) :
    (applyWrites (setupWrites L pad a) m).index q = v :=
  writes_index_lookup _ _ _ _ (fun w h hq => setup_index_unique pl h hw hq rfl) (.inr ⟨_, hw, rfl⟩)

private theorem setup_stable (L : Layout) (pad : ℕ) (a : I.Agent) (m : Mem) (q : ℕ)
    (hq : ¬ L.temporary I q) : (applyWrites (setupWrites L pad a) m).data q = m.data q :=
  writes_data_frame _ _ _ (fun _ hw heq => hq (setup_data_temp L pad a hw heq))

private theorem record_member (L : Layout) (pad : ℕ) (a : I.Agent) (g : I.Good) (j : I.Agent)
    {w : Write} (hw : w ∈ recordWrites L pad a g j) : w ∈ setupWrites L pad a :=
  (setup_mem L pad a w).mpr (.inr (.inr ⟨g,j,hw⟩))


private theorem valueBounds (L : Layout) {g : ℕ} (hg : g < I.m) :
    L.scratch ≤ L.scratch + 2*g ∧ L.scratch + 2*g < L.markBase I := by
  unfold Layout.markBase
  omega

private theorem markBounds (L : Layout) {g : ℕ} (hg : g < I.m) :
    L.markBase I ≤ L.markBase I + 2*g ∧ L.markBase I + 2*g < L.weightBase I := by
  unfold Layout.markBase Layout.weightBase
  omega

private theorem outside_kept {L : Layout} {q : ℕ} (h : ¬ L.temporary I q) : V5CutoffRAM.Kept q := by
  unfold Layout.temporary at h
  unfold V5CutoffRAM.Kept
  omega

private theorem install {L : Layout} {pad : ℕ} (pl : Placement L I pad)
    {d : Input I} {t f : ℚ} {c : Primitive I → ℚ} {x : I.Agent → ℚ} {m : Mem}
    (dat : InputData L pad d t c x f m) (a : I.Agent) :
    let s := applyWrites (setupWrites L pad a) m
    Packet d t c x a s ∧ s.data 60 = f ∧ s.index 52 = L.scratch ∧ s.index 54 = L.markBase I := by
  let s := applyWrites (setupWrites L pad a) m
  have idx (q v : ℕ) (h : Write.address q v ∈ controls L pad a) : s.index q = v :=
    setup_index_at pl m ((setup_mem L pad a _).mpr (.inl h))
  have nv : s.index 52 = L.scratch := idx _ _ (by simp [controls])
  have nm : s.index 54 = L.markBase I := idx _ _ (by simp [controls])
  have ng : s.index 50 = I.m := idx _ _ (by simp [controls])
  have nr : s.index 62 = I.n := idx _ _ (by simp [controls])
  have ne : s.index 58 = 1 := idx _ _ (by simp [controls])
  have nw : s.index 56 = L.weightBase I := idx _ _ (by simp [controls])
  have nb : s.index 60 = L.recordBase I := idx _ _ (by simp [controls])
  have ctl (w : Write) (q : ℕ) (h : w ∈ controls L pad a) (hq : w.dataDst = some q) :
      s.data q = (w.apply m).data q :=
    setup_data_at pl m ((setup_mem L pad a _).mpr (.inl h)) hq
  have rd (g : I.Good) (j : I.Agent) :
      V5RivalLevelsRAM.entry s (g.val*I.n+j.val) = L.record I g.val j.val := by
    simp [V5RivalLevelsRAM.entry, Layout.record, nb]
  have ra (g : I.Good) (j : I.Agent) : s.index (L.record I g.val j.val) = L.x j.val :=
    setup_index_at pl m (record_member L pad a g j (by simp [recordWrites]))
  have weight (g : I.Good) : V5CutoffRAM.weight 2 s g.val = I.v a g := by
    have h := setup_data_at pl m ((setup_mem L pad a _).mpr (.inr (.inl ⟨g, rfl⟩)))
      (show (weightOp L a g).dataDst = some (L.weightBase I + 2*g.val) by rfl)
    simpa [s, weightOp, Write.apply, Memory.putData, dat.valuation, V5CutoffRAM.weight,
      V5CutoffRAM.cell, nw] using h
  have vcell (g : ℕ) : V5RivalLevelsRAM.valueCell s g = L.scratch + 2*g := by
    simp [V5RivalLevelsRAM.valueCell, V5CutoffRAM.cell, nv]
  have mcell (g : ℕ) : V5RivalLevelsRAM.markCell s g = L.markBase I + 2*g := by
    simp [V5RivalLevelsRAM.markCell, V5CutoffRAM.cell, nm]
  have hi := pl.scratch
  have beyond (q : ℕ) (hq : L.weightBase I ≤ q) : V5RivalLevelsRAM.Protected s q := by
    refine ⟨.inr (by unfold Layout.weightBase at hq; omega), ?_, ?_⟩
    · intro g hg
      rw [ng] at hg
      rw [vcell]
      have hv := (valueBounds L hg).2
      unfold Layout.markBase Layout.weightBase at *
      omega
    · intro g hg
      rw [ng] at hg
      rw [mcell]
      have hb := (markBounds L hg).2
      omega
  have outside (q : ℕ) (hq : ¬ L.temporary I q) : V5RivalLevelsRAM.Protected s q := by
    refine ⟨outside_kept hq, ?_, ?_⟩
    · intro g hg e
      rw [ng] at hg
      apply hq
      rw [e,vcell]
      refine .inr (.inr ⟨(valueBounds L hg).1, ?_⟩)
      have hv := (valueBounds L hg).2
      unfold Layout.markBase Layout.stop Layout.recordBase at *
      omega
    · intro g hg e
      rw [ng] at hg
      apply hq
      rw [e,mcell]
      refine .inr (.inr ⟨by unfold Layout.markBase; omega, ?_⟩)
      have hb := (markBounds L hg).2
      unfold Layout.weightBase Layout.stop Layout.recordBase at *
      omega
  have layout : V5RivalLevelsRAM.Layout s := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g _; rw [vcell]; omega
    · intro g _; rw [mcell]; unfold Layout.markBase; omega
    · intro g hg j _
      rw [ng] at hg
      rw [vcell, mcell]
      have hv := (valueBounds L hg).2
      omega
    · intro g _
      apply beyond
      simp [V5CutoffRAM.cell, nw]
    · intro i ih
      rw [ng,nr] at ih
      obtain ⟨g,j,rfl⟩ := position_surj ih
      rw [rd]
      have h := (recordBounds L g j (k := 0) (by decide)).1
      unfold Layout.recordBase Layout.weightBase at *
      exact ⟨beyond _ (by omega), beyond _ (by omega), beyond _ (by omega)⟩
    · intro i ih _
      rw [ng,nr] at ih
      obtain ⟨g,j,rfl⟩ := position_surj ih
      rw [rd,ra]
      exact outside _ (pl.coordinate j).1
  have h50 := ctl (.mul 50 (L.rho a.val) L.parameter) 50 (by simp [controls]) rfl
  have h52 := ctl (.copy 52 (L.c (I := I) pad .floor)) 52 (by simp [controls]) rfl
  have h54 := ctl (.zero 54) 54 (by simp [controls]) rfl
  have h56 := ctl (.copy 56 (L.c (I := I) pad .ceiling)) 56 (by simp [controls]) rfl
  have h58 := ctl (.zero 58) 58 (by simp [controls]) rfl
  have h60 := ctl (.copy 60 L.sentinel) 60 (by simp [controls]) rfl
  refine ⟨⟨layout, ng, nr, ne, ?_, weight, ?_, ?_, ?_, ?_⟩, ?_, nv, nm⟩
  · simpa [Write.apply, Memory.putData, dat.scale, dat.parameter] using h50
  · change V5CutoffRAM.ReadKey s 52 54 = _
    simp only [V5CutoffRAM.ReadKey, lex, h52, h54, Write.apply, Memory.putData, Function.update_self, dat.cost]
  · change V5CutoffRAM.ReadKey s 56 58 = _
    simp only [V5CutoffRAM.ReadKey, lex, h56, h58, Write.apply, Memory.putData, Function.update_self, dat.cost]
  · intro g j
    unfold V5RivalLevelsRAM.flag
    rw [rd]
    by_cases e : a = j
    · have hz := setup_data_at pl m (record_member L pad a g j
          (w := .zero (L.record I g.val j.val + 2)) (by simp [recordWrites,e])) rfl
      simpa [s, Write.apply, Memory.putData, e] using
        (show 0 < s.data (L.record I g.val j.val+2) ↔ False by
          rw [hz]; simp [Write.apply, Memory.putData])
    · have hp := setup_data_at pl m (record_member L pad a g j
          (w := .mul (L.record I g.val j.val + 2) (L.v I a.val g.val) (L.v I j.val g.val))
          (by simp [recordWrites,e])) rfl
      change 0 < (applyWrites (setupWrites L pad a) m).data _ ↔ _
      rw [hp]
      simp only [Write.apply, Memory.putData, Function.update_self, dat.valuation]
      constructor
      · intro hpos
        rcases mul_pos_iff.mp hpos with hp | hn
        · exact ⟨hp.1, Ne.symm e, hp.2⟩
        · exact ((not_lt_of_ge (I.nonneg a g)) hn.1).elim
      · rintro ⟨ha, _, hj⟩
        exact mul_pos ha hj
  · intro g j
    have h := setup_data_at pl m (record_member L pad a g j
      (w := .copy (L.record I g.val j.val) (L.c pad (.gain a j g))) (by simp [recordWrites])) rfl
    have hx := setup_stable L pad a m _ (pl.coordinate j).1
    simp [V5RivalLevelsRAM.leaf, V5RivalLevelsRAM.leafValue, rd, ra, lex, h, hx,
      Write.apply, Memory.putData, dat.coordinate, dat.cost, s]
  · simpa [Write.apply, Memory.putData, dat.sentinel] using h60

/-- The sentinel is a finite implementation of missing rival levels, not the lower clip. -/
structure Separated (f : ℚ) (c : Primitive I → ℚ) (x : I.Agent → ℚ) : Prop where
  floor : f ≤ c .floor
  leaf : ∀ (a j : I.Agent) (g : I.Good), j ≠ a → 0 < I.v a g → 0 < I.v j g →
    f < x j + c (.gain a j g)

private theorem row_run {L : Layout} {pad : ℕ} (pl : Placement L I pad)
    {d : Input I} {t f : ℚ} {c : Primitive I → ℚ} {x : I.Agent → ℚ} {m : Mem} {B : ℕ}
    (dat : InputData L pad d t c x f m) (a : I.Agent) (sep : Separated f c x)
    {fac : V5Localize.Factors I} (hd : d.Matches fac) (ht : 0 ≤ t)
    (hs : (applyWrites (setupWrites L pad a) m).AllData (fun q => ratBits q ≤ B)) :
    let s := applyWrites (setupWrites L pad a) m
    ∃ u, (V5RivalLevelsRAM.fragment false true).Run (fun q => ratBits q ≤ width B I) s (rowCount I) u ∧
      u.data 0 = V5DecisionAlgorithm.row d t c x a ∧ V5RivalLevelsRAM.Frame s u := by
  let s := applyWrites (setupWrites L pad a) m
  obtain ⟨pkt, sf, _, _⟩ := install pl dat a
  have hρ : 0 ≤ d.rho a := Rat.cast_nonneg.mp (by rw [hd.1 a]; exact (fac.rho_pos a).le)
  have hScale : 0 ≤ s.data 50 := by rw [pkt.scale]; exact mul_nonneg hρ ht
  have hWeight (g : ℕ) (hg : g < s.index 50) : 0 ≤ V5CutoffRAM.weight 2 s g := by
    rw [pkt.goods] at hg
    exact pkt.weight ⟨g,hg⟩ ▸ I.nonneg a ⟨g,hg⟩
  have lo : V5RivalLevelsRAM.floor s ≤ V5CutoffRAM.ReadKey s 52 54 := by
    rw [V5RivalLevelsRAM.floor, sf, pkt.lower]
    exact lex_le.mpr sep.floor
  have hsep (k : ℕ) (hk : k < s.index 50 * s.index 62) (retained : V5RivalLevelsRAM.flag s k) :
      V5RivalLevelsRAM.floor s < V5RivalLevelsRAM.leaf false s k := by
    rw [pkt.goods, pkt.rivals] at hk
    obtain ⟨g,j,rfl⟩ := position_surj hk
    obtain ⟨hg, hj, hv⟩ := (pkt.retained g j).mp retained
    rw [pkt.leaf, V5RivalLevelsRAM.floor, sf]
    exact lt_of_not_ge (fun h => (not_le_of_gt (sep.leaf a j g hj hg hv)) (lex_le.mp h))
  obtain ⟨u, run, hu, hf⟩ := V5RivalLevelsRAM.row_correct false true s B pkt.layout hs hScale hWeight lo hsep
  have he := hu.trans (packet_agreement pkt hd ht)
  have hkey : V5CutoffRAM.ReadKey u 0 2 = lex (V5DecisionAlgorithm.row d t c x a) :=
    WithBot.coe_inj.mp (WithTop.coe_inj.mp he)
  have hg : s.index 50 = I.m := pkt.goods
  have hj : s.index 62 = I.n := pkt.rivals
  have he : s.index 58 = 1 := pkt.exponent
  rw [hg, hj, he] at run
  exact ⟨u, run,
    congrArg (fun k : Key => (ofLex k).1) hkey, hf⟩


private theorem input_frame {L : Layout} {pad : ℕ} {d : Input I} {t f : ℚ}
    {c : Primitive I → ℚ} {x : I.Agent → ℚ} {m s : Mem}
    (pl : Placement L I pad) (dat : InputData L pad d t c x f m)
    (frame : ∀ q, L.external I q → s.data q = m.data q) : InputData L pad d t c x f s where
  coordinate j := (frame _ (pl.coordinate j)).trans (dat.coordinate j)
  cost p := (frame _ (pl.cost p)).trans (dat.cost p)
  valuation a g := (frame _ (pl.valuation a g)).trans (dat.valuation a g)
  scale a := (frame _ (pl.scale a)).trans (dat.scale a)
  parameter := (frame _ pl.parameter).trans dat.parameter
  sentinel := (frame _ pl.sentinel).trans dat.sentinel

private theorem setup_run {L : Layout} {pad : ℕ} {d : Input I} {t f : ℚ}
    {c : Primitive I → ℚ} {x : I.Agent → ℚ} {m : Mem} {B : ℕ}
    (pl : Placement L I pad) (dat : InputData L pad d t c x f m) (bound : Arithmetic B d t c x)
    (hm : m.AllData (fun q => ratBits q ≤ B)) (a : I.Agent) (hi : m.index 80 = a.val) :
    (setup L I pad).Run (fun q => ratBits q ≤ B) m (setupCount I)
      (applyWrites (setupWrites L pad a) (m.putIndex 106 (a.val+1))) := by
  let s := m.putIndex 106 (a.val+1)
  have dat' : InputData L pad d t c x f s := input_frame pl dat (fun _ _ => rfl)
  have ev := writes_eval _ _ s hm (fun _ h => setup_safe dat' bound a h) (setup_independent L pad a pl)
  have exec := Fragment.Run.ofBlock (P := fun q => ratBits q ≤ B) ev
  rw [setup_length] at exec
  let fs := (List.finRange I.n).map fun a => code (setupWrites L pad a)
  let k : Fin fs.length := ⟨a.val, by simpa [fs] using a.isLt⟩
  have hk : fs[k] = code (setupWrites L pad a) := by
    simp [fs, k, List.getElem_finRange]
  have rr := dispatch_run (fun q => ratBits q ≤ B) 0 fs k m (by simpa [k] using hi) hm
    (13 + I.m*(1+4*I.n)) _ (by simpa only [hk, Nat.zero_add, k, s, code] using exec)
  simpa [setup, fs, setupCount, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using rr

private theorem scrub_form (L : Layout) (I : Instance) (w : Write)
    (h : w ∈ scrubWrites L I) : ∃ q, w = .zero q ∧ L.temporary I q := by
  rcases List.mem_append.mp h with hs | hs
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
    have hj' := List.mem_range.mp hj
    exact ⟨2*j, rfl, .inl ⟨by omega, by omega⟩⟩
  · obtain ⟨g,hg,hw⟩ := List.mem_flatMap.mp hs
    have hg' := List.mem_range.mp hg
    have hv := valueBounds L hg'
    have hb := markBounds L hg'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨_, rfl, .inr (.inr ⟨hv.1, by unfold Layout.markBase Layout.stop Layout.recordBase at *; omega⟩)⟩
    · exact ⟨_, rfl, .inr (.inr ⟨by unfold Layout.markBase; omega,
        by unfold Layout.weightBase Layout.stop Layout.recordBase at *; omega⟩)⟩

private theorem scrub_frame (L : Layout) (I : Instance) (s : Mem) (q : ℕ)
    (h : ¬ L.temporary I q) : (applyWrites (scrubWrites L I) s).data q = s.data q :=
  writes_data_frame _ _ _ (fun w hw hd => by
    obtain ⟨j, rfl, hj⟩ := scrub_form L I w hw
    cases Option.some.inj hd
    exact h hj)

private theorem scrub_at (L : Layout) (I : Instance) (s : Mem) (q : ℕ)
    (h : Write.zero q ∈ scrubWrites L I) : (applyWrites (scrubWrites L I) s).data q = 0 := by
  refine writes_data_lookup _ _ _ _ ?_ ?_ (.inr ⟨_, h, rfl⟩)
  · intro w hw k hk j hj
    obtain ⟨r, rfl, _⟩ := scrub_form L I k hk
    simp [Write.sources] at hj
  · intro w hw hd
    obtain ⟨j, rfl, _⟩ := scrub_form L I w hw
    cases Option.some.inj hd
    simp [Write.apply, Memory.putData]

private theorem scrub_index (L : Layout) (I : Instance) (s : Mem) (q : ℕ) :
    (applyWrites (scrubWrites L I) s).index q = s.index q :=
  writes_index_frame _ _ _ (fun w hw => by obtain ⟨j, rfl, _⟩ := scrub_form L I w hw; simp [Write.indexDst])

private theorem scrub_covers {L : Layout} {s : Mem} {q : ℕ}
    (ng : s.index 50 = I.m) (nv : s.index 52 = L.scratch) (nm : s.index 54 = L.markBase I)
    (h : ¬ V5RivalLevelsRAM.Protected s q) : Write.zero q ∈ scrubWrites L I := by
  classical
  by_cases hk : V5CutoffRAM.Kept q
  · by_cases hv : ∀ g < s.index 50, q ≠ V5RivalLevelsRAM.valueCell s g
    · have hnm : ¬ ∀ g < s.index 50, q ≠ V5RivalLevelsRAM.markCell s g := fun hh => h ⟨hk,hv,hh⟩
      push Not at hnm
      obtain ⟨g, hg, rfl⟩ := hnm
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨g, List.mem_range.mpr (by simpa [ng] using hg),
        by simp [V5RivalLevelsRAM.markCell, V5CutoffRAM.cell, nm]⟩
    · push Not at hv
      obtain ⟨g, hg, rfl⟩ := hv
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨g, List.mem_range.mpr (by simpa [ng] using hg),
        by simp [V5RivalLevelsRAM.valueCell, V5CutoffRAM.cell, nv]⟩
  · unfold V5CutoffRAM.Kept at hk
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨q/2, List.mem_range.mpr (by omega), by congr 1; omega⟩

private theorem scrub_if_dirty {L : Layout} {s : Mem} {q : ℕ}
    (ng : s.index 50 = I.m) (nv : s.index 52 = L.scratch) (nm : s.index 54 = L.markBase I)
    (hq : ¬ L.temporary I q) : V5RivalLevelsRAM.Protected s q := by
  by_contra! h
  obtain ⟨j, he, ht⟩ := scrub_form L I _ (scrub_covers ng nv nm h)
  cases he
  exact hq ht

private def committed (L : Layout) (a : I.Agent) (u : Mem) : Mem :=
  applyWrites (scrubWrites L I) ((u.putIndex 106 (a.val+1)).putData (L.out a.val) (u.data 0))

private theorem commit_run {L : Layout} {u : Mem} {P : ℚ → Prop} (a : I.Agent)
    (hi : u.index 80 = a.val) (hu : u.AllData P) (hz : P 0) :
    (commit L I).Run P u (commitCount I) (committed L a u) := by
  let fs := (List.range I.n).map fun a => code [.copy (L.out a) 0]
  let k : Fin fs.length := ⟨a.val, by simpa [fs] using a.isLt⟩
  let s := u.putIndex 106 (a.val+1)
  let w := s.putData (L.out a.val) (u.data 0)
  have he : fs[k] = code [.copy (L.out a.val) 0] := by simp [fs, k]
  have hcopy := Block.Eval.op_copy (safe := Memory.AllData P) s (L.out a.val) 0 hu (hu.putData _ (hu 0))
  have hcode : (code [.copy (L.out a.val) 0]).Run P s 1 w := by
    exact Fragment.Run.ofBlock (P := P) (hcopy.seq (Block.Eval.skip hcopy.safe_end))
  have hdispatch := dispatch_run P 0 fs k u (by simpa [k] using hi) hu 1 w
    (by simpa only [he, Nat.zero_add] using hcode)
  have hscrub := Fragment.Run.ofBlock (P := P) (writes_eval P (scrubWrites L I) w hcopy.safe_end
    (fun r hr => by obtain ⟨j, rfl, _⟩ := scrub_form L I r hr; exact hz)
    (fun r hr b hb q hq => by obtain ⟨j, rfl, _⟩ := scrub_form L I b hb; simp [Write.sources] at hq))
  rw [scrub_length] at hscrub
  have hd : (dispatch 0 fs).Run P u (2*I.n+1+1) w := by simpa [fs] using hdispatch
  exact (hd.seq hscrub).mono (by unfold commitCount; omega)

private theorem committed_data {L : Layout} {u : Mem} (a : I.Agent) (q : ℕ)
    (hq : ¬ L.temporary I q) : (committed L a u).data q =
      if q = L.out a.val then u.data 0 else u.data q := by
  rw [committed, scrub_frame L I _ _ hq]
  by_cases he : q = L.out a.val <;> simp [Memory.putIndex, Memory.putData, he, Function.update_of_ne]

private theorem committed_index {L : Layout} {u : Mem} (a : I.Agent) (q : ℕ) (hq : q ≠ 106) :
    (committed L a u).index q = u.index q := by
  simp [committed, scrub_index, Memory.putIndex, Memory.putData, Function.update_of_ne hq]

private theorem expr_bound {P : ℚ → Prop} {c : Primitive I → ℚ} {x : I.Agent → ℚ}
    (hcost : ∀ p, P (c p)) (hleaf : ∀ j p, P (x j + c p)) (e : V5Trial.Expr I.Agent (Primitive I)) :
    P (e.eval c x) := by
  induction e with
  | leaf l => rcases l with ⟨p,j⟩; cases p <;> simp [V5Trial.Expr.eval, V5Trial.Leaf.eval, hcost, hleaf]
  | min a b ha hb =>
    by_cases h : a.eval c x ≤ b.eval c x
    · simpa [V5Trial.Expr.eval, min_eq_left h] using ha
    · simpa [V5Trial.Expr.eval, min_eq_right (le_of_not_ge h)] using hb
  | max a b ha hb =>
    by_cases h : a.eval c x ≤ b.eval c x
    · simpa [V5Trial.Expr.eval, max_eq_right h] using hb
    · simpa [V5Trial.Expr.eval, max_eq_left (le_of_not_ge h)] using ha

private theorem width_after_commit {L : Layout} {B : ℕ} {s u : Mem}
    (a : I.Agent) (hs : s.AllData (fun q => ratBits q ≤ B))
    (ng : s.index 50 = I.m) (nv : s.index 52 = L.scratch) (nm : s.index 54 = L.markBase I)
    (fr : V5RivalLevelsRAM.Frame s u) (hz : ratBits (0 : ℚ) ≤ B) (ho : ratBits (u.data 0) ≤ B)
    (out : ¬ L.temporary I (L.out a.val)) : (committed L a u).AllData (fun q => ratBits q ≤ B) := by
  intro q
  by_cases hq : q = L.out a.val
  · subst q; simpa [committed_data a _ out] using ho
  · by_cases hkeep : V5RivalLevelsRAM.Protected s q
    · rw [committed]
      by_cases hcut : Write.zero q ∈ scrubWrites L I
      · rw [scrub_at L I _ _ hcut]; exact hz
      · rw [writes_data_frame _ _ _ (fun w hw hd => by
            obtain ⟨j, rfl, _⟩ := scrub_form L I w hw
            cases Option.some.inj hd; exact hcut hw)]
        simpa [Memory.putData, Memory.putIndex, Function.update_of_ne hq, fr.1 _ hkeep] using hs q
    · unfold committed
      rw [scrub_at L I _ _ (scrub_covers ng nv nm hkeep)]
      exact hz


/-- The polynomial installer budget follows from a common input height bound. -/
theorem arithmetic_height {d : Input I} {t : ℚ} {c : Primitive I → ℚ} {x : I.Agent → ℚ}
    {H : ℕ} (rho : ∀ a, V5RamSize.Height H (d.rho a)) (parameter : V5RamSize.Height H t)
    (val : ∀ a g, V5RamSize.Height H (I.v a g))
    (cost : ∀ p, V5RamSize.Height H (c p)) (coord : ∀ j, V5RamSize.Height H (x j)) :
    Arithmetic (3 + 2*(H+H+1)) d t c x := by
  refine ⟨(show ratBits (0 : ℚ) = 3 by decide).le.trans (by omega), ?_, ?_, ?_, ?_⟩
  · intro p; exact ((cost p).mono (by omega : H ≤ H+H+1)).ratBits
  · intro a; exact (((rho a).mul parameter).mono (Nat.le_succ _)).ratBits
  · intro a j g; exact (((val a g).mul (val j g)).mono (Nat.le_succ _)).ratBits
  · intro j p; exact ((coord j).add (cost p)).ratBits

private def Invariant (L : Layout) (d : Input I) (t : ℚ) (c : Primitive I → ℚ)
    (x : I.Agent → ℚ) (B : ℕ) (m : Mem) (i : ℕ) (s : Mem) : Prop :=
  s.AllData (fun q => ratBits q ≤ B) ∧ s.index 80 = i ∧ s.index 82 = I.n ∧
  s.index 107 = m.index 82 ∧ (∀ q, L.external I q → s.data q = m.data q) ∧
  ∀ a : I.Agent, a.val < i → s.data (L.out a.val) = V5DecisionAlgorithm.row d t c x a

set_option maxHeartbeats 1000000 in
/-- All agents' exact strict rows are committed to the output vector in source order.
Every intermediate rational register fits `width B I`; resetting the native dirty
cells after each row keeps the bound independent of the number of agents. -/
theorem batch_correct {L : Layout} {pad : ℕ} {d : Input I} {t f : ℚ}
    {c : Primitive I → ℚ} {x : I.Agent → ℚ} {m : Mem} {B : ℕ}
    (pl : Placement L I pad) (dat : InputData L pad d t c x f m)
    (bound : Arithmetic B d t c x) (hm : m.AllData (fun q => ratBits q ≤ B))
    (sep : Separated f c x) {fac : V5Localize.Factors I} (hd : d.Matches fac) (ht : 0 ≤ t) :
    ∃ u, (fragment L I pad).Run (fun q => ratBits q ≤ width B I) m (count I) u ∧
      u.index 82 = m.index 82 ∧ (∀ q, L.external I q → u.data q = m.data q) ∧
      ∀ a : I.Agent, u.data (L.out a.val) = (V5DecisionAlgorithm.rowArray d t c x).get a := by
  let P := fun q : ℚ => ratBits q ≤ width B I
  let iv := Invariant L d t c x B m
  let boot := (m.putIndex 107 (m.index 82)).putIndex 82 I.n
  have hmW : m.AllData P := fun q => (hm q).trans (width_base B I)
  have hzero : P 0 := bound.zero.trans (width_base B I)
  have boot_exec : (Fragment.ofBlock (.straight [.addrCopy 107 82, .addrConst 82 I.n])).Run P m 2 boot := by
    have sav := Block.Eval.op_addrCopy (safe := Memory.AllData P) m 107 82 hmW hmW
    have hset := Block.Eval.op_addrConst (safe := Memory.AllData P) (m.putIndex 107 (m.index 82)) 82 I.n hmW hmW
    exact Fragment.Run.ofBlock (P := P) (sav.seq (hset.seq (Block.Eval.skip hset.safe_end)))
  have step (i : ℕ) (hi : i < I.n) (s : Mem) (hs : iv i s) :
      ∃ a b u, (setup L I pad).Run P s (setupCount I) a ∧
        (V5RivalLevelsRAM.fragment false true).Run P a (rowCount I) b ∧
        (commit L I).Run P b (commitCount I) u ∧ iv (i+1) (u.putIndex 80 (u.index 80+1)) := by
    obtain ⟨hb, hi80, hi82, hbackup, hdata, hout⟩ := hs
    let a : I.Agent := ⟨i, hi⟩
    let v := s.putIndex 106 (a.val+1)
    let w := applyWrites (setupWrites L pad a) v
    have ds := input_frame pl dat hdata
    have dv : InputData L pad d t c x f v := input_frame pl ds (fun _ _ => rfl)
    have sr := setup_run pl ds bound hb a hi80
    have hw := sr.safe_end
    obtain ⟨pkt, _, nv, nm⟩ := install pl dv a
    obtain ⟨u, ur, result, uf⟩ := row_run pl dv a sep hd ht hw
    have keepIndex (q : ℕ) (hq : q = 80 ∨ q = 82 ∨ q = 107) : u.index q = s.index q := by
      have hge : 26 ≤ q := by rcases hq with rfl|rfl|rfl <;> decide
      have hn : q ≠ 106 := by rcases hq with rfl|rfl|rfl <;> decide
      rw [uf.2 q (.inr hge)]
      change w.index q = s.index q
      unfold w
      rw [writes_index_frame _ _ _ (fun _ hx => setup_index_away L pad a pl hx hq)]
      simp [v, Memory.putIndex, Function.update_of_ne hn]
    have hr := commit_run (L := L) (P := P) a ((keepIndex 80 (.inl rfl)).trans hi80) ur.safe_end hzero
    have k80 := (committed_index (L := L) a 80 (u := u) (by decide)).trans ((keepIndex 80 (.inl rfl)).trans hi80)
    have k82 := (committed_index (L := L) a 82 (u := u) (by decide)).trans ((keepIndex 82 (.inr (.inl rfl))).trans hi82)
    have k107 := (committed_index (L := L) a 107 (u := u) (by decide)).trans ((keepIndex 107 (.inr (.inr rfl))).trans hbackup)
    have valueB : ratBits (u.data 0) ≤ B := by
      rw [result, V5DecisionAlgorithm.row_correct hd t ht]
      exact expr_bound (I := I) (c := c) (x := x) (P := fun q => ratBits q ≤ B) bound.costs bound.leaf _
    have endB := width_after_commit a hw pkt.goods nv nm uf bound.zero valueB (pl.output a)
    have stable (q : ℕ) (hq : ¬ L.temporary I q) : u.data q = s.data q :=
      (uf.1 q (scrub_if_dirty pkt.goods nv nm hq)).trans (setup_stable L pad a v q hq)
    refine ⟨w, u, committed L a u, widen sr (width_base B I), ur, hr,
      endB, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Memory.putIndex, k80]
    · simp [Memory.putIndex, k82]
    · simp [Memory.putIndex, k107]
    · intro q hq
      have hne : q ≠ L.out a.val := by
        intro e; apply hq.2; rw [e]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left a.isLt _⟩
      change (committed L a u).data q = m.data q
      rw [committed_data a q hq.1, ite_eq_right hne, stable q hq.1]
      exact hdata q hq
    · intro j hj
      change (committed L a u).data (L.out j.val) = _
      rw [committed_data a _ (pl.output j)]
      by_cases e : j = a
      · subst j; simpa using result
      · have hne : L.out j.val ≠ L.out a.val := fun eql => e (Fin.ext (Nat.add_left_cancel eql))
        rw [ite_eq_right hne, stable _ (pl.output j)]
        exact hout j (lt_of_le_of_ne (Nat.le_of_lt_succ hj) (fun hv => e (Fin.ext hv)))
  have init : iv 0 (boot.putIndex 80 0) := by
    refine ⟨hm, ?_, ?_, ?_, ?_, ?_⟩
    · simp [boot, Memory.putIndex]
    · simp [boot, Memory.putIndex]
    · simp [boot, Memory.putIndex]
    · intro q _; rfl
    · intro a ha; exact (Nat.not_lt_zero _ ha).elim
  obtain ⟨u, run, hu⟩ := V5RivalLevelsRAM.batch_correct false true (setup L I pad) (commit L I) P iv boot
    I.n (setupCount I) (rowCount I) (commitCount I) hmW init
    (fun _ _ h => ⟨fun q => (h.1 q).trans (width_base B I), h.2.1, h.2.2.1⟩) step
  obtain ⟨_, _, _, hbackup, hstable, hresult⟩ := hu
  let out := u.putIndex 82 (u.index 107)
  have restore := Fragment.Run.ofBlock (P := P) (Block.Eval.op_addrCopy (safe := Memory.AllData P) u 82 107
    run.safe_end run.safe_end)
  refine ⟨out, (boot_exec.seq (run.seq restore)).mono (by unfold count; omega), ?_, hstable, ?_⟩
  · simp [out, Memory.putIndex, hbackup]
  · intro a
    exact (hresult a a.isLt).trans (V5DecisionAlgorithm.rowArray_get d t c x a).symm

end EF1FPO.V5DecisionRowsRAM
