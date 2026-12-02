import FairDivision.Cake.Model
import RandomizedProportionalCake.Upper.ProbeDraw
import FairDivision.Cake.Probability.Repair
import FairDivision.Cake.Allocation.Rounding
import RandomizedProportionalCake.Upper.Thresholds

/-!
# One observed repair attempt

The two ranks are supplied separately. The first uses half-open deficit
bins; rank one selects the last positive cell. The second uses the verified
uniform rank draw from the unlisted pool. Only the single issued evaluation
reply can affect the update. A mass table appears only in projection and
agreement theorems, not in the query decision.
-/

set_option autoImplicit false
noncomputable section

namespace RandomizedProportionalCake.Upper.RepairStage

open FairDivision.Cake

open Rounding
open scoped BigOperators

abbrev Cells (b : ℕ) := Fin b
abbrev Lists (k b : ℕ) := Cells b → Finset (Agent k)

def total {b : ℕ} (d : Amounts b) : ℝ := ∑ j, d j

def crossing {b : ℕ} (d : Amounts b) (u : Point) : Finset (Cells b) :=
  Finset.univ.filter fun j => u.val*total d < prefixSum d (j.val+1)

def positives {b : ℕ} (d : Amounts b) : Finset (Cells b) :=
  Finset.univ.filter fun j => 0 < d j

def chooseCell {b : ℕ} (d : Amounts b) (u : Point) : Option (Cells b) :=
  if h : (crossing d u).Nonempty then some ((crossing d u).min' h)
  else if hp : (positives d).Nonempty then some ((positives d).max' hp) else none

private theorem prefix_le_total {b : ℕ} (d : Amounts b) (hn : ∀ j, 0 ≤ d j)
    {t : ℕ} (ht : t ≤ b) : prefixSum d t ≤ total d := by
  simpa only [prefixSum_total, total] using prefixSum_mono d hn ht

private theorem total_nonneg {b : ℕ} {d : Amounts b} (hn : ∀ j, 0 ≤ d j) : 0 ≤ total d :=
  Finset.sum_nonneg (fun j _ => hn j)

private theorem crossing_sound {b : ℕ} {d : Amounts b} (hn : ∀ j, 0 ≤ d j)
    {u : Point} (hc : (crossing d u).Nonempty) :
    let j := (crossing d u).min' hc
    prefixSum d j.val ≤ u.val*total d ∧ u.val*total d < prefixSum d (j.val+1) ∧ 0 < d j := by
  let j := (crossing d u).min' hc
  have hz := mul_nonneg u.2.1 (total_nonneg hn)
  have hhi : u.val*total d < prefixSum d (j.val+1) :=
    (Finset.mem_filter.mp (Finset.min'_mem _ hc)).2
  have hlo : prefixSum d j.val ≤ u.val*total d := by
    by_cases hzj : j.val = 0
    · rw [hzj, prefixSum_zero]
      exact hz
    · by_contra! ht
      let l : Fin b := ⟨j.val-1, by have := j.isLt; omega⟩
      have hl : l.val + 1 = j.val := by change j.val-1+1 = j.val; omega
      have hlm : l ∈ crossing d u := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, by rw [hl]; exact ht⟩
      have hle : j.val ≤ l.val := Finset.min'_le (crossing d u) l hlm
      omega
  refine ⟨hlo,hhi,?_⟩
  rw [prefixSum_succ d j.isLt] at hhi
  linarith

private theorem crossing_exists {b : ℕ} {d : Amounts b} {u : Point}
    (hu : u < 1) (hd : 0 < total d) : (crossing d u).Nonempty := by
  have hb : 0 < b := by
    by_contra! h
    have he : b = 0 := by omega
    subst b
    simp [total] at hd
  let j : Fin b := ⟨b-1, Nat.sub_lt hb (by decide)⟩
  have hj : j.val+1 = b := by change b-1+1 = b; omega
  refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  rw [hj, prefixSum_total]
  simpa [total] using mul_lt_mul_of_pos_right (show u.val < (1:ℝ) from hu) hd

private theorem no_cross_at_one {b : ℕ} {d : Amounts b} (hn : ∀ j, 0 ≤ d j) :
    ¬ (crossing d 1).Nonempty := by
  rintro ⟨j,hj⟩
  have hhi : (1:ℝ)*total d < prefixSum d (j.val+1) := (Finset.mem_filter.mp hj).2
  exact (not_lt_of_ge (prefix_le_total d hn j.isLt)) (by simpa using hhi)

theorem chooseCell_none_iff {b : ℕ} (d : Amounts b) (hn : ∀ j, 0 ≤ d j) (u : Point) :
    chooseCell d u = none ↔ total d = 0 := by
  constructor
  · intro hnone
    have hneg : ¬ (positives d).Nonempty := by
      intro hp
      unfold chooseCell at hnone
      split at hnone <;> contradiction
    apply Finset.sum_eq_zero
    intro j _
    exact le_antisymm (le_of_not_gt (fun hp => hneg ⟨j,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hp⟩⟩)) (hn j)
  · intro ht
    have hp : ¬ (positives d).Nonempty := by
      rintro ⟨j,hj⟩
      have hj' := (Finset.mem_filter.mp hj).2
      have hle : d j ≤ total d := Finset.single_le_sum (fun l _ => hn l) (Finset.mem_univ j)
      linarith
    have hc : ¬ (crossing d u).Nonempty := by
      intro h
      have hpos := (crossing_sound hn h).2.2
      exact hp ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpos⟩⟩
    simp [chooseCell,hc,hp]

/-- Exact bin specification for a bounded weighted choice. -/
theorem chooseCell_spec {b : ℕ} (d : Amounts b) (hn : ∀ j, 0 ≤ d j)
    (u : Point) {j : Cells b} (h : chooseCell d u = some j) :
    0 < d j ∧ (u < 1 → prefixSum d j.val ≤ u.val*total d ∧
      u.val*total d < prefixSum d (j.val+1)) ∧ (u = 1 → ∀ l, 0 < d l → l ≤ j) := by
  unfold chooseCell at h
  split at h
  · rename_i hc
    have he := Option.some.inj h
    subst j
    have ht := crossing_sound hn hc
    exact ⟨ht.2.2,fun _ => ⟨ht.1,ht.2.1⟩,fun hu => (no_cross_at_one hn (hu ▸ hc)).elim⟩
  · rename_i hc
    split at h
    · rename_i hp
      have he := Option.some.inj h
      subst j
      have hpos : 0 < d ((positives d).max' hp) :=
        (Finset.mem_filter.mp (Finset.max'_mem _ hp)).2
      have htot : 0 < total d := hpos.trans_le (Finset.single_le_sum
        (fun j _ => hn j) (Finset.mem_univ _))
      exact ⟨hpos,fun hu => (hc (crossing_exists hu htot)).elim,
        fun _ l hl => Finset.le_max' (positives d) l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩)⟩
    · contradiction

structure State (k b : ℕ) where
  lists : Lists k b
  reference : Cells b → ℝ
  mass : Cells b → Agent k → ℝ

def State.Valid {k b : ℕ} (S : State k b) : Prop :=
  (∀ j, (S.lists j).Nonempty) ∧ ∀ j l, j ≠ l → Disjoint (S.lists j) (S.lists l)

def score (kind : Kind) (v : ℝ) : ℝ := match kind with
  | .cake => v
  | .burntCake => -v

def worstSet {k b : ℕ} (kind : Kind) (S : State k b) (j : Cells b) : Finset (Agent k) := by
  classical
  exact (S.lists j).filter fun i => ∀ l ∈ S.lists j, score kind (S.mass j i) ≤ score kind (S.mass j l)

def worst {k b : ℕ} (kind : Kind) (S : State k b) (j : Cells b) : Option (Agent k) :=
  if h : (worstSet kind S j).Nonempty then some ((worstSet kind S j).max' h) else none

private theorem worst_nonempty {k b : ℕ} (kind : Kind) (S : State k b) (j : Cells b)
    (h : (S.lists j).Nonempty) : (worstSet kind S j).Nonempty := by
  classical
  let f (i : Agent k) := score kind (S.mass j i)
  let V := (S.lists j).image f
  have hV : V.Nonempty := h.image f
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (Finset.min'_mem V hV)
  refine ⟨i,Finset.mem_filter.mpr ⟨hi,?_⟩⟩
  intro l hl
  change f i ≤ f l
  rw [he]
  exact Finset.min'_le V _ (Finset.mem_image_of_mem f hl)

theorem worst_exists {k b : ℕ} (kind : Kind) (S : State k b) (j : Cells b)
    (h : (S.lists j).Nonempty) : ∃ i, worst kind S j = some i := by
  have hw := worst_nonempty kind S j h
  exact ⟨_,by simp only [worst, dite_eq_left hw]; rfl⟩

/-- The victim has minimum score, and is the largest index attaining it. -/
theorem worst_spec {k b : ℕ} {kind : Kind} {S : State k b} {j : Cells b} {i : Agent k}
    (h : worst kind S j = some i) :
    i ∈ S.lists j ∧ (∀ l ∈ S.lists j, score kind (S.mass j i) ≤ score kind (S.mass j l)) ∧
    ∀ l ∈ S.lists j, score kind (S.mass j l) = score kind (S.mass j i) → l ≤ i := by
  unfold worst at h
  split at h
  · rename_i hn
    have he := Option.some.inj h
    subst i
    have hm := Finset.mem_filter.mp (Finset.max'_mem _ hn)
    refine ⟨hm.1,hm.2,fun l hl heq => ?_⟩
    apply Finset.le_max'
    apply Finset.mem_filter.mpr
    exact ⟨hl,fun r hr => heq.le.trans (hm.2 r hr)⟩
  · contradiction

def worstValue {k b : ℕ} (kind : Kind) (S : State k b) (j : Cells b) : ℝ :=
  (worst kind S j).elim 0 (fun i => score kind (S.mass j i))

def deficit {k b : ℕ} (kind : Kind) (S : State k b) (j : Cells b) : ℝ :=
  max 0 (score kind (S.reference j) - worstValue kind S j)

def totalDeficit {k b : ℕ} (kind : Kind) (S : State k b) : ℝ := total (deficit kind S)

def listed {k b : ℕ} (S : State k b) : Finset (Agent k) := Finset.univ.biUnion S.lists

def unlisted {k b : ℕ} (S : State k b) : Finset (Agent k) := Finset.univ \ listed S

private theorem not_mem_list_of_unlisted {k b : ℕ} {S : State k b} {i : Agent k}
    (hi : i ∈ unlisted S) (j : Cells b) : i ∉ S.lists j := by
  intro hm
  exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hm⟩)

theorem unlisted_nonempty_of_card {k b : ℕ} (S : State k b) (hk : 0 < k)
    (hcap : ((listed S).card : ℝ) ≤ (k : ℝ)/20) : (unlisted S).Nonempty := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hh : ((listed S).card : ℝ) < (k : ℝ) := hcap.trans_lt (by linarith)
  have hnat : (listed S).card < k := by exact_mod_cast hh
  apply Finset.card_pos.mp
  unfold unlisted
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  omega

structure Offer (k b : ℕ) where
  cell : Cells b
  agent : Agent k

def chooseOffer {k b : ℕ} (kind : Kind) (S : State k b) (u v : Point) : Option (Offer k b) :=
  (chooseCell (deficit kind S) u).bind fun j =>
    if hp : (unlisted S).Nonempty then some ⟨j,UniformChoice.draw (unlisted S) hp v⟩ else none

theorem chooseOffer_none_iff {k b : ℕ} (kind : Kind) (S : State k b) (u v : Point)
    (hp : (unlisted S).Nonempty) : chooseOffer kind S u v = none ↔ totalDeficit kind S = 0 := by
  have hc := chooseCell_none_iff (deficit kind S) (fun _ => le_max_left _ _) u
  cases h : chooseCell (deficit kind S) u with
  | none => simpa [chooseOffer,h,hp,totalDeficit] using hc
  | some j => simpa [chooseOffer,h,hp,totalDeficit] using hc

theorem chooseOffer_spec {k b : ℕ} {kind : Kind} {S : State k b} {u v : Point} {o : Offer k b}
    (h : chooseOffer kind S u v = some o) :
    chooseCell (deficit kind S) u = some o.cell ∧ o.agent ∈ unlisted S := by
  cases hcell : chooseCell (deficit kind S) u with
  | none => simp [chooseOffer,hcell] at h
  | some j =>
    by_cases hp : (unlisted S).Nonempty
    · have he : (⟨j,UniformChoice.draw (unlisted S) hp v⟩ : Offer k b) = o := by
        simpa [chooseOffer,hcell,hp] using h
      subst o
      exact ⟨rfl, UniformChoice.draw_mem (unlisted S) hp v⟩
    · simp [chooseOffer,hcell,hp] at h

theorem chooseOffer_of_cell {k b : ℕ} (kind : Kind) (S : State k b) (u v : Point)
    (hp : (unlisted S).Nonempty) {j : Cells b} (hcell : chooseCell (deficit kind S) u = some j) :
    chooseOffer kind S u v = some ⟨j,UniformChoice.draw (unlisted S) hp v⟩ := by
  simp [chooseOffer,hcell,hp]

def evalFor {k b : ℕ} (x : Fin (b+1) → Point) (o : Offer k b) : EvalQuery k :=
  (o.agent,x o.cell.castSucc,x o.cell.succ)

def request {k b : ℕ} (kind : Kind) (S : State k b) (x : Fin (b+1) → Point)
    (u v : Point) : Option (EvalQuery k) := (chooseOffer kind S u v).map (evalFor x)

theorem request_legal {k b : ℕ} (kind : Kind) (S : State k b) (x : Fin (b+1) → Point)
    (hx : Monotone x) (u v : Point) {q : EvalQuery k} (h : request kind S x u v = some q) :
    q.2.1 ≤ q.2.2 := by
  obtain ⟨o,_,he⟩ := Option.map_eq_some_iff.mp h
  rw [← he]
  apply hx
  change o.cell.val ≤ o.cell.val+1
  omega

def replace {k b : ℕ} (S : State k b) (o : Offer k b) (old : Agent k) (reply : ℝ) : State k b :=
  { lists := Function.update S.lists o.cell (insert o.agent ((S.lists o.cell).erase old))
    reference := S.reference
    mass := Function.update S.mass o.cell (Function.update (S.mass o.cell) o.agent reply) }

def victim {k b : ℕ} (kind : Kind) (S : State k b) (o : Offer k b) (reply : ℝ) : Option (Agent k) :=
  (worst kind S o.cell).bind fun old =>
    if o.agent ∈ unlisted S ∧ score kind (S.mass o.cell old) < score kind reply then some old
    else none

def finish {k b : ℕ} (kind : Kind) (S : State k b) (o : Offer k b) (reply : ℝ) : State k b :=
  (victim kind S o reply).elim S (fun old => replace S o old reply)

structure Attempt (k b : ℕ) where
  next : State k b
  observed : Option (EvalQuery k × ℝ)

/-- Issue at most one query; the only new numeric input is its recorded reply. -/
def attempt {k b : ℕ} (kind : Kind) (S : State k b) (x : Fin (b+1) → Point)
    (u v : Point) (eval : EvalQuery k → ℝ) : Attempt k b :=
  match chooseOffer kind S u v with
  | none => ⟨S,none⟩
  | some o =>
    let q := evalFor x o
    let reply := eval q
    ⟨finish kind S o reply,some (q,reply)⟩

theorem attempt_skip {k b : ℕ} (kind : Kind) (S : State k b) (x : Fin (b+1) → Point)
    (u v : Point) (eval : EvalQuery k → ℝ) (hp : (unlisted S).Nonempty)
    (hzero : totalDeficit kind S = 0) : attempt kind S x u v eval = ⟨S,none⟩ := by
  simp [attempt,(chooseOffer_none_iff kind S u v hp).2 hzero]

theorem attempt_congr_reply {k b : ℕ} (kind : Kind) (S : State k b) (x : Fin (b+1) → Point)
    (u v : Point) (f g : EvalQuery k → ℝ)
    (h : ∀ q, request kind S x u v = some q → f q = g q) :
    attempt kind S x u v f = attempt kind S x u v g := by
  cases hc : chooseOffer kind S u v with
  | none => simp [attempt,hc]
  | some o =>
    have hr := h (evalFor x o) (by simp [request,hc])
    simp [attempt,hc,hr]

theorem victim_spec {k b : ℕ} {kind : Kind} {S : State k b} {o : Offer k b} {reply : ℝ}
    {old : Agent k} (h : victim kind S o reply = some old) :
    worst kind S o.cell = some old ∧ o.agent ∈ unlisted S ∧
      score kind (S.mass o.cell old) < score kind reply := by
  obtain ⟨i,hi,he⟩ := Option.bind_eq_some_iff.mp h
  by_cases hh : o.agent ∈ unlisted S ∧ score kind (S.mass o.cell i) < score kind reply
  · have heq : i = old := Option.some.inj (by simpa only [ite_eq_left hh] using he)
    subst i
    exact ⟨hi,hh⟩
  · simp [hh] at he

theorem victim_of_better {k b : ℕ} {kind : Kind} {S : State k b} {o : Offer k b}
    {reply : ℝ} {old : Agent k} (hw : worst kind S o.cell = some old)
    (hf : o.agent ∈ unlisted S) (hb : score kind (S.mass o.cell old) < score kind reply) :
    victim kind S o reply = some old := by simp [victim,hw,hf,hb]

def project {k b : ℕ} (M : Thresholds.MassTable k b) (L : Lists k b) (r : Agent k) : State k b :=
  ⟨L,M.mass r,fun j i => if i ∈ L j then M.mass i j else 0⟩

/-- Hidden entries do not affect the observed state presented to this attempt. -/
theorem project_congr {k b : ℕ} (M N : Thresholds.MassTable k b) (L : Lists k b) (r : Agent k)
    (hr : ∀ j, M.mass r j = N.mass r j)
    (hL : ∀ j i, i ∈ L j → M.mass i j = N.mass i j) : project M L r = project N L r := by
  have href : M.mass r = N.mass r := funext hr
  have hm : (fun j i => if i ∈ L j then M.mass i j else 0) =
      (fun j i => if i ∈ L j then N.mass i j else 0) := by
    funext j i
    by_cases hi : i ∈ L j <;> simp [hi,hL]
  unfold project
  rw [href,hm]

@[simp] theorem replace_lists_at {k b : ℕ} (S : State k b) (o : Offer k b)
    (old : Agent k) (reply : ℝ) :
    (replace S o old reply).lists o.cell = insert o.agent ((S.lists o.cell).erase old) := by
  simp [replace]

private theorem replace_disjoint_off {k b : ℕ} {S : State k b} (hv : S.Valid)
    {o : Offer k b} (hf : o.agent ∈ unlisted S) (old : Agent k) (reply : ℝ)
    (j : Cells b) (hj : o.cell ≠ j) :
    Disjoint ((replace S o old reply).lists o.cell) ((replace S o old reply).lists j) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj'
  rw [replace_lists_at] at hi
  have hmem : i ∈ S.lists j := by simpa [replace,hj.symm] using hj'
  rcases Finset.mem_insert.mp hi with he | he
  · subst i
    exact not_mem_list_of_unlisted hf j hmem
  · exact Finset.disjoint_left.mp (hv.2 o.cell j hj) (Finset.mem_erase.mp he).2 hmem

theorem replace_valid {k b : ℕ} {S : State k b} (h : S.Valid) {o : Offer k b}
    (hf : o.agent ∈ unlisted S) (old : Agent k) (reply : ℝ) : (replace S o old reply).Valid := by
  constructor
  · intro j
    by_cases hj : j = o.cell
    · subst j
      exact ⟨o.agent,by simp⟩
    · simpa [replace,hj] using h.1 j
  · intro j l hn
    by_cases hj : j = o.cell
    · subst j
      exact replace_disjoint_off h hf old reply l hn
    · by_cases hl : l = o.cell
      · subst l
        exact (replace_disjoint_off h hf old reply j (Ne.symm hj)).symm
      · simpa [replace,hj,hl] using h.2 j l hn

theorem replace_card {k b : ℕ} {S : State k b} {o : Offer k b} {old : Agent k}
    (ho : old ∈ S.lists o.cell) (hf : o.agent ∈ unlisted S) (reply : ℝ) (j : Cells b) :
    ((replace S o old reply).lists j).card = (S.lists j).card := by
  by_cases hj : j = o.cell
  · subst j
    rw [replace_lists_at, Finset.card_insert_of_notMem, Finset.card_erase_add_one ho]
    intro hi
    exact not_mem_list_of_unlisted hf o.cell (Finset.mem_erase.mp hi).2
  · simp [replace,hj]

private theorem replace_deficit_off {k b : ℕ} (kind : Kind) (S : State k b) (o : Offer k b)
    (old : Agent k) (reply : ℝ) (j : Cells b) (hj : j ≠ o.cell) :
    deficit kind (replace S o old reply) j = deficit kind S j := by
  have he : worstSet kind (replace S o old reply) j = worstSet kind S j := by
    simp [worstSet,replace,hj]
  have hw : worst kind (replace S o old reply) j = worst kind S j := by
    unfold worst
    rw [he]
  simp only [deficit,worstValue,hw]
  simp [replace,hj]

private theorem replace_deficit_at {k b : ℕ} {kind : Kind} {S : State k b} {o : Offer k b}
    {old : Agent k} {reply : ℝ} (h : S.Valid) (hf : o.agent ∈ unlisted S)
    (ho : worst kind S o.cell = some old)
    (hb : score kind (S.mass o.cell old) < score kind reply) :
    deficit kind (replace S o old reply) o.cell ≤ deficit kind S o.cell := by
  let T := replace S o old reply
  have hv := replace_valid h hf old reply
  obtain ⟨i,hi⟩ := worst_exists kind T o.cell (hv.1 _)
  have hm := (worst_spec hi).1
  change i ∈ (replace S o old reply).lists o.cell at hm
  rw [replace_lists_at] at hm
  have hscore : score kind (S.mass o.cell old) ≤ score kind (T.mass o.cell i) := by
    rcases Finset.mem_insert.mp hm with he | he
    · subst i
      simpa [T,replace] using hb.le
    · obtain ⟨_,him⟩ := Finset.mem_erase.mp he
      have hn : i ≠ o.agent := fun heq => not_mem_list_of_unlisted hf o.cell (heq ▸ him)
      simpa [T,replace,hn] using (worst_spec ho).2.1 i him
  have hw : worstValue kind S o.cell ≤ worstValue kind T o.cell := by
    simpa only [worstValue,ho,hi,Option.elim_some] using hscore
  exact max_le_max_left 0 (sub_le_sub_left hw _)

def belowCell {k b : ℕ} (kind : Kind) (S : State k b) (θ : Cells b → ℝ) (j : Cells b) :
    Finset (Agent k) := (S.lists j).filter fun i => score kind (S.mass j i) < score kind (θ j)

def belowCount {k b : ℕ} (kind : Kind) (S : State k b) (θ : Cells b → ℝ) : ℕ :=
  ∑ j, (belowCell kind S θ j).card

private theorem replace_below_at {k b : ℕ} (kind : Kind) (S : State k b) (θ : Cells b → ℝ)
    (o : Offer k b) (old : Agent k) (reply : ℝ) (hf : o.agent ∈ unlisted S) :
    belowCell kind (replace S o old reply) θ o.cell =
      if score kind reply < score kind (θ o.cell) then
        insert o.agent ((belowCell kind S θ o.cell).erase old)
      else (belowCell kind S θ o.cell).erase old := by
  ext i
  by_cases hi : i = o.agent
  · subst i
    have hm := not_mem_list_of_unlisted hf o.cell
    by_cases hh : score kind reply < score kind (θ o.cell) <;>
      simp [belowCell,replace,hm,hh]
  · by_cases hh : score kind reply < score kind (θ o.cell) <;>
      simp [belowCell,replace,hi,hh,and_assoc]

private theorem below_card_replaced {k b : ℕ} {kind : Kind} {S : State k b} {θ : Cells b → ℝ}
    {o : Offer k b} {old : Agent k} {reply : ℝ} (hm : old ∈ S.lists o.cell)
    (hf : o.agent ∈ unlisted S) (hb : score kind (S.mass o.cell old) < score kind reply) :
    (belowCell kind (replace S o old reply) θ o.cell).card ≤ (belowCell kind S θ o.cell).card ∧
    (score kind (S.mass o.cell old) < score kind (θ o.cell) →
      score kind (θ o.cell) ≤ score kind reply →
      (belowCell kind (replace S o old reply) θ o.cell).card < (belowCell kind S θ o.cell).card) := by
  rw [replace_below_at kind S θ o old reply hf]
  by_cases hnew : score kind reply < score kind (θ o.cell)
  · rw [ite_eq_left hnew]
    have hOld : old ∈ belowCell kind S θ o.cell := Finset.mem_filter.mpr ⟨hm,hb.trans hnew⟩
    have hFresh : o.agent ∉ (belowCell kind S θ o.cell).erase old := by
      intro hi
      exact not_mem_list_of_unlisted hf o.cell (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).1
    rw [Finset.card_insert_of_notMem hFresh,Finset.card_erase_add_one hOld]
    exact ⟨le_rfl,fun _ hle => (not_lt_of_ge hle hnew).elim⟩
  · rw [ite_eq_right hnew]
    refine ⟨Finset.card_le_card (Finset.erase_subset _ _),fun hlt _ => ?_⟩
    have hOld : old ∈ belowCell kind S θ o.cell := Finset.mem_filter.mpr ⟨hm,hlt⟩
    have hc := Finset.card_erase_add_one hOld
    omega

/-- Deterministic progress for a single genuine replacement. -/
theorem replacement_progress {k b : ℕ} {kind : Kind} {S : State k b} {θ : Cells b → ℝ}
    {o : Offer k b} {old : Agent k} {reply : ℝ} (hv : S.Valid)
    (ho : worst kind S o.cell = some old) (hf : o.agent ∈ unlisted S)
    (hb : score kind (S.mass o.cell old) < score kind reply) :
    let T := replace S o old reply
    totalDeficit kind T ≤ totalDeficit kind S ∧ belowCount kind T θ ≤ belowCount kind S θ ∧
    (score kind (S.mass o.cell old) < score kind (θ o.cell) →
      score kind (θ o.cell) ≤ score kind reply → belowCount kind T θ < belowCount kind S θ) := by
  let T := replace S o old reply
  have hc := below_card_replaced (θ := θ) (worst_spec ho).1 hf hb
  have hcOff (j : Cells b) (hj : j ≠ o.cell) : belowCell kind T θ j = belowCell kind S θ j := by
    simp [belowCell,T,replace,hj]
  have hcAll (j : Cells b) : (belowCell kind T θ j).card ≤ (belowCell kind S θ j).card := by
    by_cases hj : j = o.cell
    · subst j
      exact hc.1
    · rw [hcOff j hj]
  refine ⟨?_, Finset.sum_le_sum (fun j _ => hcAll j), ?_⟩
  · unfold totalDeficit total
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j = o.cell
    · subst j
      exact replace_deficit_at hv hf ho hb
    · exact (replace_deficit_off kind S o old reply j hj).le
  · intro hlo hhi
    exact Finset.sum_lt_sum (fun j _ => hcAll j) ⟨o.cell,Finset.mem_univ _,hc.2 hlo hhi⟩

def GoodOffer {k b : ℕ} (kind : Kind) (S : State k b) (θ : Cells b → ℝ)
    (o : Offer k b) (reply : ℝ) : Prop :=
  o.agent ∈ unlisted S ∧ worstValue kind S o.cell < score kind (θ o.cell) ∧
    score kind (θ o.cell) ≤ score kind reply

/-- Covers rejected and accepted offers; an offer meeting the threshold in a
cell whose worst member is below threshold spends at least one unit. -/
theorem finish_progress {k b : ℕ} (kind : Kind) (S : State k b) (θ : Cells b → ℝ)
    (o : Offer k b) (reply : ℝ) (hv : S.Valid) :
    let T := finish kind S o reply
    T.Valid ∧ (∀ j, (T.lists j).card = (S.lists j).card) ∧
      totalDeficit kind T ≤ totalDeficit kind S ∧ belowCount kind T θ ≤ belowCount kind S θ ∧
      (GoodOffer kind S θ o reply → belowCount kind T θ < belowCount kind S θ) := by
  cases hV : victim kind S o reply with
  | none =>
    have hng : ¬ GoodOffer kind S θ o reply := by
      rintro ⟨hf,hlo,hhi⟩
      obtain ⟨old,ho⟩ := worst_exists kind S o.cell (hv.1 _)
      rw [worstValue,ho,Option.elim_some] at hlo
      have he := victim_of_better ho hf (hlo.trans_le hhi)
      rw [hV] at he
      contradiction
    simp [finish,hV,hv,hng]
  | some old =>
    obtain ⟨ho,hf,hb⟩ := victim_spec hV
    have hprog := replacement_progress (θ := θ) hv ho hf hb
    simp only [finish,hV,Option.elim_some]
    refine ⟨replace_valid hv hf old reply,replace_card (worst_spec ho).1 hf reply,
      hprog.1,hprog.2.1,?_⟩
    rintro ⟨_,hlo,hhi⟩
    rw [worstValue,ho,Option.elim_some] at hlo
    exact hprog.2.2 hlo hhi

/-- Thus a bounded attempt has the same invariants, and its event is exactly
its one requested evaluation (if any). -/
theorem attempt_progress {k b : ℕ} (kind : Kind) (S : State k b) (θ : Cells b → ℝ)
    (grid : Fin (b+1) → Point) (u v : Point) (eval : EvalQuery k → ℝ) (hv : S.Valid) :
    let A := attempt kind S grid u v eval
    A.observed.map Prod.fst = request kind S grid u v ∧
      A.next.Valid ∧ (∀ j, (A.next.lists j).card = (S.lists j).card) ∧
      totalDeficit kind A.next ≤ totalDeficit kind S ∧ belowCount kind A.next θ ≤ belowCount kind S θ ∧
      (∀ o, chooseOffer kind S u v = some o → GoodOffer kind S θ o (eval (evalFor grid o)) →
        belowCount kind A.next θ < belowCount kind S θ) := by
  cases hc : chooseOffer kind S u v with
  | none => simp [attempt,request,hc,hv]
  | some o =>
    have hh := finish_progress kind S θ o (eval (evalFor grid o)) hv
    simp only [attempt,request,hc,Option.map_some, true_and]
    refine ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,?_⟩
    intro o' ho hg
    have he : o = o' := Option.some.inj ho
    subst o'
    exact hh.2.2.2.2 hg

def Agrees {k b : ℕ} (S : State k b) (M : Thresholds.MassTable k b) (r : Agent k) : Prop :=
  (∀ j, S.reference j = M.mass r j) ∧
    ∀ j i, i ∈ S.lists j → S.mass j i = M.mass i j

theorem project_agrees {k b : ℕ} (M : Thresholds.MassTable k b) (L : Lists k b) (r : Agent k) :
    Agrees (project M L r) M r := by
  refine ⟨fun _ => rfl,?_⟩
  intro j i hi
  exact ite_eq_left hi

/-- Truthful evaluation preserves the ghost table's agreement with the
observed list. No other unqueried value is copied from the table. -/
theorem finish_agrees {k b : ℕ} (kind : Kind) {S : State k b} {M : Thresholds.MassTable k b}
    {r : Agent k} (h : Agrees S M r) (o : Offer k b) (reply : ℝ)
    (hr : reply = M.mass o.agent o.cell) : Agrees (finish kind S o reply) M r := by
  cases he : victim kind S o reply with
  | none => simpa [finish,he] using h
  | some old =>
    simp only [finish,he,Option.elim_some]
    refine ⟨h.1,?_⟩
    intro j i hm
    by_cases hj : j = o.cell
    · subst j
      rw [replace_lists_at] at hm
      rcases Finset.mem_insert.mp hm with hnew | hkeep
      · subst i
        simpa [replace] using hr
      · have hi := (Finset.mem_erase.mp hkeep).2
        have hf := (victim_spec he).2.1
        have hne : i ≠ o.agent := fun eq => not_mem_list_of_unlisted hf o.cell (eq ▸ hi)
        simpa [replace,hne] using h.2 o.cell i hi
    · have hi : i ∈ S.lists j := by simpa [replace,hj] using hm
      simpa [replace,hj] using h.2 j i hi

/-- Two full tables with identical observed values and identical answer to
the issued evaluation yield the same one-step observable outcome. -/
theorem attempt_project_congr {k b : ℕ} (kind : Kind) (M N : Thresholds.MassTable k b)
    (L : Lists k b) (r : Agent k) (grid : Fin (b+1) → Point) (u v : Point)
    (f g : EvalQuery k → ℝ) (hr : ∀ j, M.mass r j = N.mass r j)
    (hL : ∀ j i, i ∈ L j → M.mass i j = N.mass i j)
    (he : ∀ q, request kind (project M L r) grid u v = some q → f q = g q) :
    attempt kind (project M L r) grid u v f = attempt kind (project N L r) grid u v g := by
  rw [← project_congr M N L r hr hL]
  exact attempt_congr_reply kind (project M L r) grid u v f g he

/-- The deterministic good-offer event lands in `Repair`'s strict counted
progress event whenever the supplied states are connected by this attempt. -/
theorem good_offer_in_progress {Ω : Type*} {k b : ℕ} (kind : Kind) (θ : Cells b → ℝ)
    (states : ℕ → Ω → State k b) (bad : ℕ → Set Ω) (t : ℕ) (ω : Ω) (hb : ω ∈ bad t)
    (hv : (states t ω).Valid) (o : Offer k b) (reply : ℝ)
    (hnext : states (t+1) ω = finish kind (states t ω) o reply)
    (hg : GoodOffer kind (states t ω) θ o reply) :
    ω ∈ Repair.progress bad (fun j z => belowCount kind (states j z) θ) t := by
  refine ⟨hb,?_⟩
  change belowCount kind (states (t+1) ω) θ < belowCount kind (states t ω) θ
  rw [hnext]
  exact (finish_progress kind (states t ω) θ o reply hv).2.2.2.2 hg

end RandomizedProportionalCake.Upper.RepairStage
