import SantaClaus.Algorithm.TrailBalance

/-! A prescribed-cardinality augmentation as a perfect matching. Surplus
positions can absorb only previously unused goods or uncovered agents. -/
noncomputable section
namespace SantaClaus.Augment
open ExchangeTree
open scoped Classical

def Owners {I : Inst} (M : Alloc I) : Finset (Fin I.n) :=
  Finset.univ.filter fun i => ∃ g, M g = some i

theorem mem {I : Inst} (M : Alloc I) (i : Fin I.n) :
    i ∈ Owners M ↔ ∃ g, M g = some i := by
  simp [Owners]

def Free (s : ExchangeInput) (Y : List (TrailSC s)) : Prop :=
  initialSC s Y ∧ ∀ t ∈ Y, bigTrail s t.1 t.2 none

structure Success (s : ExchangeInput) (A : Alloc s.I) : Prop where
  keep : Owners s.M ⊆ Owners A
  starts : Owners A ⊆ Owners s.M ∪ s.R
  goods : ∀ g, s.M g ≠ none → A g ≠ none
  count : (Owners s.M).card + (s.R.card + 1) / 2 = (Owners A).card
  big : ∀ i g, A g = some i → 1 / (lossSC s.I.n s.h : ℚ) ≤ s.I.v i g
  single : ∀ i g g', A g = some i → A g' = some i → g = g'

variable {s : ExchangeInput} {Y : List (TrailSC s)}

def moves (s : ExchangeInput) : List (TrailSC s) → Agent s → Good s → ℚ
  | [], _, _ => 0
  | t :: ys, i, g => trailShares s t.1 t.2 i g + moves s ys i g

def entry (s : ExchangeInput) (Y : List (TrailSC s)) (i : Agent s) (g : Good s) : ℚ :=
  moves s Y i g + if s.M g = some i ∧ g ∉ Y.flatMap Prod.snd then 1 else 0

theorem columns (hn : (Y.flatMap Prod.snd).Nodup) (g : Good s) :
    ∑ i, moves s Y i g = if g ∈ Y.flatMap Prod.snd then 1 else 0 := by
  induction Y with
  | nil => simp [moves]
  | cons t ys ih =>
    rw [List.flatMap_cons] at hn
    simp only [moves,Finset.sum_add_distrib,trailShares_column _ hn.of_append_left,
      ih hn.of_append_right,List.flatMap_cons,List.mem_append]
    by_cases hg : g ∈ t.2
    · simp [hg,List.disjoint_left.mp hn.disjoint hg]
    · simp [hg]

theorem rows (ha : (Y.map Prod.fst).Nodup) (hn : (Y.flatMap Prod.snd).Nodup)
    (hb : ∀ t ∈ Y, bigTrail s t.1 t.2 none) (i : Agent s) :
    ∑ g, moves s Y i g = (if i ∈ Y.map Prod.fst then 1 else 0) +
      trailVisits s (Y.flatMap Prod.snd) (some i) := by
  induction Y with
  | nil => simp [moves,trailVisits]
  | cons t ys ih =>
    rw [List.flatMap_cons] at hn
    rw [List.map_cons] at ha
    have hr := (hb t (by simp)).routed.balance hn.of_append_left i
    simp only [reduceCtorEq,ite_false,add_zero] at hr
    have ht := ih (List.nodup_cons.mp ha).2 hn.of_append_right
      (fun u hu => hb u (List.mem_cons_of_mem _ hu))
    have hv : trailVisits s (t.2 ++ ys.flatMap Prod.snd) (some i) =
        trailVisits s t.2 (some i) + trailVisits s (ys.flatMap Prod.snd) (some i) := by
      rw [trailVisits,trailVisits,trailVisits,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hg : g ∈ t.2
      · simp [hg,List.disjoint_left.mp hn.disjoint hg]
      · simp [hg]
    have he : (if i ∈ t.1 :: ys.map Prod.fst then (1 : ℚ) else 0) =
        (if t.1 = i then 1 else 0) + (if i ∈ ys.map Prod.fst then 1 else 0) := by
      by_cases hi : t.1 = i
      · subst i
        simp [ha.notMem]
      · simp [hi,Ne.symm hi]
    simp only [moves,Finset.sum_add_distrib,hr,ht,List.flatMap_cons,List.map_cons,hv,he]
    ring

theorem separate (h : Free s Y) {i : Agent s} (hi : i ∈ Y.map Prod.fst) :
    i ∈ s.R ∧ i ∉ Owners s.M := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
  have hr := h.1.2.2.2 t ht
  exact ⟨hr,fun ho => by
    obtain ⟨g,hg⟩ := (mem _ _).mp ho
    exact s.unmatched _ hr g hg⟩

theorem entry_rows (h : Free s Y) (i : Agent s) :
    ∑ g, entry s Y i g =
      if i ∈ Owners s.M ∪ (Y.map Prod.fst).toFinset then 1 else 0 := by
  have hm : (∑ g : Good s, if s.M g = some i then (1 : ℚ) else 0) =
      if i ∈ Owners s.M then 1 else 0 := by
    by_cases hi : i ∈ Owners s.M
    · obtain ⟨g,hg⟩ := (mem _ _).mp hi
      rw [Finset.sum_eq_single g,ite_eq_left hg,ite_eq_left hi]
      · intro k _ hk
        exact ite_eq_right fun he => hk (s.single i k g he hg)
      · simp
    · rw [ite_eq_right hi]
      exact Finset.sum_eq_zero fun g _ => ite_eq_right fun he => hi ((mem _ _).mpr ⟨g,he⟩)
  simp only [entry,Finset.sum_add_distrib,rows h.1.2.1 h.1.2.2.1 h.2]
  rw [add_assoc,trailVisits,← Finset.sum_add_distrib]
  have hv : ∀ g : Good s,
      (if s.M g = some i then (if g ∈ Y.flatMap Prod.snd then (1 : ℚ) else 0) else 0) +
      (if s.M g = some i ∧ g ∉ Y.flatMap Prod.snd then 1 else 0) =
      (if s.M g = some i then 1 else 0) := by
    intro g
    by_cases hg : g ∈ Y.flatMap Prod.snd <;> simp [hg]
  simp only [hv,hm,Finset.mem_union,List.mem_toFinset]
  by_cases hi : i ∈ Y.map Prod.fst
  · simp [hi,(separate h hi).2]
  · simp [hi]

theorem entry_cols (h : Free s Y) (g : Good s) :
    ∑ i, entry s Y i g =
      if g ∈ Y.flatMap Prod.snd ∨ s.M g ≠ none then 1 else 0 := by
  simp only [entry,Finset.sum_add_distrib,columns h.1.2.2.1]
  by_cases hg : g ∈ Y.flatMap Prod.snd
  · simp [hg]
  · cases hm : s.M g <;> simp [hg]

theorem entry_values (h : Free s Y) (i : Agent s) (g : Good s) :
    entry s Y i g = 0 ∨ 1 ≤ entry s Y i g ∧ 1 / loss s ≤ s.I.v i g := by
  have hx (a : Agent s) (xs : List (Good s)) :
      trailShares s a xs i g = 0 ∨ 1 ≤ trailShares s a xs i g := by
    induction xs generalizing a with
    | nil => exact Or.inl rfl
    | cons k xs ih =>
      rw [trailShares]
      split
      · exact Or.inr (le_add_of_nonneg_right (trailShares_nonneg _ _ _ _))
      · rw [zero_add]
        exact ih _
  have hy (Z : List (TrailSC s)) (hb : ∀ t ∈ Z, bigTrail s t.1 t.2 none) :
      moves s Z i g = 0 ∨ 1 ≤ moves s Z i g ∧ 1 / loss s ≤ s.I.v i g := by
    induction Z with
    | nil => exact Or.inl rfl
    | cons t zs ih =>
      have ht := ih fun u hu => hb u (List.mem_cons_of_mem _ hu)
      rw [moves]
      rcases hx t.1 t.2 with he|he
      · rwa [he,zero_add]
      have hv := (hb t (by simp)).big (lt_of_lt_of_le zero_lt_one he)
      exact Or.inr ⟨le_add_of_le_of_nonneg he
        (ht.elim (fun hz => hz.ge) fun hz => zero_le_one.trans hz.1), hv⟩
  rw [entry]
  rcases hy Y h.2 with he|⟨hl,hv⟩
  · rw [he,zero_add]
    split
    · next hm => exact Or.inr ⟨le_rfl,s.big _ _ hm.1⟩
    · exact Or.inl rfl
  · exact Or.inr ⟨le_add_of_le_of_nonneg hl (by split <;> norm_num),hv⟩

theorem unique {β : Type} [Fintype β] (v : β → ℚ) (hv : ∀ j, v j = 0 ∨ 1 ≤ v j)
    (hb : ∑ j, v j ≤ 1) {i j : β} (hi : 0 < v i) (hj : 0 < v j) : i = j := by
  by_contra h
  have ht := Finset.sum_le_sum_of_subset_of_nonneg (f := v)
    (Finset.subset_univ ({i,j} : Finset β)) fun k _ _ =>
      (hv k).elim (fun he => he.ge) (fun hl => zero_le_one.trans hl)
  rw [Finset.sum_pair h] at ht
  have hl := (hv i).resolve_left hi.ne'
  linarith

theorem witness (h : Free s Y) : ∃ A, Success s A := by
  have val (i : Agent s) (g : Good s) : entry s Y i g = 0 ∨ 1 ≤ entry s Y i g :=
    (entry_values h i g).imp_right And.left
  have nonneg (i : Agent s) (g : Good s) : 0 ≤ entry s Y i g :=
    (val i g).elim (fun he => he.ge) (fun hl => zero_le_one.trans hl)
  let A : Alloc s.I := fun g =>
    if hx : ∃ i, 0 < entry s Y i g then some hx.choose else none
  have iffA (i : Agent s) (g : Good s) : A g = some i ↔ 0 < entry s Y i g := by
    unfold A
    split
    · next hx =>
      rw [Option.some.injEq]
      exact ⟨fun he => he ▸ hx.choose_spec, fun hi => unique (fun j => entry s Y j g)
        (fun j => val j g) (by rw [entry_cols h]; split <;> norm_num) hx.choose_spec hi⟩
    · next hx => exact ⟨by simp,fun hi => (hx ⟨i,hi⟩).elim⟩
  have eq : Owners A = Owners s.M ∪ (Y.map Prod.fst).toFinset := by
    ext i
    rw [mem]
    simp only [iffA]
    have hh := Finset.sum_pos_iff_of_nonneg (s := Finset.univ) (f := entry s Y i)
      (fun g _ => nonneg i g)
    rw [entry_rows h] at hh
    simp only [Finset.mem_univ,true_and] at hh
    rw [← hh]
    by_cases hi : i ∈ Owners s.M ∪ (Y.map Prod.fst).toFinset
    · rw [ite_eq_left hi]
      exact iff_of_true zero_lt_one hi
    · rw [ite_eq_right hi]
      exact iff_of_false (lt_irrefl _) hi
  refine ⟨A,?_,?_,?_,?_,?_,?_⟩
  · rw [eq]
    exact Finset.subset_union_left
  · rw [eq]
    exact Finset.union_subset_union_right fun i hi => (separate h (List.mem_toFinset.mp hi)).1
  · intro g hg
    have hp : 0 < ∑ i, entry s Y i g := by
      rw [entry_cols h,ite_eq_left (Or.inr hg)]
      exact zero_lt_one
    obtain ⟨i,_,hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => nonneg j g)).mp hp
    rw [(iffA _ _).mpr hi]
    simp
  · have hd : Disjoint (Owners s.M) (Y.map Prod.fst).toFinset :=
      Finset.disjoint_left.mpr fun i hi hu => (separate h (List.mem_toFinset.mp hu)).2 hi
    rw [eq,Finset.card_union_of_disjoint hd,List.toFinset_card_of_nodup h.1.2.1,
      List.length_map,h.1.1]
  · intro i g hg
    exact ((entry_values h i g).resolve_left ((iffA _ _).mp hg).ne').2
  · intro i g k hg hk
    exact unique (entry s Y i) (val i) (by rw [entry_rows h]; split <;> norm_num)
      ((iffA _ _).mp hg) ((iffA _ _).mp hk)

def target (s : ExchangeInput) := (Owners s.M).card + (s.R.card + 1) / 2
def width (s : ExchangeInput) := s.I.m + (s.I.n - target s)

def edge (s : ExchangeInput) (u v : ℕ) : Prop :=
  (∃ g : Good s, u = g.val ∧
    ((∃ i : Agent s, v = i.val ∧ i ∈ Owners s.M ∪ s.R ∧ 1 / loss s ≤ s.I.v i g) ∨
      (s.I.n ≤ v ∧ s.M g = none))) ∨
  (s.I.m ≤ u ∧ ∃ i : Agent s, v = i.val ∧ i ∉ Owners s.M)

def matrix (s : ExchangeInput) (u v : Fin (width s)) : ℚ :=
  if edge s u.val v.val then 1 else 0

def accept (s : ExchangeInput) (f : Fin (width s) → ℕ) : Prop :=
  target s ≤ s.I.n ∧ target s ≤ s.I.m ∧
  ∀ u, f u < width s ∧ edge s u.val (f u) ∧
    ∀ v, f u = f v → u.val = v.val

def decode (s : ExchangeInput) (f : Fin (width s) → ℕ) : Alloc s.I :=
  fun g => if h : f (Fin.castAdd (s.I.n - target s) g) < s.I.n then some ⟨_, h⟩ else none

theorem bounds {A : Alloc s.I} (h : Success s A) :
    target s ≤ s.I.n ∧ target s ≤ s.I.m ∧
    Fintype.card {g : Good s // A g = none} = s.I.m - target s := by
  let B := Finset.univ.filter fun g : Good s => A g ≠ none
  have ht : target s = (Owners A).card := h.count
  have hb : B.card = (Owners A).card := by
    have pick (g : Good s) (hg : g ∈ B) : ∃ i, A g = some i :=
      Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp hg).2
    apply Finset.card_bij (fun g hg => (pick g hg).choose)
    · exact fun g hg => (mem _ _).mpr ⟨g,(pick g hg).choose_spec⟩
    · intro g hg k hk he
      exact h.single _ _ _ ((pick g hg).choose_spec.trans (congrArg some he)) (pick k hk).choose_spec
    · intro i hi
      obtain ⟨g,hg⟩ := (mem _ _).mp hi
      have hm : g ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [hg]⟩
      exact ⟨g,hm,Option.some.inj ((pick g hm).choose_spec.symm.trans hg)⟩
  refine ⟨ht.le.trans ?_,ht.le.trans (hb.ge.trans ?_),?_⟩
  · simpa using Finset.card_le_univ (Owners A)
  · simpa using Finset.card_le_univ B
  · have he : (Finset.univ.filter fun g : Good s => A g = none) = Bᶜ := by ext g; simp [B]
    rw [Fintype.card_subtype,he,Finset.card_compl,hb,ht]
    simp

theorem complete {A : Alloc s.I} (h : Success s A) :
    ∃ σ : Equiv.Perm (Fin (width s)), ∀ u, 0 < matrix s u (σ u) := by
  obtain ⟨hn,hm,hc⟩ := bounds h
  let free := Fintype.equivFinOfCardEq hc
  have hd : Fintype.card {i : Agent s // i ∉ Owners A} = s.I.n - target s := by
    rw [Fintype.card_subtype_compl (fun i => i ∈ Owners A)]
    simp [target,h.count]
  let idle := (Fintype.equivFinOfCardEq hd).symm
  let f (g : Good s) := if he : ∃ i, A g = some i then he.choose.val else
    s.I.n + (free ⟨g,not_ne_iff.mp (mt Option.ne_none_iff_exists'.mp he)⟩).val
  have real (g : Good s) (i : Agent s) (hg : A g = some i) : f g = i.val := by
    have hx : ∃ i, A g = some i := ⟨i,hg⟩
    unfold f
    rw [dite_eq_left hx]
    exact congrArg Fin.val (Option.some.inj (hx.choose_spec.symm.trans hg))
  have vacant (g : Good s) (hg : A g = none) :
      f g = s.I.n + (free ⟨g,hg⟩).val := by
    unfold f
    exact dite_eq_right (by simp [hg])
  have apart (g : Good s) (j : Fin (s.I.n - target s)) : f g ≠ (idle j).val.val := by
    cases hg : A g with
    | none =>
      rw [vacant _ hg]
      exact (Nat.lt_of_lt_of_le (idle j).val.isLt (Nat.le_add_right _ _)).ne'
    | some i =>
      rw [real _ _ hg]
      intro he
      exact (idle j).property ((mem _ _).mpr ⟨g,hg.trans (congrArg some (Fin.ext he))⟩)
  have inj : Function.Injective f := by
    intro g k he
    cases hg : A g with
    | none =>
      rw [vacant _ hg] at he
      cases hk : A k with
      | none =>
        rw [vacant _ hk] at he
        exact congrArg Subtype.val (free.injective (Fin.ext (Nat.add_left_cancel he)))
      | some i =>
        rw [real _ _ hk] at he
        omega
    | some i =>
      rw [real _ _ hg] at he
      cases hk : A k with
      | none =>
        rw [vacant _ hk] at he
        omega
      | some j =>
        rw [real _ _ hk] at he
        exact h.single j g k (hg.trans (congrArg some (Fin.ext he))) hk
  let splitRows : Good s ⊕ Fin (s.I.n - target s) ≃ Fin (width s) := finSumFinEquiv
  let φ : Good s ⊕ Fin (s.I.n - target s) → ℕ := Sum.elim f (fun j => (idle j).val.val)
  have embed : Function.Injective φ := by
    rintro (g|j) (k|l) he
    · exact congrArg Sum.inl (inj he)
    · exact (apart g l he).elim
    · exact (apart k j he.symm).elim
    · exact congrArg Sum.inr (idle.injective (Subtype.ext (Fin.ext he)))
  have lim (r) : φ r < width s ∧ edge s (splitRows r).val (φ r) := by
    rcases r with g|j
    · change f g < width s ∧ edge s g.val (f g)
      cases hg : A g with
      | none =>
        rw [vacant _ hg]
        refine ⟨?_, .inl ⟨g,rfl,.inr ⟨Nat.le_add_right _ _,?_⟩⟩⟩
        · have lt := (free ⟨g,hg⟩).isLt
          unfold width
          omega
        · exact not_ne_iff.mp fun hu => h.goods g hu hg
      | some i =>
        rw [real _ _ hg]
        exact ⟨by unfold width; omega,
          .inl ⟨g,rfl,.inl ⟨i,rfl,h.starts ((mem _ _).mpr ⟨g,hg⟩),h.big i g hg⟩⟩⟩
    · change (idle j).val.val < width s ∧ edge s (s.I.m + j.val) (idle j).val.val
      have hi := (idle j).val.isLt
      exact ⟨by unfold width; omega,.inr ⟨Nat.le_add_right _ _,(idle j).val,rfl,
        fun ho => (idle j).property (h.keep ho)⟩⟩
  let F : Fin (width s) → Fin (width s) :=
    fun r => ⟨φ (splitRows.symm r),(lim _).1⟩
  have hf : Function.Injective F :=
    fun _ _ he => splitRows.symm.injective (embed (congrArg Fin.val he))
  refine ⟨Equiv.ofBijective F ⟨hf,Finite.surjective_of_injective hf⟩,fun r => ?_⟩
  have he := (lim (splitRows.symm r)).2
  rw [Equiv.apply_symm_apply] at he
  exact (show 0 < matrix s r (F r) by rw [matrix,ite_eq_left he]; exact zero_lt_one)

theorem valid {A : Alloc s.I} (h : Success s A)
    {σ : Equiv.Perm (Fin (width s))} (hσ : ∀ u, 0 < matrix s u (σ u)) :
    accept s (fun u => (σ u).val) := by
  obtain ⟨hn,hm,_⟩ := bounds h
  refine ⟨hn,hm,fun u => ⟨(σ u).isLt,?_,fun v he => congrArg Fin.val (σ.injective (Fin.ext he))⟩⟩
  by_contra he
  have hp := hσ u
  rw [matrix,ite_eq_right he] at hp
  exact (lt_irrefl _) hp

theorem sound {f : Fin (width s) → ℕ} (h : accept s f) :
    Success s (decode s f) := by
  obtain ⟨hn,hm,hv⟩ := h
  let L : Good s → Fin (width s) := Fin.castAdd (s.I.n - target s)
  let D : Fin (s.I.n - target s) → Fin (width s) := Fin.natAdd s.I.m
  have distinct (u v) (he : f u = f v) : u.val = v.val := (hv u).2.2 v he
  have onto (i : Agent s) : ∃ u, f u = i.val := by
    let F : Fin (width s) → Fin (width s) := fun u => ⟨f u,(hv u).1⟩
    have hi : Function.Injective F :=
      fun u v he => Fin.ext (distinct _ _ (congrArg Fin.val he))
    obtain ⟨u,hu⟩ := Finite.surjective_of_injective hi ⟨i.val,by unfold width; omega⟩
    exact ⟨u,congrArg Fin.val hu⟩
  have iffA (g : Good s) (i : Agent s) : decode s f g = some i ↔ f (L g) = i.val := by
    rw [decode]
    split
    · rw [Option.some.injEq,Fin.ext_iff]
    · next h =>
      exact iff_of_false (by simp) fun he => h (he.symm ▸ i.isLt)
  have real (g : Good s) : (∃ i : Agent s, f (L g) = i.val ∧
      i ∈ Owners s.M ∪ s.R ∧ 1 / loss s ≤ s.I.v i g) ∨
      (s.I.n ≤ f (L g) ∧ s.M g = none) := by
    rcases (hv (L g)).2.1 with ⟨k,hk,ha⟩|⟨hu,_⟩
    · have he : g = k := Fin.ext hk
      rwa [← he] at ha
    · exact (g.isLt.not_ge hu).elim
  have matched (g : Good s) (i : Agent s) (hg : decode s f g = some i) :
      i ∈ Owners s.M ∪ s.R ∧ 1 / loss s ≤ s.I.v i g := by
    have he := (iffA g i).mp hg
    rcases real g with ⟨j,hj,hs⟩|⟨hj,_⟩
    · rwa [show j = i from Fin.ext (hj.symm.trans he)] at hs
    · omega
  have extra (u : Fin (width s)) (hu : s.I.m ≤ u.val) :
      ∃ i : Agent s, f u = i.val ∧ i ∉ Owners s.M := by
    rcases (hv u).2.1 with ⟨g,hg,_⟩|⟨_,hr⟩
    · omega
    · exact hr
  have used (i : Agent s) (u : Fin (width s)) (hu : f u = i.val) :
      i ∈ Owners (decode s f) ↔ u.val < s.I.m := by
    rw [mem]
    constructor
    · rintro ⟨g,hg⟩
      rw [distinct u (L g) (hu.trans ((iffA _ _).mp hg).symm)]
      exact g.isLt
    · intro hx
      let g : Good s := ⟨u.val,hx⟩
      exact ⟨g,(iffA _ _).mpr ((congrArg f (show L g = u from Fin.ext rfl)).trans hu)⟩
  refine ⟨?_,?_,?_,?_,fun i g hg => (matched g i hg).2,?_⟩
  · intro i hi
    obtain ⟨u,hu⟩ := onto i
    apply (used i u hu).mpr
    by_contra! hbad
    obtain ⟨j,hj,hno⟩ := extra u hbad
    exact hno ((show i = j from Fin.ext (hu.symm.trans hj)) ▸ hi)
  · intro i hi
    obtain ⟨g,hg⟩ := (mem _ _).mp hi
    exact (matched _ _ hg).1
  · intro g hg
    rcases real g with ⟨i,hi,_⟩|⟨_,ho⟩
    · rw [(iffA g i).mpr hi]
      simp
    · contradiction
  · have hd (j : Fin (s.I.n - target s)) := extra (D j) (Nat.le_add_right _ _)
    let B (j : Fin (s.I.n - target s)) : Agent s := (hd j).choose
    have eb (j) : f (D j) = (B j).val := (hd j).choose_spec.1
    have hc : (Finset.univ : Finset (Fin (s.I.n - target s))).card =
        (Owners (decode s f))ᶜ.card := by
      apply Finset.card_bij (fun j _ => B j)
      · intro j _
        rw [Finset.mem_compl,used _ _ (eb j)]
        exact not_lt.mpr (Nat.le_add_right _ _)
      · intro j _ k _ he
        have he' := distinct (D j) (D k)
          ((eb j).trans ((congrArg Fin.val he).trans (eb k).symm))
        exact Fin.ext (Nat.add_left_cancel he')
      · intro i hi
        obtain ⟨u,hu⟩ := onto i
        rw [Finset.mem_compl,used i u hu] at hi
        have hh := u.isLt
        unfold width at hh
        let j : Fin (s.I.n - target s) := ⟨u.val - s.I.m, by omega⟩
        have he : D j = u := Fin.ext (Nat.add_sub_of_le (not_lt.mp hi))
        exact ⟨j,Finset.mem_univ _,Fin.ext ((eb j).symm.trans ((congrArg f he).trans hu))⟩
    rw [Finset.card_univ,Fintype.card_fin,Finset.card_compl,Fintype.card_fin] at hc
    have ho : (Owners (decode s f)).card ≤ s.I.n := by
      simpa using Finset.card_le_univ (Owners (decode s f))
    change target s = _
    omega
  · intro i g k hg hk
    exact Fin.ext (distinct (L g) (L k)
      (((iffA g i).mp hg).trans ((iffA k i).mp hk).symm))

end SantaClaus.Augment
