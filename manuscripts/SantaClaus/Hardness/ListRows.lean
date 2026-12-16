import SantaClaus.Hardness.ListCells

/-! Convert the source list semantics to bounded indices. Repeating a row
cyclically allows every bit pattern of the index to denote a valid entry.
A truly empty row is detected before conversion. -/
noncomputable section
namespace SantaClaus.ListRows
open Finset

variable {α : Type} {rs : List (List α)} {xs : List ℤ} {u : ℤ} {p : ListPlan}

def available (rs : List (List α)) := ∀ i : Fin rs.length, 0 < (rs.get i).length

def width (rs : List (List α)) := (rs.map List.length).foldl max 1

def row (rs : List (List α)) (i : ℕ) := rs[i]?.getD []

def entry [Zero α] (rs : List (List α)) (i j : ℕ) :=
  let r := row rs i
  r[j % r.length]?.getD 0

def item (xs : List ℤ) (i j : ℕ) := if j%2 = 0 then 0 else xs[i]?.getD 0

def chosen (n : ℕ) (f : ListCells.Values) (a : ℕ → ℕ) :=
  ∑ i ∈ range n, f i (a i)


-- uses:
theorem max_le_iff (l : List ℕ) (a b : ℕ) :
    l.foldl max a ≤ b ↔ a ≤ b ∧ ∀ z ∈ l, z ≤ b := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons,ih,_root_.max_le_iff,List.forall_mem_cons]
    tauto

-- uses: max_le_iff
theorem width_le (rs : List (List α)) (b : ℕ) :
    width rs ≤ b ↔ 1 ≤ b ∧ ∀ i : Fin rs.length, (rs.get i).length ≤ b := by
  rw [width,max_le_iff]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · exact fun h i => h _ (List.mem_map.mpr ⟨_,rs.get_mem i,rfl⟩)
  · intro h z hz
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
    exact h i

-- uses:
theorem available_of_mem {f : Fin rs.length → α} (h : ∀ i, f i ∈ rs.get i) : available rs := by
  intro i
  obtain ⟨n, _⟩ := List.mem_iff_get.mp (h i)
  exact Nat.zero_lt_of_lt n.isLt

-- uses:
theorem row_get (rs : List (List α)) (i : Fin rs.length) : row rs i.val = rs.get i := by
  simp only [row,List.getElem?_eq_getElem i.isLt,Option.getD_some,List.get_eq_getElem]

-- uses: row_get
theorem entry_mem [Zero α] (h : available rs) (i : Fin rs.length) (j : ℕ) :
    entry rs i.val j ∈ rs.get i := by
  simp only [entry,row_get,List.getElem?_eq_getElem (Nat.mod_lt j (h i)),Option.getD_some]
  exact List.getElem_mem _

-- uses: row_get width_le
theorem indices [Zero α] {f : Fin rs.length → α} (h : ∀ i, f i ∈ rs.get i)
    (hp : p.V = width rs) : ∃ a : ℕ → ℕ, (∀ i, a i < 2^p.q) ∧
    ∀ i : Fin rs.length, entry rs i.val (a i.val) = f i := by
  choose b he using fun i => List.mem_iff_get.mp (h i)
  let a (x : ℕ) := if hx : x < rs.length then (b ⟨x,hx⟩).val else 0
  have hw := ((width_le rs p.V).mp hp.ge).2
  have hV : p.V < 2^p.q := Nat.size_le.mp (Nat.le_succ _)
  refine ⟨a,?_,?_⟩
  · intro i
    unfold a
    split
    · exact (b _).isLt.trans ((hw _).trans_lt hV)
    · positivity
  · intro i
    simp only [entry,row_get,a,i.isLt,↓reduceDIte,Fin.eta,
      Nat.mod_eq_of_lt (b i).isLt,List.getElem?_eq_getElem (b i).isLt,Option.getD_some]
    exact he i

-- uses: indices entry_mem
theorem sum_iff {rs : List (List ℤ)} (h : available rs) (hk : p.k = rs.length)
    (hw : p.V = width rs) : ListCells.choices p (entry rs) u ↔ (Source.sum rs u).yes := by
  unfold ListCells.choices
  rw [hk]
  constructor
  · rintro ⟨a,_,ha⟩
    refine ⟨fun i => entry rs i.val (a i.val),fun i => entry_mem h i _,?_⟩
    rw [List.sum_ofFn,Fin.sum_univ_eq_sum_range (fun i => entry rs i (a i))]
    exact ha
  · rintro ⟨f,hf,hs⟩
    obtain ⟨a,ha,he⟩ := indices hf hw
    refine ⟨a,fun i _ => ha i,?_⟩
    rw [← Fin.sum_univ_eq_sum_range]
    rw [List.sum_ofFn] at hs
    exact (sum_congr rfl fun i _ => he i).trans hs

-- uses:
theorem chosen_cons (x : ℤ) (xs : List ℤ) (a : ℕ → ℕ) :
    chosen (x :: xs).length (item (x :: xs)) a =
      chosen xs.length (item xs) (fun i => a (i+1)) + (if a 0 % 2 = 0 then 0 else x) := by
  rw [chosen,List.length_cons,Finset.sum_range_succ']
  simp only [chosen,item,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]

-- uses: chosen_cons
theorem chosen_sublist (xs : List ℤ) (a : ℕ → ℕ) :
    ∃ ys : List ℤ, ys.Sublist xs ∧ ys.sum = chosen xs.length (item xs) a := by
  induction xs generalizing a with
  | nil => exact ⟨[],List.Sublist.slnil,by simp [chosen]⟩
  | cons x xs ih =>
    obtain ⟨ys,hy,he⟩ := ih (fun i => a (i+1))
    rw [chosen_cons,← he]
    split
    · exact ⟨ys,hy.cons x,by simp⟩
    · exact ⟨x :: ys,hy.cons_cons x,by simp [add_comm]⟩

-- uses: chosen_cons
theorem sublist_chosen {ys : List ℤ} (h : ys.Sublist xs) :
    ∃ a : ℕ → ℕ, (∀ i, a i < 2) ∧ chosen xs.length (item xs) a = ys.sum := by
  induction h with
  | slnil => exact ⟨fun _ => 0,fun _ => Nat.zero_lt_succ 1,by simp [chosen]⟩
  | cons x _ ih =>
    obtain ⟨a,ha,he⟩ := ih
    refine ⟨fun i => if i = 0 then 0 else a (i-1),?_,?_⟩
    · intro i
      cases i with
      | zero => simp
      | succ i => simpa only [Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one] using ha i
    · rw [chosen_cons]
      simp [he]
  | cons_cons x _ ih =>
    obtain ⟨a,ha,he⟩ := ih
    refine ⟨fun i => if i = 0 then 1 else a (i-1),?_,?_⟩
    · intro i
      cases i with
      | zero => simp
      | succ i => simpa only [Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one] using ha i
    · rw [chosen_cons]
      simp [he,add_comm]

-- uses: chosen_sublist sublist_chosen
theorem subset_iff (hk : p.k = xs.length) :
    ListCells.choices p (item xs) u ↔ (Source.subset xs u).yes := by
  unfold ListCells.choices
  rw [hk]
  constructor
  · rintro ⟨a,_,he⟩
    obtain ⟨ys,hy,hz⟩ := chosen_sublist xs a
    exact ⟨ys,hy,hz.trans he⟩
  · rintro ⟨ys,hy,he⟩
    obtain ⟨a,ha,hz⟩ := sublist_chosen hy
    have hq : 2 ≤ 2^p.q := by
      rw [ListPlan.q,pow_succ]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    exact ⟨a,fun i _ => (ha i).trans_le hq,hz.trans he⟩

-- uses: entry_mem ListPlan.Valid.magnitude_bound
theorem sum_bounds {rs : List (List ℤ)} (h : p.Valid) (hr : available rs)
    (hk : p.k = rs.length) (hw : p.V = width rs) (hb : (Source.sum rs u).bounded p.B) :
    (∀ i < p.k, ∀ j < 2^p.q, (entry rs i j).natAbs ≤ p.magnitude) ∧ u.natAbs ≤ p.magnitude := by
  have hm (z : ℤ) (hz : z ∈ u :: rs.flatten) : z.natAbs ≤ p.magnitude := by
    apply le_of_lt
    apply h.magnitude_bound
    have ha := hb _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
    simpa only [ListPlan.x,hk,hw,Source.x,Source.k,Source.V,width] using ha
  refine ⟨?_,hm _ (by simp)⟩
  intro i hi j _
  let a : Fin rs.length := ⟨i,hi.trans_eq hk⟩
  exact hm _ (List.mem_cons_of_mem _
    (List.mem_flatten.mpr ⟨_,rs.get_mem a,entry_mem hr a j⟩))

-- uses: ListPlan.Valid.magnitude_bound
theorem subset_bounds (h : p.Valid) (hk : p.k = xs.length)
    (hw : p.V = 1) (hb : (Source.subset xs u).bounded p.B) :
    (∀ i < p.k, ∀ j < 2^p.q, (item xs i j).natAbs ≤ p.magnitude) ∧ u.natAbs ≤ p.magnitude := by
  have hm (z : ℤ) (hz : z ∈ u :: xs) : z.natAbs ≤ p.magnitude := by
    apply le_of_lt
    apply h.magnitude_bound
    have ha := hb _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
    simpa only [ListPlan.x,hk,hw,Source.x,Source.k,Source.V] using ha
  refine ⟨?_,hm _ (by simp)⟩
  intro i hi j _
  have hi' := hi.trans_eq hk
  rw [item,List.getElem?_eq_getElem hi',Option.getD_some]
  split
  · simp
  · exact hm _ (List.mem_cons_of_mem _ (List.getElem_mem hi'))

end SantaClaus.ListRows
