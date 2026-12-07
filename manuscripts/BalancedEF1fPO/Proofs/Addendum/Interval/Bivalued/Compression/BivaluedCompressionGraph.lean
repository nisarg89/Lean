import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Compression.BivaluedBellmanCompression

/-! Construction of the integer Bellman graph from finite threshold flags. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.BivaluedCompressionGraph
open BivaluedBellmanCompression BivaluedCostCompression

abbrev Flags (n r : ℕ) := Fin n → Fin n → Fin (2*r+1) → Bool

def offset {r : ℕ} (s : Fin (2*r+1)) : ℤ := (s.val:ℤ)-r

def arcs {n r : ℕ} (weak strict : Flags n r) : Edges n := fun j =>
  (List.finRange n).flatMap fun i =>
    (List.finRange (2*r+1)).map fun s =>
      if weak i j s then (i, ((n+1:ℕ):ℤ)*offset s + if strict i j s then 1 else 0) else (j,0)

private theorem fold_le {n : ℕ} (x : Fin n → ℤ) (rows : List (Fin n × ℤ)) (v z : ℤ) :
    rows.foldl (fun w a => max w (x a.1+a.2)) v ≤ z ↔
      v ≤ z ∧ ∀ a ∈ rows, x a.1+a.2 ≤ z := by
  induction rows generalizing v with
  | nil => simp
  | cons a rows ih => simp [ih,max_le_iff,and_assoc]

private theorem offset_mem {r : ℕ} (s : Fin (2*r+1)) : offset s ∈ shifts r := by
  have hs := s.isLt
  simp only [shifts,Finset.mem_Icc,offset]
  omega

private theorem offset_covers {r : ℕ} {k : ℤ} (hk : k ∈ shifts r) :
    ∃ s : Fin (2*r+1), offset s=k := by
  have bounds := Finset.mem_Icc.mp hk
  refine ⟨⟨(k+r).toNat,by omega⟩,?_⟩
  dsimp [offset]
  omega

private theorem next {n r : ℕ} (t : Fin n → ℚ) (weak strict : Flags n r)
    (hw : ∀ i j s, weak i j s = decide (t i + (offset s:ℚ) ≤ t j))
    (hs : ∀ i j s, strict i j s = decide (t i + (offset s:ℚ) < t j))
    (x : Fin n → ℕ) (j : Fin n) :
    step (arcs weak strict) (fun i => (x i:ℤ)) j = (relax t r x j:ℤ) := by
  let v := step (arcs weak strict) (fun i => (x i:ℤ)) j
  have relaxBound (z : ℕ) : relax t r x j ≤ z ↔ x j ≤ z ∧
      ∀ i k, k ∈ shifts r → t i+(k:ℚ) ≤ t j → (x i:ℤ)+edge t i j k ≤ (z:ℤ) := by
    simp only [relax,max_le_iff,Finset.sup_le_iff,Finset.mem_univ,true_implies]
    constructor
    · rintro ⟨own,all⟩
      refine ⟨own,fun i k hk hle => ?_⟩
      have bound := all i k hk
      rw [if_pos hle] at bound
      omega
    · rintro ⟨own,all⟩
      refine ⟨own,fun i k hk => ?_⟩
      split
      · rename_i hle
        have h := all i k hk hle
        omega
      · omega
  have test (z : ℕ) : v ≤ (z:ℤ) ↔ relax t r x j ≤ z := by
    rw [relaxBound]
    rw [show v ≤ (z:ℤ) ↔ max 0 (x j:ℤ) ≤ z ∧
          ∀ a ∈ arcs weak strict j, (x a.1:ℤ)+a.2 ≤ (z:ℤ) from
      fold_le (fun i => (x i:ℤ)) (arcs weak strict j) _ _]
    simp only [max_le_iff,arcs,List.forall_mem_flatMap,List.forall_mem_map,
      List.mem_finRange,true_implies]
    constructor
    · rintro ⟨⟨_,own⟩,all⟩
      refine ⟨by exact_mod_cast own,fun i k hk hle => ?_⟩
      obtain ⟨s,rfl⟩ := offset_covers hk
      have h := all i s
      simpa [hw,hs,hle,edge] using h
    · rintro ⟨own,all⟩
      refine ⟨⟨by positivity,by exact_mod_cast own⟩,fun i s => ?_⟩
      by_cases hle : t i+(offset s:ℚ) ≤ t j
      · simpa [hw,hs,hle,edge] using all i (offset s) (offset_mem s) hle
      · simpa [hw,hs,hle] using (show (x j:ℤ) ≤ (z:ℤ) by exact_mod_cast own)
  have nonneg : 0 ≤ v := by
    unfold v step
    generalize arcs weak strict j = es
    have grow (es : List (Fin n × ℤ)) (a : ℤ) :
        a ≤ es.foldl (fun w b => max w ((x b.1:ℤ)+b.2)) a := by
      induction es generalizing a with
      | nil => exact le_rfl
      | cons b es ih => exact le_trans (le_max_left _ _) (ih _)
    exact (le_max_left 0 _).trans (grow es _)
  have left := (test (relax t r x j)).mpr le_rfl
  have right := (test v.toNat).mp (by omega)
  change v = _
  omega

theorem compressed_labels {n r : ℕ} (t : Fin n → ℚ) (weak strict : Flags n r)
    (hw : ∀ i j s, weak i j s = decide (t i + (offset s:ℚ) ≤ t j))
    (hs : ∀ i j s, strict i j s = decide (t i + (offset s:ℚ) < t j))
    (j : Fin n) :
    (offsets (arcs weak strict) (n*bound n r) j) = (compress t r j : ℤ) := by
  suffices agree : ∀ k j, offsets (arcs weak strict) k j = (iterates t r k j:ℤ) by
    exact agree _ _
  intro k
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
    intro i
    rw [offsets,funext ih]
    exact next t weak strict hw hs (iterates t r k) i

end FairDivision.FE.MixedManna.Interval.BivaluedCompressionGraph
