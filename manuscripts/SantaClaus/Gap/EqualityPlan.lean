import SantaClaus.Gap.MatrixPlan
import SantaClaus.Gap.GridBlock
import SantaClaus.Gap.WireMatch

/-! The original lists and the auxiliary lists write to the same cells,
with one coefficient at each endpoint of a replacement equality. -/
noncomputable section
namespace SantaClaus.ListData
open GridBlock
open scoped Classical

variable (r : ListData)

def weight (b : Prop) : CodeField := if b then 1 else 0

def packed (i j s a : ℕ) (fromSource : Bool) :=
  weight (s < r.blockSize ∧ if fromSource then r.sourceMark i j s a else r.copyMark i j s a)

def wireCell (k i a x y t : ℕ) : CodeField :=
  let w := padWidth r.K
  let u := origin w x y
  let v := relay w x y
  let s := pair k (cell w x y) t
  (if i = u then r.packed u v s a true else 0) +
    (if i = r.q + v then r.packed u v s a false else 0)

def wireCount (cap i : ℕ) :=
  if i < r.K then r.count i else if i < r.q then 1 else min (2^r.bitsPerAux) cap

def equalityPlan (k cap : ℕ) : MatrixPlan where
  J := 2*r.q
  d := r.q
  P := padWidth r.K ^ 3
  count := r.wireCount cap
  row := axis (padWidth r.K) (fun i => i / padWidth r.K)
  col := axis (padWidth r.K) (fun i => i % padWidth r.K)
  cell := r.wireCell k

variable {r} (h : r.ValidWires)

private theorem weight_zero {A B : Prop} :
    weight A + weight B = 0 ↔ (A ↔ B) := by
  have hc : (1:CodeField) + 1 = 0 := by
    rw [one_add_one_eq_two]
    simpa using CharP.cast_eq_zero CodeField 2
  by_cases ha : A <;> by_cases hb : B <;> simp [weight,ha,hb,hc]

include h

theorem equality_correct (k cap : ℕ) : (r.equalityPlan k cap).Correct := by
  let w := padWidth r.K
  have hw : 0 < w := Nat.succ_pos _
  have hl (i : ℕ) (hi : i < w^2) : i / w < w := upper hw hi
  have hr (i : ℕ) (_ : i < w^2) : i % w < w := Nat.mod_lt _ hw
  refine ⟨?_,⟨fun _ hi _ hx => axis_lt hw hl hi hx,
    fun _ hi _ hx _ hy => axis_inj hw hl hi hx hy⟩,
    ⟨fun _ hi _ hx => axis_lt hw hr hi hx,
    fun _ hi _ hx _ hy => axis_inj hw hr hi hx hy⟩,?_⟩
  · exact (paddedBounds h.positive).2.2.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  intro i _ a _ x hx y hy t he
  obtain ⟨ho,ha,_⟩ := bounds hw hx hy
  have eq : i = origin w x y ∨ i = w^2 + relay w x y := by
    by_contra! hn
    apply he
    change r.wireCell k i a x y t = 0
    simp only [wireCell,show padWidth r.K = w from rfl,show r.q = w^2 from rfl,
      ite_eq_right hn.1,ite_eq_right hn.2,add_zero]
  have hY : fst w y < w := upper hw ((Nat.div_lt_iff_lt_mul hw).mpr
    (by rwa [← pow_succ]))
  have hZ : snd w y < w := Nat.mod_lt _ hw
  rcases eq with he | he
  · subst i
    exact ⟨axis_hit (f := fun i => i/w) hw hx (.inl ⟨ho,high _ hY⟩),axis_hit (f := fun i => i%w) hw hy (.inl ⟨ho,low _ hY⟩)⟩
  · subst i
    exact ⟨axis_hit (f := fun i => i/w) hw hx (.inr ⟨Nat.le_add_right _ (relay w x y),by rw [Nat.add_sub_cancel_left]; exact high _ hZ⟩),
      axis_hit (f := fun i => i%w) hw hy (.inr ⟨Nat.le_add_right _ (relay w x y),by rw [Nat.add_sub_cancel_left]; exact low _ hZ⟩)⟩

private theorem cell_zero (k : ℕ) (f : ℕ → ℕ) {x y : ℕ}
    (hx : x < padWidth r.K ^ 3) (hy : y < padWidth r.K ^ 3) (t : ℕ) :
    let w := padWidth r.K
    let i := origin w x y
    let j := relay w x y
    let s := pair k (cell w x y) t
    (∑ a ∈ Finset.range (2*r.q), r.wireCell k a (f a) x y t) = 0 ↔
      (s < r.blockSize ∧ r.sourceMark i j s (f i) ↔
       s < r.blockSize ∧ r.copyMark i j s (f (r.q+j))) := by
  intro w i j s
  obtain ⟨hi,hj,_⟩ := bounds (show 0 < w from Nat.succ_pos _) hx hy
  have hi' : i < 2*r.q := by
    change i < r.q at hi
    omega
  have hj' : r.q+j < 2*r.q := by
    change j < r.q at hj
    omega
  change (∑ a ∈ Finset.range (2*r.q),
    ((if a = i then r.packed i j s (f a) true else 0) +
    (if a = r.q+j then r.packed i j s (f a) false else 0))) = 0 ↔ _
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr hi'),ite_eq_left (Finset.mem_range.mpr hj')]
  simp only [packed,weight_zero,Bool.false_eq_true,ite_true,ite_false]

private theorem matched_iff {k : ℕ} (hk : r.blockSize ≤ r.q*k) (f : ℕ → ℕ) :
    (∀ x < padWidth r.K ^ 3, ∀ y < padWidth r.K ^ 3, ∀ t < k,
      (∑ a ∈ Finset.range (2*r.q), r.wireCell k a (f a) x y t) = 0) ↔
      r.Match f (fun j => f (r.q+j)) := by
  have hw : 0 < padWidth r.K := Nat.succ_pos _
  constructor
  · intro he i hi j hj s hs
    have hk' := hs.trans_le hk
    have hpos : 0 < k := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hk'
    have hu := (Nat.div_lt_iff_lt_mul hpos).mpr hk'
    obtain ⟨x,hx,y,hy,ex,ey,ez⟩ := realize hw hi hj hu
    have hx' := (cell_zero h k f hx hy (s%k)).mp (he x hx y hy _ (Nat.mod_lt _ hpos))
    simpa only [ex,ey,ez,GridBlock.split hpos,hs,true_and] using hx'
  · intro hm x hx y hy t _
    apply (cell_zero h k f hx hy t).mpr
    obtain ⟨hi,hj,_⟩ := bounds hw hx hy
    exact and_congr_right fun hs => hm _ hi _ hj _ hs

theorem wire_satisfiable {k cap : ℕ} (hk : r.blockSize ≤ r.q*k) (hc : 2^r.bitsPerAux ≤ cap) :
    (r.equalityPlan k cap).Satisfiable k ↔
      ∃ f : ℕ → ℕ, (∀ i < r.K, f i < r.count i) ∧ r.Consistent f := by
  have hq : r.K ≤ r.q := (paddedBounds h.positive).1
  simp only [MatrixPlan.Satisfiable,equalityPlan,wireCount,min_eq_left hc]
  constructor
  · rintro ⟨f,hf,he⟩
    refine ⟨f,fun i hi => ?_,(h.consistent_iff f).mpr
      ⟨fun j => f (r.q+j),?_,(matched_iff h hk f).mp he⟩⟩
    · simpa only [ite_eq_left hi] using hf i (by omega)
    · intro j hj
      simpa only [ite_eq_right (show ¬ r.q+j < r.K by omega),
        ite_eq_right (show ¬ r.q+j < r.q by omega)] using hf (r.q+j) (by omega)
  · rintro ⟨f,hf,he⟩
    obtain ⟨g,hg,hm⟩ := (h.consistent_iff f).mp he
    let u (i : ℕ) := if i < r.K then f i else if i < r.q then 0 else g (i-r.q)
    refine ⟨u,?_,(matched_iff h hk u).mpr ?_⟩
    · intro i hi
      unfold u
      split
      · exact hf _ (by omega)
      · split
        · exact Nat.zero_lt_one
        · exact hg _ (by omega)
    · intro i hi j hj s hs
      have hu : u (r.q+j) = g j := by
        unfold u
        rw [ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]
      dsimp only
      rw [hu]
      by_cases hl : i < r.K
      · rw [show u i = f i from ite_eq_left hl]
        exact hm i hi j hj s hs
      · simp [sourceMark,copyMark,mark,hl]

end SantaClaus.ListData
