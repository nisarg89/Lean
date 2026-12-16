import SantaClaus.Gap.MatrixPlan
import SantaClaus.Gap.ListData

/-! XOR choices share the entire array. The fastest varying index is
the coefficient within the generator basis. -/
noncomputable section
namespace SantaClaus.ListData
variable (r : ListData)

def xorEntry (i a n : ℕ) : ℕ :=
  if n < r.width i then (r.bit i a n).toNat else 0

def xorPlan (k : ℕ) : MatrixPlan where
  J := r.K
  d := r.K^2
  P := r.K^2
  count := r.count
  row := fun _ j => j
  col := fun _ j => j
  cell := fun i a x y t => r.xorEntry i a (t+k*(y+r.K^2*x))

theorem xor_correct (k : ℕ) (hk : 0 < r.K) : (r.xorPlan k).Correct := by
  refine ⟨?_,⟨fun _ _ _ hj => hj,fun _ _ _ _ _ _ h => h⟩,
    ⟨fun _ _ _ hj => hj,fun _ _ _ _ _ _ h => h⟩,?_⟩
  · exact (show r.K^2 ≤ r.K^2+2 by omega).trans (Nat.le_mul_of_pos_left _ hk)
  · intro i _ a _ x hx y hy t _
    exact ⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩

variable {r}

private theorem xorIndices {P k z : ℕ} (hz : z < P^2*k) :
    ∃ x < P, ∃ y < P, ∃ t < k, z = t+k*(y+P*x) := by
  have hp : 0 < P := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hz
  have hk : 0 < k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hz
  have hu := (Nat.div_lt_iff_lt_mul hk).mpr hz
  have hv : z/k/P < P := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [← sq])
  refine ⟨z/k/P,hv,z/k%P,Nat.mod_lt _ hp,z%k,Nat.mod_lt _ hk,?_⟩
  rw [Nat.mod_add_div,Nat.mod_add_div]

private theorem Fits.xor_total {x : GapSource} (h : r.Fits x) (u : ∀ i, Fin (x.count i))
    (f : ℕ → ℕ) (hf : ∀ i : Fin x.K, f i = (u i).val) (n : ℕ) :
    (∑ i ∈ Finset.range r.K, (r.xorEntry i (f i) n : CodeField)) = 0 ↔
    Even (∑ i, if h : n < x.width i then (x.entry i (u i) ⟨n,h⟩).toNat else 0) := by
  rw [← Nat.cast_sum,CharP.cast_eq_zero_iff CodeField 2,even_iff_two_dvd,h.lists,
    ← Fin.sum_univ_eq_sum_range]
  apply Iff.of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [xorEntry,h.width,hf i]
  by_cases hn : n < x.width i
  · rw [ite_eq_left hn,dite_eq_left hn,h.bit i (u i) ⟨n,hn⟩]
  · rw [ite_eq_right hn,dite_eq_right hn]

theorem Fits.xor_iff {x : GapSource} (h : r.Fits x) (hv : GapValid x) (hd : x.d = 4)
    {k : ℕ} (hk : r.K*r.H ≤ (r.K^2)^2*k) :
    gapYes x ↔ (r.xorPlan k).Satisfiable k := by
  obtain ⟨_,_,_,hcases⟩ := hv
  obtain ⟨_,m,hm,hw⟩ := hcases.resolve_left (fun h3 => by have := h3.1; omega)
  simp only [gapYes,hd,show (4:ℕ) ≠ 3 by decide,ite_false,MatrixPlan.Satisfiable,xorPlan]
  constructor
  · rintro ⟨u,hu⟩
    let f (i : ℕ) := if hi : i < x.K then (u ⟨i,hi⟩).val else 0
    have hf (i : Fin x.K) : f i = (u i).val := dite_eq_left i.isLt
    refine ⟨f,?_,fun _ _ _ _ _ _ => (h.xor_total u f hf _).mpr (hu _)⟩
    intro i hi
    let j : Fin x.K := ⟨i,by rwa [h.lists] at hi⟩
    change f j < r.count j
    rw [hf,h.count]
    exact (u j).isLt
  · rintro ⟨f,hf,he⟩
    let u (i : Fin x.K) : Fin (x.count i) :=
      ⟨f i,by rw [← h.count]; exact hf i (by rw [h.lists]; exact i.isLt)⟩
    refine ⟨u,fun n => ?_⟩
    by_cases hn : n < m
    · apply (h.xor_total u f (fun _ => rfl) n).mp
      rw [h.lists,h.budget] at hk
      obtain ⟨a,ha,b,hb,t,ht,hn'⟩ := xorIndices (hn.trans_le (hm.trans hk))
      rw [← h.lists] at ha hb hn'
      rw [hn']
      exact he a ha b hb t ht
    · simp [hw,hn]

end SantaClaus.ListData
