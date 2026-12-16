import SantaClaus.Gap.ListData
import SantaClaus.Gap.SteinerBudget

/-! Within each unordered pair, the ports of its lower endpoint order the wires.
Ranks modulo the padded list count give the auxiliary list, and the quotients
are stored in disjoint intervals for the neighbors of each endpoint. -/
noncomputable section
namespace SantaClaus.ListData

variable (r : ListData)

def q := paddedLists r.K
def blockSize := roundQuotient (4*r.H) r.q

def before (i j n : ℕ) :=
  ((Finset.range n).filter fun a => r.otherList i a = j).card

def offset (i j : ℕ) :=
  ∑ h ∈ Finset.range j, (r.before i h (r.width i) / r.q + 1)

def wireRank (i a : ℕ) :=
  if i < r.otherList i a then r.before i (r.otherList i a) a
  else r.before (r.otherList i a) i (r.otherPort i a)

def aux (i a : ℕ) := r.wireRank i a % r.q
def slot (i a : ℕ) := r.offset i (r.otherList i a) + r.wireRank i a / r.q

structure ValidWires : Prop where
  positive : 0 < r.K
  large : r.K ^ 2 ≤ r.H
  width : ∀ i < r.K, r.width i ≤ r.H
  list : ∀ i < r.K, ∀ a < r.width i, r.otherList i a < r.K
  port : ∀ i < r.K, ∀ a < r.width i, r.otherPort i a < r.width (r.otherList i a)
  different : ∀ i < r.K, ∀ a < r.width i, r.otherList i a ≠ i
  backList : ∀ i < r.K, ∀ a < r.width i,
    r.otherList (r.otherList i a) (r.otherPort i a) = i
  backPort : ∀ i < r.K, ∀ a < r.width i,
    r.otherPort (r.otherList i a) (r.otherPort i a) = a

variable {r}

theorem Fits.validWires {x : GapSource} (h : r.Fits x) (hv : GapValid x)
    (hd : x.d = 3) (hh : x.K^2 ≤ x.H) : r.ValidWires := by
  obtain ⟨hk,_,_,her⟩ := hv
  obtain ⟨_,hw,hinv,hdiff⟩ := her.resolve_right (fun h4 => by have := h4.1; omega)
  refine ⟨h.lists.symm ▸ hk,by rw [h.lists,h.budget]; exact hh,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    let j : Fin x.K := ⟨i,by rwa [h.lists] at hi⟩
    rw [show i = j.val from rfl, h.width j, h.budget]
    exact hw j
  all_goals
    intro i hi a ha
    let j : Fin x.K := ⟨i,by rwa [h.lists] at hi⟩
    let b : Fin (x.width j) := ⟨a,by rw [← h.width]; exact ha⟩
    have he : r.otherList i a = (x.mate ⟨j,b⟩).1.val := h.otherList j b
    have hf : r.otherPort i a = (x.mate ⟨j,b⟩).2.val := h.otherPort j b
  · rw [he,h.lists]; exact (x.mate ⟨j,b⟩).1.isLt
  · rw [he,hf,h.width]; exact (x.mate ⟨j,b⟩).2.isLt
  · rw [he]
    exact fun e => hdiff ⟨j,b⟩ (Fin.ext e)
  · rw [he,hf,h.otherList,Sigma.eta,hinv ⟨j,b⟩]
  · rw [he,hf,h.otherPort,Sigma.eta,hinv ⟨j,b⟩]

namespace ValidWires

variable (h : r.ValidWires) {i j a b : ℕ}

private theorem beforeStrict (ha : a < b) (he : r.otherList i a = j) :
    r.before i j a < r.before i j b := by
  apply Finset.card_lt_card
  constructor
  · exact Finset.filter_subset_filter _ (Finset.range_mono ha.le)
  · intro h
    have he' := h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha,he⟩)
    exact (lt_irrefl a) (Finset.mem_range.mp (Finset.mem_filter.mp he').1)

private theorem offsetMono (i : ℕ) (hj : a ≤ b) : r.offset i a ≤ r.offset i b := by
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hj)

include h

theorem qpos : 0 < r.q := by
  exact h.positive.trans_le (paddedBounds h.positive).1

theorem offsetBound (hi : i < r.K) : r.offset i r.K ≤ r.blockSize := by
  have hq : r.q ≤ 2*r.K := by
    unfold q paddedLists padWidth
    nlinarith [Nat.sqrt_le' (r.K - 1), Nat.sub_add_cancel h.positive,
      show 2*(r.K-1).sqrt ≤ (r.K-1).sqrt^2+1 from
        (by have ht := Nat.lt_succ_self (r.K-1).sqrt; nlinarith [Nat.sub_add_cancel h.positive])]
  have hK : r.K*r.q ≤ 2*r.H := by
    nlinarith only [Nat.mul_le_mul_left r.K hq,h.large]
  have hc : (∑ j ∈ Finset.range r.K, r.before i j (r.width i)) = r.width i := by
    have eq (j : ℕ) : r.before i j (r.width i) =
        ∑ a ∈ Finset.range (r.width i), if r.otherList i a = j then 1 else 0 := by
      simp only [before,Finset.sum_boole,Nat.cast_id]
    simp_rw [eq]
    rw [Finset.sum_comm]
    have he (a : ℕ) (ha : a ∈ Finset.range (r.width i)) :
        (∑ j ∈ Finset.range r.K, if r.otherList i a = j then 1 else 0) = 1 := by
      simp [h.list i hi a (Finset.mem_range.mp ha)]
    rw [Finset.sum_congr rfl he]
    simp
  have ho : r.offset i r.K * r.q ≤ r.width i + r.K*r.q := by
    rw [← hc,offset,Finset.sum_mul]
    calc
      _ ≤ ∑ j ∈ Finset.range r.K, (r.before i j (r.width i) + r.q) := by
        exact Finset.sum_le_sum fun j _ => by rw [add_mul,one_mul]; gcongr; exact Nat.div_mul_le_self _ _
      _ = _ := by simp [Finset.sum_add_distrib]
  exact (Nat.le_div_iff_mul_le h.qpos).mpr (by have := h.width i hi; have := h.qpos; omega)

private theorem opposite (hi : i < r.K) (hj : j < r.K) :
    r.before i j (r.width i) ≤ r.before j i (r.width j) := by
  apply Finset.card_le_card_of_injOn (r.otherPort i)
  · intro a ha
    have he := (Finset.mem_filter.mp ha).2
    have hc := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    rw [← he]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (h.port i hi a hc), h.backList i hi a hc⟩
  · intro a ha b hb he
    obtain ⟨ha, ea⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, eb⟩ := Finset.mem_filter.mp hb
    have wa := h.backPort i hi a (Finset.mem_range.mp ha)
    have wb := h.backPort i hi b (Finset.mem_range.mp hb)
    rw [ea,he] at wa
    rw [eb] at wb
    exact wa.symm.trans wb

theorem rankBound (hi : i < r.K) (ha : a < r.width i) :
    r.wireRank i a < r.before i (r.otherList i a) (r.width i) := by
  unfold wireRank
  split
  · exact beforeStrict ha rfl
  · exact (beforeStrict (h.port i hi a ha) (h.backList i hi a ha)).trans_le
      (h.opposite (h.list i hi a ha) hi)

theorem auxBack (hi : i < r.K) (ha : a < r.width i) :
    r.aux (r.otherList i a) (r.otherPort i a) = r.aux i a := by
  have ne := h.different i hi a ha
  simp only [aux,wireRank,h.backList i hi a ha,h.backPort i hi a ha]
  split <;> split <;> first | rfl | omega

private theorem slotBefore (hi : i < r.K) (ha : a < r.width i)
    (hj : r.otherList i a < j) : r.slot i a < r.offset i j := by
  apply lt_of_lt_of_le _ (offsetMono i hj)
  unfold slot offset
  rw [Finset.sum_range_succ]
  exact Nat.add_lt_add_left (Nat.lt_succ_of_le
    (Nat.div_le_div_right (h.rankBound hi ha).le)) _

theorem slotBound (hi : i < r.K) (ha : a < r.width i) : r.slot i a < r.blockSize := by
  exact (h.slotBefore hi ha (h.list i hi a ha)).trans_le (h.offsetBound hi)

theorem unique (hi : i < r.K) (ha : a < r.width i) (hb : b < r.width i)
    (he : r.aux i a = r.aux i b) (hs : r.slot i a = r.slot i b) : a = b := by
  have hn : r.otherList i a = r.otherList i b := by
    rcases lt_trichotomy (r.otherList i a) (r.otherList i b) with hl|heq|hl
    · have hl' := h.slotBefore hi ha hl
      rw [hs] at hl'
      exact False.elim ((not_lt.mpr (Nat.le_add_right _ _)) hl')
    · exact heq
    · have hl' := h.slotBefore hi hb hl
      rw [← hs] at hl'
      exact False.elim ((not_lt.mpr (Nat.le_add_right _ _)) hl')
  unfold slot at hs
  rw [hn,add_right_inj] at hs
  have hr : r.wireRank i a = r.wireRank i b := by
    unfold aux at he
    have h₁ := Nat.div_add_mod (r.wireRank i a) r.q
    have h₂ := Nat.div_add_mod (r.wireRank i b) r.q
    rw [he,hs,h₂] at h₁
    exact h₁.symm
  have key {j x y k : ℕ} (ex : r.otherList j x = k) (ey : r.otherList j y = k)
      (er : r.before j k x = r.before j k y) : x = y := by
    rcases lt_trichotomy x y with hl|hxy|hl
    · exact False.elim ((beforeStrict hl ex).ne er)
    · exact hxy
    · exact False.elim ((beforeStrict hl ey).ne er.symm)
  unfold wireRank at hr
  rw [hn] at hr
  split at hr
  · exact key hn rfl hr
  · have ex := h.backList i hi a ha
    rw [hn] at ex
    have he' := key ex (h.backList i hi b hb) hr
    have ea := h.backPort i hi a ha
    rw [hn,he',h.backPort i hi b hb] at ea
    exact ea.symm

end ValidWires
end SantaClaus.ListData
