import SantaClaus.Hardness.SparsePacket
import SantaClaus.Hardness.ScanControl
import Algorithms.SC.BatchFP

/-! A single bounded computation of all decision bits in a packet. -/
noncomputable section
namespace SantaClaus.Sparse
open Complexity
open scoped Classical

def passed (M : Machine) (w : Word) (j i k : ℕ) :=
  (constructorResult M (fieldAt (w.drop 1) i) j)[k]?.getD false = true

def ready (M : Machine) (w : Word) (j : ℕ) :=
  w[0]?.getD false = true ∧ ∀ i < packedCount (w.drop 1), passed M w j i 0

def accepts (M : Machine) (w : Word) (j : ℕ) :=
  ∃ i < packedCount (w.drop 1), passed M w j i 1

def test (M : Machine) (w : Word) (j : ℕ) :=
  if ready M w j then [decide (accepts M w j)] else []

def packet (L : List SATInput) := true :: pack (L.map satBits)

theorem test_fp (M : Machine) {w : Word → Word} {j : Word → ℕ} (hw : w ∈ FP)
    (hj : UnaryFn j) : (fun z => test M (w z) (j z)) ∈ FP := by
  have hd := drop_mem_FP hw (UnaryFn.const 1)
  have hn := packedCount_fp.comp hd
  have hx := fieldAt_fp (mem_FP_comp Cobham.fstBlock_mem_FP hd) UnaryFn.index
  have hc := constructorResult_fp M hx hj.lift
  have h₀ := FPPred.forall_lt hn (FPPred.getBit hc (UnaryFn.const 0))
  have h₁ := FPPred.exists_lt hn (FPPred.getBit hc (UnaryFn.const 1))
  have hr : FPPred (fun z => ready M (w z) (j z)) := by
    apply ((FPPred.getBit hw (UnaryFn.const 0)).and h₀).of_iff
    intro z
    simp only [ready,passed,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]
  have ha : FPPred (fun z => accepts M (w z) (j z)) := by
    apply h₁.of_iff
    intro z
    simp only [accepts,passed,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]
  exact hr.ite_mem_FP ha.flag_mem_FP (constFn_mem_FP [])

theorem passed_packet (M : Machine) (L : List SATInput) (j i k : ℕ) (hi : i < L.length) :
    passed M (packet L) j i k ↔ (constructorResult M (satBits L[i]) j)[k]?.getD false = true := by
  change (constructorResult M (fieldAt (pack (L.map satBits)) i) j)[k]?.getD false = true ↔ _
  rw [fieldAt_pack _ i (by simpa using hi),List.getElem_map]

theorem ready_packet (M : Machine) (L : List SATInput) (j : ℕ) :
    ready M (packet L) j ↔ ∀ u ∈ L, constructorResult M (satBits u) j ≠ [] := by
  have hn : packedCount ((packet L).drop 1) = L.length := by
    change packedCount (pack _) = _
    rw [packedCount_pack,List.length_map]
  rw [ready,hn]
  constructor
  · intro h u hu
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hu
    have hx := (passed_packet M L j i 0 hi).mp (h.2 i hi)
    intro he
    simp [he] at hx
  · intro h
    refine ⟨rfl,?_⟩
    intro i hi
    rw [passed_packet _ _ _ _ _ hi]
    obtain ⟨y,hy,_⟩ := (constructorSound M (satBits L[i]) j).resolve_left
      (h _ (List.getElem_mem hi))
    rw [hy]
    rfl

theorem accepts_packet (M : Machine) (L : List SATInput) (j : ℕ)
    (h : ∀ u ∈ L, ∃ t, Decision M (satBits u) (satYes u) t)
    (hr : ready M (packet L) j) :
    accepts M (packet L) j ↔ ∃ u ∈ L, satYes u := by
  have hn : packedCount ((packet L).drop 1) = L.length := by
    change packedCount (pack _) = _
    rw [packedCount_pack,List.length_map]
  have he (i : ℕ) (hi : i < L.length) : passed M (packet L) j i 1 ↔ satYes L[i] := by
    rw [passed_packet _ _ _ _ _ hi]
    obtain ⟨_,b,hb,he⟩ := h _ (List.getElem_mem hi)
    obtain ⟨y,hy,hy'⟩ := (constructorSound M (satBits L[i]) j).resolve_left
      ((ready_packet _ _ _).mp hr _ (List.getElem_mem hi))
    rw [hy,hy'.unique hb]
    exact he
  rw [accepts,hn]
  constructor
  · rintro ⟨i,hi,hp⟩
    exact ⟨_,List.getElem_mem hi,(he i hi).mp hp⟩
  · rintro ⟨x,hx,hy⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨i,hi,(he i hi).mpr hy⟩

theorem verdict (M : Machine) (L : List SATInput) (j : ℕ)
    (h : ∀ u ∈ L, ∃ t, Decision M (satBits u) (satYes u) t) :
    test M (packet L) j = [] ∨ test M (packet L) j = [decide (∃ u ∈ L, satYes u)] := by
  unfold test
  split
  · rename_i hr
    exact Or.inr (congrArg (fun b : Bool => [b]) (decide_eq_decide.mpr
      (accepts_packet M L j h hr)))
  · exact Or.inl rfl

theorem complete (M : Machine) (L : List SATInput) (j : ℕ)
    (h : ∀ u ∈ L, ∃ t, Decision M (satBits u) (satYes u) t ∧ t ≤ (j:ℝ)) :
    test M (packet L) j ≠ [] := by
  have hr : ready M (packet L) j := by
    apply (ready_packet M L j).mpr
    intro u hu
    obtain ⟨_,⟨b,hb,_⟩,ht⟩ := h u hu
    rw [constructorComplete hb ht]
    simp
  simp [test,hr]

theorem pending (M : Machine) (j : ℕ) : test M [] j = [] := by
  simp [test,ready]

end SantaClaus.Sparse
