import SantaClaus.Hardness.SparseTest
import SantaClaus.Hardness.SparsePadding
import SantaClaus.Applications.MinRandomContracts

/-! A fixed satisfiable leaf is enough for a shared random tape. -/
noncomputable section
namespace SantaClaus.Sparse
open Complexity
open scoped Classical ENNReal

def wins (M : RandomMachine) (x c : Word) :=
  (tapeResult M x c)[1]?.getD false = true

def someLeaf (M : RandomMachine) (p c : Word) :=
  ∃ i < packedCount (p.drop 1), wins M (fieldAt (p.drop 1) i) c

def leafTest (M : RandomMachine) (B : Word → ℕ → Word) : PaddedTest :=
  fun x j c => decide (someLeaf M (B x j) c)

theorem leafTest_fp (M : RandomMachine) {B : Word → ℕ → Word} (hb : FamilyFP B) :
    PaddedTestFP (leafTest M B) := by
  intro x c j hx hj hc
  have hd := drop_mem_FP (hb hx hj) (UnaryFn.const 1)
  have hn := packedCount_fp.comp hd
  have hw := fieldAt_fp (mem_FP_comp Cobham.fstBlock_mem_FP hd) UnaryFn.index
  have ht := tapeResult_fp M hw (mem_FP_comp Cobham.fstBlock_mem_FP hc)
  have hm := FPPred.exists_lt hn (FPPred.getBit ht (UnaryFn.const 1))
  have hp : FPPred (fun z => someLeaf M (B (x z) (j z)) (c z)) := by
    apply hm.of_iff
    intro z
    simp only [someLeaf,wins,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]
  exact hp.flag_mem_FP

theorem leaf_iff (M : RandomMachine) (L : List SATInput) (c : Word) :
    someLeaf M (packet L) c ↔ ∃ u ∈ L, wins M (satBits u) c := by
  have hn : packedCount ((packet L).drop 1) = L.length := by
    change packedCount (pack _) = _
    rw [packedCount_pack,List.length_map]
  have he (i : ℕ) (hi : i < L.length) : fieldAt ((packet L).drop 1) i = satBits L[i] := by
    change fieldAt (pack (L.map satBits)) i = _
    rw [fieldAt_pack _ i (by simpa using hi),List.getElem_map]
  rw [someLeaf,hn]
  constructor
  · rintro ⟨i,hi,h⟩
    rw [he i hi] at h
    exact ⟨_,List.getElem_mem hi,h⟩
  · rintro ⟨x,hx,hy⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨i,hi,by rw [he i hi]; exact hy⟩

theorem mass_deadline {M : RandomMachine} {x : Word} {k : ℕ} (h : HaltsBy M x k)
    (P : Word → Prop) : Mass M x P ≤ (outputBy M x P k).toReal := by
  obtain ⟨t,ht,hh⟩ := h
  have hk : t ≤ k := by exact_mod_cast ht
  have he : survival M x t = 0 := by
    simp [survival,coinMass,hh]
  have hz : (survival M x k).toReal ≤ (survival M x t).toReal := survival_antitone M x hk
  rw [he,ENNReal.toReal_zero] at hz
  have hle := mass_le_one M x (fun w => P w ∨ ¬P w)
  rw [mass_union _ _ _ _ (fun _ hp hn => hn hp)] at hle
  have hc := outputBy_le_mass M x (fun w => ¬P w) k
  linarith [survival_partition M x k P]

theorem positive_leaf {M : RandomMachine} {L : List SATInput} {k : ℕ} {a : SATInput}
    (ha : a ∈ L) (h : HaltsBy M (satBits a) k)
    (hp : 2 / 3 ≤ Mass M (satBits a) (· = [true])) :
    2 / 3 ≤ eventProb k (someLeaf M (packet L)) := by
  apply (hp.trans (mass_deadline h (· = [true]))).trans
  rw [outputBy,← eventProb_coin]
  apply bitAverage_mono
  intro c _
  split
  · rename_i he
    have hh : someLeaf M (packet L) c := by
      apply (leaf_iff M L c).mpr
      refine ⟨a,ha,?_⟩
      simp [wins,tapeResult,he.1,he.2]
    simp [hh]
  · split <;> norm_num

theorem negative_leaf {M : RandomMachine} {L : List SATInput}
    (h : ∀ a ∈ L, Mass M (satBits a) (· = [false]) = 1) :
    ∀ c, ¬ someLeaf M (packet L) c := by
  intro c hc
  obtain ⟨a,ha,hw⟩ := (leaf_iff M L c).mp hc
  by_cases he : (execute M (satBits a) c).state = none
  · have hx := halted_of_mass_one (h a ha) c he
    change (execute M (satBits a) c).revOut.reverse = [false] at hx
    simp [wins,tapeResult,he,hx] at hw
  · simp [wins,tapeResult,he] at hw

end SantaClaus.Sparse
