import SantaClaus.Applications.ScheduleLayout

/-! A variable number of target candidates per gate. The same bounded
scan can handle inactive candidates and alternative lists with repeats. -/
noncomputable section
namespace SantaClaus.IncidenceList
open Complexity ScheduleLayout

structure Targets (N : WideNet) where
  count : Fin N.G → ℕ
  aim : ∀ j, Fin (count j) → Option N.Good
  exactRow : ∀ j a, a ∈ N.choices j ↔ ∃ k, aim j k = some a

def label {m : ℕ} : Option (Fin m) → Word
  | none => []
  | some a => List.replicate (a.val+1) true

variable {N : WideNet}

def candidates (t : Targets N) (j : Fin N.G) : Word :=
  pack [List.replicate (t.count j) true, tab fun k => label (t.aim j k)]

def source (t : Targets N) : Word :=
  pack [List.replicate N.G true, List.replicate N.O true, List.replicate N.M true,
    List.replicate N.D true, tab (candidates t), tab (fun i : Fin (N.O*(N.D+1)) =>
      label (N.gift (finProdFinEquiv.symm i)))]

def gateHit (z : Word) (j a : ℕ) : Prop :=
  let v := fieldAt (fieldAt z 4) j
  ∃ k < dim 0 v, (fieldAt (fieldAt v 1) k).length = a+1

def slotHit (z : Word) (j a : ℕ) : Prop :=
  (fieldAt (fieldAt z 5) j).length = a+1

def slots (z : Word) := dim 1 z * (dim 3 z+1)
def width (z : Word) := dim 2 z + 1

theorem dimensions (t : Targets N) :
    (∀ i < 4, fieldAt (source t) i = fieldAt (wideBits N) i) ∧
    dim 0 (source t) = N.G ∧ slots (source t) = N.O*(N.D+1) ∧
    width (source t) = N.M+1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> unfold source wideBits <;>
      rw [fieldAt_pack _ _ (by simp), fieldAt_pack _ _ (by simp)] <;> rfl
  · unfold dim source
    rw [fieldAt_pack _ _ (by simp)]
    simp
  · unfold slots dim source
    rw [fieldAt_pack _ _ (by simp), fieldAt_pack _ _ (by simp)]
    simp
  · unfold width dim source
    rw [fieldAt_pack _ _ (by simp)]
    simp

theorem label_exact {m : ℕ} (x : Option (Fin m)) (a : Fin m) :
    (label x).length = a.val+1 ↔ x = some a := by
  cases x <;> simp [label, Fin.ext_iff]

-- uses: label_exact
theorem targets_exact (t : Targets N) :
    (∀ j : Fin N.G, ∀ a : N.Good, gateHit (source t) j a ↔ a ∈ N.choices j) ∧
    (∀ j : Fin (N.O*(N.D+1)), ∀ a : N.Good, slotHit (source t) j a ↔
      N.gift (finProdFinEquiv.symm j) = some a) := by
  constructor
  · intro j a
    have hg : fieldAt (source t) 4 = tab (candidates t) := by
      unfold source
      rw [fieldAt_pack _ _ (by simp)]
      rfl
    have hc : dim 0 (candidates t j) = t.count j := by
      unfold candidates dim
      rw [fieldAt_pack _ _ (by simp)]
      simp
    have ht : fieldAt (candidates t j) 1 = tab (fun k => label (t.aim j k)) := by
      unfold candidates
      rw [fieldAt_pack _ _ (by simp)]
      rfl
    dsimp only [gateHit]
    rw [hg, fieldAt_tab, hc, ht, t.exactRow]
    constructor
    · rintro ⟨k,hk,he⟩
      let i : Fin (t.count j) := ⟨k,hk⟩
      refine ⟨i, (label_exact _ _).mp ?_⟩
      rw [← fieldAt_tab (fun u => label (t.aim j u)) i]
      exact he
    · rintro ⟨k,he⟩
      refine ⟨k,k.isLt,?_⟩
      rw [fieldAt_tab, label_exact]
      exact he
  · intro j a
    have h : fieldAt (source t) 5 = tab (fun i : Fin (N.O*(N.D+1)) =>
        label (N.gift (finProdFinEquiv.symm i))) := by
      unfold source
      rw [fieldAt_pack _ _ (by simp)]
      rfl
    rw [slotHit, h, fieldAt_tab, label_exact]

theorem targets_fp : UnaryFn (dim 0) ∧ UnaryFn slots ∧ UnaryFn width ∧
    ∀ {w : Word → Word} {j a : Word → ℕ}, w ∈ FP → UnaryFn j → UnaryFn a →
      (FPPred fun z => gateHit (w z) (j z) (a z)) ∧
      (FPPred fun z => slotHit (w z) (j z) (a z)) := by
  have dim_fp (i : ℕ) : UnaryFn (dim i) :=
    UnaryFn.length (fieldAt_fp id_mem_FP (UnaryFn.const i))
  have one := UnaryFn.const 1
  refine ⟨dim_fp 0, (dim_fp 1).mul ((dim_fp 3).add one), (dim_fp 2).add one, ?_⟩
  intro w j a hw hj ha
  have hrow := fieldAt_fp (fieldAt_fp hw (UnaryFn.const 4)) hj
  have hcnt := (dim_fp 0).comp hrow
  have htable := fieldAt_fp hrow (UnaryFn.const 1)
  have hk := UnaryFn.length (fieldAt_fp (mem_FP_comp Cobham.fstBlock_mem_FP htable)
    UnaryFn.index)
  have hg := FPPred.exists_lt hcnt (FPPred.eq hk (ha.lift.add one))
  constructor
  · simpa only [pairFst_pair, pairSnd_pair, List.length_replicate, gateHit,
      Function.comp_def] using hg
  · exact FPPred.eq (UnaryFn.length (fieldAt_fp (fieldAt_fp hw (UnaryFn.const 5)) hj))
      (ha.add one)

end SantaClaus.IncidenceList
