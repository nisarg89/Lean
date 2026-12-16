import SantaClaus.Applications.ScheduleLayout
import SantaClaus.Gap.AllocationTable

/-! Compute each rational valuation directly from the unsplit incidence
matrices that also serve as the input to the scheduling conversion. -/
noncomputable section
namespace SantaClaus.AllocationLayout
open Complexity ScheduleLayout Sum

def agents (z : Word) := dim 0 z + dim 1 z
def goods (z : Word) := dim 2 z + 1

def outgoing (z : Word) (i a : ℕ) : Prop :=
  ∃ d < dim 3 z, marked z 5 (d+1+(dim 3 z+1)*i) a

open Classical in
def value (z : Word) (i a : ℕ) : Word :=
  let x := i - dim 0 z
  if i < dim 0 z then
    if marked z 4 i a then ratBits 1 else ratBits 0
  else if marked z 5 ((dim 3 z+1)*x) a then ratBits 1
  else if outgoing z x a then (small (dim 3 z)).drop 1 else ratBits 0

-- uses: headers
theorem size_exact (N : WideNet) :
    agents (wideBits N) = N.instanceSC.n ∧ goods (wideBits N) = N.instanceSC.m := by
  obtain ⟨hg, ho, hm, _⟩ := headers N
  rw [agents, goods, hg, ho, hm]
  exact ⟨rfl, rfl⟩

theorem value_fp : UnaryFn agents ∧ UnaryFn goods ∧
    ∀ {w : Word → Word} {j i : Word → ℕ}, w ∈ FP → UnaryFn j → UnaryFn i →
      (fun z => value (w z) (j z) (i z)) ∈ FP := by
  classical
  have dim_fp (i : ℕ) : UnaryFn (dim i) :=
    UnaryFn.length (fieldAt_fp id_mem_FP (UnaryFn.const i))
  have one := UnaryFn.const 1
  refine ⟨(dim_fp 0).add (dim_fp 1), (dim_fp 2).add one, ?_⟩
  intro w j i hw hj hi
  have mark {y : Word → Word} (hy : y ∈ FP) (h : ℕ) {a b : Word → ℕ}
      (ha : UnaryFn a) (hb : UnaryFn b) : FPPred fun z => marked (y z) h (a z) (b z) :=
    FPPred.eq (UnaryFn.length (fieldAt_fp (fieldAt_fp
      (fieldAt_fp hy (UnaryFn.const h)) ha) hb)) one
  have g := (dim_fp 0).comp hw
  have d := (dim_fp 3).comp hw
  have base := (d.add one).mul (hj.sub g)
  have exit : FPPred fun z => outgoing (w z) (j z - dim 0 (w z)) (i z) := by
    have q := FPPred.exists_lt d (mark (mem_FP_comp Cobham.fstBlock_mem_FP hw) 5
      ((UnaryFn.index.add one).add base.lift) hi.lift)
    simpa only [pairFst_pair, pairSnd_pair, List.length_replicate, outgoing, Function.comp_def] using q
  have hsmall : (fun z => (small (dim 3 (w z))).drop 1) ∈ FP := by
    change (fun z => frame [false] ++ (frame (natBits 1) ++
      (frame (natBits (dim 3 (w z))) ++ []))) ∈ FP
    exact Cobham.appendFn_mem_FP (constFn_mem_FP _)
      (Cobham.appendFn_mem_FP (constFn_mem_FP _)
        (Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP d)) (constFn_mem_FP [])))
  have yes := constFn_mem_FP (ratBits 1)
  have no := constFn_mem_FP (ratBits 0)
  exact (FPPred.lt hj g).ite_mem_FP ((mark hw 4 hj hi).ite_mem_FP yes no)
    ((mark hw 5 base hi).ite_mem_FP yes (exit.ite_mem_FP hsmall no))

-- uses: headers slotMarked
theorem outgoing_iff (N : WideNet) (i : Fin N.O) (a : N.Good) :
    outgoing (wideBits N) i a ↔ ∃ d : Fin N.D, N.gift (i,d.succ) = some a := by
  have hd := (headers N).2.2.2
  rw [outgoing, hd]
  constructor
  · rintro ⟨d, hd', hm⟩
    let j : Fin N.D := ⟨d,hd'⟩
    exact ⟨j, (slotMarked N (i,j.succ) a).mp hm⟩
  · rintro ⟨d, hm⟩
    exact ⟨d, d.isLt, (slotMarked N (i,d.succ) a).mpr hm⟩

open Classical in
theorem ordinaryValue (N : WideNet) (sep : N.separated) (i : Fin N.O) (a : N.Good) :
    N.rowValue (inr i) a = if N.gift (i,0) = some a then 1
      else if ∃ d : Fin N.D, N.gift (i,d.succ) = some a then 1 / (N.D:ℚ) else 0 := by
  classical
  have single (d : Fin (N.D+1)) (h : N.gift (i,d) = some a) :
      N.rowValue (inr i) a = N.weight d := by
    rw [WideNet.rowValue, Finset.sum_eq_single d, ite_eq_left h]
    · intro b _ hbd
      exact ite_eq_right fun hb => hbd (sep i b d a hb h)
    · simp
  split
  · rename_i h
    rw [single 0 h]
    simp [WideNet.weight]
  · rename_i h
    split
    · rename_i hm
      obtain ⟨d, hd⟩ := hm
      rw [single _ hd]
      simp [WideNet.weight]
    · rename_i hn
      rw [WideNet.rowValue]
      apply Finset.sum_eq_zero
      intro d hmem
      clear hmem
      apply ite_eq_right
      cases d using Fin.cases
      · exact h
      · rename_i k
        exact fun he => hn ⟨k, he⟩

-- uses: headers gateMarked slotMarked small_exact outgoing_iff ordinaryValue
theorem value_exact (N : WideNet) (sep : N.separated) (i : Fin N.instanceSC.n)
    (a : Fin N.instanceSC.m) :
    value (wideBits N) i a = ratBits (N.instanceSC.v i a) := by
  classical
  obtain ⟨hg, _, _, hd⟩ := headers N
  obtain ⟨j, rfl⟩ := N.agentIdx.surjective i
  change _ = ratBits (N.rowValue (N.agentIdx.symm (N.agentIdx j)) a)
  rw [Equiv.symm_apply_apply]
  dsimp only [value]
  rw [hg, hd]
  rcases j with j | j
  · have hj : (N.agentIdx (inl j)).val = j.val := rfl
    rw [hj, ite_eq_left j.isLt, WideNet.rowValue]
    simp only [gateMarked N j a]
    split <;> rfl
  · have hj : (N.agentIdx (inr j)).val = N.G + j.val := rfl
    have hD : 0 < N.D := by have := N.large; omega
    have hown : marked (wideBits N) 5 ((N.D+1)*j.val) a ↔ N.gift (j,0) = some a := by
      have he : (finProdFinEquiv ((j,0) : N.Slot)).val = (N.D+1)*j.val := by
        change 0 + _ = _
        rw [zero_add]
      rw [← he, slotMarked]
    rw [hj, ite_eq_right (by omega), Nat.add_sub_cancel_left, ordinaryValue N sep]
    simp only [hown, outgoing_iff N j a, small_exact _ hD]
    split <;> first | rfl | split <;> rfl

end SantaClaus.AllocationLayout
