import Algorithms.SC.Frame
import SantaClaus.Applications.BinaryReplacement

/-! Serialization of the incidence table and the local computation of every
entry of the split scheduling layout. A gate is indexed by its original
gate number and its position along the private chain. -/
noncomputable section
namespace SantaClaus.ScheduleLayout
open Complexity Sum

def flag (P : Prop) [Decidable P] : Word := if P then [true] else []

def gateTable (N : WideNet) : Word :=
  tab fun g : Fin N.G => tab fun a : N.Good => flag (a ∈ N.choices g)

def slotTable (N : WideNet) : Word :=
  tab fun j : Fin (N.O * (N.D+1)) =>
    tab fun a : N.Good => flag (N.gift (finProdFinEquiv.symm j) = some a)

/-- Unary headers, then two row-major incidence matrices. Slot zero
is the ordinary agent's own good, or the empty row at the root. -/
def wideBits (N : WideNet) : Word :=
  pack [List.replicate N.G true, List.replicate N.O true,
    List.replicate N.M true, List.replicate N.D true, gateTable N, slotTable N]

def dim (i : ℕ) (z : Word) := (fieldAt z i).length

def machines (z : Word) : ℕ :=
  dim 2 z + 1 + dim 0 z * dim 2 z + dim 1 z

def jobs (z : Word) : ℕ :=
  dim 0 z * (dim 2 z + 1) + dim 1 z * (dim 3 z + 1)

abbrev marked (z : Word) (h j i : ℕ) : Prop :=
  (fieldAt (fieldAt (fieldAt z h) j) i).length = 1

def small (D : ℕ) : Word :=
  true :: pack [[false], natBits 1, natBits D]

def timed (p : Option ℚ) : Word :=
  match p with
  | none => [false]
  | some t => true :: ratBits t

def cell (z : Word) (j i : ℕ) : Word :=
  let m := dim 2 z
  let D := dim 3 z
  let G := dim 0 z
  let cut := G*(m+1)
  let priv := m+1+G*m
  if j < cut then
    if i < m+1 then
      if j%(m+1) = i ∧ marked z 4 (j/(m+1)) i then timed (some 1) else [false]
    else
      let k := i-(m+1)
      if i < priv ∧ j/(m+1) = k/m ∧ (k%m = j%(m+1) ∨ k%m+1 = j%(m+1))
      then timed (some 1) else [false]
  else
    let t := j-cut
    if i < m+1 then
      if marked z 5 t i then timed (some 1) else [false]
    else if i = priv + t/(D+1) then
      if t%(D+1) = 0 then timed (some 1) else small D
    else [false]

theorem headers (N : WideNet) :
    dim 0 (wideBits N) = N.G ∧ dim 1 (wideBits N) = N.O ∧
    dim 2 (wideBits N) = N.M ∧ dim 3 (wideBits N) = N.D := by
  unfold dim wideBits
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [fieldAt_pack _ _ (by simp)] <;> simp

theorem gateMarked (N : WideNet) (g : Fin N.G) (a : N.Good) :
    marked (wideBits N) 4 g a ↔ a ∈ N.choices g := by
  have h : fieldAt (wideBits N) 4 = gateTable N := by
    unfold wideBits
    rw [fieldAt_pack _ _ (by simp)]
    rfl
  rw [marked, h, gateTable, fieldAt_tab, fieldAt_tab]
  simp [flag]
  split <;> simp_all

theorem slotMarked (N : WideNet) (s : N.Slot) (a : N.Good) :
    marked (wideBits N) 5 (finProdFinEquiv s) a ↔ N.gift s = some a := by
  have h : fieldAt (wideBits N) 5 = slotTable N := by
    unfold wideBits
    rw [fieldAt_pack _ _ (by simp)]
    rfl
  rw [marked, h, slotTable, fieldAt_tab, fieldAt_tab]
  simp [flag]
  split <;> simp_all

theorem small_exact (D : ℕ) (hd : 0 < D) :
    small D = timed (some (1 / (D:ℚ))) := by
  have hd' : (0:ℚ) < D := by exact_mod_cast hd
  simp [small, timed, ratBits, one_div, Rat.num_inv, Rat.den_inv, hd.ne',
    Int.sign_eq_one_iff_pos.mpr (show (0:ℤ) < D by exact_mod_cast hd), not_lt.mpr (inv_pos.mpr hd').le]

theorem dimensions (N : WideNet) :
    machines (wideBits N) = N.splitNet.table.m ∧
    jobs (wideBits N) = N.splitNet.table.jobs := by
  obtain ⟨hg, ho, hm, hd⟩ := headers N
  rw [machines, jobs, hg, ho, hm, hd]
  exact ⟨rfl, rfl⟩

theorem layout_fp :
    UnaryFn machines ∧ UnaryFn jobs ∧
    ∀ {w : Word → Word} {j i : Word → ℕ}, w ∈ FP → UnaryFn j → UnaryFn i →
      (fun z => cell (w z) (j z) (i z)) ∈ FP := by
  have dim_fp (i : ℕ) : UnaryFn (dim i) :=
    UnaryFn.length (fieldAt_fp id_mem_FP (UnaryFn.const i))
  have one := UnaryFn.const 1
  refine ⟨(((dim_fp 2).add one).add ((dim_fp 0).mul (dim_fp 2))).add (dim_fp 1),
    ((dim_fp 0).mul ((dim_fp 2).add one)).add ((dim_fp 1).mul ((dim_fp 3).add one)), ?_⟩
  intro w j i hw hj hi
  have marked_fp (h : ℕ) {a : Word → ℕ} (ha : UnaryFn a) :
      FPPred fun z => marked (w z) h (a z) (i z) :=
    FPPred.eq (UnaryFn.length (fieldAt_fp (fieldAt_fp
      (fieldAt_fp hw (UnaryFn.const h)) ha) hi)) one
  have m := (dim_fp 2).comp hw
  have d := (dim_fp 3).comp hw
  have g := (dim_fp 0).comp hw
  have m1 := m.add one
  have cut := g.mul m1
  have priv := m1.add (g.mul m)
  have k := hi.sub m1
  have t := hj.sub cut
  have hsmall : (fun z => small (dim 3 (w z))) ∈ FP := by
    change (fun z => [true] ++ (frame [false] ++ (frame (natBits 1) ++
      (frame (natBits (dim 3 (w z))) ++ [])))) ∈ FP
    exact Cobham.appendFn_mem_FP (constFn_mem_FP _) (Cobham.appendFn_mem_FP
      (constFn_mem_FP _) (Cobham.appendFn_mem_FP (constFn_mem_FP _)
        (Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP d)) (constFn_mem_FP _))))
  have yes := constFn_mem_FP (timed (some 1))
  have no := constFn_mem_FP [false]
  have horig := (FPPred.eq (hj.mod m1) hi).and (marked_fp 4 (hj.div m1))
  have hlink := (FPPred.lt hi priv).and ((FPPred.eq (hj.div m1) (k.div m)).and
    ((FPPred.eq (k.mod m) (hj.mod m1)).or (FPPred.eq ((k.mod m).add one) (hj.mod m1))))
  have hgate := (FPPred.lt hi m1).ite_mem_FP (horig.ite_mem_FP yes no)
    (hlink.ite_mem_FP yes no)
  have hpriv := (FPPred.eq hi (priv.add (t.div (d.add one)))).ite_mem_FP
    ((FPPred.eq (t.mod (d.add one)) (UnaryFn.const 0)).ite_mem_FP yes hsmall) no
  have hslot := (FPPred.lt hi m1).ite_mem_FP ((marked_fp 5 t).ite_mem_FP yes no) hpriv
  exact (FPPred.lt hj cut).ite_mem_FP hgate hslot

theorem gateOld (N : WideNet) (g : Fin N.G) (b a : N.Good) :
    N.splitNet.permitted (inl (N.nodeIdx (g,b))) (inl (N.old a)) ↔
      b = a ∧ a ∈ N.choices g := by
  change _ ∈ N.row (N.nodeIdx.symm (N.nodeIdx (g,b))).1
    (N.nodeIdx.symm (N.nodeIdx (g,b))).2 ↔ _
  rw [Equiv.symm_apply_apply]
  simp [WideNet.row, Sum.exists, WideNet.join, WideNet.old, chainStep]

theorem gateLink (N : WideNet) (g h : Fin N.G) (b : N.Good) (k : N.Link) :
    N.splitNet.permitted (inl (N.nodeIdx (g,b))) (inl (N.goodIdx (inr (h,k)))) ↔
      g = h ∧ (k.castSucc = b ∨ k.succ = b) := by
  change _ ∈ N.row (N.nodeIdx.symm (N.nodeIdx (g,b))).1
    (N.nodeIdx.symm (N.nodeIdx (g,b))).2 ↔ _
  rw [Equiv.symm_apply_apply]
  simp [WideNet.row, Sum.exists, WideNet.join, WideNet.old, chainStep]
  exact and_comm

theorem slotOld (N : WideNet) (s : N.Slot) (a : N.Good) :
    N.splitNet.permitted (inr s) (inl (N.old a)) ↔ N.gift s = some a := by
  rcases s with ⟨i,d⟩
  cases d using Fin.cases
  · simp [ScheduleNet.permitted, ScheduleNet.gift, WideNet.splitNet,
      WideNet.gift, WideNet.old]
  · simp [ScheduleNet.permitted, ScheduleNet.gift, WideNet.splitNet,
      WideNet.gift, WideNet.old]

theorem slotLink (N : WideNet) (s : N.Slot) (g : Fin N.G) (k : N.Link) :
    ¬N.splitNet.permitted (inr s) (inl (N.goodIdx (inr (g,k)))) := by
  rcases s with ⟨i,d⟩
  cases d using Fin.cases
  · simp [ScheduleNet.permitted, ScheduleNet.gift, WideNet.splitNet,
      WideNet.old]
  · simp [ScheduleNet.permitted, ScheduleNet.gift, WideNet.splitNet,
      WideNet.old]

theorem gateCell (N : WideNet) (a : N.Node) (i : N.splitNet.Mach) :
    cell (wideBits N) (N.splitNet.jobIdx (inl (N.nodeIdx a))) (N.splitNet.machIdx i) =
      timed (N.splitNet.dur (inl (N.nodeIdx a)) i) := by
  rcases a with ⟨g,b⟩
  let j := N.nodeIdx (g,b)
  have hj : (N.splitNet.jobIdx (inl (N.nodeIdx (g,b)))).val = j.val := rfl
  have hcut : j.val < N.G*(N.M+1) := j.isLt
  have hdiv : j.val / (N.M+1) = g.val :=
    congrArg (fun p : N.Node => p.1.val) (N.nodeIdx.symm_apply_apply (g,b))
  have hmod : j.val % (N.M+1) = b.val :=
    congrArg (fun p : N.Node => p.2.val) (N.nodeIdx.symm_apply_apply (g,b))
  obtain ⟨hg, _, hm, hd⟩ := headers N
  dsimp only [cell]
  rw [hg, hm, hd, hj, ite_eq_left hcut, hdiv, hmod]
  rcases i with a | i
  · obtain ⟨u, rfl⟩ := N.goodIdx.surjective a
    rcases u with a | ⟨h,k⟩
    · have hi : (N.splitNet.machIdx (inl (N.goodIdx (inl a)))).val = a.val := rfl
      rw [hi, ite_eq_left a.isLt, ScheduleNet.dur]
      have hp := gateOld N g b a
      unfold WideNet.old at hp
      simp only [gateMarked N g a, hp, Fin.ext_iff, ScheduleNet.cost]
      split <;> rfl
    · let l := finProdFinEquiv (h,k)
      have hi : (N.splitNet.machIdx (inl (N.goodIdx (inr (h,k))))).val = N.M+1+l.val := rfl
      have h₁ : ¬N.M+1+l.val < N.M+1 := by omega
      have h₂ : N.M+1+l.val < N.M+1+N.G*N.M := Nat.add_lt_add_left l.isLt _
      have hl : l.val / N.M = h.val :=
        congrArg (fun p : Fin N.G × N.Link => p.1.val) (finProdFinEquiv.symm_apply_apply (h,k))
      have hl' : l.val % N.M = k.val :=
        congrArg (fun p : Fin N.G × N.Link => p.2.val) (finProdFinEquiv.symm_apply_apply (h,k))
      rw [hi, ite_eq_right h₁, ScheduleNet.dur]
      simp only [Nat.add_sub_cancel_left, h₂, true_and, hl, hl', gateLink N g h b k,
        Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, ScheduleNet.cost]
      split <;> rfl
  · have hi : (N.splitNet.machIdx (inr i)).val = N.M+1+N.G*N.M+i.val := rfl
    rw [hi, ite_eq_right (by omega), ite_eq_right (fun h => by have := h.1; omega), ScheduleNet.dur]
    rw [ite_eq_right (by simp [ScheduleNet.permitted])]
    rfl

theorem ordinaryCell (N : WideNet) (s : N.Slot) (i : N.splitNet.Mach) :
    cell (wideBits N) (N.splitNet.jobIdx (inr s)) (N.splitNet.machIdx i) =
      timed (N.splitNet.dur (inr s) i) := by
  let j := finProdFinEquiv s
  let c := N.G*(N.M+1)
  have hj : (N.splitNet.jobIdx (inr s)).val = c + j.val := rfl
  have hcut : ¬c + j.val < N.G*(N.M+1) := by unfold c; omega
  have hdiv : j.val / (N.D+1) = s.1.val :=
    congrArg (fun p : N.Slot => p.1.val) (finProdFinEquiv.symm_apply_apply s)
  have hmod : j.val % (N.D+1) = s.2.val :=
    congrArg (fun p : N.Slot => p.2.val) (finProdFinEquiv.symm_apply_apply s)
  obtain ⟨hg, _, hm, hd⟩ := headers N
  dsimp only [cell]
  rw [hg, hm, hd, hj, ite_eq_right hcut]
  have he : c + j.val - N.G*(N.M+1) = j.val := Nat.add_sub_cancel_left _ _
  rw [he, hdiv, hmod]
  rcases i with a | i
  · obtain ⟨u, rfl⟩ := N.goodIdx.surjective a
    rcases u with a | ⟨g,k⟩
    · have hi : (N.splitNet.machIdx (inl (N.goodIdx (inl a)))).val = a.val := rfl
      rw [hi, ite_eq_left a.isLt, ScheduleNet.dur]
      have hp := slotOld N s a
      unfold WideNet.old at hp
      simp only [j, slotMarked N s a, hp, ScheduleNet.cost]
      split <;> rfl
    · let l := finProdFinEquiv (g,k)
      have hi : (N.splitNet.machIdx (inl (N.goodIdx (inr (g,k))))).val = N.M+1+l.val := rfl
      have hlt : l.val < N.G*N.M := l.isLt
      rw [hi, ite_eq_right (by omega), ite_eq_right (by omega), ScheduleNet.dur,
        ite_eq_right (slotLink N s g k)]
      rfl
  · have hi : (N.splitNet.machIdx (inr i)).val = N.M+1+N.G*N.M+i.val := rfl
    rw [hi, ite_eq_right (by omega), ScheduleNet.dur]
    have hD : 0 < N.D := by have := N.large; omega
    rw [small_exact _ hD]
    have hp : N.splitNet.permitted (inr s) (inr i) ↔ i.val = s.1.val := by
      change s.1 = i ↔ _
      rw [eq_comm, Fin.ext_iff]
    simp only [Nat.add_left_cancel_iff, hp, ScheduleNet.cost, Fin.ext_iff, Fin.val_zero]
    split <;> first | rfl | split <;> rfl

-- uses: gateCell ordinaryCell
theorem cell_exact (N : WideNet) (j : Fin N.splitNet.table.jobs)
    (i : Fin N.splitNet.table.m) :
    cell (wideBits N) j i = timed (N.splitNet.table.duration j i) := by
  obtain ⟨j, rfl⟩ := N.splitNet.jobIdx.surjective j
  obtain ⟨i, rfl⟩ := N.splitNet.machIdx.surjective i
  change _ = timed (N.splitNet.dur
    (N.splitNet.jobIdx.symm (N.splitNet.jobIdx j))
    (N.splitNet.machIdx.symm (N.splitNet.machIdx i)))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases j with a | s
  · obtain ⟨b, rfl⟩ := N.nodeIdx.surjective a
    exact gateCell N b i
  · exact ordinaryCell N s i

end SantaClaus.ScheduleLayout
