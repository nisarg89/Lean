import EF1FPO.StronglyPolynomial.ParametricBracketRAM
import EF1FPO.StronglyPolynomial.RecordedRivals
import OAI.Optimization.LinearProgramming.RAM.CallableBootOps
import OAI.Optimization.LinearProgramming.RAM.StrideCopy

/-! Preserve the bracket's local registers across a strict oracle call,
including the cold bit machine and the numerical scalar scrub. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace EF1FPO.BracketSpill

open OAI.Optimization.LinearProgramming RAM RAM.Callable
abbrev Mem := Memory ℚ

def bracket : V5ParametricBracketRAM.Layout := ⟨480,500⟩
def slots : List (ℕ × ℕ) := [(500,700),(501,718),(502,720),(503,722),
  (504,702),(505,724),(506,726),(507,728)]
def spillOps : List Boot.AddressOp := (slots.map fun (j,b) => .copy b j)++
  [.set 686 0,.set 688 0,.set 710 480,.copy 712 704,.set 716 9]
def recoverOps : List Boot.AddressOp := (slots.map fun (j,b) => .copy j b)++
  [.copy 505 688,.copy 710 704,.set 712 480,.set 716 9]
def copySpan : Block := StrideCopy.block false 710 712 714 716 40 1 1
def save : Block := .seq (Boot.program spillOps) copySpan
def restore : Block := .seq (.op (.copy 37 483)) <| .seq (Boot.program recoverOps) <|
  .seq copySpan (.straight [.copy 483 37,.load 486 690])

def saveIndex (j : ℕ) : Prop := j ∈ (slots.map Prod.snd)++[686,688,710,712,714,716]
def restoreIndex (j : ℕ) : Prop := j ∈ (slots.map Prod.fst)++[710,712,714,716]

structure Saved (s t : Mem) : Prop where
  localData : ∀ j < 9, t.data (s.index 704+j) = s.data (480+j)
  localIndex : ∀ p ∈ slots, t.index p.2 = s.index p.1
  dataFrame : ∀ r, r ≠ 40 → (r < s.index 704 ∨ s.index 704+9 ≤ r) → t.data r = s.data r
  indexFrame : ∀ r, ¬saveIndex r → t.index r = s.index r
  init : RecordedRivals.External t none []

structure Restored (start finish t : Mem) : Prop where
  localData : ∀ j < 9, j ≠ 3 → j ≠ 6 → t.data (480+j) = start.data (480+j)
  localIndex : ∀ p ∈ slots, p.1 ≠ 505 → t.index p.1 = start.index p.1
  verdict : t.data 483 = finish.data 483
  capture : t.data 486 = finish.data (finish.index 690)
  found : t.index 505 = finish.index 688
  dataFrame : ∀ r, r ≠ 37 → r ≠ 40 → (r < 480 ∨ 489 ≤ r) → t.data r = finish.data r
  indexFrame : ∀ r, ¬restoreIndex r → t.index r = finish.index r

private theorem copy_run (P : ℚ → Prop) (m : Mem) (A B : ℕ)
    (safe : m.AllData P) (src : m.index 710 = A) (dest : m.index 712 = B)
    (size : m.index 716 = 9) (a : 40 < A) (b : 40 < B)
    (apart : A+9 ≤ B ∨ B+9 ≤ A) :
    ∃ t, Block.Eval (Memory.AllData P) copySpan m 65 t ∧
      (∀ j < 9, t.data (B+j) = m.data (A+j)) ∧
      (∀ j, j ≠ 40 → (j < B ∨ B+9 ≤ j) → t.data j = m.data j) ∧
      ∀ j, j ≠ 710 → j ≠ 712 → j ≠ 714 → t.index j = m.index j := by
  obtain ⟨t,run,values,frame,_,_,_,index⟩ := StrideCopy.block_correct P m false
    710 712 714 716 40 1 1 9 safe size (by decide) (by decide) (by intro h; cases h)
    (by intro j hj; simp [StrideCopy.address_forward,src]; omega)
    (by intro j hj; simp [StrideCopy.address_forward,dest]; omega)
    (by intro k j hkj hj; simp [StrideCopy.address_forward,src,dest]; omega)
  refine ⟨t,run,?_,?_,index⟩
  · simpa [StrideCopy.address_forward,src,dest] using values
  · intro j h outside
    apply frame j h
    intro k hk
    simp [StrideCopy.address_forward,dest]
    omega

theorem save_run (m : Mem) (P : ℚ → Prop) (safe : m.AllData P) (hi : 600 ≤ m.index 704) :
    ∃ t, Block.Eval (Memory.AllData P) save m 78 t ∧ Saved m t := by
  let a := Boot.applyOps spillOps m
  have op := Boot.ops_spec P spillOps m safe
  have src : a.index 710 = 480 := by
    simp [a,spillOps,slots,Boot.applyOps,Boot.AddressOp.apply]
  have dst : a.index 712 = m.index 704 := by
    simp [a,spillOps,slots,Boot.applyOps,Boot.AddressOp.apply]
  have size : a.index 716 = 9 := by
    simp [a,spillOps,slots,Boot.applyOps,Boot.AddressOp.apply]
  obtain ⟨t,run,vals,dat,ix⟩ := copy_run P a 480 (m.index 704) op.safe_end src dst size
    (by decide) (by omega) (.inl (by omega))
  refine ⟨t,op.seq run,⟨?_,?_,?_,?_,?_⟩⟩
  · intro j hj
    simpa [a] using vals j hj
  · intro p hp
    simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rw [ix _ (by decide) (by decide) (by decide)] <;>
      simp [a,spillOps,slots,Boot.applyOps,Boot.AddressOp.apply]
  · intro r low span
    simpa [a] using dat r low span
  · intro r hr
    simp [saveIndex,slots,not_or] at hr
    rw [ix _ (by tauto) (by tauto) (by tauto)]
    simp [a,spillOps,slots,Boot.applyOps,Boot.AddressOp.apply,hr]
  · have init (j : ℕ) (h : j=686 ∨ j=688) : t.index j = 0 := by
      rcases h with rfl|rfl <;> rw [ix _ (by decide) (by decide) (by decide)] <;>
        simp [a,spillOps,slots,Boot.applyOps,Boot.AddressOp.apply]
    exact ⟨init _ (.inl rfl),init _ (.inr rfl)⟩

theorem restore_run (start finish : Mem) (P : ℚ → Prop) (safe : finish.AllData P)
    (hi : 600 ≤ finish.index 704) (captureHi : 600 ≤ finish.index 690)
    (words : ∀ j < 9, finish.data (finish.index 704+j) = start.data (480+j))
    (headers : ∀ p ∈ slots, finish.index p.2 = start.index p.1) :
    ∃ t, Block.Eval (Memory.AllData P) restore finish 80 t ∧ Restored start finish t := by
  let q := finish.putData 37 (finish.data 483)
  have qSafe : q.AllData P := safe.putData _ (safe 483)
  have hold : Block.Eval (Memory.AllData P) (.op (.copy 37 483)) finish 1 q :=
    .op_copy _ _ _ safe qSafe
  let a := Boot.applyOps recoverOps q
  have op := Boot.ops_spec P recoverOps q qSafe
  have src : a.index 710 = finish.index 704 := by
    simp [a,q,recoverOps,slots,Boot.applyOps,Boot.AddressOp.apply]
  have dst : a.index 712 = 480 := by
    simp [a,recoverOps,slots,Boot.applyOps,Boot.AddressOp.apply]
  have size : a.index 716 = 9 := by
    simp [a,recoverOps,slots,Boot.applyOps,Boot.AddressOp.apply]
  obtain ⟨t,run,vals,dat,ix⟩ := copy_run P a (finish.index 704) 480 op.safe_end src dst size
    (by omega) (by decide) (.inr (by omega))
  have valT : t.data 37 = finish.data 483 := by
    rw [dat _ (by decide) (.inl (by decide))]
    simp [a,q]
  have addr : t.index 690 = finish.index 690 := by
    rw [ix _ (by decide) (by decide) (by decide)]
    simp [a,q,recoverOps,slots,Boot.applyOps,Boot.AddressOp.apply]
  have cap : t.data (t.index 690) = finish.data (finish.index 690) := by
    rw [addr,dat _ (by omega) (.inr (by omega))]
    simp [a,q,show finish.index 690 ≠ 37 by omega]
  let u := t.putData 483 (finish.data 483)
  let v := u.putData 486 (finish.data (finish.index 690))
  have hU : u.AllData P := run.safe_end.putData _ (safe _)
  have hV : v.AllData P := hU.putData _ (safe _)
  have step : Block.Eval (Memory.AllData P) (.op (.copy 483 37)) t 1 u := by
    simpa only [valT] using Block.Eval.op_copy t 483 37 run.safe_end
      (run.safe_end.putData _ (run.safe_end _))
  have back : Block.Eval (Memory.AllData P) (.op (.load 486 690)) u 1 v := by
    have value : u.data (u.index 690) = finish.data (finish.index 690) := by
      change (t.putData 483 (finish.data 483)).data (t.index 690) = _
      rw [Memory.putData_ne _ (by rw [addr]; omega) _,cap]
    simpa only [value] using Block.Eval.op_load u 486 690 hU (hU.putData _ (hU _))
  refine ⟨v,hold.seq (op.seq (run.seq (step.seq (back.seq (.skip hV))))),⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro j hj notVerdict notCapture
    have n37 : finish.index 704+j ≠ 37 := by omega
    simp [v,u,show 480+j ≠ 483 by omega,show 480+j ≠ 486 by omega,vals j hj,a,q,n37,words j hj]
  · intro p hp hn
    change t.index p.1 = _
    have h := headers p hp
    simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | contradiction | (
      rw [ix _ (by decide) (by decide) (by decide)]
      simpa [a,q,recoverOps,slots,Boot.applyOps,Boot.AddressOp.apply] using h)
  · simp [v,u]
  · simp [v]
  · change t.index 505 = _
    rw [ix _ (by decide) (by decide) (by decide)]
    simp [a,q,recoverOps,slots,Boot.applyOps,Boot.AddressOp.apply]
  · intro r n37 n40 free
    simp [v,u,show r ≠ 483 by omega,show r ≠ 486 by omega,dat r n40 free,a,q,n37]
  · intro r free
    change t.index r = _
    simp [restoreIndex,slots,not_or] at free
    rw [ix _ (by tauto) (by tauto) (by tauto)]
    simp [a,q,recoverOps,slots,Boot.applyOps,Boot.AddressOp.apply,free]

end EF1FPO.BracketSpill
