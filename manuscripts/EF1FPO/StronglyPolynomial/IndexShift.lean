import OAI.Optimization.LinearProgramming.RAM.CallableScopedAccess
import OAI.Optimization.LinearProgramming.RAM.CallableBootOps

/-! A unary address shift whose stride is a product of resident address
registers. Reuse the checked counted-loop invariant. -/
set_option autoImplicit false
namespace EF1FPO.IndexShift

open OAI.Optimization.LinearProgramming RAM RAM.Callable
abbrev Mem := Memory ℚ
abbrev Loop := ℕ × ℕ

def block (dst : ℕ) : List Loop → Block
  | [] => .op (.incr dst dst)
  | (ctr,size)::more => .forRange ctr size (block dst more)

def cost (m : Mem) : List Loop → ℕ
  | [] => 1
  | (_,size)::more => m.index size * (cost m more+3)+2

def offset (m : Mem) : List Loop → ℕ
  | [] => 1
  | (_,size)::more => m.index size * offset m more

def counters (xs : List Loop) := xs.map Prod.fst
def sizes (xs : List Loop) := xs.map Prod.snd

structure Layout (dst : ℕ) (xs : List Loop) : Prop where
  nodup : (dst::counters xs).Nodup
  readOnly : ∀ i ∈ sizes xs, i ∉ dst::counters xs

theorem same_inputs (m t : Mem) (xs : List Loop)
    (frame : ∀ i ∈ sizes xs, t.index i = m.index i) :
    cost t xs = cost m xs ∧ offset t xs = offset m xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih =>
    obtain ⟨ctr,size⟩ := a
    have eq := frame size (by simp [sizes])
    obtain ⟨c,o⟩ := ih (fun i hi => frame i (by simp [sizes] at *; tauto))
    simp [cost, offset, eq, c, o]

theorem block_run (P : ℚ → Prop) (dst : ℕ) (xs : List Loop) (m : Mem)
    (place : Layout dst xs) (safe : m.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) (block dst xs) m (cost m xs) t ∧
      t.data = m.data ∧ t.index dst = m.index dst+offset m xs ∧
      ∀ i ∉ dst::counters xs, t.index i = m.index i := by
  induction xs generalizing m with
  | nil =>
    exact ⟨m.putIndex dst (m.index dst+1), Block.Eval.op_incr m dst dst safe safe, rfl,
      Memory.putIndex_same _ _ _, fun i hi => Memory.putIndex_ne _ (by simpa [counters] using hi) _⟩
  | cons a l ih =>
    obtain ⟨ctr,size⟩ := a
    have nd := place.nodup
    have dc : dst ≠ ctr := fun h => (List.nodup_cons.mp nd).1 (by simp [counters,h])
    have cn : ctr ∉ counters l := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
    have sn := place.readOnly size (by simp [sizes])
    have rest : Layout dst l := by
      refine ⟨List.nodup_cons.mpr ⟨?_, (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2⟩, ?_⟩
      · intro c
        exact (List.nodup_cons.mp nd).1 (by simp [counters] at *; tauto)
      · intro i hi
        have h := place.readOnly i (by simp [sizes] at *; tauto)
        simp only [counters, List.map_cons, List.mem_cons, not_or] at h ⊢
        exact ⟨h.1,h.2.2⟩
    let Inv (j : ℕ) (t : Mem) := t.data = m.data ∧ t.index ctr = j ∧
      t.index dst = m.index dst+j*offset m l ∧ ∀ i ∉ dst::counters ((ctr,size)::l), t.index i = m.index i
    have init : Inv 0 (m.putIndex ctr 0) := by
      refine ⟨rfl, by simp, by simp [dc], ?_⟩
      intro i hi
      exact Memory.putIndex_ne _ (fun h => hi (by simp [counters, h])) _
    obtain ⟨t, exec, dat, _, write, frame⟩ := Block.Eval.forRange_invariant_exact
      (body := block dst l) ctr size (m.index size) (cost m l) Inv m safe init
      (fun _ t h => ⟨fun i => h.1 ▸ safe i, h.2.1, h.2.2.2 size sn⟩) (by
        intro j _ t h
        have input := same_inputs m t l (fun i hi =>
          h.2.2.2 i (place.readOnly i (by simp [sizes] at *; tauto)))
        obtain ⟨u, exec, dat, dst', outside⟩ := ih t rest (show t.AllData P from fun i => h.1 ▸ safe i)
        have ctr' : u.index ctr = t.index ctr := outside ctr (by simp [dc.symm,cn])
        refine ⟨u, by simpa only [input.1] using exec, dat.trans h.1, ?_, ?_, ?_⟩
        · simp [ctr', h.2.1]
        · simp [dc, dst', h.2.2.1, input.2, Nat.succ_mul, Nat.add_assoc]
        · intro i hi
          have still : i ∉ dst::counters l := fun e => hi (by simp [counters] at *; tauto)
          exact (Memory.putIndex_ne _ (fun e => hi (by simp [counters, e])) _).trans
            ((outside i still).trans (h.2.2.2 i hi)))
    exact ⟨t,exec,dat,write,frame⟩

end EF1FPO.IndexShift
