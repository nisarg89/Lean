import EF1FPO.StronglyPolynomial.GridGainsRAM
import OAI.Optimization.LinearProgramming.RAM.CallableBootOps

/-! Uniform row-major multiplier for the strict solver's primitive gain input. -/
set_option autoImplicit false
namespace EF1FPO.ValuationScale

open OAI.Optimization.LinearProgramming RAM RAM.Callable
abbrev Mem := Memory ℚ

def cell : Block := .straight
  [.load 14 410,.mul 14 12 14,.store 414 14,.incr 410 410,.incr 414 414]

def row : Block := .seq (.op (.load 12 412))
  (.seq (.forRange 418 554 cell) (.op (.incr 412 412)))

def fragment (destination : ℕ) : Fragment := .ofBlock (.seq
  (.straight [.addrCopy 410 556,.addrCopy 412 558,.addrCopy 414 destination])
  (.forRange 416 552 row))

def clock (n e : ℕ) : ℕ := 5+n*(8*e+7)

structure Layout (destination : ℕ) (m : Mem) (n e : ℕ) : Prop where
  count : m.index 552 = n
  entries : m.index 554 = e
  headerApart : destination ≠ 410 ∧ destination ≠ 412
  values : 32 ≤ m.index 556 ∧ m.index 556+n*e ≤ m.index destination
  rhos : 32 ≤ m.index 558 ∧ m.index 558+n ≤ m.index destination
  out : 32 ≤ m.index destination

abbrev indexScratch (r : ℕ) : Prop := r ∈ ([410,412,414,416,418] : List ℕ)

instance (dst : ℕ) : (fragment dst).FixedAccess := by unfold fragment; infer_instance

private structure At (P : ℚ → Prop) (dst : ℕ) (m t : Mem) (n e j g : ℕ) : Prop where
  safe : t.AllData P
  agent : t.index 416 = j
  input : t.index 410 = m.index 556+j*e+g
  multiplier : t.index 412 = m.index 558+j
  output : t.index 414 = m.index dst+j*e+g
  written : ∀ l < n, ∀ k < e, l*e+k < j*e+g →
    t.data (m.index dst+l*e+k) = m.data (m.index 558+l)*m.data (m.index 556+l*e+k)
  data : ∀ r, r ≠ 12 → r ≠ 14 → (r < m.index dst ∨ m.index dst+n*e ≤ r) → t.data r = m.data r
  index : ∀ r, ¬indexScratch r → t.index r = m.index r

private theorem cell_run (dst : ℕ) (m t : Mem) (n e j g : ℕ) (P : ℚ → Prop)
    (L : Layout dst m n e) (h : At P dst m t n e j g) (hj : j < n) (hg : g < e)
    (counter : t.index 418 = g) (rho : t.data 12 = m.data (m.index 558+j))
    (wide : P (m.data (m.index 558+j)*m.data (m.index 556+j*e+g))) :
    ∃ u, Block.Eval (Memory.AllData P) cell t 5 u ∧
      At P dst m (u.putIndex 418 (u.index 418+1)) n e j (g+1) ∧
      (u.putIndex 418 (u.index 418+1)).index 418 = g+1 ∧
      (u.putIndex 418 (u.index 418+1)).data 12 = m.data (m.index 558+j) := by
  let x := m.data (m.index 556+j*e+g)
  let y := m.data (m.index 558+j)*x
  let w := m.index dst+j*e+g
  have low := L.out
  have vlow := L.values.1
  have flat := V5GridGainsRAM.flatten_lt hj hg
  have hx := h.data (m.index 556+j*e+g) (by omega) (by omega)
    (Or.inl (by have ub := L.values.2; omega))
  have read : t.data (t.index 410) = x := by rw [h.input,hx]
  let a := t.putData 14 x
  let b := a.putData 14 y
  let c := b.putData w y
  let d := c.putIndex 410 (c.index 410+1)
  let u := d.putIndex 414 (d.index 414+1)
  let out := u.putIndex 418 (u.index 418+1)
  have aSafe : a.AllData P := h.safe.putData _ (by rw [← read]; exact h.safe _)
  have bSafe : b.AllData P := aSafe.putData _ wide
  have cSafe : c.AllData P := bSafe.putData _ wide
  have A : Block.Eval (Memory.AllData P) (.op (.load 14 410)) t 1 a :=
    by simpa only [read,a] using Block.Eval.op_load t 14 410 h.safe (h.safe.putData _ (h.safe _))
  have B : Block.Eval (Memory.AllData P) (.op (.mul 14 12 14)) a 1 b := by
    have eq : a.data 12*a.data 14 = y := by simp [a,rho,y]
    simpa only [b,eq] using Block.Eval.op_mul a 14 12 14 aSafe (eq.symm ▸ bSafe)
  have C : Block.Eval (Memory.AllData P) (.op (.store 414 14)) b 1 c := by
    have address : b.index 414 = w := h.output
    have value : b.data 14 = y := Memory.putData_same _ _ _
    simpa only [c,address,value] using Block.Eval.op_store b 414 14 bSafe (bSafe.putData _ (bSafe _))
  have D : Block.Eval (Memory.AllData P) (.op (.incr 410 410)) c 1 d :=
    .op_incr _ _ _ cSafe cSafe
  have U : Block.Eval (Memory.AllData P) (.op (.incr 414 414)) d 1 u :=
    .op_incr _ _ _ cSafe cSafe
  have all : Block.Eval (Memory.AllData P) cell t 5 u :=
    A.seq (B.seq (C.seq (D.seq (U.seq (.skip cSafe)))))
  refine ⟨u,all,⟨cSafe,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · simp [out,u,d,c,b,a,h.agent]
  · simp [out,u,d,c,b,a,h.input,Nat.add_assoc]
  · simp [out,u,d,c,b,a,h.multiplier]
  · simp [out,u,d,c,b,a,h.output,Nat.add_assoc]
  · intro l hl k hk done
    have near : 32 ≤ m.index dst+l*e+k := by omega
    have read := h.written l hl k hk
    by_cases same : l*e+k = j*e+g
    · have Loff := V5GridGainsRAM.flatten_eq hk hg same
      obtain ⟨rfl,rfl⟩ := Loff
      simp [out,u,d,c,w,y,x]
    · have ne : m.index dst+l*e+k ≠ w := by dsimp [w]; omega
      have old := read (by omega)
      simp [out,u,d,c,b,a,ne,show m.index dst+l*e+k ≠ 14 by omega,old]
  · intro r r12 r14 range
    have ne : r ≠ w := by dsimp [w]; rcases range with hh|hh <;> omega
    simp [out,u,d,c,b,a,ne,r14,h.data r r12 r14 range]
  · intro r hr
    simp only [indexScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    simp [out,u,d,c,b,a,hr.1,hr.2.2.1,hr.2.2.2.2,h.index r (by
      simpa [indexScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] using hr)]
  · simp [out,u,d,c,b,a,counter]
  · simp [out,u,d,c,b,a,show 12 ≠ w by dsimp [w]; omega,rho]

private theorem row_run (dst : ℕ) (m t : Mem) (n e j : ℕ) (P : ℚ → Prop)
    (L : Layout dst m n e) (h : At P dst m t n e j 0) (hj : j < n)
    (wide : ∀ g < e, P (m.data (m.index 558+j)*m.data (m.index 556+j*e+g))) :
    ∃ u, Block.Eval (Memory.AllData P) row t (8*e+4) u ∧
      At P dst m (u.putIndex 416 (u.index 416+1)) n e (j+1) 0 := by
  let rho := m.data (m.index 558+j)
  let a := t.putData 12 rho
  have hr : t.data (t.index 412) = rho := by
    rw [h.multiplier]
    have lo := L.rhos.1
    have hi := L.rhos.2
    exact h.data _ (by omega) (by omega) (Or.inl (by omega))
  have hs : a.AllData P := h.safe.putData _ (by rw [← hr]; exact h.safe _)
  have load : Block.Eval (Memory.AllData P) (.op (.load 12 412)) t 1 a := by
    simpa only [hr,a] using Block.Eval.op_load t 12 412 h.safe (h.safe.putData _ (h.safe _))
  let Inv (g : ℕ) (v : Mem) : Prop :=
    At P dst m v n e j g ∧ v.index 418 = g ∧ v.data 12 = rho
  have init : Inv 0 (a.putIndex 418 0) := by
    refine ⟨⟨hs,?_,?_,?_,?_,?_,?_,?_⟩,by simp,by simp [a]⟩
    · simp [a,h.agent]
    · simp [a,h.input]
    · simp [a,h.multiplier]
    · simp [a,h.output]
    · intro l hl g hg hl'
      have h12 : m.index dst+l*e+g ≠ 12 := by have := L.out; omega
      simpa [a,h12] using h.written l hl g hg hl'
    · intro r r12 r14 away
      simp [a,r12,h.data r r12 r14 away]
    · intro r hr
      have h418 : r ≠ 418 := fun he => hr (by simp [indexScratch,he])
      simp [a,h418,h.index r hr]
  obtain ⟨z, loop, done, _, rEq⟩ := Block.Eval.forRange_invariant_exact
    (body := cell) 418 554 e 5 Inv a hs init
    (fun _ u hu => ⟨hu.1.safe,hu.2.1,(hu.1.index 554 (by decide)).trans L.entries⟩)
    (fun g hg z hz => cell_run dst m z n e j g P L hz.1 hj hg hz.2.1 hz.2.2 (wide g hg))
  let u := z.putIndex 412 (z.index 412+1)
  let out := u.putIndex 416 (u.index 416+1)
  have inc : Block.Eval (Memory.AllData P) (.op (.incr 412 412)) z 1 u :=
    .op_incr _ _ _ loop.safe_end loop.safe_end
  refine ⟨u, ?_, done.safe, ?_,?_,?_,?_,?_,?_,?_⟩
  · have clockEq : 1+(e*(5+3)+2+1) = 8*e+4 := by omega
    simpa only [row,clockEq] using load.seq (loop.seq inc)
  · simp [out,u,done.agent]
  · simp [out,u,done.input,Nat.succ_mul,Nat.add_assoc]
  · simp [out,u,done.multiplier,Nat.add_assoc]
  · simp [out,u,done.output,Nat.succ_mul,Nat.add_assoc]
  · intro a ha b hb lt
    exact done.written a ha b hb (by simpa [Nat.succ_mul,Nat.add_assoc] using lt)
  · exact done.data
  · intro r hr
    have h412 : r ≠ 412 := fun e => hr (by simp [indexScratch,e])
    have h416 : r ≠ 416 := fun e => hr (by simp [indexScratch,e])
    simp [out,u,h412,h416,done.index r hr]

theorem run (destination : ℕ) (m : Mem) (n e : ℕ) (P : ℚ → Prop)
    (layout : Layout destination m n e) (safe : m.AllData P)
    (wide : ∀ j < n, ∀ g < e,
      P (m.data (m.index 558+j) * m.data (m.index 556+j*e+g))) :
    ∃ t, (fragment destination).Run P m (clock n e) t ∧
      (∀ j < n, ∀ g < e, t.data (m.index destination+j*e+g) =
        m.data (m.index 558+j) * m.data (m.index 556+j*e+g)) ∧
      (∀ r, r ≠ 12 → r ≠ 14 → (r < m.index destination ∨ m.index destination+n*e ≤ r) →
        t.data r = m.data r) ∧
      ∀ r, ¬ indexScratch r → t.index r = m.index r := by
  let ops : List Boot.AddressOp := [.copy 410 556,.copy 412 558,.copy 414 destination]
  let a := Boot.applyOps ops m
  have start := Boot.ops_spec P ops m safe
  have init : At P destination m (a.putIndex 416 0) n e 0 0 := by
    refine ⟨start.safe_end,by simp,?_,?_,?_,?_,?_,?_⟩
    · simp [a,ops,Boot.applyOps,Boot.AddressOp.apply]
    · simp [a,ops,Boot.applyOps,Boot.AddressOp.apply]
    · simp [a,ops,Boot.applyOps,Boot.AddressOp.apply,layout.headerApart.1,layout.headerApart.2]
    · omega
    · intro r _ _ _
      exact congrFun (Boot.ops_data ops m) r
    · intro r h
      have h410 : r ≠ 410 := fun eq => h (by simp [indexScratch,eq])
      have h412 : r ≠ 412 := fun eq => h (by simp [indexScratch,eq])
      have h414 : r ≠ 414 := fun eq => h (by simp [indexScratch,eq])
      have h416 : r ≠ 416 := fun eq => h (by simp [indexScratch,eq])
      simp [a,ops,Boot.applyOps,Boot.AddressOp.apply,h410,h412,h414,h416]
  obtain ⟨t, rows, done⟩ := Block.Eval.forRange_invariant_exact
    (body := row) 416 552 n (8*e+4) (fun j t => At P destination m t n e j 0) a start.safe_end init
    (fun j t h => ⟨h.safe,h.agent,(h.index 552 (by decide)).trans layout.count⟩)
    (fun j hj t h => row_run destination m t n e j P layout h hj (wide j hj))
  have exec : (fragment destination).Run P m (3+(n*(8*e+4+3)+2)) t :=
    Fragment.Run.ofBlock (start.seq rows)
  refine ⟨t,exec.mono ?_,?_,done.data,done.index⟩
  · unfold clock
    rw [show 8*e+4+3 = 8*e+7 by omega]
    omega
  · intro j hj g hg
    exact done.written j hj g hg (by simpa using V5GridGainsRAM.flatten_lt hj hg)

end EF1FPO.ValuationScale
