import EF1FPO.StronglyPolynomial.TightPathsRAMCorrectModel
import OAI.Optimization.LinearProgramming.RAM.CallableBootOps

/-! The flat edge tape used by the exact trial extractor. Every actual
expression leaf occurs in the tape. Extra edges can be used only when they
are tight at the recovered integer solution. -/

set_option autoImplicit false

namespace EF1FPO.V5TightPathsRAM.Universal

open OAI.Optimization.LinearProgramming RAM RAM.Callable

structure Ports where
  scratch : ℕ
  count : ℕ
  costs : ℕ
  factors : ℕ

def extraction : V5TightPathsRAM.Ports := ⟨620,336,604,606,608,612,614⟩
def materializer : Ports := ⟨648,320,82,610⟩

def targets (n : ℕ) : List (Option (Fin n)) := none :: (List.finRange n).map some

def edges (n D : ℕ) : List (WireEdge n D) :=
  (List.finRange n).flatMap fun i => (targets n).flatMap fun j =>
    (List.finRange D).map fun e => ⟨i,j,e⟩

def numEdges (n D : ℕ) : ℕ := n*(n+1)*D

def params (A : Ports) (R : V5TightPathsRAM.Ports) : Set ℕ :=
  {76,74,A.count,A.costs,A.factors,R.forest,R.edges}

def work (A : Ports) (R : V5TightPathsRAM.Ports) (q : ℕ) : Prop :=
  A.scratch ≤ q ∧ q ≤ A.scratch+11 ∨ q = R.edgeCount

def tape (R : V5TightPathsRAM.Ports) (m : Mem) (n D q : ℕ) : Prop :=
  m.index R.edges ≤ q ∧ q < m.index R.edges+6*numEdges n D

def write (A : Ports) (R : V5TightPathsRAM.Ports) (m : Mem) (n D q : ℕ) : Prop :=
  work A R q ∨ tape R m n D q

structure Setup (A : Ports) (R : V5TightPathsRAM.Ports) (m : Mem) (n D : ℕ) : Prop where
  rows : m.index 76 = n
  names : m.index A.count = D
  separateCount : R.edgeCount < A.scratch ∨ A.scratch+11 < R.edgeCount
  separateTape : ∀ q, tape R m n D q → ¬ work A R q
  inputs : ∀ p ∈ params A R, ¬ write A R m n D p

def recordOps (A : Ports) (R : V5TightPathsRAM.Ports) : List Boot.AddressOp :=
  let a := A.scratch
  ([1,2,3,4,5,6].flatMap fun d =>
    [Boot.AddressOp.store (a+7) (a+d), .incr (a+7) (a+7)]) ++
    [.incr (a+5) (a+5),.incr (a+6) (a+6),.incr R.edgeCount R.edgeCount]

def costRow (A : Ports) (R : V5TightPathsRAM.Ports) : Block :=
  let a := A.scratch
  .seq (Boot.program [.copy (a+5) A.costs,.copy (a+6) A.factors]) <|
    .forRange (a+9) A.count (Boot.program (recordOps A R))

def nextTarget (A : Ports) : List Boot.AddressOp :=
  let a := A.scratch
  [.incr (a+2) (a+2),.incr (a+2) (a+2),.incr (a+2) (a+2)]

def sourceRow (A : Ports) (R : V5TightPathsRAM.Ports) : Block :=
  let a := A.scratch
  .seq (Boot.program [.copy (a+2) R.forest,.set (a+4) R.scalar]) <|
    .seq (costRow A R) <|
      .seq (Boot.program (nextTarget A ++ [.copy (a+4) 74])) <|
        .seq (.forRange (a+10) 76
          (.seq (costRow A R) (Boot.program (nextTarget A ++ [.incr (a+4) (a+4)])))) <|
          Boot.program [.incr (a+1) (a+1),.incr (a+1) (a+1),.incr (a+1) (a+1),.incr (a+3) (a+3)]

def startOps (A : Ports) (R : V5TightPathsRAM.Ports) : List Boot.AddressOp :=
  let a := A.scratch
  [.copy (a+1) R.forest,.incr (a+1) (a+1),.incr (a+1) (a+1),.incr (a+1) (a+1),
   .copy (a+3) 74,.copy (a+7) R.edges,.set R.edgeCount 0]

def block (A : Ports) (R : V5TightPathsRAM.Ports) : Block :=
  .seq (Boot.program (startOps A R)) (.forRange (A.scratch+11) 76 (sourceRow A R))

def fragment (A : Ports) (R : V5TightPathsRAM.Ports) : Fragment := .ofBlock (block A R)

def clock (n D : ℕ) : ℕ := 9+n*(19+(4+18*D)+n*(11+18*D))

theorem covers {n D : ℕ} (G : V5Trial.System (Fin n) (Fin D)) :
    V5TightPaths.Covers (Correct.pureRoster (edges n D)) G := by
  intro i
  have all (l : V5Trial.Leaf (Fin n) (Fin D)) : l ∈ Correct.pureRoster (edges n D) i := by
    have hit : (⟨i,l.target,l.cost⟩ : WireEdge n D) ∈ edges n D := by
      apply List.mem_flatMap.mpr
      refine ⟨i,List.mem_finRange i,?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨l.target,?_,List.mem_map.mpr ⟨l.cost,List.mem_finRange _,rfl⟩⟩
      cases l.target <;> simp [targets,List.mem_finRange]
    apply List.mem_map.mpr
    exact ⟨⟨i,l.target,l.cost⟩,List.mem_filter.mpr ⟨hit,by simp⟩,by cases l; rfl⟩
  have h (e : V5Trial.Expr (Fin n) (Fin D)) : V5TightPaths.Covered (Correct.pureRoster (edges n D) i) e := by
    induction e with
    | leaf l => exact all l
    | min a b ha hb => exact ⟨ha,hb⟩
    | max a b ha hb => exact ⟨ha,hb⟩
  exact h (G.expr i)

private theorem flat_length {α β : Type*} (ls : List α) (f : α → List β) (b : ℕ)
    (h : ∀ a ∈ ls, (f a).length = b) : (ls.flatMap f).length = ls.length*b := by
  induction ls with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons,List.length_append,h a (by simp),ih (fun j hj => h j (by simp [hj]))]
    simp [Nat.succ_mul,Nat.add_comm]

theorem size (n D : ℕ) : (edges n D).length = numEdges n D := by
  let per (i : Fin n) (j : Option (Fin n)) := (List.finRange D).map fun e => (⟨i,j,e⟩ : WireEdge n D)
  have mlen (i : Fin n) : ((targets n).flatMap (per i)).length = (n+1)*D := by
    rw [flat_length (targets n) (per i) D (by simp [per])]
    simp [targets,Nat.add_comm]
  change ((List.finRange n).flatMap fun i => (targets n).flatMap (per i)).length = _
  rw [flat_length (List.finRange n) (fun i => (targets n).flatMap (per i)) ((n+1)*D) (by
    intro i _
    exact mlen i)]
  simp [numEdges,Nat.mul_assoc]

private abbrev sourceWordsAt (A : Ports) (R : V5TightPathsRAM.Ports) (m : Mem) {n D : ℕ}
    (i : Fin n) (t : Option (Fin n)) (e : Fin D) : List ℕ :=
  wire R m (fun e => m.index A.costs+e.val) (fun e => m.index A.factors+e.val) ⟨i,t,e⟩

private def namesAt (A : Ports) (R : V5TightPathsRAM.Ports) (m : Mem) {n : ℕ}
    (i : Fin n) (j : Option (Fin n)) (D bound : ℕ) : List ℕ :=
  ((List.finRange D).take bound).flatMap (sourceWordsAt A R m i j)

private def targetsAt (A : Ports) (R : V5TightPathsRAM.Ports) (m : Mem) {n : ℕ}
    (i : Fin n) (D bound : ℕ) : List ℕ :=
  ((List.finRange n).take bound).flatMap (fun j => namesAt A R m i (some j) D D)

private def sourcesAt (A : Ports) (R : V5TightPathsRAM.Ports) (m : Mem) (n D bound : ℕ) : List ℕ :=
  ((List.finRange n).take bound).flatMap (fun i =>
    namesAt A R m i none D D ++ targetsAt A R m i D n)

private theorem names_len (A : Ports) (R : V5TightPathsRAM.Ports) (m : Mem) {n : ℕ}
    (i : Fin n) (j : Option (Fin n)) (D bound : ℕ) (h : bound ≤ D) :
    (namesAt A R m i j D bound).length = 6*bound := by
  unfold namesAt
  rw [flat_length _ _ 6 (by simp [wire]),List.length_take,List.length_finRange,min_eq_left h,Nat.mul_comm]

private theorem targets_len (A : Ports) (R : V5TightPathsRAM.Ports) (m : Mem) {n : ℕ}
    (i : Fin n) (D bound : ℕ) (h : bound ≤ n) :
    (targetsAt A R m i D bound).length = bound*(6*D) := by
  unfold targetsAt
  rw [flat_length _ _ (6*D) (fun j _ => names_len A R m i (some j) D D le_rfl),
    List.length_take,List.length_finRange,min_eq_left h]

private theorem sources_len (A : Ports) (R : V5TightPathsRAM.Ports) (m : Mem) (n D bound : ℕ)
    (h : bound ≤ n) : (sourcesAt A R m n D bound).length = bound*((n+1)*(6*D)) := by
  unfold sourcesAt
  rw [flat_length _ _ ((n+1)*(6*D)) (by
    intro i _
    rw [List.length_append,names_len A R m i none D D le_rfl,targets_len A R m i D n le_rfl,Nat.add_mul,one_mul]
    omega),List.length_take,List.length_finRange,min_eq_left h]

private theorem fin_take_succ (n j : ℕ) (h : j<n) :
    (List.finRange n).take (j+1) = (List.finRange n).take j ++ [⟨j,h⟩] := by
  rw [List.take_succ_eq_append_getElem (show j < (List.finRange n).length by simpa using h)]
  simp

private theorem names_succ (A : Ports) (R : V5TightPathsRAM.Ports) (m : Mem) {n : ℕ}
    (i : Fin n) (t : Option (Fin n)) (D d : ℕ) (hd : d < D) :
    namesAt A R m i t D (d+1) = namesAt A R m i t D d ++ sourceWordsAt A R m i t (⟨d,hd⟩ : Fin D) := by
  simp [namesAt,fin_take_succ D d hd]

private theorem targets_succ (A : Ports) (R : V5TightPathsRAM.Ports) (m : Mem) {n : ℕ}
    (i : Fin n) (D j : ℕ) (hj : j<n) :
    targetsAt A R m i D (j+1) = targetsAt A R m i D j ++ namesAt A R m i (some ⟨j,hj⟩) D D := by
  simp [targetsAt,fin_take_succ n j hj]

private theorem sources_succ (A : Ports) (R : V5TightPathsRAM.Ports) (m : Mem) (n D i : ℕ) (hi : i<n) :
    sourcesAt A R m n D (i+1) = sourcesAt A R m n D i ++
      (namesAt A R m ⟨i,hi⟩ none D D ++ targetsAt A R m ⟨i,hi⟩ D n) := by
  simp [sourcesAt,fin_take_succ n i hi]

private theorem all_words (A : Ports) (R : V5TightPathsRAM.Ports) (m : Mem) (n D : ℕ) :
    sourcesAt A R m n D n = (edges n D).flatMap
      (wire R m (fun e => m.index A.costs+e.val) (fun e => m.index A.factors+e.val)) := by
  simp [sourcesAt,targetsAt,namesAt,edges,targets,List.flatMap_assoc,List.flatMap_map,Function.comp_def,List.take_of_length_le]


private abbrev Frames (A : Ports) (R : V5TightPathsRAM.Ports) (m : Mem) (n D : ℕ) (u v : Mem) :=
  ∀ q, ¬ write A R m n D q → v.index q = u.index q

private theorem safe_data {W : ℕ} {u v : Mem} (e : v.data = u.data) (h : Safe W u) : Safe W v := by
  intro q
  rw [show v.data q = u.data q from congrFun e q]
  exact h q

private theorem scratch_work (A : Ports) (R : V5TightPathsRAM.Ports) (d : ℕ) (h : d≤11) :
    work A R (A.scratch+d) :=
  .inl ⟨Nat.le_add_right _ _,Nat.add_le_add_left h _⟩

private theorem scratch_count_ne {A : Ports} {R : V5TightPathsRAM.Ports} {m : Mem} {n D : ℕ}
    (h : Setup A R m n D) (d : ℕ) (hd : d≤11) : A.scratch+d ≠ R.edgeCount := by
  rcases h.separateCount with h | h <;> omega

private theorem in_tape (A : Ports) (R : V5TightPathsRAM.Ports) (m : Mem) (n D p w : ℕ)
    (lo : m.index R.edges ≤ p) (hi : p+w ≤ m.index R.edges+6*numEdges n D)
    (j : ℕ) (hj : j<w) : tape R m n D (p+j) := by
  unfold tape
  omega

private def stores (p : ℕ) (rs : List ℕ) : List Boot.AddressOp :=
  rs.flatMap fun r => [Boot.AddressOp.store p r,.incr p p]

private theorem stores_eval (A : Ports) (R : V5TightPathsRAM.Ports) (m u : Mem) (n D : ℕ)
    (h : Setup A R m n D) (p : ℕ) (rs : List ℕ)
    (pointer : work A R p) (registers : ∀ r ∈ rs, work A R r ∧ r ≠ p)
    (lo : m.index R.edges ≤ u.index p)
    (hi : u.index p+rs.length ≤ m.index R.edges+6*numEdges n D) :
    let t := Boot.applyOps (stores p rs) u
    t.index p = u.index p+rs.length ∧
      (∀ j (hj : j < rs.length), t.index (u.index p+j) = u.index rs[j]) ∧
      ∀ j, j ≠ p → (j < u.index p ∨ u.index p+rs.length ≤ j) → t.index j = u.index j := by
  induction rs generalizing u with
  | nil => simp [stores,Boot.applyOps]
  | cons r rs ih =>
    let b := u.index p
    have tapeB : tape R m n D b := by simpa using in_tape A R m n D b (r::rs).length lo hi 0 (by simp)
    have hsep := h.separateTape b tapeB
    have hp : p ≠ b := fun e => hsep (e ▸ pointer)
    have hr : r ≠ p := (registers r (by simp)).2
    let v := (u.putIndex b (u.index r)).putIndex p (b+1)
    have vp : v.index p = b+1 := by simp [v]
    have vrs (q : ℕ) (hq : q ∈ rs) : v.index q = u.index q := by
      have hh := registers q (by simp [hq])
      have ne : q ≠ b := fun e => hsep (e ▸ hh.1)
      simp [v,hh.2,ne]
    have vb : v.index b = u.index r := by simp [v,hp.symm]
    have w := ih v (fun q hq => registers q (by simp [hq])) (by rw [vp]; omega) (by rw [vp]; simp at hi; omega)
    dsimp at w
    have reduce : Boot.applyOps (stores p (r::rs)) u = Boot.applyOps (stores p rs) v := by
      simp [stores,Boot.applyOps,Boot.AddressOp.apply,v,b,hp]
    rw [reduce]
    refine ⟨?_,?_,?_⟩
    · rw [w.1,vp,List.length_cons]
      omega
    · intro j hj
      cases j with
      | zero => simpa [b] using (w.2.2 b hp.symm (.inl (by rw [vp]; omega))).trans vb
      | succ j =>
        have hJ : j < rs.length := by simpa using hj
        rw [show u.index p+(j+1) = v.index p+j by rw [vp]; omega, w.2.1 j hJ]
        exact vrs rs[j] (List.getElem_mem _)
    · intro j hP outside
      have hB : j ≠ b := by simp only [b,List.length_cons] at *; omega
      have wall : j < v.index p ∨ v.index p+rs.length ≤ j := by
        change j < b ∨ b+(rs.length+1) ≤ j at outside
        rw [vp]
        omega
      exact (w.2.2 j hP wall).trans (by simp [v,hP,hB])

private def startNamesOps (A : Ports) : List Boot.AddressOp :=
  [.copy (A.scratch+5) A.costs,.copy (A.scratch+6) A.factors]

private def endRecordOps (A : Ports) (R : V5TightPathsRAM.Ports) : List Boot.AddressOp :=
  [.incr (A.scratch+5) (A.scratch+5),.incr (A.scratch+6) (A.scratch+6),.incr R.edgeCount R.edgeCount]

private def fields (a : ℕ) : List ℕ := [a+1,a+2,a+3,a+4,a+5,a+6]

private theorem record_eval (A : Ports) (R : V5TightPathsRAM.Ports) (m u : Mem) (n D W : ℕ)
    (h : Setup A R m n D) (safe : Safe W u)
    (lo : m.index R.edges ≤ u.index (A.scratch+7))
    (hi : u.index (A.scratch+7)+6 ≤ m.index R.edges+6*numEdges n D) :
    ∃ t, Eval W (Boot.program (recordOps A R)) u 15 t ∧ t.data = u.data ∧
      t.index (A.scratch+5) = u.index (A.scratch+5)+1 ∧
      t.index (A.scratch+6) = u.index (A.scratch+6)+1 ∧
      t.index (A.scratch+7) = u.index (A.scratch+7)+6 ∧
      t.index R.edgeCount = u.index R.edgeCount+1 ∧
      (∀ j (hj : j < 6), t.index (u.index (A.scratch+7)+j) =
        u.index ((fields A.scratch)[j]'(by simpa [fields] using hj))) ∧
      ∀ j, j ≠ A.scratch+5 → j ≠ A.scratch+6 → j ≠ A.scratch+7 → j ≠ R.edgeCount →
        (j < u.index (A.scratch+7) ∨ u.index (A.scratch+7)+6 ≤ j) → t.index j = u.index j := by
  let a := A.scratch
  let p := a+7
  let f := fields a
  change m.index R.edges ≤ u.index p at lo
  change u.index p+6 ≤ m.index R.edges+6*numEdges n D at hi
  have fl : f.length = 6 := rfl
  have fp : work A R p := scratch_work A R 7 (by decide)
  have fm : ∀ j ∈ f, work A R j ∧ j ≠ p := by
    intro j hj
    simp [f,fields] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨scratch_work _ _ _ (by decide),by omega⟩
  let w := Boot.applyOps (stores p f) u
  have wbound : u.index p+f.length ≤ m.index R.edges+6*numEdges n D := by rw [fl]; exact hi
  obtain ⟨wp,ww,wf⟩ := stores_eval A R m u n D h p f fp fm lo wbound
  change w.index p = _ at wp
  have fromTape (j : ℕ) (hj : j < 6) : tape R m n D (u.index p+j) := in_tape A R m n D _ 6 lo hi j hj
  have rest (q : ℕ) (hw : work A R q) (np : q ≠ p) : w.index q = u.index q := by
    apply wf q np
    rw [fl]
    by_contra! no
    have hIn : tape R m n D q := by
      unfold tape
      omega
    exact h.separateTape q hIn hw
  let t := Boot.applyOps (endRecordOps A R) w
  have tr : Eval W (Boot.program (recordOps A R)) u 15 t := by
    have base : Eval W (Boot.program (recordOps A R)) u (recordOps A R).length
        (Boot.applyOps (recordOps A R) u) := Boot.ops_spec (fun q => ratBits q ≤ W) _ _ safe
    have eq : Boot.applyOps (recordOps A R) u = t := by
      change Boot.applyOps (stores p f ++ endRecordOps A R) u = t
      simp [Boot.applyOps,w,t]
    have clock : (recordOps A R).length = 15 := rfl
    rw [eq,clock] at base
    exact base
  have h5 : a+5 ≠ R.edgeCount := scratch_count_ne h 5 (by decide)
  have h6 : a+6 ≠ R.edgeCount := scratch_count_ne h 6 (by decide)
  have h7 : p ≠ R.edgeCount := scratch_count_ne h 7 (by decide)
  have w5 : w.index (A.scratch+5) = u.index (A.scratch+5) := rest (a+5) (scratch_work A R 5 (by decide)) (by omega)
  have w6 : w.index (A.scratch+6) = u.index (A.scratch+6) := rest (a+6) (scratch_work A R 6 (by decide)) (by omega)
  have wg := rest R.edgeCount (.inr rfl) h7.symm
  have unchanged (q : ℕ) (h5 : q ≠ a+5) (h6 : q ≠ a+6) (hg : q ≠ R.edgeCount) : t.index q = w.index q := by
    simp [t,endRecordOps,a,h5,h6,hg,Boot.applyOps,Boot.AddressOp.apply]
  refine ⟨t,tr,(Boot.ops_data _ _).trans (Boot.ops_data _ _),?_,?_,?_,?_,?_,?_⟩
  · change t.index (a+5) = u.index (a+5)+1
    simp (disch := omega) [t,endRecordOps,a,w5,h5,Boot.applyOps,Boot.AddressOp.apply]
  · change t.index (a+6) = u.index (a+6)+1
    simp (disch := omega) [t,endRecordOps,a,w6,h6,Boot.applyOps,Boot.AddressOp.apply]
  · exact (unchanged p (by omega) (by omega) h7).trans (by simpa [fl] using wp)
  · simp (disch := omega) [t,endRecordOps,a,wg,h5.symm,h6.symm,Boot.applyOps,Boot.AddressOp.apply]
  · intro j hj
    let q := u.index p+j
    have neq (d : ℕ) (hd : d≤11) : q ≠ a+d := fun e =>
      h.separateTape q (fromTape j hj) (e.symm ▸ scratch_work A R d hd)
    have nc : q ≠ R.edgeCount := fun e => h.separateTape q (fromTape j hj) (.inr e)
    exact (unchanged q (neq 5 (by decide)) (neq 6 (by decide)) nc).trans (ww j (by rwa [fl]))
  · intro j h1 h2 h3 h4 away
    exact (unchanged j h1 h2 h4).trans (wf j h3 (by simpa [fl] using away))

private def Untouched (regs : List ℕ) (first length q : ℕ) : Prop :=
  q ∉ regs ∧ (q < first ∨ first+length ≤ q)

private theorem Untouched.before {regs : List ℕ} {first length q : ℕ} (h : Untouched regs first length q)
    {j : ℕ} (hj : j ≤ length) : Untouched regs first j q :=
  ⟨h.1,h.2.imp id (fun h => by omega)⟩

private theorem Untouched.after {regs : List ℕ} {first length q : ℕ} (h : Untouched regs first length q)
    {j : ℕ} (hj : j ≤ length) : Untouched regs (first+j) (length-j) q :=
  ⟨h.1,h.2.imp (fun h => by omega) (fun h => by omega)⟩

private theorem protected_untouched {A : Ports} {R : V5TightPathsRAM.Ports} {m : Mem} {n D q first length : ℕ}
    (exclude : ¬ write A R m n D q) (regs : List ℕ) (hRegs : ∀ r ∈ regs, work A R r)
    (lo : m.index R.edges ≤ first) (hi : first+length ≤ m.index R.edges+6*numEdges n D) :
    Untouched regs first length q := by
  refine ⟨fun hm => exclude (.inl (hRegs q hm)),?_⟩
  by_contra! no
  apply exclude
  right
  unfold tape
  omega

private theorem local_untouched {A : Ports} {R : V5TightPathsRAM.Ports} {m : Mem} {n D q first length : ℕ}
    (h : Setup A R m n D) (hw : work A R q) {regs : List ℕ} (notWritten : q ∉ regs)
    (lo : m.index R.edges ≤ first) (hi : first+length ≤ m.index R.edges+6*numEdges n D) :
    Untouched regs first length q := by
  refine ⟨notWritten,?_⟩
  by_contra! no
  apply h.separateTape q _ hw
  unfold tape
  omega

private structure Progress (A : Ports) (R : V5TightPathsRAM.Ports) (m : Mem) (s : List ℕ)
    (k : ℕ) (u : Mem) : Prop where
  size : s.length = 6*k
  count : u.index R.edgeCount = k
  head : u.index (A.scratch+7) = m.index R.edges+s.length
  filled : ∀ j (hj : j < s.length), u.index (m.index R.edges+j) = s[j]

private theorem Progress.transport {A : Ports} {R : V5TightPathsRAM.Ports} {m u v : Mem} {s : List ℕ} {k : ℕ}
    (h : Progress A R m s k u) (p : v.index (A.scratch+7) = u.index (A.scratch+7))
    (c : v.index R.edgeCount = u.index R.edgeCount)
    (e : ∀ j < s.length, v.index (m.index R.edges+j) = u.index (m.index R.edges+j)) :
    Progress A R m s k v :=
  ⟨h.size,c.trans h.count,p.trans h.head,fun j hj => (e j hj).trans (h.filled j hj)⟩

private theorem Progress.append_words {A : Ports} {R : V5TightPathsRAM.Ports} {m u v : Mem}
    {s w : List ℕ} {k l : ℕ} (h : Progress A R m s k u) (len : w.length = 6*l)
    (p : v.index (A.scratch+7) = u.index (A.scratch+7)+w.length)
    (c : v.index R.edgeCount = u.index R.edgeCount+l)
    (e : ∀ j < s.length, v.index (m.index R.edges+j) = u.index (m.index R.edges+j))
    (new : ∀ j (hj : j < w.length), v.index (u.index (A.scratch+7)+j) = w[j]) :
    Progress A R m (s++w) (k+l) v := by
  refine ⟨by simp [h.size,len,Nat.mul_add],by rw [c,h.count],by rw [p,h.head,List.length_append,Nat.add_assoc],?_⟩
  intro j hj
  by_cases old : j < s.length
  · rw [List.getElem_append_left old,e j old,h.filled j old]
  · have hjw : j-s.length<w.length := by simp at hj; omega
    have addr : m.index R.edges+j = u.index (A.scratch+7)+(j-s.length) := by rw [h.head]; omega
    rw [List.getElem_append_right (by omega),addr,new _ hjw]

private def costRegs (A : Ports) (R : V5TightPathsRAM.Ports) : List ℕ :=
  [A.scratch+5,A.scratch+6,A.scratch+7,A.scratch+9,R.edgeCount]

private theorem costRegs_work (A : Ports) (R : V5TightPathsRAM.Ports) :
    ∀ r ∈ costRegs A R, work A R r := by
  intro r hr
  simp [costRegs] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact scratch_work A R 5 (by decide)
  · exact scratch_work A R 6 (by decide)
  · exact scratch_work A R 7 (by decide)
  · exact scratch_work A R 9 (by decide)
  · exact .inr rfl

private theorem const_regs (A : Ports) (R : V5TightPathsRAM.Ports) (m : Mem) {n D : ℕ}
    (h : Setup A R m n D) (p : ℕ) (hp : p ∈ params A R) (r : ℕ) (hr : work A R r) : p ≠ r :=
  fun e => h.inputs p hp (.inl (e.symm ▸ hr))

private theorem bounded_addr {A : Ports} {R : V5TightPathsRAM.Ports} {m : Mem} {n D q p bound : ℕ}
    (h : Setup A R m n D) (qWork : work A R q) (lo : m.index R.edges ≤ p)
    (hi : p+bound ≤ m.index R.edges+6*numEdges n D) : q < p ∨ p+bound ≤ q :=
  (local_untouched h qWork (regs := []) (by simp) lo hi).2

private structure NameLoop {n : ℕ} (A : Ports) (R : V5TightPathsRAM.Ports) (m u : Mem)
    (i : Fin n) (j : Option (Fin n)) (D count : ℕ) (wordsBefore : List ℕ) (k : ℕ) (v : Mem) : Prop where
  within : k ≤ D
  data : v.data = u.data
  kept : ∀ p, Untouched (costRegs A R) (m.index R.edges+wordsBefore.length) (6*k) p → v.index p = u.index p
  progress : Progress A R m (wordsBefore++namesAt A R m i j D k) (count+k) v
  costLoc : v.index (A.scratch+5) = m.index A.costs+k
  factorLoc : v.index (A.scratch+6) = m.index A.factors+k
  countLoc : v.index (A.scratch+9) = k

private theorem cost_run {n : ℕ} (A : Ports) (R : V5TightPathsRAM.Ports) (m u : Mem) (D W : ℕ)
    (h : Setup A R m n D) (i : Fin n) (j : Option (Fin n)) (wordsBefore : List ℕ) (k : ℕ)
    (entered : Progress A R m wordsBefore k u) (bounds : wordsBefore.length+6*D ≤ 6*numEdges n D)
    (safe : Safe W u) (global : Frames A R m n D m u)
    (nodeI : u.index (A.scratch+1) = vertex R m (some i))
    (nodeJ : u.index (A.scratch+2) = vertex R m j)
    (valI : u.index (A.scratch+3) = valueAddr R m (some i))
    (valJ : u.index (A.scratch+4) = valueAddr R m j) :
    ∃ t l, l ≤ 4+18*D ∧ Eval W (costRow A R) u l t ∧ t.data = u.data ∧
      Progress A R m (wordsBefore++namesAt A R m i j D D) (k+D) t ∧
      ∀ q, Untouched (costRegs A R) (m.index R.edges+wordsBefore.length) (6*D) q → t.index q = u.index q := by
  let a := A.scratch
  let w := Boot.applyOps (startNamesOps A) u
  have start : Eval W (Boot.program (startNamesOps A)) u 2 w :=
    Boot.ops_spec (fun r => ratBits r ≤ W) _ _ safe
  have readC : u.index A.costs = m.index A.costs := global _ (h.inputs _ (by simp [params]))
  have readF : u.index A.factors = m.index A.factors := global _ (h.inputs _ (by simp [params]))
  have costInit : w.index (a+5) = m.index A.costs := by
    simp (disch := omega) [w,startNamesOps,a,readC,Boot.applyOps,Boot.AddressOp.apply]
  have noFactor : A.factors ≠ a+5 := const_regs A R m h _ (by simp [params]) _ (scratch_work A R 5 (by decide))
  have factorInit : w.index (a+6) = m.index A.factors := by
    simp [w,startNamesOps,a,readF,noFactor,Boot.applyOps,Boot.AddressOp.apply]
  have static (q : ℕ) (h5 : q ≠ a+5) (h6 : q ≠ a+6) : w.index q = u.index q :=
    by simp [w,startNamesOps,a,h5,h6,Boot.applyOps,Boot.AddressOp.apply]
  let I := NameLoop A R m u i j D k wordsBefore
  have init : I 0 (w.putIndex (a+9) 0) := by
    let z := w.putIndex (a+9) 0
    have kp (q : ℕ) (n5 : q ≠ a+5) (n6 : q ≠ a+6) (n9 : q ≠ a+9) : z.index q = u.index q :=
      (Memory.putIndex_ne _ n9 _).trans (static _ n5 n6)
    have cn (d : ℕ) (hd : d≤11) : R.edgeCount ≠ a+d := (scratch_count_ne h d hd).symm
    have prog : Progress A R m wordsBefore k z := entered.transport
      (kp _ (by omega) (by omega) (by omega)) (kp _ (cn 5 (by decide)) (cn 6 (by decide)) (cn 9 (by decide)))
      (by
        intro r hr
        have tp := in_tape A R m n D (m.index R.edges) wordsBefore.length le_rfl (by omega) _ hr
        have nreg (d : ℕ) (hd : d≤11) : m.index R.edges+r ≠ a+d :=
          fun e => h.separateTape _ tp (e.symm ▸ scratch_work A R d hd)
        exact kp _ (nreg 5 (by decide)) (nreg 6 (by decide)) (nreg 9 (by decide)))
    refine ⟨Nat.zero_le _,Boot.ops_data _ _,?_,?_,?_,?_,by simp [a]⟩
    · intro q hq
      have hd := hq.1
      simp [costRegs,a] at hd
      exact kp _ hd.1 hd.2.1 hd.2.2.2.1
    · simpa [namesAt] using prog
    · simp (disch := omega) [z,a,costInit]
    · simp (disch := omega) [z,a,factorInit]
  have monotone (x : ℕ) (hx : x ≤ D) : (m.index R.edges+wordsBefore.length)+(6*x) ≤
      m.index R.edges+6*numEdges n D := by omega
  obtain ⟨t,l,tl,loop,out⟩ := Block.Eval.forRange_invariant (safe := Safe W)
    (body := Boot.program (recordOps A R)) (a+9) A.count D 15 I w start.safe_end init (by
      intro d v hv
      have input := h.inputs A.count (by simp [params])
      have readD := hv.kept A.count (protected_untouched input _ (costRegs_work A R)
        (Nat.le_add_right _ _) (monotone d hv.within))
      exact ⟨safe_data hv.data safe,hv.countLoc,(readD.trans (global _ input)).trans h.names⟩) (by
      intro d hd u0 fp
      have bd : d ≤ D := Nat.le_of_lt hd
      have hn := names_len A R m i j D d bd
      have cursorEq : u0.index (a+7) = m.index R.edges+wordsBefore.length+6*d := by
        simpa [List.length_append,hn,Nat.add_assoc] using fp.progress.head
      have lo : m.index R.edges ≤ u0.index (a+7) := by omega
      have hi : u0.index (a+7)+6 ≤ m.index R.edges+6*numEdges n D := by omega
      obtain ⟨v,ex,data,nc,nf,np,ng,words,keep⟩ := record_eval A R m u0 n D W h (safe_data fp.data safe) lo hi
      have cN (d : ℕ) (hd : d≤11) : a+d ≠ R.edgeCount := scratch_count_ne h d hd
      have state (r : ℕ) (hr : r≤4) :
          u0.index (a+r) = u.index (a+r) := by
        have cmp := cN r (by omega)
        apply fp.kept
        apply local_untouched h (scratch_work A R r (by omega)) _ (Nat.le_add_right _ _) (monotone d bd)
        simp [a,costRegs,cmp]
        omega
      let z := v.putIndex (a+9) (v.index (a+9)+1)
      let new := sourceWordsAt A R m i j (⟨d,hd⟩ : Fin D)
      have newLen : new.length = 6 := rfl
      have local9 (q : ℕ) (hq : q ≠ a+9) : z.index q = v.index q := Memory.putIndex_ne _ hq _
      have addTape (q : ℕ) (hq : q<6) : tape R m n D (u0.index (a+7)+q) := in_tape A R m n D _ _ lo hi _ hq
      have older (q : ℕ) (hq : q<(wordsBefore++namesAt A R m i j D d).length) :
          z.index (m.index R.edges+q) = u0.index (m.index R.edges+q) := by
        let adr := m.index R.edges+q
        have lt : adr<u0.index (a+7) := by simp [List.length_append,hn] at hq; dsimp [adr]; omega
        have hp : tape R m n D adr := by unfold tape; dsimp [adr]; omega
        have hh (e : ℕ) (he : e≤11) : adr ≠ a+e := fun f => h.separateTape _ hp (f.symm ▸ scratch_work A R e he)
        have hc : adr ≠ R.edgeCount := fun f => h.separateTape _ hp (.inr f)
        exact (local9 adr (hh 9 (by decide))).trans
          (keep adr (hh 5 (by decide)) (hh 6 (by decide)) (hh 7 (by decide)) hc (.inl lt))
      have freshly (q : ℕ) (hq : q<new.length) : z.index (u0.index (a+7)+q) = new[q] := by
        have q6 : q<6 := by rwa [newLen] at hq
        have free9 : u0.index (a+7)+q ≠ a+9 := fun e =>
          h.separateTape _ (addTape q q6) (e.symm ▸ scratch_work A R 9 (by decide))
        rw [local9 _ free9,words _ q6]
        interval_cases q
        · exact (state 1 (by decide)).trans nodeI
        · exact (state 2 (by decide)).trans nodeJ
        · exact (state 3 (by decide)).trans valI
        · exact (state 4 (by decide)).trans valJ
        · exact fp.costLoc
        · exact fp.factorLoc
      have progress := fp.progress.append_words (l := 1) (w := new) newLen
        ((local9 _ (by omega)).trans np) ((local9 _ (cN 9 (by decide)).symm).trans ng) older freshly
      have index9 := (keep (a+9) (by omega) (by omega) (by omega) (cN 9 (by decide))
        (bounded_addr h (scratch_work A R 9 (by decide)) lo hi)).trans fp.countLoc
      refine ⟨v,15,le_rfl,ex,Nat.succ_le_of_lt hd,data.trans fp.data,?_,?_,?_,?_,?_⟩
      · intro q hq
        have hn := hq.1
        simp [costRegs,a] at hn
        have rest : q < u0.index (a+7) ∨ u0.index (a+7)+6 ≤ q := by
          have f := hq.2
          rw [cursorEq]
          omega
        exact (local9 q hn.2.2.2.1).trans
          ((keep q hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.2 rest).trans
            (fp.kept _ (hq.before (by omega))))
      · simpa only [names_succ A R m i j D d hd,List.append_assoc,Nat.add_assoc] using progress
      · exact (local9 _ (by omega)).trans (by simpa [Nat.add_assoc,fp.costLoc] using nc)
      · exact (local9 _ (by omega)).trans (by simpa [Nat.add_assoc,fp.factorLoc] using nf)
      · simp [a,index9])
  apply Exists.intro t
  apply Exists.intro (2+l)
  exact ⟨by omega,start.seq loop,out.data,out.progress,out.kept⟩

private def direct : Boot.AddressOp → Option ℕ
  | .set p _ | .copy p _ | .incr p _ | .decr p _ | .load p _ => some p
  | .store _ _ => none

private theorem static_frame (ls : List Boot.AddressOp) (s : Mem) (q : ℕ)
    (h : ∀ op ∈ ls, ∃ p, direct op = some p ∧ q ≠ p) :
    (Boot.applyOps ls s).index q = s.index q := by
  induction ls generalizing s with
  | nil => rfl
  | cons op ops ih =>
    have keep : (op.apply s).index q = s.index q := by
      obtain ⟨p,hp,ne⟩ := h op (by simp)
      cases op <;> simp [direct] at hp <;> subst p <;> simp [Boot.AddressOp.apply,ne]
    exact (ih (op.apply s) (fun j hj => h j (List.mem_cons_of_mem _ hj))).trans keep

private theorem static_progress {A : Ports} {R : V5TightPathsRAM.Ports} {m u v : Mem} {n D k : ℕ}
    {ws : List ℕ} (h : Setup A R m n D) (prog : Progress A R m ws k u)
    (bounds : ws.length ≤ 6*numEdges n D)
    (hold : ∀ q, (∀ d ≤ 11, q ≠ A.scratch+d) → v.index q = u.index q)
    (head : v.index (A.scratch+7) = u.index (A.scratch+7)) : Progress A R m ws k v :=
  prog.transport head (hold _ (fun d hd => (scratch_count_ne h d hd).symm)) (by
    intro j hj
    have tapeJ := in_tape A R m n D (m.index R.edges) ws.length le_rfl (by omega) j hj
    exact hold _ (fun d hd he => h.separateTape _ tapeJ (he.symm ▸ scratch_work _ _ d hd)))

private theorem static_outside {A : Ports} {R : V5TightPathsRAM.Ports} {m u v : Mem} {n D : ℕ}
    (hold : ∀ q, (∀ d ≤ 11, q ≠ A.scratch+d) → v.index q = u.index q) :
    Frames A R m n D u v := by
  intro q hq
  exact hold q (fun d hd he => hq (.inl (he.symm ▸ scratch_work A R d hd)))

private theorem static_bump (A : Ports) (u : Mem) (d : ℕ) (bound : d≤11) (value : ℕ) :
    ∀ q, (∀ d ≤ 11, q ≠ A.scratch+d) → (u.putIndex (A.scratch+d) value).index q = u.index q :=
  fun _ h => Memory.putIndex_ne _ (h _ bound) _

private def targetEntryOps (A : Ports) : List Boot.AddressOp := nextTarget A ++ [.copy (A.scratch+4) 74]

private def targetNextOps (A : Ports) : List Boot.AddressOp := nextTarget A ++ [.incr (A.scratch+4) (A.scratch+4)]

private def sourceNextOps (A : Ports) : List Boot.AddressOp :=
  [.incr (A.scratch+1) (A.scratch+1),.incr (A.scratch+1) (A.scratch+1),
    .incr (A.scratch+1) (A.scratch+1),.incr (A.scratch+3) (A.scratch+3)]

private def terminalOps (A : Ports) (R : V5TightPathsRAM.Ports) : List Boot.AddressOp :=
  [.copy (A.scratch+2) R.forest,.set (A.scratch+4) R.scalar]

private theorem targetEntry_keep (A : Ports) (s : Mem) (q : ℕ)
    (h2 : q ≠ A.scratch+2) (h4 : q ≠ A.scratch+4) :
    (Boot.applyOps (targetEntryOps A) s).index q = s.index q := by
  simp (disch := omega) [targetEntryOps,nextTarget,Boot.applyOps,Boot.AddressOp.apply,h2,h4]

private theorem targetNext_keep (A : Ports) (s : Mem) (q : ℕ)
    (h2 : q ≠ A.scratch+2) (h4 : q ≠ A.scratch+4) :
    (Boot.applyOps (targetNextOps A) s).index q = s.index q := by
  simp (disch := omega) [targetNextOps,nextTarget,Boot.applyOps,Boot.AddressOp.apply,h2,h4]

private theorem sourceNext_keep (A : Ports) (s : Mem) (q : ℕ)
    (h1 : q ≠ A.scratch+1) (h3 : q ≠ A.scratch+3) :
    (Boot.applyOps (sourceNextOps A) s).index q = s.index q := by
  simp (disch := omega) [sourceNextOps,Boot.applyOps,Boot.AddressOp.apply,h1,h3]

private theorem terminal_keep (A : Ports) (R : V5TightPathsRAM.Ports) (s : Mem) (q : ℕ)
    (h2 : q ≠ A.scratch+2) (h4 : q ≠ A.scratch+4) :
    (Boot.applyOps (terminalOps A R) s).index q = s.index q := by
  simp (disch := omega) [terminalOps,Boot.applyOps,Boot.AddressOp.apply,h2,h4]

private abbrev BroadFrame (A : Ports) (R : V5TightPathsRAM.Ports) (m : Mem) (n D : ℕ) (s t : Mem) :=
  ∀ q, (¬ write A R m n D q ∨ q = A.scratch+11) → t.index q = s.index q

private theorem static_cost_bound {A : Ports} {R : V5TightPathsRAM.Ports} {m : Mem} {n D : ℕ}
    (h : Setup A R m n D) (r : ℕ) (hr : r ≤ 11) (h5 : r ≠ 5) (h6 : r ≠ 6) (h7 : r ≠ 7) (h9 : r ≠ 9)
    {p l : ℕ} (lo : m.index R.edges ≤ p) (hi : p+l ≤ m.index R.edges+6*numEdges n D) :
    Untouched (costRegs A R) p l (A.scratch+r) :=
  local_untouched h (scratch_work A R r hr) (by
    have hN := scratch_count_ne h r hr
    simp [costRegs,hN,h5,h6,h7,h9]) lo hi

private structure TargetLoop {n : ℕ} (A : Ports) (R : V5TightPathsRAM.Ports) (m u : Mem) (i : Fin n)
    (D k : ℕ) (ws : List ℕ) (j : ℕ) (s : Mem) : Prop where
  data : s.data = u.data
  frame : BroadFrame A R m n D u s
  ready : Progress A R m (ws++targetsAt A R m i D j) (k+j*D) s
  source : s.index (A.scratch+1) = vertex R m (some i)
  sourceValue : s.index (A.scratch+3) = valueAddr R m (some i)
  target : s.index (A.scratch+2) = row R m (j+1)
  targetValue : s.index (A.scratch+4) = m.index 74+j
  counter : s.index (A.scratch+10) = j

private theorem run_targets {n : ℕ} (A : Ports) (R : V5TightPathsRAM.Ports) (m u : Mem) (D W : ℕ)
    (h : Setup A R m n D) (i : Fin n) (ws : List ℕ) (k : ℕ)
    (prog : Progress A R m ws k u) (bounds : ws.length+n*(6*D) ≤ 6*numEdges n D)
    (safe : Safe W u) (base : Frames A R m n D m u)
    (node : u.index (A.scratch+1) = vertex R m (some i)) (value : u.index (A.scratch+3) = valueAddr R m (some i))
    (target : u.index (A.scratch+2) = row R m 1) (targetValue : u.index (A.scratch+4) = m.index 74) :
    ∃ t l, l ≤ n*(11+18*D)+2 ∧
      Eval W (.forRange (A.scratch+10) 76 (.seq (costRow A R) (Boot.program (targetNextOps A)))) u l t ∧
      t.data = u.data ∧ BroadFrame A R m n D u t ∧
      Progress A R m (ws++targetsAt A R m i D n) (k+n*D) t ∧
      t.index (A.scratch+1) = vertex R m (some i) ∧ t.index (A.scratch+3) = valueAddr R m (some i) := by
  let a := A.scratch
  let I := TargetLoop A R m u i D k ws
  have init : I 0 (u.putIndex (a+10) 0) := by
    let u0 := u.putIndex (a+10) 0
    have keep (q : ℕ) (ne : q ≠ a+10) : u0.index q = u.index q := Memory.putIndex_ne _ ne _
    refine ⟨rfl,?_,?_,?_,?_,?_,?_,by simp [a]⟩
    · intro q hq
      rcases hq with hq | rfl
      · exact static_outside (static_bump A u 10 (by decide) 0) q hq
      · exact keep _ (by omega)
    · have p := static_progress h prog (by omega) (static_bump A u 10 (by decide) 0) (keep _ (by omega))
      simpa [targetsAt] using p
    all_goals first | exact (keep _ (by omega)).trans node | exact (keep _ (by omega)).trans value |
      exact (keep _ (by omega)).trans target | simpa using (keep _ (by omega)).trans targetValue
  obtain ⟨t,l,cost,loop,out⟩ := Block.Eval.forRange_invariant (safe := Safe W)
    (body := .seq (costRow A R) (Boot.program (targetNextOps A))) (a+10) 76 n (8+18*D) I u safe init (by
      intro j s hs
      have st := h.inputs 76 (by simp [params])
      exact ⟨safe_data hs.data safe,hs.counter,((hs.frame _ (.inl st)).trans (base _ st)).trans h.rows⟩) (by
      intro j hj s hs
      let vj : Fin n := ⟨j,hj⟩
      let p := ws++targetsAt A R m i D j
      have length : p.length = ws.length+j*(6*D) := by
        simp [p,targets_len A R m i D j hj.le]
      have lim : p.length+6*D ≤ 6*numEdges n D := by
        rw [length,Nat.add_assoc, ← Nat.succ_mul]
        exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)) _).trans bounds
      have frame : Frames A R m n D m s := fun q hq => (hs.frame _ (.inl hq)).trans (base _ hq)
      obtain ⟨v,c,cb,step,dat,prog,kept⟩ := cost_run A R m s D W h i (some vj) p (k+j*D)
        hs.ready lim (safe_data hs.data safe) frame hs.source hs.target hs.sourceValue hs.targetValue
      have boundNew : (m.index R.edges+p.length)+6*D ≤ m.index R.edges+6*numEdges n D := by omega
      have vFrame : BroadFrame A R m n D s v := by
        intro q hq
        rcases hq with hq | rfl
        · exact kept _ (protected_untouched hq _ (costRegs_work A R) (Nat.le_add_right _ _) boundNew)
        · exact kept _ (static_cost_bound h 11 (by decide) (by decide) (by decide) (by decide) (by decide)
            (Nat.le_add_right _ _) boundNew)
      have opt (r : ℕ) (hr : r≤11) (h5 : r ≠ 5) (h6 : r ≠ 6) (h7 : r ≠ 7) (h9 : r ≠ 9) :
          v.index (a+r) = s.index (a+r) :=
        kept _ (static_cost_bound h r hr h5 h6 h7 h9 (Nat.le_add_right _ _) boundNew)
      have v2 : v.index (A.scratch+2) = row R m (j+1) := (opt 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.target
      have v4 : v.index (A.scratch+4) = m.index 74+j := (opt 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.targetValue
      let v0 := Boot.applyOps (targetNextOps A) v
      have advance : Eval W (Boot.program (targetNextOps A)) v 4 v0 := Boot.ops_spec (fun r => ratBits r ≤ W) _ _ step.safe_end
      let z := v0.putIndex (a+10) (v0.index (a+10)+1)
      have kin (q : ℕ) (hn2 : q≠a+2) (hn4 : q≠a+4) (hn10 : q≠a+10) : z.index q = v.index q :=
        (Memory.putIndex_ne _ hn10 _).trans (targetNext_keep A v _ hn2 hn4)
      have tail (q : ℕ) (hq : ∀ d ≤ 11, q ≠ A.scratch+d) : z.index q = v.index q :=
        kin _ (hq 2 (by decide)) (hq 4 (by decide)) (hq 10 (by decide))
      have after := static_progress h prog
        (by simpa [List.length_append,names_len A R m i (some vj) D D le_rfl] using lim)
        tail (kin _ (by omega) (by omega) (by omega))
      have zdata : z.data = u.data := (Boot.ops_data _ _).trans (dat.trans hs.data)
      refine ⟨v0,c+4,by omega,step.seq advance,zdata,?_,?_,?_,?_,?_,?_,?_⟩
      · intro q hq
        have zz : z.index q = v.index q := by
          rcases hq with hx | rfl
          · exact static_outside tail q hx
          · exact kin _ (by omega) (by omega) (by omega)
        exact zz.trans ((vFrame _ hq).trans (hs.frame _ hq))
      · simpa only [p,targets_succ A R m i D j hj,List.append_assoc,Nat.succ_mul,Nat.add_assoc] using after
      · exact (kin _ (by omega) (by omega) (by omega)).trans
          ((opt 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.source)
      · exact (kin _ (by omega) (by omega) (by omega)).trans
          ((opt 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.sourceValue)
      · simp (disch := omega) [z,v0,a,targetNextOps,nextTarget,Boot.applyOps,Boot.AddressOp.apply,v2,row]
        omega
      · simp (disch := omega) [z,v0,a,targetNextOps,nextTarget,Boot.applyOps,Boot.AddressOp.apply,v4,Nat.add_assoc]
      · have v10 := (opt 10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.counter
        have end10 := (targetNext_keep A v (a+10) (by omega) (by omega)).trans v10
        simp [a,v0,end10])
  rw [show 8+18*D+3 = 11+18*D by omega] at cost
  exact ⟨t,l,cost,loop,out.data,out.frame,out.ready,out.source,out.sourceValue⟩

private theorem run_source {n : ℕ} (A : Ports) (R : V5TightPathsRAM.Ports) (m u : Mem) (D W : ℕ)
    (h : Setup A R m n D) (i : Fin n) (ws : List ℕ) (k : ℕ)
    (prog : Progress A R m ws k u) (bounds : ws.length+(n+1)*(6*D) ≤ 6*numEdges n D)
    (safe : Safe W u) (base : Frames A R m n D m u)
    (node : u.index (A.scratch+1) = vertex R m (some i)) (value : u.index (A.scratch+3) = valueAddr R m (some i)) :
    ∃ t l, l ≤ 16+(4+18*D)+n*(11+18*D) ∧ Eval W (sourceRow A R) u l t ∧
      t.data = u.data ∧ BroadFrame A R m n D u t ∧
      Progress A R m (ws++(namesAt A R m i none D D++targetsAt A R m i D n)) (k+(n+1)*D) t ∧
      t.index (A.scratch+1) = vertex R m (some i)+3 ∧
      t.index (A.scratch+3) = valueAddr R m (some i)+1 := by
  let a := A.scratch
  let v := Boot.applyOps (terminalOps A R) u
  have beginRun : Eval W (Boot.program (terminalOps A R)) u 2 v := Boot.ops_spec (fun r => ratBits r≤W) _ _ safe
  have beginKeep (q : ℕ) (eq : ∀ d≤11, q ≠ a+d) : v.index q = u.index q :=
    terminal_keep A R u q (eq 2 (by decide)) (eq 4 (by decide))
  have initF : Frames A R m n D u v := static_outside beginKeep
  have initB : BroadFrame A R m n D u v := by
    intro q hq
    rcases hq with hq | rfl
    · exact initF q hq
    · exact terminal_keep A R u _ (by omega) (by omega)
  have init := static_progress h prog (by omega) beginKeep (terminal_keep A R u _ (by omega) (by omega))
  have a1 := (terminal_keep A R u (a+1) (by omega) (by omega)).trans node
  have a3 := (terminal_keep A R u (a+3) (by omega) (by omega)).trans value
  have getF : u.index R.forest = m.index R.forest := base _ (h.inputs _ (by simp [params]))
  have a2 : v.index (a+2) = vertex R m (none : Option (Fin n)) := by
    simp (disch := omega) [v,terminalOps,a,Boot.applyOps,Boot.AddressOp.apply,getF,vertex,row]
  have a4 : v.index (a+4) = valueAddr R m (none : Option (Fin n)) := by
    simp [v,terminalOps,a,Boot.applyOps,Boot.AddressOp.apply,valueAddr]
  have terminalBound : ws.length+6*D ≤ 6*numEdges n D := by
    have hb := Nat.mul_le_mul_right (6*D) (show 1≤n+1 by omega)
    simp at hb
    omega
  obtain ⟨w,c,cBound,record,dat,terminalProg,kept⟩ := cost_run A R m v D W h i none ws k
    init terminalBound beginRun.safe_end (fun q eq => (initF _ eq).trans (base _ eq)) a1 a2 a3 a4
  have boundW : m.index R.edges+ws.length+6*D ≤ m.index R.edges+6*numEdges n D := by omega
  have wFrame : BroadFrame A R m n D v w := by
    intro q cq
    rcases cq with hnot | rfl
    · exact kept _ (protected_untouched hnot _ (costRegs_work A R) (Nat.le_add_right _ _) boundW)
    · exact kept _ (static_cost_bound h 11 (by decide) (by decide) (by decide) (by decide) (by decide)
        (Nat.le_add_right _ _) boundW)
  have keptLow (r : ℕ) (hr : r≤4) : w.index (a+r) = v.index (a+r) :=
    kept _ (static_cost_bound h r (by omega) (by omega) (by omega) (by omega) (by omega) (Nat.le_add_right _ _) boundW)
  have w2 : w.index (A.scratch+2) = row R m 0 := (keptLow 2 (by decide)).trans a2
  have wMem : Frames A R m n D m w := fun q hq => (wFrame _ (.inl hq)).trans ((initF _ hq).trans (base _ hq))
  have getY : w.index 74 = m.index 74 := wMem _ (h.inputs _ (by simp [params]))
  have eq74 : 74 ≠ A.scratch+2 := const_regs A R m h _ (by simp [params]) _ (scratch_work A R 2 (by decide))
  let w0 := Boot.applyOps (targetEntryOps A) w
  have wRun : Eval W (Boot.program (targetEntryOps A)) w 4 w0 := Boot.ops_spec (fun r => ratBits r≤W) _ _ record.safe_end
  have w0keep (q : ℕ) (eq : ∀ d≤11, q ≠ a+d) : w0.index q = w.index q :=
    targetEntry_keep A w _ (eq 2 (by decide)) (eq 4 (by decide))
  have w0frame : BroadFrame A R m n D w w0 := by
    intro q hq
    rcases hq with hq | rfl
    · exact static_outside w0keep q hq
    · exact targetEntry_keep A w _ (by omega) (by omega)
  have boundTerminal : (ws++namesAt A R m i none D D).length+n*(6*D) ≤ 6*numEdges n D := by
    rw [List.length_append,names_len A R m i none D D le_rfl]
    rw [show ws.length+6*D+n*(6*D) = ws.length+(n+1)*(6*D) by ring]
    exact bounds
  have w0prog := static_progress h terminalProg (by omega) w0keep (targetEntry_keep A w _ (by omega) (by omega))
  have target : w0.index (a+2) = row R m 1 := by
    simp (disch := omega) [w0,targetEntryOps,nextTarget,a,Boot.applyOps,Boot.AddressOp.apply,w2,row]
  have targetVal : w0.index (a+4) = m.index 74 := by
    simp [w0,targetEntryOps,nextTarget,a,Boot.applyOps,Boot.AddressOp.apply,eq74,getY]
  obtain ⟨x,l,finalCost,run,xd,xf,xprog,x1,x3⟩ := run_targets A R m w0 D W h i _ _ w0prog boundTerminal
    wRun.safe_end (fun q hq => (w0frame _ (.inl hq)).trans (wMem _ hq))
    ((targetEntry_keep A w _ (by omega) (by omega)).trans ((keptLow 1 (by decide)).trans a1))
    ((targetEntry_keep A w _ (by omega) (by omega)).trans ((keptLow 3 (by decide)).trans a3)) target targetVal
  let t := Boot.applyOps (sourceNextOps A) x
  have e : Eval W (Boot.program (sourceNextOps A)) x 4 t := Boot.ops_spec (fun r => ratBits r≤W) _ _ run.safe_end
  have allRun : Eval W (sourceRow A R) u (2+(c+(4+(l+4)))) t :=
    beginRun.seq (record.seq (wRun.seq (run.seq e)))
  have tf (q : ℕ) (hh : ∀ d≤11, q ≠ a+d) : t.index q = x.index q :=
    sourceNext_keep A x q (hh 1 (by decide)) (hh 3 (by decide))
  have boundFinal : ((ws++namesAt A R m i none D D)++targetsAt A R m i D n).length ≤ 6*numEdges n D := by
    rw [List.length_append, targets_len A R m i D n le_rfl]
    exact boundTerminal
  have tp := static_progress h xprog boundFinal tf (sourceNext_keep A x _ (by omega) (by omega))
  refine ⟨t,_,by omega,allRun,(Boot.ops_data _ _).trans (xd.trans ((Boot.ops_data _ _).trans
    (dat.trans (Boot.ops_data _ _)))),?_,?_,?_,?_⟩
  · intro q hq
    have hk : t.index q = x.index q := by
      rcases hq with he | rfl
      · exact static_outside tf q he
      · exact sourceNext_keep A x _ (by omega) (by omega)
    exact hk.trans ((xf _ hq).trans ((w0frame _ hq).trans ((wFrame _ hq).trans (initB _ hq))))
  · simpa only [List.append_assoc,Nat.succ_mul,Nat.add_assoc,Nat.add_comm (n*D) D] using tp
  · simp (disch := omega) [t,sourceNextOps,Boot.applyOps,Boot.AddressOp.apply,x1]
  · simp (disch := omega) [t,sourceNextOps,Boot.applyOps,Boot.AddressOp.apply,x3]

private structure SourceLoop (A : Ports) (R : V5TightPathsRAM.Ports) (m : Mem) (n D i : ℕ) (u : Mem) : Prop where
  data : u.data = m.data
  frame : Frames A R m n D m u
  progress : Progress A R m (sourcesAt A R m n D i) (i*((n+1)*D)) u
  node : u.index (A.scratch+1) = row R m (i+1)
  value : u.index (A.scratch+3) = m.index 74+i
  cursor : u.index (A.scratch+11) = i

theorem materialize (A : Ports) (R : V5TightPathsRAM.Ports) (m : Mem) (n D W : ℕ)
    (c : Fin D → ℤ) (h : Setup A R m n D) (safe : Safe W m)
    (cost : ∀ e : Fin D, m.data (m.index A.costs+e.val) = (c e : ℚ)) :
    ∃ t, (fragment A R).Run (fun x : ℚ => ratBits x ≤ W) m (clock n D) t ∧
      t.data = m.data ∧
      (∀ q, ¬ write A R m n D q → t.index q = m.index q) ∧
      RosterInput R t (edges n D) (fun e => m.index A.costs+e.val) (fun e => m.index A.factors+e.val) c := by
  let a := A.scratch
  let v := Boot.applyOps (startOps A R) m
  have boot : Eval W (Boot.program (startOps A R)) m 7 v := Boot.ops_spec (fun r => ratBits r≤W) _ _ safe
  have nc (d : ℕ) (hd:d≤11) : A.scratch+d ≠ R.edgeCount := scratch_count_ne h d hd
  have read (u : ℕ) (hu : u ∈ params A R) (d : ℕ) (hd:d≤11) : u ≠ A.scratch+d :=
    const_regs A R m h u hu _ (scratch_work A R d hd)
  have n1 := nc 1 (by decide)
  have n3 := nc 3 (by decide)
  have n7 := nc 7 (by decide)
  have val1 := read 74 (by simp [params]) 1 (by decide)
  have edge1 := read R.edges (by simp [params]) 1 (by decide)
  have edge3 := read R.edges (by simp [params]) 3 (by decide)
  let I := SourceLoop A R m n D
  have init : I 0 (v.putIndex (a+11) 0) := by
    let v0 := v.putIndex (a+11) 0
    refine ⟨Boot.ops_data _ _,?_,?_,?_,?_,by simp [a]⟩
    · intro q hq
      have ne (d : ℕ) (hd:d≤11) : q ≠ a+d := fun he =>
        hq (.inl (he.symm ▸ scratch_work _ _ d hd))
      have cn : q ≠ R.edgeCount := fun e => hq (.inl (.inr e))
      have ne1 := ne 1 (by decide)
      have ne3 := ne 3 (by decide)
      have ne7 := ne 7 (by decide)
      exact (Memory.putIndex_ne _ (ne 11 (by decide)) _).trans
        (by simp [v,startOps,a,ne1,ne3,ne7,cn,Boot.applyOps,Boot.AddressOp.apply])
    · simp only [sourcesAt,List.take_zero,List.flatMap_nil,Nat.zero_mul]
      refine ⟨rfl,?_,?_,?_⟩
      · have e : R.edgeCount ≠ A.scratch+11 := (nc 11 (by decide)).symm
        simp [v0,v,startOps,a,e,Boot.applyOps,Boot.AddressOp.apply]
      · simp (disch := omega) [v0,v,startOps,a,edge1,edge3,n7,Boot.applyOps,Boot.AddressOp.apply]
      · intro j hj
        simp at hj
    · simp (disch := omega) [v0,v,startOps,a,n1,Boot.applyOps,Boot.AddressOp.apply,row]
    · simp (disch := omega) [v0,v,startOps,a,n3,val1,Boot.applyOps,Boot.AddressOp.apply]
  obtain ⟨t,l,runCost,run,out⟩ := Block.Eval.forRange_invariant (safe := Safe W)
    (body := sourceRow A R) (a+11) 76 n (16+(4+18*D)+n*(11+18*D)) I v boot.safe_end init (by
      intro i u hu
      exact ⟨safe_data hu.data safe,hu.cursor,(hu.frame _ (h.inputs _ (by simp [params]))).trans h.rows⟩) (by
      intro i hi u hu
      let ix : Fin n := ⟨i,hi⟩
      let ws := sourcesAt A R m n D i
      have bound : ws.length+(n+1)*(6*D) ≤ 6*numEdges n D := by
        rw [sources_len A R m n D i hi.le, ← Nat.succ_mul]
        have hh := Nat.mul_le_mul_right ((n+1)*(6*D)) (Nat.succ_le_of_lt hi)
        convert hh using 1 <;> unfold numEdges <;> ring
      obtain ⟨x,k,kBound,exec,dt,hframe,px,node,val⟩ := run_source A R m u D W h ix ws _ hu.progress
        bound (safe_data hu.data safe) hu.frame hu.node hu.value
      have cursor : x.index (a+11) = i := (hframe _ (.inr rfl)).trans hu.cursor
      let z := x.putIndex (a+11) (x.index (a+11)+1)
      have bump := static_bump A x 11 (by decide) (x.index (a+11)+1)
      have plen : (ws++(namesAt A R m ix none D D++targetsAt A R m ix D n)).length ≤ 6*numEdges n D := by
        rw [List.length_append,List.length_append,names_len A R m ix none D D le_rfl,
          targets_len A R m ix D n le_rfl,Nat.add_mul,one_mul] at *
        omega
      have pz := static_progress h px plen bump (Memory.putIndex_ne _ (by omega) _)
      refine ⟨x,k,kBound,exec,dt.trans hu.data,?_,?_,?_,?_,?_⟩
      · exact fun q hq => (static_outside bump _ hq).trans ((hframe _ (.inl hq)).trans (hu.frame _ hq))
      · simpa only [sources_succ A R m n D i hi,Nat.succ_mul] using pz
      · have zz := Memory.putIndex_ne x (show a+1 ≠ a+11 by omega) (x.index (a+11)+1)
        exact zz.trans (node.trans (by simp [vertex,row,ix]; omega))
      · have zz := Memory.putIndex_ne x (show a+3 ≠ a+11 by omega) (x.index (a+11)+1)
        exact zz.trans (by simpa [valueAddr,ix,Nat.add_assoc] using val)
      · simp [a,cursor])
  have e := boot.seq run
  have time : 7+l ≤ clock n D := by
    unfold clock
    calc
      7+l ≤ 7+(n*(16+(4+18*D)+n*(11+18*D)+3)+2) := Nat.add_le_add_left runCost _
      _ = _ := by ring
  refine ⟨t,(Fragment.Run.ofBlock e).mono time,out.data,out.frame,?_,?_,?_⟩
  · exact out.progress.count.trans (by rw [size,numEdges,Nat.mul_assoc])
  · intro j
    rw [congrFun out.data]
    exact cost j
  · have fnode : t.index R.forest = m.index R.forest := out.frame _ (h.inputs _ (by simp [params]))
    have fvals : t.index 74 = m.index 74 := out.frame _ (h.inputs _ (by simp [params]))
    have fwire : t.index R.edges = m.index R.edges := out.frame _ (h.inputs _ (by simp [params]))
    have eq (e : WireEdge n D) :
        wire R t (fun e => m.index A.costs+e.val) (fun e => m.index A.factors+e.val) e =
        wire R m (fun e => m.index A.costs+e.val) (fun e => m.index A.factors+e.val) e := by
      rcases e with ⟨i,j,k⟩
      cases j <;> simp [wire,vertex,row,valueAddr,fnode,fvals]
    have den : (edges n D).flatMap (wire R t (fun e => m.index A.costs+e.val) (fun e => m.index A.factors+e.val)) =
        sourcesAt A R m n D n := by
      rw [all_words]
      congr 1
      funext e
      exact eq e
    dsimp only
    rw [fwire,den]
    exact out.progress.filled

end EF1FPO.V5TightPathsRAM.Universal
