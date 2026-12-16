import SantaClaus.Hardness.UtilityTable
import SantaClaus.Hardness.ScanControl

/-! Evaluate each layer of the rounded demand table on unary-padded input. -/
noncomputable section
namespace SantaClaus.PromiseTest
open Complexity QueryNetwork.Index
open scoped Classical

structure Efficient (r : Word → Board) : Prop where
  n : UnaryFn (fun w => (r w).agents)
  m : UnaryFn (fun w => (r w).goods)
  b : UnaryFn (fun w => (r w).b)
  cap : UnaryFn (fun w => (r w).cap)
  units : ∀ {z : Word → Word} {i j : Word → ℕ}, z ∈ FP → UnaryFn i → UnaryFn j →
    UnaryFn (fun w => (r (z w)).units (i w) (j w))

variable {r : Word → Board} (h : Efficient r)

theorem bit_map (p : Word → ℕ → Prop) [∀ z, DecidablePred (p z)]
    {n : Word → ℕ} (hn : UnaryFn n)
    (hp : FPPred (fun w => p (pairFst w) (pairSnd w).length)) :
    (fun w => (List.range (n w)).map (fun i => decide (p w i))) ∈ FP := by
  apply bitwise_mem_FP hn.mem_FP
    (hp.ite_mem_FP (constFn_mem_FP [true]) (constFn_mem_FP [false]))
  intro x i
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate]
  split
  · rw [decide_eq_true (by assumption)]
  · rw [decide_eq_false (by assumption)]

include h in
theorem depth_fp : UnaryFn (fun w => (r w).D) := by
  exact ((UnaryFn.const 2).mul h.b).mul ((UnaryFn.const 1).max h.m)

include h in
theorem rows_fp : UnaryFn (fun w => (r w).rows) := by
  exact ((depth_fp h).add (UnaryFn.const 1)).powMin h.n h.cap

include h in
theorem code_fp {z : Word → Word} {g j u : Word → ℕ}
    (hz : z ∈ FP) (hg : UnaryFn g) (hj : UnaryFn j) (hu : UnaryFn u) :
    UnaryFn (fun w => (r (z w)).code (g w) (j w) (u w)) := by
  have hc := h.cap.comp hz
  have hb := ((depth_fp h).comp hz).add (UnaryFn.const 1)
  have hv := h.units (mem_FP_comp Cobham.fstBlock_mem_FP hz) UnaryFn.index hg.lift
  have hd := readDigit_fp hc.lift hb.lift hj.lift UnaryFn.index
  exact assemble_fp (a := fun w i =>
    readDigit (r (z w)).cap ((r (z w)).D+1) (j w) i -
      (if u w = i+1 then (r (z w)).units i (g w) else 0)) hc hb (h.n.comp hz)
    (hd.sub (UnaryFn.ite (FPPred.eq hu.lift (UnaryFn.index.add (UnaryFn.const 1)))
      hv (UnaryFn.const 0)))

include h in
theorem target_fp : UnaryFn (fun w => (r w).target) := by
  exact assemble_fp (a := fun w _ => (r w).D - max 1 (r w).goods)
    h.cap ((depth_fp h).add (UnaryFn.const 1)) h.n
    (((depth_fp h).sub ((UnaryFn.const 1).max h.m)).lift)

include h in
theorem accept_fp {z a : Word → Word} {g j : Word → ℕ}
    (hz : z ∈ FP) (ha : a ∈ FP) (hg : UnaryFn g) (hj : UnaryFn j) :
    FPPred (fun w => (r (z w)).accept (a w) (g w) (j w)) := by
  have ht := code_fp h (mem_FP_comp Cobham.fstBlock_mem_FP hz) hg.lift hj.lift UnaryFn.index
  have he := FPPred.getBit (mem_FP_comp Cobham.fstBlock_mem_FP ha) ht
  apply (FPPred.exists_lt ((h.n.comp hz).add (UnaryFn.const 1)) he).of_iff
  intro w
  simp only [Board.accept,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]

def state (r : Word → Board) (w : Word) (g : ℕ) :=
  frame w ++ searchInput ((r w).table g) g

def step (r : Word → Board) (u : Word) :=
  let w := frameBody u
  let v := frameRest u
  let g := frameSize v
  let bits := (List.range (r w).rows).map fun j => decide ((r w).accept (searchBody v) g j)
  frame w ++ searchInput bits (g+1)

include h in
theorem state_fp : (fun w => state r w 0) ∈ FP := by
  have hi := bit_map (fun _ i => i = 0) (rows_fp h) (FPPred.eq UnaryFn.index (UnaryFn.const 0))
  have hh := Cobham.appendFn_mem_FP (frame_fp id_mem_FP)
    (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) hi)
  exact hh

include h in
theorem step_fp : step r ∈ FP := by
  have hg : UnaryFn (fun u => frameSize (frameRest u)) := UnaryFn.leadingTrueLength frameRest_fp
  have hw := mem_FP_comp frameRest_fp searchBody_fp
  have hx := accept_fp h (mem_FP_comp Cobham.fstBlock_mem_FP frameBody_fp)
    (mem_FP_comp Cobham.fstBlock_mem_FP hw) hg.lift UnaryFn.index
  have hm := bit_map (fun u j => (r (frameBody u)).accept (searchBody (frameRest u))
    (frameSize (frameRest u)) j) ((rows_fp h).comp frameBody_fp) hx
  exact Cobham.appendFn_mem_FP (frame_fp frameBody_fp)
    (Cobham.appendFn_mem_FP (hg.add (UnaryFn.const 1)).mem_FP
      (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) hm))

theorem state_eq (r : Word → Board) (w : Word) (i : ℕ) :
    (step r)^[i] (state r w 0) = state r w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [step,state,(frame_split _ _).1,(frame_split _ _).2,
      (searchBody_input _ _).1,(searchBody_input _ _).2,Board.table]

include h in
theorem run_fp : (fun w => state r w (r w).goods) ∈ FP := by
  have hb := (((UnaryFn.length (frame_fp id_mem_FP)).add h.m).add (UnaryFn.const 1)).add
    (rows_fp h)
  have hs (z : Word) (i : ℕ) (hi : i ≤ (List.replicate (r z).goods true).length) :
      ((step r)^[i] (state r z 0)).length ≤
        (List.replicate ((frame z).length+(r z).goods+1+(r z).rows) true).length := by
    rw [state_eq]
    simp only [state,searchInput,List.length_replicate,List.length_cons,List.length_append,
      Board.table_length] at hi ⊢
    omega
  have hp := iterate_mem_FP (step_fp h) (state_fp h) h.m.mem_FP hb.mem_FP hs
  simpa only [List.length_replicate,state_eq] using hp

include h in
theorem result_fp : FPPred (fun w => (r w).result = true) := by
  have hv := mem_FP_comp (mem_FP_comp (run_fp h) frameRest_fp) searchBody_fp
  apply (FPPred.getBit hv (target_fp h)).of_iff
  intro w
  simp only [Function.comp_apply,state,(frame_split _ _).2,(searchBody_input _ _).2,Board.result]

end SantaClaus.PromiseTest
