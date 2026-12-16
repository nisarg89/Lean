import Algorithms.SC.FiniteFieldElimination

/-! Reachability for a numbered graph whose edges advance one layer.
A bounded scan stores exactly one flag for each vertex. -/
noncomputable section
namespace SantaClaus
open Complexity Relation
open scoped Classical

structure LayerGraph where
  vertices : ℕ
  root : ℕ
  steps : ℕ
  edge : ℕ → ℕ → Prop
  terminal : ℕ → Prop

namespace LayerGraph

def marked (a : Word) (j : ℕ) : Prop := (fieldAt a j)[0]?.getD false = true

variable (g : LayerGraph)

def firstLayer : Word :=
  FFE.fields g.vertices fun j => [decide (j = g.root)]

def propagate (a : Word) : Word :=
  FFE.fields g.vertices fun j => [decide (j = g.root ∨
    ∃ i < g.vertices, marked a i ∧ g.edge i j)]

def reached (n j : ℕ) : Prop := marked (g.propagate^[n] g.firstLayer) j

def valid : Prop := ∀ j < g.vertices, g.terminal j → g.reached g.steps j

-- uses: FFE.fieldAt_fields
theorem valid_iff {V : Type} (e : V ≃ Fin g.vertices) (root : V) (level : V → ℕ)
    (E : V → V → Prop) (T : V → Prop)
    (hr : (e root).val = g.root)
    (he : ∀ u v, g.edge (e u) (e v) ↔ E u v)
    (ht : ∀ v, g.terminal (e v) ↔ T v)
    (inc : ∀ u v, E u v → level v = level u + 1)
    (bound : ∀ v, T v → level v ≤ g.steps) :
    g.valid ↔ ∀ v, T v → ReflTransGen E root v := by
  have base (v : V) : g.reached 0 (e v) ↔ v = root := by
    rw [reached, Function.iterate_zero_apply, marked, firstLayer, FFE.fieldAt_fields (e v).isLt]
    simp only [List.getElem?_cons_zero, Option.getD_some, decide_eq_true_eq, ← hr,
      ← Fin.ext_iff, e.injective.eq_iff]
  have step (k : ℕ) (v : V) : g.reached (k+1) (e v) ↔
      v = root ∨ ∃ u, g.reached k (e u) ∧ E u v := by
    rw [reached, Function.iterate_succ_apply', marked, propagate, FFE.fieldAt_fields (e v).isLt]
    simp only [List.getElem?_cons_zero, Option.getD_some, decide_eq_true_eq, ← hr,
      ← Fin.ext_iff, e.injective.eq_iff]
    apply or_congr_right
    constructor
    · rintro ⟨i,hi,hm,hE⟩
      obtain ⟨u,hu⟩ := e.surjective ⟨i,hi⟩
      refine ⟨u, ?_, (he u v).mp ?_⟩
      · rw [reached,hu]
        exact hm
      · rw [hu]
        exact hE
    · rintro ⟨u,hu,hE⟩
      exact ⟨_, (e u).isLt, hu, (he u v).mpr hE⟩
  have sound (k : ℕ) (v : V) (h : g.reached k (e v)) : ReflTransGen E root v := by
    induction k generalizing v with
    | zero => rw [(base v).mp h]
    | succ k ih =>
      rcases (step k v).mp h with rfl | ⟨u,hu,hE⟩
      · exact .refl
      · exact (ih u hu).tail hE
  have complete (v : V) (path : ReflTransGen E root v) :
      ∀ k, level v ≤ k → g.reached k (e v) := by
    induction path with
    | refl =>
      rintro (_|k) _
      · exact (base _).mpr rfl
      · exact (step k _).mpr (.inl rfl)
    | @tail u v _ edge ih =>
      have hh := inc u v edge
      rintro (_|k) h
      · omega
      · exact (step k _).mpr (.inr ⟨u, ih k (by omega), edge⟩)
  constructor
  · exact fun ok v t => sound g.steps v (ok _ (e v).isLt ((ht v).mpr t))
  · intro ok j hj t
    obtain ⟨v,hv⟩ := e.surjective ⟨j,hj⟩
    have tv := (ht v).mp (by rw [hv]; exact t)
    have path := complete v (ok v tv) _ (bound v tv)
    rw [hv] at path
    exact path

structure Computable (a : Word → LayerGraph) : Prop where
  vertices : UnaryFn (fun z => (a z).vertices)
  root : UnaryFn (fun z => (a z).root)
  steps : UnaryFn (fun z => (a z).steps)
  edge : ∀ {z : Word → Word} {i j : Word → ℕ}, z ∈ FP → UnaryFn i → UnaryFn j →
    FPPred (fun w => (a (z w)).edge (i w) (j w))
  terminal : ∀ {z : Word → Word} {i : Word → ℕ}, z ∈ FP → UnaryFn i →
    FPPred (fun w => (a (z w)).terminal (i w))

-- uses: FFE.fields_fp FFE.fields_length fieldAt_fp
theorem Computable.valid_fp {a : Word → LayerGraph} (h : Computable a) :
    FPPred (fun w => (a w).valid) := by
  let start (w : Word) := pair w (a w).firstLayer
  let step (w : Word) := pair (pairFst w) ((a (pairFst w)).propagate (pairSnd w))
  have fst := Cobham.fstBlock_mem_FP
  have snd := Cobham.sndBlock_mem_FP
  have hb : start ∈ FP := by
    apply mem_FP_pair id_mem_FP
    unfold firstLayer
    exact FFE.fields_fp h.vertices (FPPred.eq UnaryFn.index h.root.lift).flag_mem_FP
  have hs : step ∈ FP := by
    apply mem_FP_pair fst
    unfold propagate
    apply FFE.fields_fp (h.vertices.comp fst)
    apply FPPred.flag_mem_FP
    apply FPPred.or (FPPred.eq UnaryFn.index h.root.lift.lift)
    have mark := FPPred.getBit
      (fieldAt_fp (mem_FP_comp fst (mem_FP_comp fst snd)) UnaryFn.index) (UnaryFn.const 0)
    have edge := h.edge (mem_FP_comp fst (mem_FP_comp fst fst)) UnaryFn.index UnaryFn.index.lift
    apply (FPPred.exists_lt h.vertices.lift.lift (mark.and edge)).of_iff
    intro w
    simp only [marked, Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]
  have sim (w : Word) (k : ℕ) :
      step^[k] (start w) = pair w ((a w).propagate^[k] (a w).firstLayer) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      simp only [step, pairFst_pair, pairSnd_pair]
  have width := (((UnaryFn.const 2).mul (UnaryFn.length id_mem_FP)).add (UnaryFn.const 2)).add
    (h.vertices.mul (UnaryFn.const 3))
  have short (w : Word) (i : ℕ) (_ : i ≤ (List.replicate (a w).steps true).length) :
      (step^[i] (start w)).length ≤
        (List.replicate (2*w.length+2+(a w).vertices*3) true).length := by
    rw [sim, pair_length, List.length_replicate]
    apply Nat.add_le_add_left
    cases i with
    | zero =>
      rw [Function.iterate_zero_apply, firstLayer]
      exact FFE.fields_length (C := 1) (by intros; exact le_rfl)
    | succ k =>
      rw [Function.iterate_succ_apply', propagate]
      exact FFE.fields_length (C := 1) (by intros; exact le_rfl)
  have it := iterate_mem_FP hs hb h.steps.mem_FP width.mem_FP short
  have all := FPPred.getBit
    (fieldAt_fp (mem_FP_comp fst (mem_FP_comp it snd)) UnaryFn.index) (UnaryFn.const 0)
  have term := h.terminal fst UnaryFn.index
  apply (FPPred.forall_lt h.vertices (term.not.or all)).of_iff
  intro w
  simp only [valid, reached, marked, Function.comp_apply, pairFst_pair, pairSnd_pair,
    List.length_replicate, sim, ← imp_iff_not_or]

end LayerGraph
end SantaClaus
