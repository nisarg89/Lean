import SantaClaus.Gap.RawDigits

/-! Membership in the right span by bounded search over the full coefficient
space, followed by coordinatewise zero-sum tests. -/
noncomputable section
namespace SantaClaus.QueryNetwork.RawFields
open Complexity Index FFE
open scoped Classical

set_option exponentiation.threshold 16384

variable (r : RawFields) (e : Alphabet)

def combination (y t : ℕ) : CodeField :=
  ∑ j ∈ Finset.range r.rows, scalar e (readDigit r.cap 16384 y j) * r.right j t

def inSpan (k i : ℕ) : Prop :=
  ∃ y < min (16384^r.rows) r.cap,
    ∀ t < r.length, r.combination e y t = r.claim e k i t

def total (k t : ℕ) : CodeField :=
  ∑ i ∈ Finset.range r.stages, r.claim e k i t

def accepts (k : ℕ) : ℕ :=
  if (∀ i < r.stages, r.inSpan e k i) ∧ (∀ t < r.length, r.total e k t = 0) then 1 else 0

variable {r e} {u : CodeFieldˣ ≃ Fin 16383} {p : CodePair} {J s L : ℕ}
  {G : QueryNetwork p J s L}

def coeffNumbers (e : Alphabet) (n : ℕ) := Index.func (Equiv.refl (Fin n)) e

-- uses: readDigit_exact scalar_exact
theorem combination_exact (h : Fits r G e u) (a : Fin p.l → CodeField) (t : Fin p.r) :
    r.combination e (coeffNumbers e p.l a) t = (∑ j, a j • p.right j) t := by
  rw [combination,h.rows, ← Fin.sum_univ_eq_sum_range, Finset.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [coeffNumbers,readDigit_exact e h.basisCap a j,scalar_exact,h.right j t]
  rfl

-- uses: claim_exact combination_exact
theorem inSpan_exact [NeZero J] (h : Fits r G e u) (hd : 1 < G.D)
    (x : Fin J → Symbols p.r) (i : Fin J) :
    r.inSpan e (G.claimNumbers e x) i ↔ x i ∈ p.W := by
  rw [inSpan,h.rows,h.length,min_eq_left h.basisCap,CodePair.W,
    Submodule.mem_span_range_iff_exists_fun CodeField]
  constructor
  · rintro ⟨y,hy,he⟩
    let a := (coeffNumbers e p.l).symm ⟨y,hy⟩
    refine ⟨a,?_⟩
    funext t
    rw [← combination_exact h a t,← claim_exact h hd x i t]
    unfold a
    rw [Equiv.apply_symm_apply]
    exact he t t.isLt
  · rintro ⟨a,ha⟩
    refine ⟨coeffNumbers e p.l a,(coeffNumbers e p.l a).isLt,?_⟩
    intro j hj
    let t : Fin p.r := ⟨j,hj⟩
    exact (combination_exact h a t).trans
      ((congrFun ha t).trans (claim_exact h hd x i t).symm)

-- uses: claim_exact inSpan_exact
theorem accepts_exact [NeZero J] (h : Fits r G e u) (hd : 1 < G.D)
    (k : Fin (16384^(p.r * J))) :
    r.accepts e k = 1 ↔
      (∀ i, (G.claimNumbers e).symm k i ∈ p.W) ∧ (∑ i, (G.claimNumbers e).symm k i) = 0 := by
  obtain ⟨x,rfl⟩ := (G.claimNumbers e).surjective k
  rw [Equiv.symm_apply_apply]
  have vs : (∀ i < r.stages, r.inSpan e (G.claimNumbers e x) i) ↔ ∀ i, x i ∈ p.W := by
    rw [h.stages,Fin.forall_iff]
    exact forall_congr' fun i => forall_congr' fun hi => inSpan_exact h hd x ⟨i,hi⟩
  have zero : (∀ t < r.length, r.total e (G.claimNumbers e x) t = 0) ↔ ∑ i, x i = 0 := by
    rw [h.length,funext_iff,Fin.forall_iff]
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    let t : Fin p.r := ⟨j,hj⟩
    change r.total e (G.claimNumbers e x) t = 0 ↔ (∑ i, x i) t = 0
    rw [total,h.stages, ← Fin.sum_univ_eq_sum_range,Finset.sum_apply]
    have he : (∑ i : Fin J, r.claim e (G.claimNumbers e x) i t) =
        ∑ i : Fin J, x i t := Finset.sum_congr rfl fun i _ => claim_exact h hd x i t
    rw [he]
  unfold accepts
  simp only [vs,zero,ite_eq_left_iff,zero_ne_one,imp_false,not_not]

namespace Computable
variable {d : Word → RawFields} (h : Computable e d)
  {z : Word → Word} (hz : z ∈ FP) {x i t : Word → ℕ}
include h hz

-- uses: FFE.ScalarFP.binary FFE.ScalarFP.sum scalar_fp readDigit_fp
theorem combination_fp (hx : UnaryFn x) (ht : UnaryFn t) :
    ScalarFP e (fun w => (d (z w)).combination e (x w) (t w)) := by
  have cap := h.cap.comp hz
  have v := scalar_fp e (readDigit_fp cap.lift (UnaryFn.const 16384) hx.lift UnaryFn.index)
  have y := h.right (mem_FP_comp Cobham.fstBlock_mem_FP hz) UnaryFn.index ht.lift
  unfold combination
  apply ScalarFP.sum (h.rows.comp hz)
  exact ScalarFP.binary (· * ·) v (show ScalarFP e
    (fun w => (d (z (pairFst w))).right (pairSnd w).length (t (pairFst w))) from y)

-- uses: combination_fp claim_fp
theorem inSpan_fp (hx : UnaryFn x) (hi : UnaryFn i) :
    FPPred (fun w => (d (z w)).inSpan e (x w) (i w)) := by
  have p := Cobham.fstBlock_mem_FP
  have q := mem_FP_comp p hz
  have q₂ := mem_FP_comp p q
  have a := h.combination_fp q₂ UnaryFn.index.lift UnaryFn.index
  have b := h.shape.claim_fp q₂ e hx.lift.lift hi.lift.lift UnaryFn.index
  have eq := FPPred.eq a b
  have all := FPPred.forall_lt (h.length.comp q) eq
  have ex := FPPred.exists_lt
    ((UnaryFn.const 16384).powMin (h.rows.comp hz) (h.cap.comp hz)) all
  apply ex.of_iff
  intro w
  simp only [inSpan,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate,
    ← Fin.ext_iff,e.injective.eq_iff]

-- uses: FFE.ScalarFP.sum claim_fp
theorem total_fp (hx : UnaryFn x) (ht : UnaryFn t) :
    ScalarFP e (fun w => (d (z w)).total e (x w) (t w)) := by
  unfold total
  apply ScalarFP.sum (h.stages.comp hz)
  exact h.shape.claim_fp (mem_FP_comp Cobham.fstBlock_mem_FP hz)
    e hx.lift UnaryFn.index ht.lift

-- uses: inSpan_fp total_fp FFE.ScalarFP.nonzero
theorem accepts_fp (hx : UnaryFn x) :
    UnaryFn (fun w => (d (z w)).accepts e (x w)) := by
  have q := mem_FP_comp Cobham.fstBlock_mem_FP hz
  have hm := FPPred.forall_lt (h.stages.comp hz)
    (h.inSpan_fp q hx.lift UnaryFn.index)
  have ht := FPPred.forall_lt (h.length.comp hz)
    (h.total_fp q hx.lift UnaryFn.index).nonzero.not
  have ok : FPPred fun w =>
      (∀ i < (d (z w)).stages, (d (z w)).inSpan e (x w) i) ∧
      (∀ t < (d (z w)).length, (d (z w)).total e (x w) t = 0) := by
    simpa only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate,
      not_not,ne_eq] using hm.and ht
  exact UnaryFn.ite ok (UnaryFn.const 1) (UnaryFn.const 0)

end Computable
end SantaClaus.QueryNetwork.RawFields
