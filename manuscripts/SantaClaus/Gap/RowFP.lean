import SantaClaus.Gap.TargetRows

/-! Address the numbered rows at polynomial cost in a padded description.
The basic field operations may be supplied by tables or by direct algorithms. -/
noncomputable section
namespace SantaClaus.QueryNetwork.RowData
open Complexity Index

structure Computable (r : Word → RowData) : Prop where
  stages : UnaryFn (fun w => (r w).stages)
  base : UnaryFn (fun w => (r w).base)
  hist : UnaryFn (fun w => (r w).hist)
  digits : UnaryFn (fun w => (r w).digits)
  claims : UnaryFn (fun w => (r w).claims)
  zeroH : UnaryFn (fun w => (r w).zeroH)
  zeroD : UnaryFn (fun w => (r w).zeroD)
  count : ∀ {z : Word → Word} {i : Word → ℕ}, z ∈ FP → UnaryFn i →
    UnaryFn (fun w => (r (z w)).count (i w))
  accept : ∀ {z : Word → Word} {k : Word → ℕ}, z ∈ FP → UnaryFn k →
    UnaryFn (fun w => (r (z w)).accept (k w))
  response : ∀ {z : Word → Word} {i k a : Word → ℕ}, z ∈ FP →
    UnaryFn i → UnaryFn k → UnaryFn a →
    UnaryFn (fun w => (r (z w)).response (i w) (k w) (a w))
  projection : ∀ {z : Word → Word} {i t k a b : Word → ℕ}, z ∈ FP →
    UnaryFn i → UnaryFn t → UnaryFn k → UnaryFn a → UnaryFn b →
    UnaryFn (fun w => (r (z w)).projection (i w) (t w) (k w) (a w) (b w))

namespace Computable

variable {r : Word → RowData} (h : Computable r) {z : Word → Word}
  (hz : z ∈ FP) {i g k a b : Word → ℕ}

include h hz

-- uses: Index.sum_fp
theorem offset_fp (hi : UnaryFn i) :
    UnaryFn (fun w => (r (z w)).offset (i w)) := by
  have hw := mem_FP_comp Cobham.fstBlock_mem_FP hz
  exact Index.sum_fp (a := fun w j =>
    (r (z w)).hist * ((r (z w)).base * (r (z w)).count j)) hi
    ((h.hist.comp hw).mul ((h.base.comp hw).mul (h.count hw UnaryFn.index)))

-- uses: offset_fp
theorem dimensions_fp :
    UnaryFn (fun w => (r (z w)).ordinary) ∧ UnaryFn (fun w => (r (z w)).cut) ∧
    UnaryFn (fun w => (r (z w)).gates) ∧ UnaryFn (fun w => (r (z w)).goods) := by
  have n := h.stages.comp hz
  have d := h.base.comp hz
  have a := h.hist.comp hz
  have b := h.digits.comp hz
  have ord := (n.mul a).add ((h.offset_fp hz n).add (n.mul (a.mul b)))
  have left := n.mul (a.mul d)
  have gates := left.add (a.mul b)
  exact ⟨ord,left,gates,ord.add (gates.add (b.mul (b.mul b)))⟩

-- uses: offset_fp
theorem locate_fp (ha : UnaryFn a) :
    UnaryFn (fun w => (r (z w)).locate (a w)) := by
  have hw := mem_FP_comp Cobham.fstBlock_mem_FP hz
  have pos := h.offset_fp hw (UnaryFn.index.add (UnaryFn.const 1))
  apply ((h.stages.comp hz).find (FPPred.lt ha.lift pos)).of_eq
  intro w
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate, Function.comp_apply, locate]

set_option maxHeartbeats 1200000 in
-- uses: Index.readDigit_fp Index.assemble_fp dimensions_fp
theorem leaf_fp (ha : UnaryFn a) (hb : UnaryFn b) (hk : UnaryFn k) :
    UnaryFn (fun w => (r (z w)).leafIndex (a w) (b w) (k w)) := by
  have n := h.stages.comp hz
  have d := h.base.comp hz
  have T := h.digits.comp hz
  have H := h.hist.comp hz
  obtain ⟨o,_,g,_⟩ := h.dimensions_fp hz
  have B := d.mul d
  have x := readDigit_fp H.lift (d.mul B).lift ha.lift UnaryFn.index
  have v := x.mod B.lift
  have y := h.projection (mem_FP_comp Cobham.fstBlock_mem_FP hz) UnaryFn.index
    hb.lift hk.lift (v.div d.lift) (v.mod d.lift)
  have copy : UnaryFn (fun w => (r (z w)).copies (a w)) :=
    assemble_fp (a := fun w j => (r (z w)).block (a w) j /
      ((r (z w)).base * (r (z w)).base)) T d n (x.div B.lift)
  have proj : UnaryFn (fun w => (r (z w)).projections (a w) (b w) (k w)) := by
    unfold projections
    apply assemble_fp T d n
    exact y
  exact o.add (g.add ((proj.add (T.mul copy)).add ((T.mul T).mul hb)))

set_option maxHeartbeats 1200000 in
-- uses: dimensions_fp offset_fp leaf_fp
theorem row_fp (hg : UnaryFn g) (hk : UnaryFn k) :
    UnaryFn (fun w => (r (z w)).rowCount (g w)) ∧
    UnaryFn (fun w => (r (z w)).rowEntry (g w) (k w)) := by
  have n := h.stages.comp hz
  have d := h.base.comp hz
  have T := h.digits.comp hz
  have H := h.hist.comp hz
  have one := UnaryFn.const 1
  have zero := UnaryFn.const 0
  obtain ⟨o,cut,_,_⟩ := h.dimensions_fp hz
  have i := hg.div (H.mul d)
  have c := h.count hz i
  have first := FPPred.lt hg cut
  refine ⟨(UnaryFn.ite first c (h.claims.comp hz)).add one, ?_⟩
  have k' := hk.sub one
  have x := hg.mod (H.mul d)
  have pair := (k'.add (c.mul (x.mod d))).add ((d.mul c).mul (x.div d))
  have choice := (n.mul H).add ((h.offset_fp hz i).add pair)
  have w := hg.sub cut
  have leaf := h.leaf_fp hz (w.div T) (w.mod T) k'
  have ok := FPPred.eq (h.accept hz k') one
  have alt := UnaryFn.ite first (choice.add one) (UnaryFn.ite ok (leaf.add one) zero)
  exact UnaryFn.ite (FPPred.eq hk zero) ((o.add hg).add one) alt

set_option maxHeartbeats 1200000 in
-- uses: Index.overwrite_fp locate_fp offset_fp
theorem choiceNext_fp (ha : UnaryFn a) (hb : UnaryFn b) :
    UnaryFn (fun w => (r (z w)).choiceNext (a w) (b w)) := by
  have n := h.stages.comp hz
  have d := h.base.comp hz
  have T := h.digits.comp hz
  have H := h.hist.comp hz
  have i := h.locate_fp hz ha
  have c := h.count hz i
  have x := ha.sub (h.offset_fp hz i)
  have v := x.mod (d.mul c)
  have z' := h.response hz i (v.mod c) hb
  have q := (z'.add (d.mul hb)).add ((d.mul d).mul (v.div c))
  have w := overwrite_fp H (d.mul (d.mul d)) n (x.div (d.mul c)) i q
  have next := i.add (UnaryFn.const 1)
  exact UnaryFn.ite (FPPred.lt next n) (w.add (H.mul next))
    ((n.mul H).add ((h.offset_fp hz n).add ((h.zeroD.comp hz).add (T.mul w))))

set_option maxHeartbeats 1200000 in
-- uses: Index.overwrite_fp dimensions_fp offset_fp
theorem digitNext_fp (ha : UnaryFn a) (hb : UnaryFn b) :
    UnaryFn (fun w => (r (z w)).digitNext (a w) (b w)) := by
  have n := h.stages.comp hz
  have d := h.base.comp hz
  have T := h.digits.comp hz
  have H := h.hist.comp hz
  obtain ⟨o,cut,_,_⟩ := h.dimensions_fp hz
  have i := ha.div (H.mul T)
  have v := ha.mod (H.mul T)
  have t := overwrite_fp T d n (v.mod T) i hb
  have w := t.add (T.mul (v.div T))
  have next := i.add (UnaryFn.const 1)
  exact UnaryFn.ite (FPPred.lt next n)
    ((n.mul H).add ((h.offset_fp hz n).add (w.add ((H.mul T).mul next))))
    (o.add (cut.add w))

set_option maxHeartbeats 1200000 in
-- uses: dimensions_fp offset_fp choiceNext_fp digitNext_fp
theorem slot_fp (ha : UnaryFn a) (hb : UnaryFn b) :
    UnaryFn (fun w => (r (z w)).slotEntry (a w) (b w)) := by
  have n := h.stages.comp hz
  have d := h.base.comp hz
  have H := h.hist.comp hz
  have one := UnaryFn.const 1
  have zero := UnaryFn.const 0
  have o := (h.dimensions_fp hz).1
  have seed := hb.sub one
  have x := ha.sub (n.mul H)
  have endBlock := h.offset_fp hz n
  have stage := o.add ((seed.add (d.mul (ha.mod H))).add ((H.mul d).mul (ha.div H)))
  have select := h.choiceNext_fp hz x seed
  have digits := h.digitNext_fp hz (x.sub endBlock) seed
  have alt := UnaryFn.ite (FPPred.lt ha (n.mul H)) stage
    (UnaryFn.ite (FPPred.lt x endBlock) select digits)
  have own := UnaryFn.ite (FPPred.eq ha (h.zeroH.comp hz)) zero (ha.add one)
  exact UnaryFn.ite (FPPred.eq hb zero) own (alt.add one)

end Computable
end SantaClaus.QueryNetwork.RowData
