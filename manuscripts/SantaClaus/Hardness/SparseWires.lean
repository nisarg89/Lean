import SantaClaus.Hardness.SparseLists
import SantaClaus.Hardness.SparseBudget
import ArithmeticPrograms.Machines.FPWordPredicates

/-! Tests and indexed reads in the sparsification controller. -/
noncomputable section
namespace SantaClaus.Sparse
open Complexity
variable {α : Type} {A : Codec α} {xs : Word → List α} {f g : Word → α}

-- uses:
theorem budget_fp (q : ℕ) {v : Word → ℕ} (hv : UnaryFn v) :
    UnaryFn (fun z => budget q (v z)) := by
  have hn := hv.add (UnaryFn.const 1)
  have he := ((UnaryFn.const 2).log hn).div (UnaryFn.const q)
  apply (UnaryFn.const 2).pow_of_le he hn
  intro z
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self _ _)).trans
    (Nat.pow_log_le_self _ (by omega))

-- uses:
theorem const_wire (A : Codec α) (a : α) : Wire A (fun _ => a) := by
  exact constFn_mem_FP (A.put a)

-- uses:
theorem Wire.comp (h : Wire A f) {w : Word → Word} (hw : w ∈ FP) :
    Wire A (fun z => f (w z)) := by
  exact mem_FP_comp hw h

-- uses:
theorem Wire.ite {p : Word → Prop} [DecidablePred p]
    (hp : FPPred p) (hf : Wire A f) (hg : Wire A g) :
    Wire A (fun z => if p z then f z else g z) := by
  apply mem_FP_of_eq (hp.ite_mem_FP hf hg)
  intro z
  split <;> simp_all

-- uses:
theorem Wire.eq (hf : Wire A f) (hg : Wire A g) :
    FPPred (fun z => f z = g z) := by
  apply (FairDivision.Optimization.FPWordPredicates.wordEq hf hg).of_iff
  exact fun z => (Function.LeftInverse.injective A.inv).eq_iff

-- uses: Wire.cons const_wire
theorem Wire.singleton (hf : Wire A f) :
    Wire (many A) (fun z => [f z]) := by
  exact hf.cons (const_wire (many A) [])

-- uses: read_wire frameBody_fp frameBody_pack
theorem Wire.head (h : Wire (many A) xs) :
    Wire A (fun z => (xs z).headD (A.read [])) := by
  apply mem_FP_of_eq (read_wire A (mem_FP_comp h frameBody_fp))
  intro z
  change A.put (A.read (frameBody (encodeList A (xs z)))) = A.put ((xs z).headD _)
  cases xs z with
  | nil => rfl
  | cons a l => simp only [List.headD_cons, encodeList, List.map_cons, frameBody_pack, A.inv]

-- uses: frameRest_fp frameRest_pack
theorem Wire.tail (h : Wire (many A) xs) :
    Wire (many A) (fun z => (xs z).tail) := by
  apply mem_FP_of_eq (mem_FP_comp h frameRest_fp)
  intro z
  change frameRest (encodeList A (xs z)) = encodeList A (xs z).tail
  cases xs z with
  | nil => rfl
  | cons a l => exact frameRest_pack _ _

-- uses: Wire.length fieldAt_pack fieldAt_fp read_wire
theorem Wire.get (h : Wire (many A) xs) {i : Word → ℕ} (hi : UnaryFn i) :
    Wire A (fun z => (xs z).getD (i z) (A.read [])) := by
  have ht := read_wire A (fieldAt_fp h hi)
  have hl := FPPred.lt hi h.length
  apply mem_FP_of_eq (hl.ite_mem_FP ht (constFn_mem_FP (A.put (A.read []))))
  intro z
  change (if i z < (xs z).length then A.put (A.read (fieldAt (encodeList A (xs z)) (i z)))
    else A.put (A.read [])) = A.put ((xs z).getD (i z) _)
  split
  · rename_i hlt
    rw [encodeList, fieldAt_pack _ _ (by simpa using hlt), List.getElem_map,
      A.inv, List.getD_eq_getElem _ _ hlt]
  · rename_i hge
    rw [List.getD_eq_default _ _ (le_of_not_gt hge)]

-- uses: Wire.length Wire.get Wire.lift
theorem Wire.reverse (h : Wire (many A) xs) :
    Wire (many A) (fun z => (xs z).reverse) := by
  have hi := (h.length.lift.sub (UnaryFn.const 1)).sub UnaryFn.index
  have he := frame_fp (h.lift.get hi)
  apply mem_FP_of_eq (flatMap_range_mem_FP he h.length.mem_FP)
  intro z
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate]
  let G := fun i => (xs z).getD ((xs z).length - 1 - i) (A.read [])
  have hrev : (List.range (xs z).length).map G = (xs z).reverse := by
    apply List.ext_getElem
    · simp
    intro i hi hj
    rw [List.getElem_map, List.getElem_range, List.getElem_reverse]
    exact List.getD_eq_getElem _ _ (by rw [List.length_reverse] at hj; omega)
  change _ = encodeList A (xs z).reverse
  rw [← hrev]
  simp only [encodeList, pack, List.flatMap_map, G]

-- uses: Wire.any
theorem Wire.all (h : Wire (many A) xs) (p : Word → α → Bool)
    (hp : FPPred fun t => p (pairFst t) (A.read (pairSnd t)) = true) :
    FPPred fun z => (xs z).all (p z) = true := by
  have hn := h.any (fun z a => !(p z a)) (hp.not.of_iff fun _ => by simp)
  apply hn.not.of_iff
  intro z
  simp [List.any_eq_true, List.all_eq_true]

end SantaClaus.Sparse
