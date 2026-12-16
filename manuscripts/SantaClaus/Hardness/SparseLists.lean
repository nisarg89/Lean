import SantaClaus.Hardness.ScanControl

/-! Polynomial-time operations on the framed lists used by the sparse CNF traversal. -/
noncomputable section
namespace SantaClaus.Sparse
open Complexity
variable {α β : Type}

structure Codec (α : Type) where
  put : α → Word
  read : Word → α
  inv : ∀ x, read (put x) = x
  stable : (fun w => put (read w)) ∈ FP

def raw : Codec Word := ⟨id, id, fun _ => rfl, id_mem_FP⟩

def encodeList (A : Codec α) (xs : List α) := pack (xs.map A.put)

def decodeList (A : Codec α) (w : Word) :=
  (List.range (packedCount w)).map fun i => A.read (fieldAt w i)

-- uses: packedCount_pack fieldAt_pack
theorem decode_encode (A : Codec α) (xs : List α) :
    decodeList A (encodeList A xs) = xs := by
  unfold decodeList encodeList
  rw [packedCount_pack, List.length_map]
  apply List.ext_getElem
  · simp
  intro i h h'
  rw [List.getElem_map, List.getElem_range, fieldAt_pack _ _ (by simpa using h'),
    List.getElem_map, A.inv]

-- uses: packedCount_fp fieldAt_fp frame_fp
theorem listStable (A : Codec α) :
    (fun w => encodeList A (decodeList A w)) ∈ FP := by
  have hw := fieldAt_fp pairFst_mem_FP UnaryFn.index
  have he := frame_fp (mem_FP_comp hw A.stable)
  apply mem_FP_of_eq (flatMap_range_mem_FP he packedCount_fp.mem_FP)
  intro w
  simp only [Function.comp_def, pairFst_pair, pairSnd_pair, List.length_replicate,
    decodeList, encodeList, pack, List.flatMap_map]

def many (A : Codec α) : Codec (List α) :=
  ⟨encodeList A, decodeList A, decode_encode A, listStable A⟩

def Wire (A : Codec α) (f : Word → α) := (fun z => A.put (f z)) ∈ FP

variable {A : Codec α} {B : Codec β} {f : Word → α} {xs ys : Word → List α}

-- uses:
theorem read_wire (A : Codec α) {w : Word → Word} (h : w ∈ FP) :
    Wire A (fun z => A.read (w z)) := by
  exact mem_FP_comp h A.stable

-- uses:
theorem Wire.lift (h : Wire A f) : Wire A (fun z => f (pairFst z)) := by
  exact mem_FP_comp pairFst_mem_FP h

-- uses: packedCount_fp packedCount_pack
theorem Wire.length (h : Wire (many A) xs) : UnaryFn (fun z => (xs z).length) := by
  apply (packedCount_fp.comp h).of_eq
  intro z
  simp only [many, encodeList, packedCount_pack, List.length_map]

-- uses:
theorem Wire.append (h : Wire (many A) xs) (k : Wire (many A) ys) :
    Wire (many A) (fun z => xs z ++ ys z) := by
  apply mem_FP_of_eq (Cobham.appendFn_mem_FP h k)
  intro z
  simp only [many, encodeList, List.map_append, pack, List.flatMap_append]

-- uses: frame_fp
theorem Wire.cons (h : Wire A f) (k : Wire (many A) xs) :
    Wire (many A) (fun z => f z :: xs z) := by
  exact Cobham.appendFn_mem_FP (frame_fp h) k

def emit (g : α → List α → Word) : List α → Word
  | [] => []
  | a :: l => g a l ++ emit g l

-- uses: frameRest_pack frameBody_pack decode_encode
theorem range_emit (A : Codec α) (g : α → List α → Word) (l : List α) :
    (List.range l.length).flatMap (fun i =>
      let w := frameRest^[i] (encodeList A l)
      g (A.read (frameBody w)) (decodeList A (frameRest w))) = emit g l := by
  induction l with
  | nil => simp [emit]
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [Function.iterate_zero_apply, Function.iterate_succ_apply, encodeList,
      List.map_cons, frameBody_pack, A.inv, frameRest_pack, emit]
    change g a (decodeList A (encodeList A l)) ++ _ = _
    rw [decode_encode]
    exact congrArg (fun w => g a l ++ w) ih

-- uses: frameRest_fp
theorem skip_fp {w : Word → Word} {i : Word → ℕ} (hw : w ∈ FP) (hi : UnaryFn i) :
    (fun z => frameRest^[i z] (w z)) ∈ FP := by
  have step (z : Word) (k : ℕ) (_ : k < (List.replicate (i z) true).length) :
      (frameRest^[k+1] (w z)).length ≤ (frameRest^[k] (w z)).length + 0 := by
    rw [Function.iterate_succ_apply']
    simp only [frameRest, List.length_drop]
    omega
  simpa only [List.length_replicate] using
    iterate_mem_FP_of_step_le frameRest_fp hw hi.mem_FP 0 step

-- uses: Wire.length range_emit skip_fp
theorem Wire.emit (h : Wire (many A) xs) (g : Word → α → List α → Word)
    (hg : (fun t => g (pairFst t) (A.read (frameBody (pairSnd t)))
      (decodeList A (frameRest (pairSnd t)))) ∈ FP) :
    (fun z => Sparse.emit (g z) (xs z)) ∈ FP := by
  have hw := skip_fp h.lift UnaryFn.index
  have he := mem_FP_comp (mem_FP_pair pairFst_mem_FP hw) hg
  apply mem_FP_of_eq (flatMap_range_mem_FP he h.length.mem_FP)
  intro z
  simp only [Function.comp_def, pairFst_pair, pairSnd_pair, List.length_replicate]
  exact range_emit A (g z) (xs z)

-- uses: Wire.emit frameBody_fp
theorem Wire.concat (h : Wire (many A) xs) (g : Word → α → Word)
    (hg : (fun t => g (pairFst t) (A.read (pairSnd t))) ∈ FP) :
    (fun z => (xs z).flatMap (g z)) ∈ FP := by
  have ht := mem_FP_comp (mem_FP_pair pairFst_mem_FP
    (mem_FP_comp pairSnd_mem_FP frameBody_fp)) hg
  have hu := h.emit (fun z a _ => g z a) (by
    simpa only [Function.comp_def, pairFst_pair, pairSnd_pair] using ht)
  apply mem_FP_of_eq hu
  intro z
  induction xs z with
  | nil => rfl
  | cons a l ih => simp only [Sparse.emit, List.flatMap_cons, ih]

-- uses: Wire.concat frame_fp
theorem Wire.map (h : Wire (many A) xs) (g : Word → α → β)
    (hg : Wire B (fun t => g (pairFst t) (A.read (pairSnd t)))) :
    Wire (many B) (fun z => (xs z).map (g z)) := by
  apply mem_FP_of_eq (h.concat (fun z a => frame (B.put (g z a))) (frame_fp hg))
  intro z
  simp only [many, encodeList, pack, List.flatMap_map]

-- uses: Wire.concat
theorem Wire.flatMap (h : Wire (many A) xs) (g : Word → α → List β)
    (hg : Wire (many B) (fun t => g (pairFst t) (A.read (pairSnd t)))) :
    Wire (many B) (fun z => (xs z).flatMap (g z)) := by
  apply mem_FP_of_eq (h.concat (fun z a => encodeList B (g z a)) hg)
  intro z
  change _ = encodeList B ((xs z).flatMap (g z))
  induction xs z with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, ih]
    simp only [encodeList, List.map_append, pack, List.flatMap_append]

-- uses: Wire.flatMap frame_fp
theorem Wire.filter (h : Wire (many A) xs) (p : Word → α → Bool)
    (hp : FPPred fun t => p (pairFst t) (A.read (pairSnd t)) = true) :
    Wire (many A) (fun z => (xs z).filter (p z)) := by
  apply mem_FP_of_eq (h.concat (fun z a => if p z a then frame (A.put a) else [])
    (hp.ite_mem_FP (frame_fp (mem_FP_comp pairSnd_mem_FP A.stable)) (constFn_mem_FP [])))
  intro z
  change _ = encodeList A ((xs z).filter (p z))
  induction xs z with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    cases ha : p z a <;> simp [encodeList, pack]

-- uses: Wire.filter Wire.length
theorem Wire.any (h : Wire (many A) xs) (p : Word → α → Bool)
    (hp : FPPred fun t => p (pairFst t) (A.read (pairSnd t)) = true) :
    FPPred fun z => (xs z).any (p z) = true := by
  apply (FPPred.lt (UnaryFn.const 0) (h.filter p hp).length).of_iff
  intro z
  rw [← List.ne_nil_iff_length_pos, ne_eq, List.filter_eq_nil_iff, List.any_eq_true]
  push Not
  rfl

end SantaClaus.Sparse
