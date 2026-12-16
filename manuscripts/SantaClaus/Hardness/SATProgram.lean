import SantaClaus.Hardness.LocalProgram
import SantaClaus.Hardness.Exhaustive

/-! Compile the two dense SAT inputs to a common finite list of truth tables.
Each original variable, gate wire and clause suffix has a unique natural name. -/
noncomputable section
namespace SantaClaus.SATProgram
open Complexity LocalProgram
open scoped Classical

def name : CheckName → ℕ
  | .inl i => 2*i
  | .inr (i,j) => 2*Nat.pair i j+1

def table (f : Bool → Bool → Bool → Bool) : Word :=
  [f false false false, f false false true, f false true false, f false true true,
    f true false false, f true false true, f true true false, f true true true]

def fields (x y z : ℕ) (t : Word) :=
  pack [List.replicate x true, List.replicate y true, List.replicate z true, t]

def record (c : TruthCheck) := fields (name c.left) (name c.right) (name c.result) (table c.test)
def array (cs : List TruthCheck) := pack (cs.map record)

def contains (c : Word) (u : ℕ) : Prop :=
  (fieldAt c 0).length = u ∨ (fieldAt c 1).length = u ∨ (fieldAt c 2).length = u

def truth (a c : Word) : Prop :=
  let v := fun i => atBit a (fieldAt c i).length
  atBit (fieldAt c 3) ((if v 0 then 4 else 0) + (if v 1 then 2 else 0) +
    (if v 2 then 1 else 0)) = true

def tests (c : Word) (t H y : ℕ) : Tests where
  groups := t
  budget := H
  limit := y
  bound := c.length+1
  present i u := ∃ k < packedCount c, k % t = i ∧ contains (fieldAt c k) u
  accept i a := ∀ k < packedCount c, k % t = i → truth a (fieldAt c k)

-- uses:
theorem name_inj : Function.Injective name := by
  rintro (i|⟨i,j⟩) (k|⟨k,l⟩) he <;> simp only [name] at he
  · exact congrArg Sum.inl (by omega)
  · omega
  · omega
  · obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp
      (show Nat.pair i j = Nat.pair k l by omega)
    rfl

-- uses:
theorem name_pair_fp {i j : Word → ℕ} (hi : UnaryFn i) (hj : UnaryFn j) :
    UnaryFn (fun w => name (.inr (i w,j w))) := by
  have h := UnaryFn.ite (FPPred.lt hi hj) ((hj.mul hj).add hi) (((hi.mul hi).add hi).add hj)
  exact ((UnaryFn.const 2).mul h).add (UnaryFn.const 1)

-- uses: fieldAt_pack
theorem contains_record (c : TruthCheck) (u : ℕ) :
    contains (record c) u ↔ name c.left = u ∨ name c.right = u ∨ name c.result = u := by
  unfold contains record fields
  rw [fieldAt_pack _ 0 (by simp), fieldAt_pack _ 1 (by simp), fieldAt_pack _ 2 (by simp)]
  simp

-- uses: fieldAt_pack
theorem truth_record (c : TruthCheck) (a : Word) :
    truth a (record c) ↔ c.holds (fun x => atBit a (name x)) := by
  have ev (x y z : Bool) : atBit (table c.test) ((if x then 4 else 0) +
      (if y then 2 else 0) + (if z then 1 else 0)) = c.test x y z := by
    cases x <;> cases y <;> cases z <;> rfl
  let l := [List.replicate (name c.left) true, List.replicate (name c.right) true,
    List.replicate (name c.result) true, table c.test]
  have h0 : fieldAt (record c) 0 = List.replicate (name c.left) true := fieldAt_pack l 0 (by simp [l])
  have h1 : fieldAt (record c) 1 = List.replicate (name c.right) true := fieldAt_pack l 1 (by simp [l])
  have h2 : fieldAt (record c) 2 = List.replicate (name c.result) true := fieldAt_pack l 2 (by simp [l])
  have h3 : fieldAt (record c) 3 = table c.test := fieldAt_pack l 3 (by simp [l])
  simp only [truth, h0,h1,h2,h3,List.length_replicate,ev,TruthCheck.holds]

-- uses: fieldAt_pack
theorem name_bound (cs : List TruthCheck) (j : Fin cs.length) (u : ℕ)
    (hu : name (cs.get j).left = u ∨ name (cs.get j).right = u ∨ name (cs.get j).result = u) :
    u ≤ (array cs).length := by
  have inner (c : TruthCheck) (h : name c.left = u ∨ name c.right = u ∨ name c.result = u) :
      u ≤ (record c).length := by
    simp [record, fields, pack, frame]
    omega
  have upper (ws : List Word) (b : Word) (hb : b ∈ ws) : b.length ≤ (pack ws).length := by
    induction ws with
    | nil => simp at hb
    | cons x ws ih =>
      change _ ≤ (frame x ++ pack ws).length
      simp only [List.length_append, frame, List.length_replicate, List.length_cons]
      rcases List.mem_cons.mp hb with rfl|hm
      · omega
      · exact (ih hm).trans (Nat.le_add_left _ _)
  exact (inner _ hu).trans (upper _ _ (List.mem_map.mpr ⟨cs.get j,List.get_mem cs j,rfl⟩))

-- uses: fieldAt_pack
theorem array_get (cs : List TruthCheck) (j : Fin cs.length) :
    fieldAt (array cs) j.val = record (cs.get j) := by
  rw [array, fieldAt_pack _ _ (by simp), List.getElem_map]
  rfl

variable {w a : Word → Word} {t H y : Word → ℕ}

-- uses: fieldAt_fp
theorem contains_fp (hw : w ∈ FP) {i : Word → ℕ} (hi : UnaryFn i) :
    FPPred (fun z => contains (w z) (i z)) := by
  have h (k : ℕ) := FPPred.eq (UnaryFn.length (fieldAt_fp hw (UnaryFn.const k))) hi
  exact (h 0).or ((h 1).or (h 2))

-- uses: fieldAt_fp
theorem truth_fp (hw : w ∈ FP) (ha : a ∈ FP) :
    FPPred (fun z => truth (a z) (w z)) := by
  have h (k c : ℕ) := UnaryFn.ite
    (FPPred.getBit ha (UnaryFn.length (fieldAt_fp hw (UnaryFn.const k))))
    (UnaryFn.const c) (UnaryFn.const 0)
  exact FPPred.getBit (fieldAt_fp hw (UnaryFn.const 3)) (((h 0 4).add (h 1 2)).add (h 2 1))

-- uses: packedCount_fp fieldAt_fp contains_fp truth_fp
theorem tests_ready (hw : w ∈ FP) (ht : UnaryFn t) (hH : UnaryFn H) (hy : UnaryFn y) :
    Ready (fun z => tests (w z) (t z) (H z) (y z)) := by
  refine ⟨ht,hH,hy,(UnaryFn.length hw).add (UnaryFn.const 1),?_,?_⟩
  · intro q i u hq hi hu
    have cs := mem_FP_comp hq hw
    have check := FPPred.eq (UnaryFn.index.mod (ht.comp hq).lift) hi.lift
    have present := contains_fp
      (fieldAt_fp (mem_FP_comp Cobham.fstBlock_mem_FP cs) UnaryFn.index) hu.lift
    apply (FPPred.exists_lt (packedCount_fp.comp cs) (check.and present)).of_iff
    intro z
    simp only [tests, Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]
  · intro q i a hq hi ha
    have cs := mem_FP_comp hq hw
    have check := FPPred.eq (UnaryFn.index.mod (ht.comp hq).lift) hi.lift
    have pass := truth_fp
      (fieldAt_fp (mem_FP_comp Cobham.fstBlock_mem_FP cs) UnaryFn.index)
      (mem_FP_comp Cobham.fstBlock_mem_FP ha)
    apply (FPPred.forall_lt (packedCount_fp.comp cs) (check.and pass.not).not).of_iff
    intro z
    simp only [tests, Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate,
      not_and, not_not]

-- uses: packedCount_pack name_inj contains_record name_bound array_get truth_record
theorem tests_fit (cs : List TruthCheck) (t H y : ℕ) (hy : 2^H ≤ y)
    (hc : ∀ i, ((groupedChecks cs t).support i).card ≤ H) :
    Fits (tests (array cs) t H y) (groupedChecks cs t) H name := by
  have count : packedCount (array cs) = cs.length := by
    rw [array, packedCount_pack, List.length_map]
  refine ⟨rfl,rfl,hy,hc,name_inj,?_,?_⟩
  · intro i u
    change u < (array cs).length+1 ∧
      (∃ k < packedCount (array cs), k % t = i.val ∧ contains (fieldAt (array cs) k) u) ↔ _
    rw [count]
    constructor
    · rintro ⟨_,k,hk,hp,he⟩
      let j : Fin cs.length := ⟨k,hk⟩
      have hi : j ∈ checkIndices cs t i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
      rw [array_get cs j,contains_record] at he
      rcases he with he|he|he
      · exact ⟨⟨(cs.get j).left,Finset.mem_biUnion.mpr ⟨j,hi,by simp⟩⟩,he⟩
      · exact ⟨⟨(cs.get j).right,Finset.mem_biUnion.mpr ⟨j,hi,by simp⟩⟩,he⟩
      · exact ⟨⟨(cs.get j).result,Finset.mem_biUnion.mpr ⟨j,hi,by simp⟩⟩,he⟩
    · rintro ⟨⟨x,hx⟩,rfl⟩
      obtain ⟨j,hj,hm⟩ := Finset.mem_biUnion.mp hx
      have he : name (cs.get j).left = name x ∨ name (cs.get j).right = name x ∨
          name (cs.get j).result = name x := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hm
        rcases hm with rfl|rfl|rfl <;> simp
      exact ⟨Nat.lt_succ_of_le (name_bound cs j _ he),
        j.val, j.isLt,(Finset.mem_filter.mp hj).2, by rw [array_get,contains_record]; exact he⟩
  · intro i a _
    change (∀ k < packedCount (array cs), k % t = i.val → truth a (fieldAt (array cs) k)) ↔ _
    rw [count]
    constructor
    · intro h j hj
      have h' := h _ j.isLt (Finset.mem_filter.mp hj).2
      rwa [array_get, truth_record] at h'
    · intro h k hk hp
      let j : Fin cs.length := ⟨k,hk⟩
      rw [array_get cs j,truth_record]
      exact h j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)

def force (u : ℕ) (b : Bool) := fields u u u (table fun x _ _ => x == b)

def step (y i j : ℕ) (w : Word) :=
  fields (2*cappedNat (w.drop 1) y) (name (.inr (i,j+1))) (name (.inr (i,j)))
    (table fun x t z => z == ((x == atBit w 0) || t))

def chain (y i j : ℕ) (c : Word) :=
  (List.range (packedCount c)).flatMap (fun k => frame (step y i (j+k) (fieldAt c k))) ++
    frame (force (name (.inr (i,j+packedCount c))) false)

def cnf (y : ℕ) (c : Word) :=
  (List.range (packedCount c)).flatMap fun i =>
    frame (force (name (.inr (i,0))) true) ++ chain y i 0 (fieldAt c i)

def fromTable (b : Word) := table fun x y z => z == atBit b (Exhaustive.index x y)

def gate (y v j : ℕ) (b : Word) :=
  fields (2*cappedNat (fieldAt b 0) y) (2*cappedNat (fieldAt b 1) y)
    (2*(v+j)) (fromTable ((fieldAt b 2).take 4))

def circuit (y : ℕ) (w : Word) :=
  frame (force (2*cappedNat (fieldAt w 2) y) true) ++
  FFE.fields (packedCount (fieldAt w 3)) fun j =>
    gate y (cappedNat (fieldAt w 0) y) j (fieldAt (fieldAt w 3) j)

def compile (y : ℕ) (w : Word) :=
  if atBit w 0 then circuit y (w.drop 1) else cnf y (fieldAt (w.drop 1) 1)

-- uses: frame_fp
theorem fields_fp {x u v : Word → ℕ} (hx : UnaryFn x) (hu : UnaryFn u) (hv : UnaryFn v)
    (hw : w ∈ FP) : (fun z => fields (x z) (u z) (v z) (w z)) ∈ FP := by
  exact Cobham.appendFn_mem_FP (frame_fp hx.mem_FP)
    (Cobham.appendFn_mem_FP (frame_fp hu.mem_FP)
      (Cobham.appendFn_mem_FP (frame_fp hv.mem_FP)
        (Cobham.appendFn_mem_FP (frame_fp hw) (constFn_mem_FP []))))

-- uses: fields_fp
theorem force_fp {x : Word → ℕ} (hx : UnaryFn x) (b : Bool) :
    (fun z => force (x z) b) ∈ FP := by
  exact fields_fp hx hx hx (constFn_mem_FP _)

-- uses: fields_fp name_pair_fp cappedNat_fp
theorem step_fp (hy : UnaryFn y) {i j : Word → ℕ} (hi : UnaryFn i) (hj : UnaryFn j)
    (hw : w ∈ FP) : (fun z => step (y z) (i z) (j z) (w z)) ∈ FP := by
  let g (b : Bool) := table (fun x t z => z == ((x == b) || t))
  have hs := FPPred.getBit hw (UnaryFn.const 0)
  have sign : (fun z => g (atBit (w z) 0)) ∈ FP := by
    apply mem_FP_of_eq (hs.ite_mem_FP (constFn_mem_FP (g true)) (constFn_mem_FP (g false)))
    intro z
    unfold atBit
    cases (w z)[0]?.getD false <;> rfl
  exact fields_fp ((UnaryFn.const 2).mul (cappedNat_fp (drop_mem_FP hw (UnaryFn.const 1)) hy))
    (name_pair_fp hi (hj.add (UnaryFn.const 1))) (name_pair_fp hi hj) sign

-- uses: step_fp force_fp name_pair_fp packedCount_fp fieldAt_fp frame_fp
theorem chain_fp (hy : UnaryFn y) {i : Word → ℕ} (hi : UnaryFn i) (hw : w ∈ FP) :
    (fun z => chain (y z) (i z) 0 (w z)) ∈ FP := by
  have n := packedCount_fp.comp hw
  have lit := fieldAt_fp (mem_FP_comp Cobham.fstBlock_mem_FP hw) UnaryFn.index
  have step := step_fp hy.lift hi.lift ((UnaryFn.const 0).add UnaryFn.index) lit
  have last := force_fp (name_pair_fp hi ((UnaryFn.const 0).add n)) false
  apply mem_FP_of_eq (Cobham.appendFn_mem_FP
    (flatMap_range_mem_FP (frame_fp step) n.mem_FP) (frame_fp last))
  intro z
  simp only [chain, Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

-- uses: chain_fp force_fp name_pair_fp packedCount_fp fieldAt_fp frame_fp
theorem cnf_fp (hy : UnaryFn y) (hw : w ∈ FP) : (fun z => cnf (y z) (w z)) ∈ FP := by
  have c := fieldAt_fp (mem_FP_comp Cobham.fstBlock_mem_FP hw) UnaryFn.index
  have start := frame_fp (force_fp (name_pair_fp UnaryFn.index (UnaryFn.const 0)) true)
  have step := Cobham.appendFn_mem_FP start (chain_fp hy.lift UnaryFn.index c)
  apply mem_FP_of_eq (flatMap_range_mem_FP step (packedCount_fp.comp hw).mem_FP)
  intro z
  simp only [cnf, Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

-- uses: fields_fp cappedNat_fp fieldAt_fp
theorem gate_fp (hy : UnaryFn y) {v j : Word → ℕ} (hv : UnaryFn v) (hj : UnaryFn j)
    (hw : w ∈ FP) : (fun z => gate (y z) (v z) (j z) (w z)) ∈ FP := by
  have body := take_mem_FP (fieldAt_fp hw (UnaryFn.const 2)) (UnaryFn.const 4)
  have lit := mem_FP_of_bounded_key body (L := 4)
    (fun z => by rw [List.length_take]; exact min_le_left _ _) fromTable
  exact fields_fp ((UnaryFn.const 2).mul (cappedNat_fp (fieldAt_fp hw (UnaryFn.const 0)) hy))
    ((UnaryFn.const 2).mul (cappedNat_fp (fieldAt_fp hw (UnaryFn.const 1)) hy))
    ((UnaryFn.const 2).mul (hv.add hj)) lit

-- uses: gate_fp force_fp FFE.fields_fp frame_fp fieldAt_fp cappedNat_fp packedCount_fp
theorem circuit_fp (hy : UnaryFn y) (hw : w ∈ FP) :
    (fun z => circuit (y z) (w z)) ∈ FP := by
  have n := cappedNat_fp (fieldAt_fp hw (UnaryFn.const 0)) hy
  have o := cappedNat_fp (fieldAt_fp hw (UnaryFn.const 2)) hy
  have gs := fieldAt_fp hw (UnaryFn.const 3)
  have g := gate_fp hy.lift n.lift UnaryFn.index
    (fieldAt_fp (mem_FP_comp Cobham.fstBlock_mem_FP gs) UnaryFn.index)
  have rows := FFE.fields_fp (f := fun z j => gate (y z) (cappedNat (fieldAt (w z) 0) (y z))
    j (fieldAt (fieldAt (w z) 3) j)) (packedCount_fp.comp gs) g
  exact Cobham.appendFn_mem_FP (frame_fp (force_fp ((UnaryFn.const 2).mul o) true)) rows

-- uses: fieldAt_fp circuit_fp cnf_fp
theorem compile_fp (hy : UnaryFn y) (hw : w ∈ FP) :
    (fun z => compile (y z) (w z)) ∈ FP := by
  have rest := drop_mem_FP hw (UnaryFn.const 1)
  exact (FPPred.getBit hw (UnaryFn.const 0)).ite_mem_FP (circuit_fp hy rest)
    (cnf_fp hy (fieldAt_fp rest (UnaryFn.const 1)))

def literals {v : ℕ} (c : List (Fin v × Bool)) :=
  pack (c.map fun l => l.2 :: natBits l.1.val)

-- uses: packedCount_pack frameRest_pack frameBody_pack cappedNat_bits
theorem chain_eq {v y : ℕ} (hy : v ≤ y) (i j : ℕ) (c : List (Fin v × Bool)) :
    chain y i j (literals c) = array (clauseChain i j c) := by
  induction c generalizing j with
  | nil =>
    simp only [chain,literals,List.map_nil,packedCount_pack,List.length_nil,List.range_zero,
      List.flatMap_nil,List.nil_append, Nat.add_zero]
    change _ = frame _ ++ []
    rw [List.append_nil]
    rfl
  | cons l c ih =>
    let b := l.2 :: natBits l.1.val
    have first : fieldAt (literals (l :: c)) 0 = b := frameBody_pack _ _
    have next (k : ℕ) : fieldAt (literals (l :: c)) (k+1) = fieldAt (literals c) k := by
      rw [fieldAt, Function.iterate_succ_apply]
      change frameBody (frameRest^[k] (frameRest (frame b ++ literals c))) = _
      rw [show frameRest (frame b ++ literals c) = literals c by exact frameRest_pack b _]
      rfl
    have len : packedCount (literals (l :: c)) = packedCount (literals c) + 1 := by
      simp only [literals,packedCount_pack,List.length_map,List.length_cons]
    have stepEq : step y i j b =
        record ⟨.inl l.1.val, .inr (i,j+1), .inr (i,j),
          fun x t z => z == ((x == l.2) || t)⟩ := by
      simp only [step, b, List.drop_one, List.tail_cons, cappedNat_bits (l.1.isLt.le.trans hy)]
      rfl
    have add (k : ℕ) : j + (k + 1) = j + 1 + k := by omega
    rw [clauseChain, show ∀ (x : TruthCheck) xs, array (x :: xs) =
      frame (record x) ++ array xs from fun _ _ => rfl, ← ih (j+1)]
    simp only [chain,len,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,
      Nat.succ_eq_add_one,next,first,Nat.add_zero,stepEq,List.append_assoc]
    rw [add (packedCount (literals c))]
    have aux (k : ℕ) : step y i (j + (k + 1)) (fieldAt (literals c) k) =
        step y i (j + 1 + k) (fieldAt (literals c) k) := by rw [add]
    simp only [aux]

-- uses: packedCount_pack fieldAt_pack chain_eq
theorem cnf_eq {v y : ℕ} (hy : v ≤ y) (cs : List (List (Fin v × Bool))) :
    cnf y (pack (cs.map literals)) = array (cnfChecks cs) := by
  have keys (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ_eq_map, List.finRange_succ, ih, List.map_cons,
        List.map_map, List.map_map]
      rfl
  rw [cnf,packedCount_pack,List.length_map,keys,List.flatMap_map]
  simp only [array,cnfChecks,List.map_flatMap,pack,List.flatMap_assoc]
  apply congrArg (fun f => (List.finRange cs.length).flatMap f)
  funext i
  change _ ++ chain y i.val 0 (fieldAt (pack (cs.map literals)) i.val) = _
  rw [fieldAt_pack _ _ (by simp),List.getElem_map]
  change _ ++ chain y i.val 0 (literals (cs.get i)) = _
  rw [chain_eq hy]
  rfl

-- uses: fieldAt_pack cappedNat_bits
theorem gate_eq {v y : ℕ} (j : ℕ) (hy : v+j ≤ y) (g : BinaryGate (v+j)) :
    gate y v j (pack [natBits g.left.val, natBits g.right.val,
      [g.table false false, g.table false true, g.table true false, g.table true true]]) =
      record ⟨.inl g.left.val,.inl g.right.val,.inl (v+j),
        fun x t z => z == g.table x t⟩ := by
  unfold gate
  rw [fieldAt_pack _ 0 (by simp),fieldAt_pack _ 1 (by simp),fieldAt_pack _ 2 (by simp)]
  simp only [List.getElem_cons_zero, List.getElem_cons_succ,
    cappedNat_bits (g.left.isLt.le.trans hy), cappedNat_bits (g.right.isLt.le.trans hy)]
  rfl

-- uses: cnf_eq gate_eq fieldAt_pack fieldAt_tab cappedNat_bits packedCount_pack FFE.fields_tab
theorem compile_eq (s : SATInput) {y : ℕ} (hy : satSize s ≤ y) :
    compile y (satBits s) = array (satChecks s) := by
  have head0 (b : Word) : compile y (false :: b) = cnf y (fieldAt b 1) := by
    simp [compile, atBit]
  have head1 (b : Word) : compile y (true :: b) = circuit y b := by
    simp [compile, atBit]
  cases s with
  | cnf v cs =>
    rw [satBits, head0, fieldAt_pack _ 1 (by simp), List.getElem_cons_succ,
      List.getElem_cons_zero, satChecks]
    simp only [satSize] at hy
    exact cnf_eq (by omega : v ≤ y) cs
  | circuit v g gs o =>
    let f (i : Fin g) := pack [natBits (gs i).left.val, natBits (gs i).right.val,
      [(gs i).table false false, (gs i).table false true,
       (gs i).table true false, (gs i).table true true]]
    let c (i : Fin g) : TruthCheck :=
      ⟨.inl (gs i).left.val, .inl (gs i).right.val,.inl (v+i.val),
        fun x t z => z == (gs i).table x t⟩
    let w := pack [natBits v, natBits g, natBits o.val, tab f]
    have h0 : fieldAt w 0 = natBits v := fieldAt_pack [natBits v, natBits g, natBits o.val, tab f] 0 (by simp)
    have h2 : fieldAt w 2 = natBits o.val := fieldAt_pack [natBits v, natBits g, natBits o.val, tab f] 2 (by simp)
    have h3 : fieldAt w 3 = tab f := fieldAt_pack [natBits v, natBits g, natBits o.val, tab f] 3 (by simp)
    have n : packedCount (tab f) = g := by rw [tab, packedCount_pack,List.length_ofFn]
    simp only [satSize] at hy
    have he : satBits (.circuit v g gs o) = true :: w := rfl
    have hc : satChecks (.circuit v g gs o) = forceBit (.inl o.val) true :: List.ofFn c := rfl
    have arr (x : TruthCheck) xs : array (x::xs) = frame (record x) ++ pack (xs.map record) := rfl
    have fr : record (forceBit (.inl o.val) true) = force (2*o.val) true := rfl
    rw [he, head1, hc, arr, fr, circuit,h0,h2,h3,n,cappedNat_bits (show v ≤ y by omega),
      cappedNat_bits (show o.val ≤ y by omega),FFE.fields_tab,List.map_ofFn]
    apply congrArg (List.append _)
    apply congrArg (@tab g)
    funext i
    rw [fieldAt_tab]
    exact gate_eq i.val (by omega) (gs i)

def output (w : Word) (t H y : ℕ) := emit (tests (compile y w) t H y)

-- uses: tests_ready compile_fp LocalProgram.Ready.emit_fp
theorem output_fp (hw : w ∈ FP) (ht : UnaryFn t) (hH : UnaryFn H) (hy : UnaryFn y) :
    (fun z => output (w z) (t z) (H z) (y z)) ∈ FP := by
  exact (tests_ready (compile_fp hy hw) ht hH hy).emit_fp

-- uses: compile_eq tests_fit satGroup_support satGroupedGap LocalProgram.Fits.correct
theorem output_spec (s : SATInput) {t H y : ℕ} (ht : 1 ≤ t) (hn : t ≤ satSize s)
    (hb : 24*satSize s ≤ H*t) (hy : 2^H ≤ y) (hl : satSize s ≤ y) :
    (output (satBits s) t H y = [] ∧ ¬satYes s) ∨ ∃ x : GapSource,
      output (satBits s) t H y = gapBits x ∧ GapValid x ∧ x.H = H ∧
      x.d = 3 ∧ x.K = t ∧ (gapYes x ↔ satYes s) := by
  rw [output, compile_eq s hl]
  have hs (i : Fin t) : ((groupedChecks (satChecks s) t).support i).card ≤ H := by
    have := satGroup_support s ht hn hb i
    omega
  exact (tests_fit (satChecks s) t H y hy hs).correct (satGroupedGap s ht hn hb)

end SantaClaus.SATProgram
