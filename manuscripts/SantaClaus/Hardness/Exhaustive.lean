import SantaClaus.Hardness.ScanControl
import Algorithms.SC.Poly

/-! Exhaustive SAT at a successful threshold with fewer wires than the
available binary exponent. A capped search is total on every raw input. -/
noncomputable section
namespace SantaClaus.Exhaustive
open Complexity
open scoped Classical

def wire (a : Word) (k : ℕ) := a[k]?.getD false

def lookup (a w : Word) := wire a (cappedNat w a.length)

def lit (a z : Word) : Prop := lookup a (z.drop 1) = wire z 0

def clause (a c : Word) : Prop := ∃ i < packedCount c, lit a (fieldAt c i)

def formula (a c : Word) : Prop := ∀ i < packedCount c, clause a (fieldAt c i)

def index (x y : Bool) : ℕ := (if x then 2 else 0) + (if y then 1 else 0)

def gate (a : Word) (k : ℕ) (z : Word) : Prop :=
  wire a k = wire (fieldAt z 2) (index (lookup a (fieldAt z 0)) (lookup a (fieldAt z 1)))

def circuit (a c : Word) : Prop :=
  lookup a (fieldAt c 2) = true ∧ ∀ j < packedCount (fieldAt c 3),
    gate a (cappedNat (fieldAt c 0) a.length + j) (fieldAt (fieldAt c 3) j)

def verify (a w : Word) : Prop :=
  if wire w 0 then circuit a (w.drop 1) else formula a (fieldAt (w.drop 1) 1)

def size (w : Word) := sourceCap (searchBody w) (frameSize w)
def small (w : Word) : Prop := size w < Nat.log 2 (frameSize w)
def found (w : Word) : Prop :=
  ∃ k < min (2^size w) (frameSize w), verify (Nat.toBitsLE (size w) k) (searchBody w)

variable {a w : Word → Word}

-- uses:
theorem equal_fp {x y : Word → Bool} (hx : FPPred (fun w => x w = true))
    (hy : FPPred (fun w => y w = true)) : FPPred (fun w => x w = y w) := by
  apply ((hx.and hy).or (hx.not.and hy.not)).of_iff
  intro z
  cases x z <;> cases y z <;> simp

-- uses: cappedNat_fp
theorem lookup_fp (ha : a ∈ FP) (hw : w ∈ FP) :
    FPPred (fun z => lookup (a z) (w z) = true) := by
  exact FPPred.getBit ha (cappedNat_fp hw (UnaryFn.length ha))

-- uses: packedCount_fp fieldAt_fp equal_fp lookup_fp
theorem clause_fp (ha : a ∈ FP) (hw : w ∈ FP) :
    FPPred (fun z => clause (a z) (w z)) := by
  have hi := fieldAt_fp (mem_FP_comp Cobham.fstBlock_mem_FP hw) UnaryFn.index
  have check := equal_fp (lookup_fp (mem_FP_comp Cobham.fstBlock_mem_FP ha)
    (drop_mem_FP hi (UnaryFn.const 1))) (FPPred.getBit hi (UnaryFn.const 0))
  apply (FPPred.exists_lt (packedCount_fp.comp hw) check).of_iff
  intro z
  simp only [clause, lit, wire, Function.comp_apply, pairFst_pair, pairSnd_pair,
    List.length_replicate]

-- uses: clause_fp packedCount_fp fieldAt_fp
theorem formula_fp (ha : a ∈ FP) (hw : w ∈ FP) :
    FPPred (fun z => formula (a z) (w z)) := by
  have h := clause_fp (mem_FP_comp Cobham.fstBlock_mem_FP ha)
    (fieldAt_fp (mem_FP_comp Cobham.fstBlock_mem_FP hw) UnaryFn.index)
  apply (FPPred.forall_lt (packedCount_fp.comp hw) h).of_iff
  intro z
  simp only [formula, Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

-- uses: equal_fp lookup_fp fieldAt_fp
theorem gate_fp (ha : a ∈ FP) {k : Word → ℕ} (hk : UnaryFn k) (hw : w ∈ FP) :
    FPPred (fun z => gate (a z) (k z) (w z)) := by
  have hx := lookup_fp ha (fieldAt_fp hw (UnaryFn.const 0))
  have hy := lookup_fp ha (fieldAt_fp hw (UnaryFn.const 1))
  have hI := (UnaryFn.ite hx (UnaryFn.const 2) (UnaryFn.const 0)).add
    (UnaryFn.ite hy (UnaryFn.const 1) (UnaryFn.const 0))
  exact equal_fp (FPPred.getBit ha hk) (FPPred.getBit (fieldAt_fp hw (UnaryFn.const 2)) hI)

-- uses: gate_fp packedCount_fp fieldAt_fp cappedNat_fp lookup_fp
theorem circuit_fp (ha : a ∈ FP) (hw : w ∈ FP) :
    FPPred (fun z => circuit (a z) (w z)) := by
  have v := cappedNat_fp (fieldAt_fp hw (UnaryFn.const 0)) (UnaryFn.length ha)
  have gs := fieldAt_fp hw (UnaryFn.const 3)
  have test := gate_fp (mem_FP_comp Cobham.fstBlock_mem_FP ha) (v.lift.add UnaryFn.index)
    (fieldAt_fp (mem_FP_comp Cobham.fstBlock_mem_FP gs) UnaryFn.index)
  apply ((lookup_fp ha (fieldAt_fp hw (UnaryFn.const 2))).and
    (FPPred.forall_lt (packedCount_fp.comp gs) test)).of_iff
  intro z
  simp only [circuit, Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

-- uses: circuit_fp formula_fp fieldAt_fp
theorem verify_fp (ha : a ∈ FP) (hw : w ∈ FP) :
    FPPred (fun z => verify (a z) (w z)) := by
  have rest := drop_mem_FP hw (UnaryFn.const 1)
  have htag := FPPred.getBit hw (UnaryFn.const 0)
  have hc := circuit_fp ha rest
  have hf := formula_fp ha (fieldAt_fp rest (UnaryFn.const 1))
  apply ((htag.and hc).or (htag.not.and hf)).of_iff
  intro z
  cases h : (w z)[0]?.getD false <;> simp [verify, wire, h]

-- uses: sourceCap_fp searchBody_fp
theorem size_fp : UnaryFn size := by
  exact sourceCap_fp searchBody_fp (UnaryFn.leadingTrueLength id_mem_FP)

-- uses: size_fp
theorem small_fp : FPPred small := by
  exact FPPred.lt size_fp ((UnaryFn.const 2).log (UnaryFn.leadingTrueLength id_mem_FP))

-- uses: size_fp searchBody_fp verify_fp
theorem found_fp : FPPred found := by
  have cap := (UnaryFn.const 2).powMin size_fp (UnaryFn.leadingTrueLength id_mem_FP)
  have h := verify_fp (toBitsLE_mem_FP size_fp.lift UnaryFn.index)
    (mem_FP_comp Cobham.fstBlock_mem_FP searchBody_fp)
  apply (FPPred.exists_lt cap h).of_iff
  intro z
  simp only [found, frameSize, Function.comp_apply, id_eq, pairFst_pair, pairSnd_pair,
    List.length_replicate]

-- uses: packedCount_pack fieldAt_pack
theorem mappedExists {α : Type} (P : Word → Prop) (l : List α) (f : α → Word) :
    (∃ i < packedCount (pack (l.map f)), P (fieldAt (pack (l.map f)) i)) ↔
    ∃ x ∈ l, P (f x) := by
  rw [packedCount_pack, List.length_map]
  constructor
  · rintro ⟨i,hi,h⟩
    rw [fieldAt_pack _ _ (by simpa), List.getElem_map] at h
    exact ⟨l[i], List.get_mem l ⟨i,hi⟩, h⟩
  · rintro ⟨x,hx,h⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨i,hi,by rw [fieldAt_pack _ _ (by simpa), List.getElem_map]; exact h⟩

-- uses: mappedExists
theorem mappedAll {α : Type} (P : Word → Prop) (l : List α) (f : α → Word) :
    (∀ i < packedCount (pack (l.map f)), P (fieldAt (pack (l.map f)) i)) ↔
    ∀ x ∈ l, P (f x) := by
  have h := mappedExists (fun b => ¬ P b) l f
  simpa only [not_exists, not_and, not_not] using not_congr h

-- uses: mappedExists mappedAll fieldAt_pack cappedNat_bits
theorem verify_cnf {v : ℕ} (cs : List (List (Fin v × Bool))) (b : Word) (hb : v ≤ b.length) :
    verify b (satBits (.cnf v cs)) ↔ ∀ c ∈ cs, ∃ l ∈ c, wire b l.1.val = l.2 := by
  let f (l : Fin v × Bool) := l.2 :: natBits l.1.val
  let g (c : List (Fin v × Bool)) := pack (c.map f)
  change formula b (fieldAt (pack [natBits v, pack (cs.map g)]) 1) ↔ _
  rw [fieldAt_pack _ _ (by simp), List.getElem_cons_succ, List.getElem_cons_zero, formula,
    mappedAll]
  apply forall_congr'
  intro c
  apply forall_congr'
  intro _
  rw [clause, show g c = pack (c.map f) from rfl, mappedExists]
  apply exists_congr
  intro l
  simp only [lit, lookup, f, List.drop_one, List.tail_cons, cappedNat_bits (l.1.isLt.le.trans hb)]
  rfl

-- uses: fieldAt_pack cappedNat_bits
theorem gate_spec {v : ℕ} (g : BinaryGate v) (b : Word) (hb : v ≤ b.length) :
    gate b v (pack [natBits g.left.val, natBits g.right.val,
      [g.table false false, g.table false true, g.table true false, g.table true true]]) ↔
      wire b v = g.table (wire b g.left.val) (wire b g.right.val) := by
  unfold gate lookup
  rw [fieldAt_pack _ 0 (by simp), fieldAt_pack _ 1 (by simp), fieldAt_pack _ 2 (by simp)]
  simp only [List.getElem_cons_zero, List.getElem_cons_succ,
    cappedNat_bits (g.left.isLt.le.trans hb), cappedNat_bits (g.right.isLt.le.trans hb)]
  cases wire b g.left.val <;> cases wire b g.right.val <;> rfl

-- uses: packedCount_pack fieldAt_pack fieldAt_tab cappedNat_bits gate_spec
theorem verify_circuit {v g : ℕ} (gs : (j : Fin g) → BinaryGate (v + j.val))
    (o : Fin (v+g)) (b : Word) (hb : v+g ≤ b.length) :
    verify b (satBits (.circuit v g gs o)) ↔ wire b o.val = true ∧
      ∀ j, wire b (v+j.val) = (gs j).table (wire b (gs j).left.val) (wire b (gs j).right.val) := by
  let row (j : Fin g) := pack [natBits (gs j).left.val, natBits (gs j).right.val,
    [(gs j).table false false, (gs j).table false true, (gs j).table true false,
      (gs j).table true true]]
  let c := pack [natBits v, natBits g, natBits o.val, tab row]
  change circuit b c ↔ _
  have h0 : fieldAt c 0 = natBits v := fieldAt_pack _ 0 (by simp)
  have h2 : fieldAt c 2 = natBits o.val := fieldAt_pack _ 2 (by simp)
  have h3 : fieldAt c 3 = tab row := fieldAt_pack _ 3 (by simp)
  have count : packedCount (tab row) = g := by rw [tab, packedCount_pack, List.length_ofFn]
  rw [circuit, h0, h2, h3, count, lookup, cappedNat_bits (o.isLt.le.trans hb),
    cappedNat_bits (show v ≤ b.length by omega)]
  apply and_congr_right
  intro _
  constructor
  · intro h j
    have hj := h _ j.isLt
    rw [fieldAt_tab] at hj
    exact (gate_spec (gs j) b (by omega)).mp hj
  · intro h j hj
    let i : Fin g := ⟨j,hj⟩
    rw [fieldAt_tab _ i]
    exact (gate_spec (gs i) b (by omega)).mpr (h i)

-- uses: verify_cnf verify_circuit
theorem verify_spec (s : SATInput) :
    (∃ b : Word, b.length = satSize s ∧ verify b (satBits s)) ↔ satYes s := by
  have store (f : ℕ → Bool) (n : ℕ) : ∃ b : Word, b.length = n ∧ ∀ i < n, wire b i = f i := by
    refine ⟨List.ofFn (fun j : Fin n => f j.val), List.length_ofFn, ?_⟩
    intro i hi
    rw [wire, List.getElem?_eq_getElem (by simpa), List.getElem_ofFn]
    rfl
  cases s with
  | cnf v cs =>
    let N := satSize (.cnf v cs)
    have hv : v ≤ N := by simp only [N, satSize]; omega
    constructor
    · rintro ⟨b,hb,h⟩
      exact ⟨fun i => wire b i.val, (verify_cnf cs b (by rw [hb]; exact hv)).mp h⟩
    · rintro ⟨a,ha⟩
      obtain ⟨b,hb,h⟩ := store (fun i => if hi : i < v then a ⟨i,hi⟩ else false) N
      refine ⟨b,hb,(verify_cnf cs b (by omega)).mpr ?_⟩
      intro c hc
      obtain ⟨l,hl,e⟩ := ha c hc
      exact ⟨l,hl,by rw [h _ (l.1.isLt.trans_le hv), dite_eq_left l.1.isLt]; exact e⟩
  | circuit v g gs o =>
    let N := satSize (.circuit v g gs o)
    have hv : v + g ≤ N := by simp only [N, satSize]; omega
    constructor
    · rintro ⟨b,hb,h⟩
      exact ⟨wire b, (verify_circuit gs o b (by rw [hb]; exact hv)).mp h⟩
    · rintro ⟨a,ho,ha⟩
      obtain ⟨b,hb,h⟩ := store a N
      refine ⟨b,hb,(verify_circuit gs o b (by omega)).mpr ⟨(h _ (o.isLt.trans_le hv)).trans ho,?_⟩⟩
      intro j
      have hl := (gs j).left.isLt
      have hr := (gs j).right.isLt
      rw [h _ (by omega), h _ (by omega), h _ (by omega)]
      exact ha j

-- uses: sourceCap_sat searchBody_input
theorem small_spec (s : SATInput) (y : ℕ) :
    small (searchInput (satBits s) y) ↔ satSize s < Nat.log 2 y := by
  obtain ⟨hlen,hbody⟩ := searchBody_input (satBits s) y
  rw [small, size, hlen, hbody, sourceCap_sat]
  have := Nat.log_le_self 2 y
  omega

-- uses: sourceCap_sat searchBody_input verify_spec
theorem found_spec (s : SATInput) {y : ℕ} (hy : satSize s < Nat.log 2 y) :
    found (searchInput (satBits s) y) ↔ satYes s := by
  obtain ⟨hlen,hbody⟩ := searchBody_input (satBits s) y
  have hN := hy.le.trans (Nat.log_le_self 2 y)
  have hy' : y ≠ 0 := by have := Nat.log_le_self 2 y; omega
  have hp := (Nat.pow_le_pow_right (by decide : 0 < 2) hy.le).trans (Nat.pow_log_le_self 2 hy')
  rw [found, size, hlen, hbody, sourceCap_sat, min_eq_left hN, min_eq_left hp, ← verify_spec]
  constructor
  · rintro ⟨k,_,h⟩
    exact ⟨_,Nat.length_toBitsLE _ _,h⟩
  · rintro ⟨b,hb,h⟩
    rw [← hb]
    exact ⟨Nat.fromBitsLE b, Nat.fromBitsLE_lt_pow_length b, by rwa [Nat.toBitsLE_fromBitsLE]⟩

def answer (s : SATInput) (w : Word) : Prop := ∃ b : Bool, w = [b] ∧ (b = true ↔ satYes s)

set_option maxHeartbeats 550000 in
/-- The general machine is called only on instances above the exhaustive range. -/
-- uses: small_spec found_spec small_fp found_fp Poly.skipEmpty Poly.retain
-- uses: Poly.bind poly_of_fp frame_split frameRest_fp frameBody_fp
theorem withSmall {X : Type} (s : X → SATInput) (y : X → ℕ)
    (large : Poly (fun i : {x : X // Nat.log 2 (y x) ≤ satSize (s x)} =>
      searchInput (satBits (s i.val)) (y i.val)) (fun i => answer (s i.val))) :
    Poly (fun x => searchInput (satBits (s x)) (y x)) (fun x => answer (s x)) := by
  let enc (x : X) := searchInput (satBits (s x)) (y x)
  let request (x : X) := if small (enc x) then [] else enc x
  have miss (x : {x : X // request x ≠ []}) : ¬small (enc x.val) := by
    intro h
    exact x.property (ite_eq_left h)
  have guarded : Poly request (fun x w =>
      if request x = [] then w = [] else answer (s x) w) := by
    apply Poly.skipEmpty (post := fun x => answer (s x))
    have eq : (fun x : {x : X // request x ≠ []} => request x.val) =
        fun x => enc x.val := funext fun x => ite_eq_right (miss x)
    rw [eq]
    obtain ⟨M,A,d,hM⟩ := large
    exact ⟨M,A,d,fun x => hM ⟨x.val,not_lt.mp
      (fun h => miss x ((small_spec (s x.val) (y x.val)).mpr h))⟩⟩
  have pre : Poly enc (fun x w => w = request x) := by
    apply poly_of_fp (small_fp.ite_mem_FP (constFn_mem_FP []) id_mem_FP)
    intro x
    rfl
  have full : Poly enc (fun x w => if request x = [] then w = [] else answer (s x) w) := by
    apply pre.bind
    let Y := {p : X × Word // p.2 = request p.1}
    have eq : (fun p : Y => p.val.2) = fun p => request p.val.1 := funext fun p => p.property
    rw [eq]
    obtain ⟨M,A,d,hM⟩ := guarded
    exact ⟨M,A,d,fun p => hM p.val.1⟩
  apply full.retain.bind
  apply poly_of_fp ((small_fp.comp frameBody_fp).ite_mem_FP
    (found_fp.comp frameBody_fp).flag_mem_FP frameRest_fp)
  intro p
  obtain ⟨w, he, hw⟩ := p.property
  rw [he, (frame_split _ _).1, (frame_split _ _).2]
  by_cases h : small (enc p.val.1)
  · rw [ite_eq_left h]
    exact ⟨_,rfl,decide_eq_true_iff.trans (found_spec (s p.val.1)
      ((small_spec _ _).mp h))⟩
  · rw [ite_eq_right h]
    have hn : request p.val.1 ≠ [] := by
      rw [show request p.val.1 = enc p.val.1 from ite_eq_right h]
      simp [enc, searchInput]
    rwa [ite_eq_right hn] at hw

end SantaClaus.Exhaustive
