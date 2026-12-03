import EF1FPO.StronglyPolynomial.TrialReplay
import EF1FPO.StronglyPolynomial.NativeSearchSetup

/-! Contiguous replay arrays and the two appended extraction work regions. -/

set_option autoImplicit false

namespace EF1FPO.V5ReplayPairRAM.TrialReplay.Layout

open OAI.Optimization.LinearProgramming RAM
open V5NativeSearchSetup (factor primitive dir hdr head endAddr layout matrixOrigin)
open V5TightPathsRAM (ScalarWrite)

def tape (n D F : ℕ) : V5ReplayRosterRAM.Tape n D :=
  ⟨primitive F D,dir F D n,fun b i => hdr F D n b i.val,
    fun b i => head F D n b i.val,fun e => factor F e.val⟩

def forest (n D F : ℕ) : ℕ := endAddr F D n

def edges (n D F : ℕ) : ℕ := forest n D F+3*(n+1)

structure PortsAt (n D F : ℕ) (m : Mem) : Prop where
  dims : m.index 76 = n ∧ m.index 320 = D
  region : m.index 604 = forest n D F ∧ m.index 606 = edges n D F
  aliases : m.index 610 = F ∧ m.index 612 = dir F D n false ∧ m.index 614 = dir F D n true ∧
    m.index 666 = primitive F D
  ends : m.index 273 = primitive F D+D ∧ m.index 274 = dir F D n false+n ∧ m.index 279 = dir F D n true+n

structure Linked (n D F : ℕ) (m : Mem) : Prop where
  primitive : ∀ i : Fin D, m.index (primitive F D+i.val) = factor F i.val
  directory : ∀ b (i : Fin n), m.index (dir F D n b+i.val) = hdr F D n b i.val
  heads : ∀ b (i : Fin n), m.index (hdr F D n b i.val) = head F D n b i.val

private def lane (n : ℕ) (b : Bool) (i : ℕ) : ℕ := (if b then n else 0)+i

private theorem lane_lt {n : ℕ} (b : Bool) (i : Fin n) : lane n b i.val < 2*n := by
  have h := i.isLt
  cases b <;> simp [lane] <;> omega

private theorem lane_inj (n : ℕ) : Function.Injective (fun x : Bool × Fin n => lane n x.1 x.2.val) := by
  intro x y h
  obtain ⟨b,i⟩ := x
  obtain ⟨c,j⟩ := y
  have hi := i.isLt
  have hj := j.isLt
  cases b <;> cases c <;> simp [lane] at h ⊢
  · exact Fin.ext h
  · omega
  · omega
  · exact Fin.ext (by omega)

private theorem dir_lane (F D n : ℕ) (b : Bool) (i : ℕ) :
    dir F D n b+i = F+2*D+lane n b i := by cases b <;> simp [dir,lane,Nat.add_assoc]

private theorem hdr_lane (F D n : ℕ) (b : Bool) (i : ℕ) :
    hdr F D n b i = F+2*D+2*n+2*lane n b i := by cases b <;> simp [hdr,lane,Nat.mul_add,Nat.add_assoc]

private theorem head_lane (F D n : ℕ) (b : Bool) (i : ℕ) :
    head F D n b i = F+2*D+6*n+(n+1)*lane n b i := by
  cases b <;> simp [head,lane,Nat.mul_add,Nat.add_assoc]
  ring

theorem native_ranges (F D n : ℕ) :
    F ≤ primitive F D ∧ primitive F D+D = F+2*D ∧
      F+2*D ≤ F+2*D+2*n ∧ F+2*D+2*n ≤ F+2*D+6*n ∧
      F+2*D+6*n ≤ forest n D F := by simp [primitive,forest,endAddr]; omega

private theorem dir_band (F D n : ℕ) (b : Bool) (i : Fin n) :
    F+2*D ≤ dir F D n b+i.val ∧ dir F D n b+i.val < F+2*D+2*n := by
  rw [dir_lane]
  have h := lane_lt b i
  omega

theorem hdr_band (F D n : ℕ) (b : Bool) (i : Fin n) :
    F+2*D+2*n ≤ hdr F D n b i.val ∧ hdr F D n b i.val+1 < F+2*D+6*n := by
  rw [hdr_lane]
  have h := lane_lt b i
  omega

theorem head_band (F D n : ℕ) (b : Bool) (i : Fin n) (j : ℕ) (hj : j≤n) :
    F+2*D+6*n ≤ head F D n b i.val+j ∧ head F D n b i.val+j < forest n D F := by
  rw [head_lane]
  have h := lane_lt b i
  have prod := Nat.mul_le_mul_left (n+1) (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at prod
  have span : (n+1)*(2*n) = 2*n*(n+1) := Nat.mul_comm _ _
  rw [span] at prod
  unfold forest endAddr
  omega

private theorem headers_inj (F D n : ℕ) :
    Function.Injective (fun x : Bool × Fin n => hdr F D n x.1 x.2.val+1) := by
  intro x y h
  apply lane_inj n
  change hdr F D n x.1 x.2.val+1 = hdr F D n y.1 y.2.val+1 at h
  change lane n x.1 x.2.val = lane n y.1 y.2.val
  rw [hdr_lane,hdr_lane] at h
  omega

private theorem head_cell_unique (F D n : ℕ) (b d : Bool) (i j : Fin n) (x y : ℕ)
    (hx : x≤n) (hy : y≤n)
    (eq : head F D n b i.val+x = head F D n d j.val+y) : (b,i)=(d,j) ∧ x=y := by
  let p := lane n b i.val
  let q := lane n d j.val
  rw [head_lane,head_lane] at eq
  change F+2*D+6*n+(n+1)*p+x = F+2*D+6*n+(n+1)*q+y at eq
  have cmp (a b : ℕ) (h : a<b) : (n+1)*a+(n+1) ≤ (n+1)*b := by
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left (n+1) (Nat.succ_le_of_lt h)
  have same : p=q := by
    rcases lt_trichotomy p q with h | h | h
    · have r := cmp p q h
      omega
    · exact h
    · have r := cmp q p h
      omega
  exact ⟨lane_inj n same,by rw [same] at eq; omega⟩

private theorem names_inj (F D n : ℕ) :
    Function.Injective (fun x : (Bool × Fin n) × Fin n => head F D n x.1.1 x.1.2.val+1+x.2.val) := by
  intro x y e
  obtain ⟨s,k⟩ := x
  obtain ⟨t,l⟩ := y
  have hx : 1+k.val≤n := by have := k.isLt; omega
  have hy : 1+l.val≤n := by have := l.isLt; omega
  have eq : head F D n s.1 s.2.val+(1+k.val) = head F D n t.1 t.2.val+(1+l.val) :=
    by simpa only [Nat.add_assoc] using e
  obtain ⟨e₁,e₂⟩ := head_cell_unique F D n s.1 t.1 s.2 t.2 (1+k.val) (1+l.val) hx hy eq
  have kk : k = l := Fin.ext (show k.val = l.val by omega)
  exact Prod.ext e₁ kk

open V5TightPathsRAM (row directory header head) in
theorem reader_ready (n D F B W : ℕ) (m : Mem)
    (large : 1024 ≤ F) (ports : PortsAt n D F m) (linked : Linked n D F m)
    (vhigh : 340 ≤ m.index 74) (chigh : 340 ≤ m.index 82) (wide : V5TightPathsRAM.width B ≤ W) :
    V5TightPathsRAM.Reader.Ready m (tape n D F) B W := by
  let U := V5TightPathsRAM.Reader.R
  let A := V5TightPathsRAM.Reader.A
  let T := tape n D F
  let top := forest n D F
  have topGE : F ≤ top := by have h := (native_ranges F D n).2.2.2.2; omega
  have eh : m.index 606 = top+3*(n+1) := ports.region.2
  have fh : m.index 604 = top := ports.region.1
  have ed : m.index U.edges = top+3*(n+1) := eh
  have fo : m.index U.forest = top := fh
  have er (b : Bool) : directory U m b = dir F D n b := by
    cases b
    · exact ports.aliases.2.1
    · exact ports.aliases.2.2.1
  have hr (b : Bool) (i : Fin n) : header U m b i.val = hdr F D n b i.val := by
    rw [header,er]
    exact linked.directory b i
  have pr (b : Bool) (i : Fin n) : V5TightPathsRAM.head U m b i.val = V5NativeSearchSetup.head F D n b i.val := by
    rw [V5TightPathsRAM.head,hr]
    exact linked.heads b i
  have scope : V5TightPathsRAM.Universal.Setup A U m n D := by
    refine ⟨ports.dims.1,ports.dims.2,.inl (by decide),?_,?_⟩
    · intro q hT hW
      change m.index 606 ≤ q ∧ q < _ at hT
      change (648 ≤ q ∧ q ≤ 659) ∨ q = 608 at hW
      omega
    · intro q hq hW
      change q=76 ∨ q=74 ∨ q=320 ∨ q=82 ∨ q=610 ∨ q=604 ∨ q=606 at hq
      rcases hW with hW | hT
      · change (648 ≤ q ∧ q ≤ 659) ∨ q=608 at hW
        omega
      · change m.index 606 ≤ q ∧ q < _ at hT
        omega
  have noDiscovery (q : ℕ) (x : q < 620 ∨ 646 < q) (y : q < top ∨ top+3*(n+1) ≤ q) :
      ¬ V5TightPathsRAM.Correct.DiscoverWrite U m n q := by
    simp only [V5TightPathsRAM.Correct.DiscoverWrite,V5TightPathsRAM.Correct.Scratch,
      V5TightPathsRAM.Correct.ForestCell,row,fo,Nat.mul_zero,Nat.add_zero]
    change ¬ ((620≤q ∧ q≤646) ∨ (top≤q ∧ q<top+3*(n+1)))
    omega
  have directoryBand (b : Bool) (i : Fin n) : F+2*D ≤ directory U m b+i.val ∧
      directory U m b+i.val < F+2*D+2*n := by rw [er]; exact dir_band F D n b i
  have hdrBand (b : Bool) (i : Fin n) : F+2*D+2*n ≤ header U m b i.val ∧
      header U m b i.val+1 < F+2*D+6*n := by rw [hr]; exact hdr_band F D n b i
  have headBand (b : Bool) (i : Fin n) (j : ℕ) (hj : j≤n) :
      F+2*D+6*n ≤ V5TightPathsRAM.head U m b i.val+j ∧ V5TightPathsRAM.head U m b i.val+j < top := by
    rw [pr]
    exact head_band F D n b i j hj
  have afterHdr : F+2*D+6*n ≤ top := (native_ranges F D n).2.2.2.2
  have emitRange (q : ℕ) (h : V5TightPathsRAM.Correct.EmitCell U m n q) :
      F+2*D+2*n ≤ q ∧ q < top := by
    obtain ⟨b,i,rfl | lt⟩ := h
    · have h := hdrBand b i
      omega
    · have h := headBand b i n le_rfl
      have z := headBand b i 0 (by omega)
      omega
  have noEmitLow (q : ℕ) (h : q < F+2*D+2*n) : ¬ V5TightPathsRAM.Correct.EmitCell U m n q :=
    fun bad => (Nat.not_le_of_lt h) (emitRange q bad).1
  have noEmitHeader (b : Bool) (i : Fin n) :
      ¬ V5TightPathsRAM.Correct.EmitCell U m n (header U m b i.val) := by
    rintro ⟨d,j,he | inner⟩
    · rw [hr,hr,hdr_lane,hdr_lane] at he
      omega
    · have h := hdrBand b i
      have z := headBand d j 0 (by omega)
      omega
  have emit : V5TightPathsRAM.Correct.EmitLayout U m n := by
    refine ⟨noEmitLow 76 (by omega),noEmitLow _ (by change 612 < _; omega),noEmitLow _ (by change 614 < _; omega),
      ?_,?_,?_,?_,?_,?_,?_⟩
    · intro b i
      have hd := directoryBand b i
      exact ⟨noDiscovery _ (.inr (by omega)) (.inl (by omega)),noEmitLow _ hd.2⟩
    · intro b i
      have h := hdrBand b i
      exact ⟨noDiscovery _ (.inr (by omega)) (.inl (by omega)),noEmitHeader b i⟩
    · intro b i
      have h := hdrBand b i
      exact noDiscovery _ (.inr (by omega)) (.inl (by omega))
    · intro b i k
      have h := headBand b i (1+k.val) (by have := k.isLt; omega)
      exact noDiscovery _ (.inr (by omega)) (.inl (by omega))
    · intro x y eq
      apply headers_inj F D n
      simpa only [hr] using eq
    · intro x y eq
      apply names_inj F D n
      simpa only [pr] using eq
    · intro b d i k j he
      have t := hdrBand b i
      have h := headBand d k (1+j.val) (by have := j.isLt; omega)
      omega
  have dlay : V5TightPathsRAM.Correct.DiscoverLayout U m n (V5TightPathsRAM.Universal.numEdges n D) := by
    refine ⟨ports.dims.1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · change 646 < m.index 604
      omega
    · exact noDiscovery 76 (.inl (by decide)) (.inl (by omega))
    · exact noDiscovery 604 (.inl (by decide)) (.inl (by omega))
    · exact noDiscovery 606 (.inl (by decide)) (.inl (by omega))
    · exact noDiscovery 608 (.inl (by decide)) (.inl (by omega))
    · exact noDiscovery 74 (.inl (by decide)) (.inl (by omega))
    · exact noDiscovery 612 (.inl (by decide)) (.inl (by omega))
    · exact noDiscovery 614 (.inl (by decide)) (.inl (by omega))
    · intro j _
      rw [ed]
      exact noDiscovery _ (.inr (by omega)) (.inr (by omega))
  have mOutside (q : ℕ) (lt : q<top) (notCount : q≠608) (safe : q<648 ∨ 659<q) :
      ¬ V5TightPathsRAM.Universal.write A U m n D q := by
    rintro (hw | htp)
    · change (648≤q ∧ q≤659) ∨ q=608 at hw
      omega
    · change m.index 606 ≤ q ∧ q < _ at htp
      omega
  have idxOutside (q : ℕ) (hLow : q<620 ∨ 646<q) (hTop : q<top)
      (hData : ¬ V5TightPathsRAM.Correct.EmitCell U m n q) : ¬ V5TightPathsRAM.IndexWrite U m q := by
    have h := noDiscovery q hLow (.inl hTop)
    rw [V5TightPathsRAM.IndexWrite,ports.dims.1]
    exact fun e => by
      rcases e with x | x | x
      · exact h (.inl x)
      · exact h (.inr x)
      · exact hData x
  have metadataPorts (q : ℕ) (hq : V5TightPathsRAM.Reader.Metadata m T q) :
      q<top ∧ q≠608 ∧ (q<620 ∨ 646<q) ∧ (q<648 ∨ 659<q) ∧
        ¬ V5TightPathsRAM.Correct.EmitCell U m n q := by
    have ll (q : ℕ) (h : q<620) (ne : q≠608) :
        q<top ∧ q≠608 ∧ (q<620 ∨ 646<q) ∧ (q<648 ∨ 659<q) ∧
          ¬ V5TightPathsRAM.Correct.EmitCell U m n q :=
      ⟨by omega,ne,.inl h,.inl (by omega),noEmitLow _ (by omega)⟩
    have high (q : ℕ) (low : F≤q) (upper : q<top) (no : ¬ V5TightPathsRAM.Correct.EmitCell U m n q) :
        q<top ∧ q≠608 ∧ (q<620 ∨ 646<q) ∧ (q<648 ∨ 659<q) ∧
          ¬ V5TightPathsRAM.Correct.EmitCell U m n q :=
      ⟨upper,by omega,.inr (by omega),.inr (by omega),no⟩
    rcases hq with e | e | ⟨b,i,e | e⟩ | e | e | e | ⟨b,e⟩ | ⟨k,e⟩
    · subst q
      exact ll 612 (by decide) (by decide)
    · subst q
      exact ll 614 (by decide) (by decide)
    · subst q
      have hd := directoryBand b i
      exact high (directory U m b+i.val) (by omega) (by omega) (noEmitLow _ hd.2)
    · subst q
      have hd := hdrBand b i
      exact high (header U m b i.val) (by omega) (by omega) (noEmitHeader b i)
    · subst q
      exact ll 110 (by decide) (by decide)
    · subst q
      exact ll 112 (by decide) (by decide)
    · subst q
      exact ll 273 (by decide) (by decide)
    · subst q
      cases b
      · exact ll 274 (by decide) (by decide)
      · exact ll 279 (by decide) (by decide)
    · subst q
      have hk := k.isLt
      change _ ∧ _ ∧ _ ∧ _ ∧ ¬ V5TightPathsRAM.Correct.EmitCell U m n (primitive F D+k.val)
      have he : F+2*D ≤ top := by omega
      exact high (primitive F D+k.val) (by unfold primitive; omega) (by unfold primitive; omega)
        (noEmitLow _ (by unfold primitive; omega))
  refine ⟨scope,dlay,emit,?_,?_,er,hr,pr,?_,linked.primitive,?_,?_,?_,wide⟩
  · intro q h
    obtain ⟨b,c,_,a,_⟩ := metadataPorts q h
    exact mOutside q b c a
  · intro q h
    obtain ⟨b,_,c,_,d⟩ := metadataPorts q h
    exact idxOutside q c b d
  · refine ⟨ports.ends.1,?_⟩
    intro b
    cases b
    · exact ports.ends.2.1
    · exact ports.ends.2.2
  · intro i
    show F+i.val = m.index 610+i.val
    rw [ports.aliases.1]
  · intro i
    change ¬ (336 ≤ m.index 74+i.val ∧ m.index 74+i.val ≤ 339)
    omega
  · intro i
    change ¬ (336 ≤ m.index 82+i.val ∧ m.index 82+i.val ≤ 339)
    omega

open V5ReplayRosterRAM (Tape ports left right serviceSlots)

theorem direct_limits {b : Bool} {i : ℕ} (h : i ∈ (ports 260 b).direct) :
    260 ≤ i ∧ i ≤ 278 ∧ i ≠ 273 ∧ i ≠ 274 ∧ i ≠ 279 ∧ i ∉ serviceSlots 260 := by
  cases b <;> simp [ports,left,right,V5ReplayRosterRAM.Ports.direct,serviceSlots] at h ⊢ <;> omega

theorem static_cases (n D F : ℕ) (p : V5Exact.Paths n D) {i : ℕ}
    (h : i ∈ (tape n D F).static 260 p) :
    (i = 273 ∨ i = 274 ∨ i = 279) ∨
    (F ≤ i ∧ i < F+2*D+6*n) ∨
    ∃ (b : Bool) (j : Fin n) (k : Fin (p j).length), i = head F D n b j.val+1+k.val := by
  simp only [Tape.static,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,
    Set.mem_range,Set.mem_iUnion] at h
  rcases h with (((ends | ⟨e,eI⟩) | ⟨b,j,eI⟩) | ⟨b,⟨j,eI⟩ | ⟨j,eI⟩⟩) | ⟨b,j,k,eI⟩
  · exact .inl ends
  · right
    left
    have he := e.isLt
    change primitive F D+e.val=i at eI
    simp only [primitive] at eI
    omega
  · right
    left
    have hh := dir_band F D n b j
    change dir F D n b+j.val=i at eI
    omega
  · right
    left
    have hh := hdr_band F D n b j
    change hdr F D n b j.val=i at eI
    omega
  · right
    left
    have hh := hdr_band F D n b j
    change hdr F D n b j.val+1=i at eI
    omega
  · exact .inr (.inr ⟨b,j,k,eI.symm⟩)

theorem writes_cases (n D F : ℕ) {b : Bool} {i : ℕ}
    (h : i ∈ (tape n D F).writes 260 b) :
    i ∈ (ports 260 b).direct ∨ ∃ j : Fin n, i = head F D n b j.val := by
  rcases h with hd | ⟨j,hi⟩
  · exact .inl hd
  · exact .inr ⟨j,hi.symm⟩

theorem tape_static_high (n D F : ℕ) (large : 1024 ≤ F) (p : V5Exact.Paths n D)
    (j : ℕ) (h : j ∈ (tape n D F).static 260 p) : 72 ≤ j := by
  rcases static_cases n D F p h with (rfl | rfl | rfl) | ⟨hf,_⟩ | ⟨b,i,k,rfl⟩
  · decide
  · decide
  · decide
  · omega
  · unfold head
    omega

theorem roster_layout (n D F : ℕ) (large : 1024 ≤ F) (p : V5Exact.Paths n D)
    (paths : ∀ i, (p i).length ≤ n) : V5ReplayRosterRAM.Layout (tape n D F) 260 p := by
  have pod (b : Bool) (i : Fin n) : F+2*D+6*n ≤ head F D n b i.val := by
    simpa only [Nat.add_zero] using (head_band F D n b i 0 (Nat.zero_le _)).1
  have headneq (b d : Bool) (i j : Fin n) (neq : b≠d) :
      head F D n b i.val ≠ head F D n d j.val := by
    intro e
    have h := (head_cell_unique F D n b d i j 0 0 (Nat.zero_le _) (Nat.zero_le _) (by simpa using e)).1
    exact neq (congrArg Prod.fst h)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro b
    apply Set.disjoint_left.mpr
    intro j hW hS
    rcases writes_cases n D F hW with direct | ⟨i,hj⟩
    · have high := direct_limits direct
      rcases static_cases n D F p hS with low | ⟨lo,_⟩ | ⟨d,k,l,e⟩
      · rcases low with rfl | rfl | rfl
        · exact high.2.2.1 rfl
        · exact high.2.2.2.1 rfl
        · exact high.2.2.2.2.1 rfl
      · omega
      · have z := pod d k
        omega
    · rcases static_cases n D F p hS with (rfl | rfl | rfl) | ⟨lo,hi⟩ | ⟨d,k,l,e⟩
      · have z := pod b i
        omega
      · have z := pod b i
        omega
      · have z := pod b i
        omega
      · have z := pod b i
        omega
      · have ll := l.isLt
        have hn := paths k
        have eq : head F D n b i.val+0 = head F D n d k.val+(1+l.val) := by
          simpa [Nat.add_assoc] using hj.symm.trans e
        have impossible := (head_cell_unique F D n b d i k 0 (1+l.val) (Nat.zero_le _) (by omega) eq).2
        omega
  · apply Set.disjoint_left.mpr
    intro j l r
    rcases writes_cases n D F l with lc | ⟨i,hi⟩
    · have bound := direct_limits lc
      rcases writes_cases n D F r with rc | ⟨i,hi⟩
      · simp [ports,left,right,V5ReplayRosterRAM.Ports.direct] at lc rc
        omega
      · have b := pod true i
        omega
    · have bl := pod false i
      rcases writes_cases n D F r with rc | ⟨q,hq⟩
      · have b := direct_limits rc
        omega
      · exact headneq false true i q (by decide) (hi.symm.trans hq)
  · apply Set.disjoint_left.mpr
    intro j hs ht
    have lo (b : Bool) (i : Fin n) := pod b i
    rcases static_cases n D F p ht with (rfl | rfl | rfl) | ⟨lj,_⟩ | ⟨b,k,l,e⟩
    · simp [serviceSlots] at hs
    · simp [serviceSlots] at hs
    · simp [serviceSlots] at hs
    · simp [serviceSlots] at hs
      omega
    · have h := lo b k
      simp [serviceSlots] at hs
      omega
  · apply Set.disjoint_left.mpr
    intro j hs hw
    rcases writes_cases n D F hw with d | ⟨i,e⟩
    · exact (direct_limits d).2.2.2.2.2 hs
    · have h := pod false i
      simp [serviceSlots] at hs
      omega
  · apply Set.disjoint_left.mpr
    intro j hs hw
    rcases writes_cases n D F hw with d | ⟨i,e⟩
    · exact (direct_limits d).2.2.2.2.2 hs
    · have h := pod true i
      simp [serviceSlots] at hs
      omega
  · intro b
    apply Set.disjoint_left.mpr
    intro j ⟨i,he⟩ hd
    have hi := pod b i
    have hl := (direct_limits hd).2.1
    change head F D n b i.val=j at he
    omega
  · intro b i
    have t := pod b i
    change 268 < head F D n b i.val
    omega
  · change 268 < primitive F D
    unfold primitive
    omega

theorem pair_valid (n D F : ℕ) (separation : (layout D).a + D ≤ F) :
    (atTape (tape n D F) (layout D).a (layout D).c).Valid := by
  have large : 311 < (layout D).a := by change 311 < 1024+D*D; omega
  have afterCenter : (layout D).a+D ≤ (layout D).c := Nat.le_add_right _ _
  refine ⟨.inr (by change 268 < 324; decide),.inr (by change 268 < 320; decide),large,
    by change 268 < (layout D).a; omega,?_,?_,?_,?_⟩
  · intro i
    change 268 < factor F i.val
    unfold factor
    omega
  · intro i
    change 305 < factor F i.val
    unfold factor
    omega
  · intro i
    apply not_not.mpr
    change (factor F i.val<300 ∨ 310<factor F i.val) ∧
      (factor F i.val < (layout D).a ∨ (layout D).a+D ≤ factor F i.val)
    unfold factor
    omega
  · intro i
    apply not_not.mpr
    change ((layout D).c+i.val<300 ∨ 310<(layout D).c+i.val) ∧
      ((layout D).c+i.val < (layout D).a ∨ (layout D).a+D ≤ (layout D).c+i.val)
    omega

theorem pair_disjoint (n D F : ℕ) (separation : (layout D).a + D ≤ F) :
    Disjoint (indices (tape n D F)) (atTape (tape n D F) (layout D).a (layout D).c).reads := by
  have high : 1024 ≤ (layout D).a := Nat.le_add_right _ _
  apply Set.disjoint_left.mpr
  intro j hj read
  simp only [Config.reads,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_range] at read
  have bounds {b : Bool} (h : j ∈ (tape n D F).writes 260 b) :
      j ≤ 278 ∨ F+2*D+6*n ≤ j := by
    rcases writes_cases n D F h with low | ⟨i,e⟩
    · exact .inl (direct_limits low).2.1
    · exact .inr (by rw [e]; simpa only [Nat.add_zero] using (head_band F D n b i 0 (Nat.zero_le _)).1)
  have hJ := hj.elim bounds bounds
  rcases read with ((e | e) | ⟨i,e⟩) | ⟨i,e⟩
  · change j=324 at e
    omega
  · change j=320 at e
    omega
  · change factor F i.val = j at e
    unfold factor at e
    have hi := i.isLt
    omega
  · change (layout D).a+i.val = j at e
    have hi := i.isLt
    omega

end EF1FPO.V5ReplayPairRAM.TrialReplay.Layout
