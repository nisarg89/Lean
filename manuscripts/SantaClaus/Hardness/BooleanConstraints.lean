import Algorithms.SC.Sources

/-! Both SAT formats as lists of Boolean constraints of arity at most three.
Original variable and gate indices use the left summand. A right index names
a suffix of a particular clause. -/
namespace SantaClaus

abbrev CheckName := ℕ ⊕ (ℕ × ℕ)
abbrev CheckValuation := CheckName → Bool

structure TruthCheck where
  left : CheckName
  right : CheckName
  result : CheckName
  test : Bool → Bool → Bool → Bool

def TruthCheck.holds (c : TruthCheck) (a : CheckValuation) : Prop :=
  c.test (a c.left) (a c.right) (a c.result) = true

def checkList (cs : List TruthCheck) (a : CheckValuation) : Prop :=
  ∀ c ∈ cs, c.holds a

def forceBit (w : CheckName) (b : Bool) : TruthCheck := ⟨w, w, w, fun x _ _ => x == b⟩

def clauseChain {v : ℕ} (i j : ℕ) : List (Fin v × Bool) → List TruthCheck
  | [] => [forceBit (.inr (i,j)) false]
  | l :: cs =>
    ⟨.inl l.1.val, .inr (i,j+1), .inr (i,j),
      fun x y z => z == ((x == l.2) || y)⟩ :: clauseChain i (j+1) cs

def cnfChecks {v : ℕ} (cs : List (List (Fin v × Bool))) : List TruthCheck :=
  (List.finRange cs.length).flatMap fun i =>
    forceBit (.inr (i.val,0)) true :: clauseChain i.val 0 (cs.get i)

def satChecks : SATInput → List TruthCheck
  | .cnf _ cs => cnfChecks cs
  | .circuit v g gates o =>
    forceBit (.inl o.val) true :: List.ofFn fun i : Fin g =>
      let h := gates i
      ⟨.inl h.left.val, .inl h.right.val, .inl (v+i.val),
        fun x y z => z == h.table x y⟩

variable {v : ℕ}

-- uses:
theorem clauseChain_length (i j : ℕ) (c : List (Fin v × Bool)) :
    (clauseChain i j c).length = c.length + 1 := by
  induction c generalizing j with
  | nil => rfl
  | cons l c ih => simp [clauseChain, ih]

-- uses:
theorem clauseChain_forced (i j : ℕ) (c : List (Fin v × Bool)) (a : CheckValuation)
    (h : checkList (clauseChain i j c) a) :
    a (.inr (i,j)) = true ↔ ∃ l ∈ c, a (.inl l.1.val) = l.2 := by
  induction c generalizing j with
  | nil =>
    have hh := h (forceBit (.inr (i,j)) false) (by simp [clauseChain])
    simp [forceBit, TruthCheck.holds] at hh
    simp [hh]
  | cons l c ih =>
    simp only [checkList, clauseChain, List.forall_mem_cons] at h
    have hh := h.1
    simp [TruthCheck.holds] at hh
    rw [hh, List.exists_mem_cons_iff]
    simp [ih (j+1) h.2]

-- uses:
theorem clauseChain_realize (i j : ℕ) (c : List (Fin v × Bool)) (a : CheckValuation)
    (h : ∀ r : ℕ, a (.inr (i,j+r)) = true ↔ ∃ l ∈ c.drop r, a (.inl l.1.val) = l.2) :
    checkList (clauseChain i j c) a := by
  induction c generalizing j with
  | nil =>
    have h₀ := h 0
    simp at h₀
    simp [clauseChain, checkList, TruthCheck.holds, forceBit, h₀]
  | cons l c ih =>
    simp only [checkList, clauseChain, List.forall_mem_cons]
    have h' (r : ℕ) : a (.inr (i,j+1+r)) = true ↔
        ∃ z ∈ c.drop r, a (.inl z.1.val) = z.2 := by
      simpa [Nat.add_assoc, Nat.add_comm 1] using h (r+1)
    refine ⟨?_, ih (j+1) h'⟩
    simp [TruthCheck.holds]
    have h₀ := h 0
    simp only [Nat.add_zero, List.drop_zero, List.exists_mem_cons_iff] at h₀
    have h₁ := h' 0
    simp only [Nat.add_zero, List.drop_zero] at h₁
    apply Bool.eq_iff_iff.mpr
    simp [h₀, h₁]

-- uses:
theorem cnfChecks_spec (cs : List (List (Fin v × Bool))) (a : CheckValuation) :
    checkList (cnfChecks cs) a ↔ ∀ i : Fin cs.length,
      a (.inr (i.val,0)) = true ∧ checkList (clauseChain i.val 0 (cs.get i)) a := by
  constructor
  · intro h i
    have hi (w : TruthCheck) (hw : w ∈ forceBit (.inr (i.val,0)) true ::
        clauseChain i.val 0 (cs.get i)) : w.holds a :=
      h w (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hw⟩)
    exact ⟨by simpa [TruthCheck.holds, forceBit] using hi _ List.mem_cons_self,
      fun w hw => hi w (List.mem_cons_of_mem _ hw)⟩
  · intro h w hw
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hw
    rcases List.mem_cons.mp hi with rfl | hr
    · simpa [TruthCheck.holds, forceBit] using (h i).1
    · exact (h i).2 _ hr

-- uses: clauseChain_length
theorem satChecks_length (s : SATInput) : (satChecks s).length ≤ 2 * satSize s + 1 := by
  cases s with
  | cnf v cs =>
    let g := fun i : Fin cs.length =>
      forceBit (.inr (i.val,0)) true :: clauseChain i.val 0 (cs.get i)
    have h (l : List (Fin cs.length)) : (l.flatMap g).length =
        ((l.map cs.get).map List.length).sum + 2*l.length := by
      induction l with
      | nil => simp
      | cons i l ih =>
        rw [List.flatMap_cons, List.length_append, ih]
        simp only [g, List.length_cons, clauseChain_length, List.map_cons, List.sum_cons]
        omega
    change ((List.finRange cs.length).flatMap g).length ≤
      2*(v + cs.length + (cs.map List.length).sum)+1
    rw [h, List.map_get_finRange, List.length_finRange]
    omega
  | circuit v g gates o =>
    simp only [satChecks, satSize, List.length_cons, List.length_ofFn]
    omega

-- uses: cnfChecks_spec clauseChain_forced clauseChain_realize
theorem satChecks_iff (s : SATInput) : (∃ a, checkList (satChecks s) a) ↔ satYes s := by
  classical
  cases s with
  | cnf v cs =>
    change (∃ a, checkList (cnfChecks cs) a) ↔
      ∃ a : Fin v → Bool, ∀ c ∈ cs, ∃ l ∈ c, a l.1 = l.2
    constructor
    · rintro ⟨a, h⟩
      refine ⟨fun i => a (.inl i.val), ?_⟩
      intro c hc
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
      obtain ⟨ht, hchain⟩ := (cnfChecks_spec cs a).mp h i
      exact (clauseChain_forced _ _ _ _ hchain).mp ht
    · rintro ⟨a, h⟩
      let b : CheckValuation := fun x => match x with
        | .inl i => if hi : i < v then a ⟨i,hi⟩ else false
        | .inr (i,j) => if hi : i < cs.length then
            decide (∃ l ∈ (cs.get ⟨i,hi⟩).drop j, a l.1 = l.2) else false
      refine ⟨b, (cnfChecks_spec cs b).mpr ?_⟩
      intro i
      constructor
      · simpa [b, i.isLt] using h (cs.get i) (List.get_mem cs i)
      · apply clauseChain_realize
        intro r
        simp [b, i.isLt]
  | circuit v g gates o =>
    have hc (a : CheckValuation) :
        checkList (satChecks (.circuit v g gates o)) a ↔
        a (.inl o.val) = true ∧ ∀ j, a (.inl (v+j.val)) =
          (gates j).table (a (.inl (gates j).left.val)) (a (.inl (gates j).right.val)) := by
      simp [checkList, satChecks, TruthCheck.holds, forceBit]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨fun i => a (.inl i), (hc a).mp ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨fun x => Sum.elim a (fun _ => false) x, (hc _).mpr ha⟩

end SantaClaus
