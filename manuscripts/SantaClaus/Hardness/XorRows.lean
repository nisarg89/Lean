import SantaClaus.Hardness.ListRows

/-! The regrouping invariant for XOR. Every packed index supplies one
row index per slot, and the output list of each group records parity at
each bit position. The first group includes the target. -/
noncomputable section
namespace SantaClaus.XorRows
open ListRows ListCells Finset

def label (p : ListPlan) (a r : ℕ) :=
  number p.q (fun b => bit p.indexBits a (b + p.q*r))

def digit (j x : ℕ) := (x.testBit j).toNat

def weight (p : ListPlan) (rs : List (List ℕ)) (u i a j : ℕ) :=
  (∑ r ∈ range p.slots, if i+p.t*r < p.k then
    digit j (entry rs (i+p.t*r) (label p a r)) else 0) +
  if i = 0 then digit j u else 0

def vector (p : ListPlan) (rs : List (List ℕ)) (u i a j : ℕ) :=
  decide (weight p rs u i a j % 2 = 1)

def labels (p : ListPlan) (a : ℕ → ℕ) (i r : ℕ) := label p (a i) r

def agrees (p : ListPlan) (rs : List (List ℕ)) (u : ℕ) (a : ℕ → ℕ) :=
  ∀ j < p.t*p.H, Even (∑ i ∈ range p.t, (vector p rs u i (a i) j).toNat)

variable {p : ListPlan} {rs : List (List ℕ)} {u : ℕ}

-- uses: Enumeration.code_lt
theorem label_lt (p : ListPlan) (a r : ℕ) : label p a r < 2^p.q := by
  exact Enumeration.code_lt (Equiv.refl (Fin p.q)) _

-- uses: Enumeration.code_lt Enumeration.decode_code ListCells.number_congr ListCells.number_bit
theorem pack_row (p : ListPlan) (b : ℕ → ℕ) (hb : ∀ r, b r < 2^p.q) :
    ∃ a < 2^p.indexBits, ∀ r < p.slots, label p a r = b r := by
  let d (x : Fin p.slots × Fin p.q) := bit p.q (b x.1.val) x.2.val
  let e : Fin p.slots × Fin p.q ≃ Fin p.indexBits := finProdFinEquiv
  refine ⟨Enumeration.code e d, Enumeration.code_lt _ _, ?_⟩
  intro r hr
  apply Eq.trans _ (number_bit (hb r))
  apply number_congr
  intro i hi
  exact congrFun (Enumeration.decode_code e d) (⟨r,hr⟩,⟨i,hi⟩)

-- uses: pack_row
theorem pack_all (h : p.Valid) (b : ℕ → ℕ) (hb : ∀ i, b i < 2^p.q) :
    ∃ a : ℕ → ℕ, (∀ i, a i < 2^p.indexBits) ∧ ∀ x < p.k, flat p (labels p a) x = b x := by
  choose a ha he using fun i => pack_row p (fun r => b (i+p.t*r)) (fun _ => hb _)
  refine ⟨a,ha,?_⟩
  intro x hx
  have hr : x / p.t < p.slots := Nat.div_lt_of_lt_mul (hx.trans h.slots_bound.1)
  rw [flat,labels,he _ _ hr,Nat.mod_add_div]

-- uses:
theorem fold_bits (l : List ℕ) (x j : ℕ) :
    digit j (l.foldl Nat.xor x) ≡ digit j x + (l.map (digit j)).sum [MOD 2] := by
  induction l generalizing x with
  | nil => simp; exact Nat.ModEq.refl _
  | cons y l ih =>
    have step : digit j (x ^^^ y) ≡ digit j x + digit j y [MOD 2] := by
      simp only [digit,Nat.testBit_xor]
      cases x.testBit j <;> cases y.testBit j <;> decide
    rw [List.foldl_cons,List.map_cons,List.sum_cons,← add_assoc]
    exact (ih _).trans (step.add (Nat.ModEq.refl _))

-- uses: fold_bits
theorem parity (l : List ℕ) (u j : ℕ) :
    Even ((l.map (digit j)).sum + digit j u) ↔ (l.foldl Nat.xor 0).testBit j = u.testBit j := by
  have hm := fold_bits l 0 j
  have h0 : digit j 0 = 0 := by simp [digit]
  rw [h0,zero_add] at hm
  rw [Nat.even_iff,← show
    (digit j (l.foldl Nat.xor 0) + digit j u) % 2 = ((l.map (digit j)).sum + digit j u) % 2
    from hm.add (Nat.ModEq.refl _)]
  unfold digit
  cases (l.foldl Nat.xor 0).testBit j <;> cases u.testBit j <;> decide

-- uses: ListCells.grouped_sum
theorem total (h : p.Valid) (rs : List (List ℕ)) (u j : ℕ) (a : ℕ → ℕ) :
    (∑ i ∈ range p.t, weight p rs u i (a i) j) =
    (∑ x ∈ range p.k, digit j (entry rs x (flat p (labels p a) x))) + digit j u := by
  let f := fun i r => (digit j (entry rs i r) : ℤ)
  let v := grouped p f (-(digit j u : ℤ)) (labels p a)
  have he (i : ℕ) : (weight p rs u i (a i) j : ℤ) = ∑ r ∈ range p.S, v i r := by
    rw [weight,Nat.cast_add,Nat.cast_sum,ListPlan.S,sum_range_succ]
    congr 1
    · refine sum_congr rfl ?_
      intro r hr
      simp only [v,grouped,mem_range.mp hr,↓reduceIte,f,labels]
      split <;> simp
    · simp [v,grouped]
  have hs := grouped_sum h f (-(digit j u : ℤ)) (labels p a)
  rw [← Nat.cast_inj (R := ℤ),Nat.cast_sum,Nat.cast_add,Nat.cast_sum]
  simp only [he]
  simpa only [SignedChunks.partialSum,sub_neg_eq_add] using hs

-- uses: total
theorem total_mod (h : p.Valid) (rs : List (List ℕ)) (u j : ℕ) (a : ℕ → ℕ) :
    Even (∑ i ∈ range p.t, (vector p rs u i (a i) j).toNat) ↔
    Even ((∑ x ∈ range p.k, digit j (entry rs x (flat p (labels p a) x))) + digit j u) := by
  have hm : (∑ i ∈ range p.t, (vector p rs u i (a i) j).toNat) ≡
      (∑ i ∈ range p.t, weight p rs u i (a i) j) [MOD 2] := by
    apply Nat.ModEq.sum
    intro i _
    unfold vector Nat.ModEq
    by_cases he : weight p rs u i (a i) j % 2 = 1
    · simp [he]
    · simp only [decide_eq_false he,Bool.toNat_false]
      omega
  rw [← total h, Nat.even_iff,Nat.even_iff]
  exact iff_of_eq (congrArg (· = 0) (show _ = _ from hm))

-- uses: ListPlan.Valid.cover ListPlan.Valid.padding ListPlan.Valid.magnitude_bound
theorem high_bits (h : p.Valid) (hk : p.k = rs.length) (hw : p.V = width rs)
    (hb : (Source.xor rs u).bounded p.B) {j : ℕ} (hj : p.t*p.H ≤ j)
    (x : ℕ) (hx : x ∈ u :: rs.flatten) : digit j x = 0 := by
  have hm : x < p.magnitude := h.magnitude_bound (by
    have hh := hb _ hx
    simpa only [ListPlan.x,hk,hw,Source.x,Source.k,Source.V,width] using hh)
  have he : p.chunk * p.t ≤ j := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left p.t (Nat.le_of_succ_le h.padding.2.1)).trans hj
  have ht := h.cover.1
  rw [ListPlan.base,← Nat.pow_mul] at ht
  have hx' := (hm.trans ht).trans_le (Nat.pow_le_pow_right (by decide) he)
  rw [digit,Nat.testBit_lt_two_pow hx']
  rfl

-- uses: total_mod parity high_bits ListRows.entry_mem
theorem agrees_iff (h : p.Valid) (hk : p.k = rs.length) (hw : p.V = width rs) (hr : available rs)
    (hb : (Source.xor rs u).bounded p.B) (a : ℕ → ℕ) :
    agrees p rs u a ↔
      (List.ofFn (fun i : Fin rs.length => entry rs i.val (flat p (labels p a) i.val))).foldl Nat.xor 0 = u := by
  let v := fun i => entry rs i (flat p (labels p a) i)
  let l := List.ofFn fun i : Fin rs.length => v i.val
  have hsum (j : ℕ) : (l.map (digit j)).sum = ∑ i ∈ range p.k, digit j (v i) := by
    rw [hk]
    unfold l
    rw [List.map_ofFn,List.sum_ofFn]
    exact Fin.sum_univ_eq_sum_range (fun x => digit j (v x)) _
  have he (j : ℕ) : Even (∑ i ∈ range p.t, (vector p rs u i (a i) j).toNat) ↔
      (l.foldl Nat.xor 0).testBit j = u.testBit j := by
    rw [total_mod h, ← parity, hsum]
  constructor
  · intro ha
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < p.t*p.H
    · exact (he j).mp (ha j hj)
    apply (parity l u j).mp
    have hx := high_bits h hk hw hb (le_of_not_gt hj)
    rw [hsum,hx u (by simp),add_zero]
    have ht : ∀ i ∈ range p.k, digit j (v i) = 0 := by
      intro i hi
      let n : Fin rs.length := ⟨i,(mem_range.mp hi).trans_eq hk⟩
      exact hx _ (List.mem_cons_of_mem _
        (List.mem_flatten.mpr ⟨_,rs.get_mem n,entry_mem hr n _⟩))
    rw [sum_eq_zero ht]
    exact ⟨0,rfl⟩
  · intro hl j _
    apply (he j).mpr
    exact congrArg (fun n : ℕ => n.testBit j) hl

-- uses: agrees_iff pack_all ListRows.indices ListRows.entry_mem
theorem correct (h : p.Valid) (hk : p.k = rs.length) (hw : p.V = width rs) (hr : available rs)
    (hb : (Source.xor rs u).bounded p.B) :
    (∃ a : ℕ → ℕ, (∀ i, a i < 2^p.indexBits) ∧ agrees p rs u a) ↔ (Source.xor rs u).yes := by
  constructor
  · rintro ⟨a,_,ha⟩
    exact ⟨fun i => entry rs i.val (flat p (labels p a) i.val),fun i => entry_mem hr i _,
      (agrees_iff h hk hw hr hb a).mp ha⟩
  · rintro ⟨f,hf,he⟩
    obtain ⟨b,hb',hb''⟩ := indices hf hw
    obtain ⟨a,ha,hl⟩ := pack_all h b hb'
    refine ⟨a,ha,(agrees_iff h hk hw hr hb a).mpr ?_⟩
    have hz : (fun i : Fin rs.length => entry rs i.val (flat p (labels p a) i.val)) = f := by
      funext i
      rw [hl _ (i.isLt.trans_eq hk.symm),hb'']
    rwa [hz]

end SantaClaus.XorRows
