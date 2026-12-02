import BalancedFairDivision.Addendum.CakeLowerHClipping
import BalancedFairDivision.Addendum.CakeLowerLocalH
import BalancedFairDivision.Addendum.CakeRigidMeasureLedger

/-! Convert the physical H chain to the four segments in H-to-E order. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeLowerHNormalize

open Set CakeQueryLowerHeadline CakeLowerHClipping CakeRigidMeasureLedger
open CakeLowerPrefixRetention (OrderedSlots)
open CakeLowerLocalH (LocalPartition)

/-- Convert an index in H-to-E order to the physical left-to-right index. -/
def ix {n : ℕ} (copy : Fin 2) (i : Fin n) : Fin n :=
  if copy = 0 then i else i.rev

private theorem ix_inv {n : ℕ} (copy : Fin 2) (i : Fin n) : ix copy (ix copy i) = i := by
  by_cases hc : copy = 0 <;> simp [ix, hc]

private noncomputable def coord (copy : Fin 2) (block : HBlock) (x : ℝ) : ℝ :=
  (if copy = 0 then x - block.left else block.right - x) / (block.right - block.left)

private theorem physical_coord (copy : Fin 2) (block : HBlock) (x : ℝ) :
    physical copy block.left block.right (coord copy block x) = x := by
  have hw : block.right - block.left ≠ 0 := (sub_pos.mpr block.ordered).ne'
  by_cases hc : copy = 0 <;> simp only [physical, coord, hc, ite_true, ite_false] <;>
    field_simp <;> ring

private theorem coord_left (copy : Fin 2) (b : HBlock) :
    coord copy b (if copy = 0 then b.left else b.right) = 0 := by
  by_cases hc : copy = 0 <;> simp [coord, hc]

private theorem coord_right (copy : Fin 2) (b : HBlock) :
    coord copy b (if copy = 0 then b.right else b.left) = 1 := by
  have h : b.right - b.left ≠ 0 := (sub_pos.mpr b.ordered).ne'
  by_cases hc : copy = 0 <;> simp [coord, hc, h]

/-- Affine local coordinates for a chain in the orientation of its copy. -/
structure Oriented {d : Division 16} (slots : OrderedSlots d)
    (retained : Fin 16 → Bool) (physical : ℝ → ℝ) (n : ℕ) where
  owner : Fin n ↪ Fin 16
  lo : Fin n → ℝ
  hi : Fin n → ℝ
  positive : ∀ i, lo i < hi i
  lo_nonneg : ∀ i, 0 ≤ lo i
  hi_le : ∀ i, hi i ≤ 1
  starts : ∀ i, i.val = 0 → lo i = 0
  ends : ∀ i, i.val + 1 = n → hi i = 1
  adjacent : ∀ i j, i.val + 1 = j.val → hi i = lo j
  image_eq : ∀ i, physical '' Icc (lo i) (hi i) =
    Icc (clipLeft slots (physical 0 ⊓ physical 1) (owner i, retained (owner i)))
      (clipRight slots (physical 0 ⊔ physical 1) (owner i, retained (owner i)))

/-- Normalize a verified physical chain, reversing its order in the right copy. -/
theorem orient {d : Division 16} {slots : OrderedSlots d}
    {retained : Fin 16 → Bool} {n : ℕ} (copy : Fin 2) (block : HBlock)
    (chain : ClipChain slots retained block.left block.right n) :
    ∃ data : Oriented slots retained (physical copy block.left block.right) n,
      ∀ i, data.owner i = (chain.slot (ix copy i)).1 := by
  let L (i : Fin n) := clipLeft slots block.left (chain.slot (ix copy i))
  let R (i : Fin n) := clipRight slots block.right (chain.slot (ix copy i))
  let l (i : Fin n) := coord copy block (if copy = 0 then L i else R i)
  let r (i : Fin n) := coord copy block (if copy = 0 then R i else L i)
  have hw : 0 < block.right - block.left := sub_pos.mpr block.ordered
  have hL (i : Fin n) : block.left ≤ L i := le_max_left _ _
  have hR (i : Fin n) : R i ≤ block.right := min_le_left _ _
  have hP (i : Fin n) : L i < R i := chain.positive _
  have hends (i : Fin n) : (L i ≤ R i) := (hP i).le
  let p : Fin n ↪ Fin 16 := ⟨fun i => (chain.slot (ix copy i)).1,
    fun i j he => (ix_inv copy i).symm.trans ((congrArg (ix copy) (chain.owners he)).trans (ix_inv copy j))⟩
  refine ⟨⟨p,l,r,?_,?_,?_,?_,?_,?_,?_⟩, fun _ => rfl⟩
  · intro i
    by_cases hc : copy = 0 <;> simp only [l, r, coord, hc, ite_true, ite_false] <;>
      apply div_lt_div_of_pos_right _ hw <;> linarith [hP i]
  · intro i
    by_cases hc : copy = 0 <;> simp only [l, coord, hc, ite_true, ite_false] <;>
      apply div_nonneg _ hw.le <;> linarith [hL i, hR i]
  · intro i
    by_cases hc : copy = 0 <;> simp only [r, coord, hc, ite_true, ite_false] <;>
      apply (div_le_one hw).2 <;> linarith [hL i, hR i]
  · intro i hi
    have h : (if copy = 0 then L i else R i) = (if copy = 0 then block.left else block.right) := by
      by_cases hc : copy = 0
      · simpa only [L, ix, hc, ite_true] using chain.starts i hi
      · simpa only [R, ix, hc, ite_false] using chain.ends i.rev (by
          have hp := i.isLt
          simp only [Fin.val_rev]
          omega)
    exact (congrArg (coord copy block) h).trans (coord_left copy block)
  · intro i hi
    have h : (if copy = 0 then R i else L i) = (if copy = 0 then block.right else block.left) := by
      by_cases hc : copy = 0
      · simpa only [R, ix, hc, ite_true] using chain.ends i hi
      · simpa only [L, ix, hc, ite_false] using chain.starts i.rev (by
          simp only [Fin.val_rev]; omega)
    exact (congrArg (coord copy block) h).trans (coord_right copy block)
  · intro i j hij
    apply congrArg (coord copy block)
    by_cases hc : copy = 0
    · simpa only [L, R, ix, hc, ite_true] using chain.adjacent i j hij
    · simpa only [L, R, ix, hc, ite_false] using (chain.adjacent j.rev i.rev (by
        have hi := i.isLt
        have hj := j.isLt
        simp only [Fin.val_rev]
        omega)).symm
  · intro i
    let f := physical copy block.left block.right
    have f0 : f 0 = (if copy = 0 then block.left else block.right) := by
      by_cases hc : copy = 0 <;> simp [f, physical, hc]
    have f1 : f 1 = (if copy = 0 then block.right else block.left) := by
      by_cases hc : copy = 0 <;> simp [f, physical, hc]
    have key : (p i, retained (p i)) = chain.slot (ix copy i) :=
      Prod.ext rfl (chain.is_retained _).symm
    change f '' Icc (l i) (r i) = Icc (clipLeft slots (f 0 ⊓ f 1) (p i, _))
      (clipRight slots (f 0 ⊔ f 1) (p i, _))
    rw [key]
    have hinterval : Icc (clipLeft slots (f 0 ⊓ f 1) (chain.slot (ix copy i)))
        (clipRight slots (f 0 ⊔ f 1) (chain.slot (ix copy i))) = Icc (L i) (R i) := by
      rw [f0, f1]
      by_cases hc : copy = 0 <;> simp [hc, L, R, block.ordered.le]
    rw [hinterval]
    have inv (x : ℝ) : f (coord copy block x) = x := physical_coord copy block x
    by_cases hc : copy = 0
    · have fm : StrictMono f := by
        intro x y hxy
        have hxy' := mul_lt_mul_of_pos_left hxy hw
        simp only [f, physical, hc, ite_true]
        linarith
      have fl : f (l i) = L i := by simpa only [l, hc, ite_true] using inv (L i)
      have fr : f (r i) = R i := by simpa only [r, hc, ite_true] using inv (R i)
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨fl ▸ fm.monotone hz.1, fr ▸ fm.monotone hz.2⟩
      · intro hx
        refine ⟨coord copy block x, ⟨?_, ?_⟩, inv x⟩
        · exact fm.le_iff_le.mp (show f (l i) ≤ f (coord copy block x) by rw [fl, inv]; exact hx.1)
        · exact fm.le_iff_le.mp (show f (coord copy block x) ≤ f (r i) by rw [fr, inv]; exact hx.2)
    · have fm : StrictAnti f := by
        intro x y hxy
        have hxy' := mul_lt_mul_of_pos_left hxy hw
        simp only [f, physical, hc, ite_false]
        linarith
      have fl : f (l i) = R i := by simpa only [l, hc, ite_false] using inv (R i)
      have fr : f (r i) = L i := by simpa only [r, hc, ite_false] using inv (L i)
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨fr ▸ fm.antitone hz.2, fl ▸ fm.antitone hz.1⟩
      · intro hx
        refine ⟨coord copy block x, ⟨?_, ?_⟩, inv x⟩
        · exact fm.le_iff_ge.mp (show f (coord copy block x) ≤ f (l i) by rw [fl, inv]; exact hx.2)
        · exact fm.le_iff_ge.mp (show f (r i) ≤ f (coord copy block x) by rw [fr, inv]; exact hx.1)

private theorem owner_count {n : ℕ} (p : Fin n ↪ Fin 16) (row : Fin 4 ↪ Fin 16)
    (f : Fin 16) (hf : f ∉ Set.range row)
    (three : ∀ r, r ≠ 1 → row r ∈ Set.range p)
    (eligible : ∀ i, p i ∈ Set.range row ∨ p i = f) :
    n = (if row 1 ∈ Set.range p then 4 else 3) + (if f ∈ Set.range p then 1 else 0) := by
  classical
  let R : Finset (Fin 4) := Finset.univ.filter fun r => row r ∈ Set.range p
  let T : Finset (Fin 16) := R.image row
  let U : Finset (Fin 16) := Finset.univ.image p
  have hT (x : Fin 16) : x ∈ T ↔ x ∈ Set.range row ∧ x ∈ Set.range p := by
    constructor
    · intro hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨⟨r, rfl⟩, (Finset.mem_filter.mp hr).2⟩
    · rintro ⟨⟨r, rfl⟩, hp⟩
      exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
  have hU (x : Fin 16) : x ∈ U ↔ x ∈ Set.range p := by simp [U, Set.mem_range]
  have hcU : U.card = n := by simp [U, Finset.card_image_of_injective _ p.injective]
  have hcT : T.card = (if row 1 ∈ Set.range p then 4 else 3) := by
    dsimp only [T]
    rw [Finset.card_image_of_injective _ row.injective]
    by_cases hr : row 1 ∈ Set.range p
    · rw [ite_eq_left hr]
      have he : R = Finset.univ := by
        ext r
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases h : r = 1
        · simpa only [h] using hr
        · exact three r h
      simp [he]
    · rw [ite_eq_right hr]
      have he : R = Finset.univ.erase 1 := by
        ext r
        simp only [R, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        by_cases h : r = 1
        · simp [h, hr]
        · simp [h, three r h]
      simp [he, Finset.card_erase_of_mem (Finset.mem_univ _)]
  by_cases hF : f ∈ Set.range p
  · have he : U = insert f T := by
      ext x
      rw [hU, Finset.mem_insert, hT]
      constructor
      · rintro ⟨i, rfl⟩
        rcases eligible i with hr | he
        · exact Or.inr ⟨hr, i, rfl⟩
        · exact Or.inl he
      · rintro (rfl | h)
        · exact hF
        · exact h.2
    calc
      n = U.card := hcU.symm
      _ = _ := by
        rw [he, Finset.card_insert_of_notMem (fun h => hf ((hT f).1 h).1), hcT, ite_eq_left hF]
  · have he : U = T := by
      ext x
      rw [hU, hT]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨(eligible i).resolve_right (fun h => hF ⟨i, h⟩), i, rfl⟩
      · exact And.right
    simp [← hcU, he, hcT, hF]

/-- The normalized intervals and their actual owners. Positive segments match the
    physical clip exactly; only the optional last F segment may be a padded point. -/
theorem exists_localPartition {d : Division 16} {slots : OrderedSlots d}
    {retained : Fin 16 → Bool} {n : ℕ} (complete : IsComplete d) (copy : Fin 2) (block : HBlock)
    (chain : ClipChain slots retained block.left block.right n)
    (row : Fin 4 ↪ Fin 16) (fAgent : Fin 16) (f_not_row : fAgent ∉ Set.range row)
    (three : ∀ r, r ≠ 1 → ∃ i, (chain.slot i).1 = row r)
    (eligible : ∀ i, (chain.slot i).1 ∈ Set.range row ∨ (chain.slot i).1 = fAgent)
    (f_terminal : ∀ i, (chain.slot i).1 = fAgent →
      if copy = 0 then i.val + 1 = n else i.val = 0) :
    ∃ part : LocalPartition d slots.left slots.right (physical copy block.left block.right),
      part.retained = retained ∧
      (∀ p : Fin 4, part.cut p.castSucc < part.cut p.succ →
        physical copy block.left block.right '' Icc (part.cut p.castSucc) (part.cut p.succ) =
        Icc (clipLeft slots block.left (part.owner p, retained (part.owner p)))
          (clipRight slots block.right (part.owner p, retained (part.owner p)))) ∧
      ((Positive slots block.left block.right (row 1, retained (row 1)) ∧
        ∃ dest : Equiv.Perm (Fin 4), (∀ r, part.owner (dest r) = row r) ∧
          (∀ p : Fin 4, part.cut p.castSucc < part.cut p.succ) ∧
          (part.cut 4 < 1 ↔ Positive slots block.left block.right (fAgent, retained fAgent))) ∨
      (¬ Positive slots block.left block.right (row 1, retained (row 1)) ∧
        ∃ dest : Equiv.Perm (Fin 4), dest 1 = 3 ∧ part.owner 3 = fAgent ∧
          (∀ r, r ≠ 1 → part.owner (dest r) = row r) ∧ part.cut 4 = 1 ∧
          (∀ p : Fin 4, p ≠ 3 → part.cut p.castSucc < part.cut p.succ) ∧
          (part.cut 3 = 1 ↔ ¬ Positive slots block.left block.right (fAgent, retained fAgent)))) := by
  classical
  let phys := physical copy block.left block.right
  obtain ⟨data, hdata⟩ := orient copy block chain
  have appear (a : Fin 16) : a ∈ Set.range data.owner ↔
      Positive slots block.left block.right (a, retained a) := by
    constructor
    · rintro ⟨i, rfl⟩
      rw [hdata]
      rw [show ((chain.slot (ix copy i)).1, retained (chain.slot (ix copy i)).1) =
        chain.slot (ix copy i) from Prod.ext rfl (chain.is_retained _).symm]
      exact chain.positive _
    · intro hp
      obtain ⟨i, hi⟩ := chain.enumerates _ hp
      refine ⟨ix copy i, ?_⟩
      rw [hdata, ix_inv, hi]
  have rows (r : Fin 4) (hr : r ≠ 1) : row r ∈ Set.range data.owner := by
    obtain ⟨i, hi⟩ := three r hr
    exact ⟨ix copy i, by rw [hdata, ix_inv, hi]⟩
  have hel (i : Fin n) := hdata i ▸ (eligible (ix copy i))
  have hlast (i : Fin n) (hi : data.owner i = fAgent) : i.val + 1 = n := by
    have h := f_terminal (ix copy i) (by rwa [hdata i] at hi)
    by_cases hc : copy = 0
    · simpa [ix, hc] using h
    · have hit := i.isLt
      simp only [ix, hc, ite_false, Fin.val_rev] at h
      omega
  let H : Prop := row 1 ∈ Set.range data.owner
  let F : Prop := fAgent ∈ Set.range data.owner
  have card : n = (if H then 4 else 3) + (if F then 1 else 0) :=
    owner_count data.owner row fAgent f_not_row rows hel
  have n_min : 3 ≤ n := by split_ifs at card <;> omega
  have missing (p : Fin 4) (h : ¬ p.val < n) : n = 3 ∧ p.val = 3 ∧ ¬ H ∧ ¬ F := by
    have hp := p.isLt
    by_cases hH : H <;> by_cases hF : F
    · simp only [hH, hF, ite_true] at card; omega
    · simp only [hH, hF, ite_true, ite_false] at card; omega
    · simp only [hH, hF, ite_true, ite_false] at card; omega
    · simp only [hH, hF, ite_false] at card
      exact ⟨by omega, by omega, hH, hF⟩
  let own (p : Fin 4) : Fin 16 := if h : p.val < n then data.owner ⟨p.val, h⟩ else fAgent
  have own_real (p : Fin 4) (h : p.val < n) : own p = data.owner ⟨p.val, h⟩ := dite_eq_left h
  have own_pad (p : Fin 4) (h : ¬ p.val < n) : own p = fAgent := dite_eq_right h
  have own_inj : Function.Injective own := by
    intro p q he
    by_cases hp : p.val < n <;> by_cases hq : q.val < n
    · rw [own_real p hp, own_real q hq] at he
      exact Fin.ext (congrArg (fun i : Fin n => i.val) (data.owner.injective he))
    · rw [own_real p hp, own_pad q hq] at he
      exact ((missing q hq).2.2.2 ⟨_, he⟩).elim
    · rw [own_pad p hp, own_real q hq] at he
      exact ((missing p hp).2.2.2 ⟨_, he.symm⟩).elim
    · exact Fin.ext ((missing p hp).2.1.trans (missing q hq).2.1.symm)
  let y (j : Fin 5) : ℝ := if j.val = 0 then 0 else
    if h : j.val - 1 < n then data.hi ⟨j.val - 1, h⟩ else 1
  have y0 : y 0 = 0 := by simp [y]
  have y_succ (p : Fin 4) (hp : p.val < n) : y p.succ = data.hi ⟨p.val, hp⟩ := by
    simp [y, Fin.val_succ, hp]
  have y_left (p : Fin 4) (hp : p.val < n) : y p.castSucc = data.lo ⟨p.val, hp⟩ := by
    by_cases hz : p.val = 0
    · rw [show p.castSucc = 0 from Fin.ext hz, y0]
      exact (data.starts ⟨p.val, hp⟩ hz).symm
    · have hprev : p.val - 1 < n := by omega
      simp only [y, Fin.val_castSucc, hz, ite_false, dite_eq_left hprev]
      exact data.adjacent _ _ (by simp only; omega)
  have y_pad (p : Fin 4) (hp : ¬ p.val < n) : y p.castSucc = 1 ∧ y p.succ = 1 := by
    obtain ⟨hn, h3, _, _⟩ := missing p hp
    have hprev : p.val - 1 < n := by omega
    constructor
    · have hz : p.val ≠ 0 := by omega
      simp only [y, Fin.val_castSucc, hz, ite_false, dite_eq_left hprev]
      exact data.ends _ (by simp only; omega)
    · simp [y, Fin.val_succ, hp]
  have y_mono : Monotone y := Fin.monotone_iff_le_succ.2 fun p => by
    by_cases hp : p.val < n
    · rw [y_left p hp, y_succ p hp]
      exact (data.positive _).le
    · simp only [(y_pad p hp).1, (y_pad p hp).2, le_refl]
  have y4_le : y 4 ≤ 1 := by
    by_cases h : 3 < n
    · have eq4 : (4 : Fin 5) = (3 : Fin 4).succ := rfl
      rw [eq4, y_succ 3 h]
      exact data.hi_le _
    · exact (y_pad 3 h).2.le
  have image_eq (p : Fin 4) (hy : y p.castSucc < y p.succ) :
      phys '' Icc (y p.castSucc) (y p.succ) =
        Icc (clipLeft slots block.left (own p, retained (own p)))
          (clipRight slots block.right (own p, retained (own p))) := by
    have hp : p.val < n := by
      by_contra hn
      rw [(y_pad p hn).1, (y_pad p hn).2] at hy
      exact (lt_irrefl _ hy)
    rw [y_left p hp, y_succ p hp, own_real p hp]
    have fmin : min (phys 0) (phys 1) = block.left := by
      by_cases hc : copy = 0 <;> simp [phys, physical, hc, block.ordered.le]
    have fmax : max (phys 0) (phys 1) = block.right := by
      by_cases hc : copy = 0 <;> simp [phys, physical, hc, block.ordered.le]
    have h := data.image_eq ⟨p.val, hp⟩
    change phys '' Icc (data.lo _) (data.hi _) = Icc
      (clipLeft slots (min (phys 0) (phys 1)) _) (clipRight slots (max (phys 0) (phys 1)) _) at h
    simpa only [fmin, fmax] using h
  let part : LocalPartition d slots.left slots.right phys :=
    ⟨slots.represents, slots.disjoint complete, retained, ⟨own, own_inj⟩, y, y_mono, y0, y4_le,
      fun p h z hz => by
        have him : phys z ∈ phys '' Icc (y p.castSucc) (y p.succ) := ⟨z, hz, rfl⟩
        rw [image_eq p h] at him
        exact ⟨(le_max_right _ _).trans him.1, him.2.trans (min_le_right _ _)⟩⟩
  refine ⟨part, rfl, image_eq, ?_⟩
  have four_rows (r : Fin 4) (hr : row r ∈ Set.range data.owner) : ∃ p : Fin 4, own p = row r := by
    obtain ⟨i, hi⟩ := hr
    have hi4 : i.val < 4 := by
      by_contra hn
      have it := i.isLt
      have hNF : n = 5 ∧ F := by
        by_cases hF : F
        · refine ⟨?_, hF⟩
          rw [ite_eq_left hF] at card
          split_ifs at card <;> omega
        · rw [ite_eq_right hF] at card
          split_ifs at card <;> omega
      obtain ⟨j, hj⟩ := hNF.2
      have hjLast := hlast j hj
      have eq : i = j := Fin.ext (by omega)
      exact f_not_row ⟨r, hi.symm.trans (eq ▸ hj)⟩
    exact ⟨⟨i.val, hi4⟩, (own_real _ i.isLt).trans hi⟩
  have perm (q : Fin 4 ↪ Fin 16) (h : ∀ r, ∃ p, own p = q r) :
      ∃ dest : Equiv.Perm (Fin 4), ∀ r, own (dest r) = q r := by
    choose t ht using h
    have inj : Function.Injective t := fun a b he =>
      q.injective ((ht a).symm.trans ((congrArg own he).trans (ht b)))
    exact ⟨Equiv.ofBijective t ⟨inj, Finite.injective_iff_surjective.mp inj⟩, ht⟩
  by_cases hH : H
  · left
    have hn : 4 ≤ n := by rw [ite_eq_left hH] at card; omega
    have allRows (r : Fin 4) : row r ∈ Set.range data.owner := by
      by_cases h : r = 1
      · simpa only [h] using hH
      · exact rows r h
    obtain ⟨dest, hd⟩ := perm row fun r => four_rows r (allRows r)
    refine ⟨(appear (row 1)).1 hH, dest, hd, ?_, ?_⟩
    · intro p
      have hp : p.val < n := p.isLt.trans_le hn
      change y p.castSucc < y p.succ
      rw [y_left p hp, y_succ p hp]
      exact data.positive _
    · change y (3 : Fin 4).succ < 1 ↔ _
      have h3 : (3 : Fin 4).val < n := by omega
      rw [y_succ 3 h3, ← appear fAgent]
      change data.hi ⟨3, h3⟩ < 1 ↔ F
      by_cases hF : F
      · rw [ite_eq_left hH, ite_eq_left hF] at card
        have h4 : 4 < n := by omega
        have he := data.adjacent (⟨3, h3⟩ : Fin n) ⟨4, h4⟩ rfl
        rw [he]
        exact ⟨fun _ => hF, fun _ => (data.positive _).trans_le (data.hi_le _)⟩
      · rw [ite_eq_left hH, ite_eq_right hF] at card
        rw [data.ends _ (by change 3 + 1 = n; omega)]
        exact ⟨fun h => (lt_irrefl _ h).elim, fun h => (hF h).elim⟩
  · right
    have hn : n = 3 + (if F then 1 else 0) := by simpa only [ite_eq_right hH] using card
    have atF : own 3 = fAgent := by
      by_cases hF : F
      · rw [ite_eq_left hF] at hn
        obtain ⟨i, hi⟩ := hF
        have hidx := hlast i hi
        have hval : i.val = 3 := by omega
        have h3 : (3 : Fin 4).val < n := by omega
        rw [own_real 3 h3, show (⟨(3 : Fin 4).val, h3⟩ : Fin n) = i from Fin.ext hval.symm]
        exact hi
      · rw [ite_eq_right hF] at hn
        exact own_pad 3 (by omega)
    let q : Fin 4 ↪ Fin 16 := ⟨fun r => if r = 1 then fAgent else row r, by
      intro a b h
      by_cases ha : a = 1 <;> by_cases hb : b = 1
      · exact ha.trans hb.symm
      · simp only [ha, hb, ite_true, ite_false] at h
        exact (f_not_row ⟨b, h.symm⟩).elim
      · simp only [ha, hb, ite_true, ite_false] at h
        exact (f_not_row ⟨a, h⟩).elim
      · exact row.injective (by simpa only [ha, hb, ite_false] using h)⟩
    have hq (r : Fin 4) : q r = if r = 1 then fAgent else row r := rfl
    have hq1 : q 1 = fAgent := by rw [hq, ite_eq_left rfl]
    obtain ⟨dest, hd⟩ := perm q fun r => by
      by_cases h : r = 1
      · exact ⟨3, by rw [h, hq1]; exact atF⟩
      · obtain ⟨p, hp⟩ := four_rows r (rows r h)
        exact ⟨p, by rw [hq, ite_eq_right h]; exact hp⟩
    have hd1 : dest 1 = 3 := own_inj ((hd 1).trans (hq1.trans atF.symm))
    have yr4 : y 4 = 1 := by
      by_cases hF : F
      · rw [ite_eq_left hF] at hn
        have h3 : (3 : Fin 4).val < n := by omega
        change y (3 : Fin 4).succ = 1
        rw [y_succ 3 h3]
        exact data.ends _ (by change 3 + 1 = n; omega)
      · rw [ite_eq_right hF] at hn
        exact (y_pad 3 (by omega)).2
    refine ⟨fun hp => hH ((appear _).2 hp), dest, hd1, atF, ?_, yr4, ?_, ?_⟩
    · intro r hr
      exact (hd r).trans (by rw [hq, ite_eq_right hr])
    · intro p hp
      have hpn : p.val < n := by
        have ph := p.isLt
        have h3 : p.val ≠ 3 := fun h => hp (Fin.ext h)
        omega
      change y p.castSucc < y p.succ
      rw [y_left p hpn, y_succ p hpn]
      exact data.positive _
    · change y (3 : Fin 4).castSucc = 1 ↔ _
      by_cases hF : F
      · rw [ite_eq_left hF] at hn
        have h3 : (3 : Fin 4).val < n := by omega
        have hlt : y (3 : Fin 4).castSucc < 1 := by
          rw [y_left 3 h3]
          exact (data.positive _).trans_le (data.hi_le _)
        constructor
        · exact fun he => (hlt.ne he).elim
        · exact fun h => (h ((appear _).1 hF)).elim
      · rw [ite_eq_right hF] at hn
        exact ⟨fun _ hp => hF ((appear _).2 hp), fun _ => (y_pad 3 (by omega)).1⟩


end FairDivision.BF.Addendum.CakeLowerHNormalize
