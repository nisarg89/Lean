import Algorithms.SC.ChartFP
import Algorithms.SC.TowerSeeds

/-! Uniform construction of both kernel images from the level. The fixed finite
root tables are shared by every input and every column. -/
noncomputable section
namespace SantaClaus.Tower
open Complexity
open scoped Classical

def block (n d : ℕ) : Fin (d * 128^n) ≃ Fin d × (Fin n → Fin 128) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finFunctionFinEquiv.symm)

def digit (n v i : ℕ) : Fin 128 :=
  ⟨v % 128^n / 128^(min i n) % 128, Nat.mod_lt _ (by decide)⟩

section
variable {n d b : ℕ}

-- uses:
theorem block_digit (u : Fin (d * 128^n)) (i : Fin n) :
    (block n d u).2 i = digit n u.val i.val := by
  apply Fin.ext
  change _ = u.val % 128^n / 128^(min i.val n) % 128
  rw [min_eq_left i.isLt.le]
  rfl

def Seeds.path (s : Seeds) (u : Fin (towerLength n)) : ℕ → CodeField
  | 0 => s.seed (block n 16256 u).1
  | k+1 => s.step (s.path u k) (digit n u.val k)

def Seeds.points (s : Seeds) (n : ℕ) (u : Fin (towerLength n)) (j : Fin (n+1)) :=
  s.path u j.val

variable (s : Seeds)

-- uses:
theorem Seeds.regular (u : Fin (towerLength n)) (k : ℕ) :
    s.path u k ^ 128 + s.path u k ≠ 0 := by
  induction k with
  | zero => exact s.initial _
  | succ k ih =>
    rw [Seeds.path, s.roots _ ih]
    have fac (x : CodeField) : x ^ 128 + x = x * (x ^ (128-1) + 1) := by
      rw [mul_add, mul_one, ← pow_succ']
    rw [fac, mul_ne_zero_iff] at ih
    exact div_ne_zero (pow_ne_zero _ ih.1) ih.2

-- uses: Seeds.regular
theorem Seeds.valid (u : Fin (towerLength n)) : validTuple (s.points n u) := by
  refine ⟨s.regular u 0, ?_⟩
  intro i
  exact s.roots _ (s.regular u i.val) _

-- uses: Seeds.regular block_digit
theorem Seeds.oneToOne (n : ℕ) : Function.Injective (s.points n) := by
  intro u v h
  apply (block n 16256).injective
  refine Prod.ext (s.injective (congrFun h 0)) ?_
  funext i
  have he : s.path u i.val = s.path v i.val := congrFun h i.castSucc
  have he' : s.path u (i.val+1) = s.path v (i.val+1) := congrFun h i.succ
  rw [Seeds.path, Seeds.path, he] at he'
  exact (block_digit (n := n) (d := 16256) u i).trans
    ((s.distinct _ (s.regular v i.val) he').trans
      (block_digit (n := n) (d := 16256) v i).symm)

def colCount (n d b : ℕ) := (d+1) * 128^n + (b+1) * 128^n

def order (n d b : ℕ) : Fin (colCount n d b) ≃ Columns n d b :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (block n (d+1)) (block n (b+1)))

def offset (t i : ℕ) := if i < t then i else i - t

-- uses: block_digit
theorem order_spec (u : Fin (colCount n d b)) :
    let c := order n d b u
    let t := (d+1)*128^n
    (firstBlock c ↔ u.val < t) ∧ columnDegree c = offset t u.val / 128^n ∧
      ∀ i, columnDigit c i = if i < n then (digit n (offset t u.val) i).val else 0 := by
  unfold colCount at u
  induction u using Fin.addCases with
  | left x =>
    have hh : order n d b (Fin.castAdd _ x) = .inl (block n (d+1) x) := by
      exact congrArg (Equiv.sumCongr (block n (d+1)) (block n (b+1)))
        (finSumFinEquiv_symm_apply_castAdd (n := (b+1)*128^n) x)
    simp only [hh, firstBlock, columnDegree, Fin.val_castAdd, x.isLt, offset, ↓reduceIte,
      iff_self, true_and]
    refine ⟨rfl, ?_⟩
    intro i
    by_cases hi : i < n
    · simp only [columnDigit, hi, ↓reduceDIte, ↓reduceIte, block_digit]
    · simp only [columnDigit, hi, ↓reduceDIte, ↓reduceIte]
  | right x =>
    have hh : order n d b (Fin.natAdd _ x) = .inr (block n (b+1) x) := by
      exact congrArg (Equiv.sumCongr (block n (d+1)) (block n (b+1)))
        (finSumFinEquiv_symm_apply_natAdd (m := (d+1)*128^n) x)
    have hx : ¬ (d+1)*128^n + x.val < (d+1)*128^n := by omega
    simp only [hh, firstBlock, columnDegree, Fin.val_natAdd, hx, offset, ↓reduceIte,
      Nat.add_sub_cancel_left, iff_self, true_and]
    refine ⟨rfl, ?_⟩
    intro i
    by_cases hi : i < n
    · simp only [columnDigit, hi, ↓reduceDIte, ↓reduceIte, block_digit]
    · simp only [columnDigit, hi, ↓reduceDIte, ↓reduceIte]

end

variable {n d b m : Word → ℕ} {e : FFE.Alphabet}

-- uses:
theorem digit_fp (hn : UnaryFn n) (hs : UnaryFn (fun w => 128 ^ n w))
    {v i : Word → ℕ} (hv : UnaryFn v) (hi : UnaryFn i) :
    UnaryFn (fun w => (digit (n w) (v w) (i w)).val) := by
  have hp := (UnaryFn.const 128).pow_of_le (hi.min hn) hs
    (fun _ => Nat.pow_le_pow_right (by decide) (min_le_right _ _))
  exact ((hv.mod hs).div hp).mod (UnaryFn.const 128)

-- uses:
theorem fixedLookup (e : FFE.Alphabet) {d : ℕ} (f : Fin d → CodeField)
    {u : Word → Fin d} (hu : UnaryFn (fun w => (u w).val)) :
    FFE.ScalarFP e (fun w => f (u w)) := by
  have short (w : Word) : (List.replicate (u w).val true).length ≤ d := by
    rw [List.length_replicate]
    exact (u w).isLt.le
  apply mem_FP_of_eq (mem_FP_of_bounded_key hu.mem_FP short (fun z =>
    if h : z.length < d then List.replicate (e (f ⟨z.length,h⟩)).val true else []))
  intro w
  simp only [List.length_replicate, (u w).isLt, ↓reduceDIte, Fin.eta]

-- uses: FFE.symbol_length FFE.decode_symbol
theorem fixedStep (f : CodeField → Fin 128 → CodeField)
    {x : Word → CodeField} (hx : FFE.ScalarFP e x)
    {u : Word → Fin 128} (hu : UnaryFn (fun w => (u w).val)) :
    FFE.ScalarFP e (fun w => f (x w) (u w)) := by
  have key := mem_FP_pair hx.bits hu.mem_FP
  have short (w : Word) :
      (pair (FFE.symbol e (x w)) (List.replicate (u w).val true)).length ≤ 158 := by
    rw [pair_length, List.length_replicate]
    have := FFE.symbol_length e (x w)
    have := (u w).isLt
    omega
  apply mem_FP_of_eq (mem_FP_of_bounded_key key short (fun z =>
    List.replicate (e (f (FFE.decode e (pairFst z))
      ⟨(pairSnd z).length % 128, Nat.mod_lt _ (by decide)⟩)).val true))
  intro w
  simp only [pairFst_pair, pairSnd_pair, FFE.decode_symbol, List.length_replicate,
    Nat.mod_eq_of_lt (u w).isLt, Fin.eta]

-- uses: JetFP.indexed JetFP.C constant_fp JetFP.read
theorem iterateField {v : Word → ℕ → CodeField}
    (h0 : FFE.ScalarFP e (fun z => v z 0)) {t : Word → ℕ} (ht : UnaryFn t)
    (F : Word → ℕ → CodeField → CodeField)
    (hf : FFE.ScalarFP e (fun z => F (pairFst (pairFst z)) (pairSnd (pairFst z)).length
      (PowerSeries.constantCoeff (readJet e (pairSnd z)))))
    (hs : ∀ w i, i < t w → v w (i+1) = F w i (v w i)) :
    FFE.ScalarFP e (fun w => v w (t w)) := by
  let C := PowerSeries.C (R := CodeField)
  have hl := UnaryFn.const 1
  have a := JetFP.indexed (v := fun w i => C (v w i)) hl (JetFP.C hl h0) ht
    (fun w i p => C (F w i (PowerSeries.constantCoeff p))) (JetFP.C hl hf)
    (by
      intro w i a b h
      have hc := h 0 (by decide)
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply] at hc
      rw [hc]
      exact fun _ _ => rfl)
    (by
      intro w i hi
      rw [hs w i hi]
      simp only [C, PowerSeries.constantCoeff_C])
  simpa only [C, PowerSeries.constantCoeff_C] using constant_fp a

-- uses: iterateField fixedLookup fixedStep digit_fp constant_fp JetFP.read
theorem Seeds.path_fp (s : Seeds) (e : FFE.Alphabet)
    (hn : UnaryFn n) (hs : UnaryFn (fun w => 128 ^ n w))
    {u : (w : Word) → Fin (towerLength (n w))} (hu : UnaryFn (fun w => (u w).val))
    {k : Word → ℕ} (hk : UnaryFn k) :
    FFE.ScalarFP e (fun w => s.path (u w) (k w)) := by
  have h0 := fixedLookup e s.seed
    (u := fun w => (block (n w) 16256 (u w)).1) (hu.div hs)
  apply iterateField (v := fun w => s.path (u w)) h0 hk
    (fun w i x => s.step x (digit (n w) (u w).val i))
  · exact fixedStep s.step (constant_fp (JetFP.read e (UnaryFn.const 1) Cobham.sndBlock_mem_FP))
      (digit_fp hn.lift.lift hs.lift.lift hu.lift.lift UnaryFn.index.lift)
  · intro w i _
    rw [Seeds.path]

-- uses: order_spec digit_fp
theorem order_fp (hn : UnaryFn n) (hs : UnaryFn (fun w => 128 ^ n w))
    (hd : UnaryFn d) {u : (w : Word) → Fin (colCount (n w) (d w) (b w))}
    (hu : UnaryFn (fun w => (u w).val)) :
    let j := fun w => order (n w) (d w) (b w) (u w)
    FPPred (fun w => firstBlock (j w)) ∧ UnaryFn (fun w => columnDegree (j w)) ∧
      UnaryFn (fun z => columnDigit (j (pairFst z)) (pairSnd z).length) := by
  have hw := (hd.add (UnaryFn.const 1)).mul hs
  have test := FPPred.lt hu hw
  have hpos := UnaryFn.ite test hu (hu.sub hw)
  refine ⟨test.of_iff (fun w => (order_spec (u w)).1.symm),
    (hpos.div hs).of_eq (fun w => (order_spec (u w)).2.1.symm), ?_⟩
  have hdigit := digit_fp hn.lift hs.lift hpos.lift UnaryFn.index
  apply (UnaryFn.ite (FPPred.lt UnaryFn.index hn.lift) hdigit (UnaryFn.const 0)).of_eq
  intro z
  exact ((order_spec (u (pairFst z))).2.2 (pairSnd z).length).symm

-- uses: FFE.matrixWord_fp FFE.fields_tab
theorem matrix_fp (e : FFE.Alphabet) (hd : UnaryFn d) (hb : UnaryFn b)
    (hdp : ∀ w, 0 < d w) (hbp : ∀ w, 0 < b w)
    (A : (w : Word) → Matrix (Fin (d w)) (Fin (b w)) CodeField)
    (hA : ∀ (q : Word → Word) (i : (w : Word) → Fin (d (q w)))
      (j : (w : Word) → Fin (b (q w))), q ∈ FP → UnaryFn (fun w => (i w).val) →
      UnaryFn (fun w => (j w).val) → FFE.ScalarFP e (fun w => A (q w) (i w) (j w))) :
    (fun w => fieldMatrixBits e (A w)) ∈ FP := by
  let T (w : Word) (i j : ℕ) := A w
    ⟨i % d w, Nat.mod_lt _ (hdp w)⟩ ⟨j % b w, Nat.mod_lt _ (hbp w)⟩
  have hT : FFE.TableFP e T := by
    intro q i j hq hi hj
    exact hA q (fun w => ⟨i w % d (q w), Nat.mod_lt _ (hdp _)⟩)
      (fun w => ⟨j w % b (q w), Nat.mod_lt _ (hbp _)⟩) hq
      (hi.mod (hd.comp hq)) (hj.mod (hb.comp hq))
  apply mem_FP_of_eq (FFE.matrixWord_fp e hd hb hT)
  intro w
  simp only [FFE.matrixWord, fieldMatrixBits, FFE.fields_tab]
  apply congrArg (@tab (d w))
  funext i
  apply congrArg (@tab (b w))
  funext j
  simp only [T, FFE.symbol, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt, Fin.eta]

def count (n m : ℕ) := colCount n (planD n m) (planD n (planT n * m))

def perm (n m : ℕ) : Fin (count n m) ≃ PlanColumns n m :=
  order n (planD n m) (planD n (planT n * m))

def rowZero (n : ℕ) : Fin (towerLength n) := ⟨0, by unfold towerLength; positivity⟩

def matA (s : Seeds) (n m : ℕ) :=
  planA (s.points n (rowZero n)) (perm n m)

def matB (s : Seeds) (n m : ℕ) :=
  planB (s.points n) (perm n m)

def basis (s : Seeds) (n m : ℕ) := FFE.outputRows (matA s n m) (matB s n m)

-- uses:
theorem plan_fp (hs : UnaryFn (fun w => 128 ^ n w)) (hm : UnaryFn m) :
    UnaryFn (fun w => planM (n w)) ∧ UnaryFn (fun w => planT (n w)) ∧
    UnaryFn (fun w => planD (n w) (m w)) ∧ UnaryFn (fun w => planL (n w) (m w)) ∧
    UnaryFn (fun w => count (n w) (m w)) := by
  have hR := (UnaryFn.const 128).mul hs
  have hM := (UnaryFn.const 128).mul (hs.pow_const 2)
  have hT := hR.pow_const 4
  have hD {v : Word → ℕ} (hv : UnaryFn v) :=
    ((hv.div hs).add (UnaryFn.const 1)).add ((UnaryFn.const 128).mul hM)
  have hL := (hT.mul (hm.add (hs.add (((UnaryFn.const 3).mul hM).mul hR)))).add
    (UnaryFn.const 1)
  exact ⟨hM, hT, hD hm, hL, (((hD hm).add (UnaryFn.const 1)).mul hs).add
    (((hD (hT.mul hm)).add (UnaryFn.const 1)).mul hs)⟩

variable (s : Seeds) (e : FFE.Alphabet)

-- uses: matrix_fp plan_fp chartComparison_fp Seeds.path_fp order_fp readJet_fp readJet_spec
theorem matA_fp (hn : UnaryFn n) (hs : UnaryFn (fun w => 128 ^ n w)) (hm : UnaryFn m) :
    (fun w => fieldMatrixBits e (matA s (n w) (m w))) ∈ FP := by
  obtain ⟨hM,hT,hD,hL,hC⟩ := plan_fp hs hm
  apply matrix_fp e hL hC (fun _ => Nat.succ_pos _) (by
    intro w
    unfold count colCount
    positivity) (fun w => matA s (n w) (m w))
  intro q i j hq hi hj
  let N (w : Word) := n (q w)
  let R (w : Word) := m (q w)
  let a (w : Word) := s.path (rowZero (N w))
  let c (w : Word) := perm (N w) (R w) (j w)
  obtain ⟨hb,hd,hdig⟩ := order_fp (b := fun w => planD (N w) (planT (N w)*R w))
    (hn.comp hq) (hs.comp hq) (hD.comp hq) (u := j) hj
  have ha := s.path_fp e (hn.comp hq).lift (hs.comp hq).lift
    (u := fun z => rowZero (N (pairFst z))) (UnaryFn.const 0) UnaryFn.index
  have hjet := chartComparison_fp (n := N) (a := a) (j := c)
    (d := fun w => planD (N w) (R w)) (b := fun w => planD (N w) (planT (N w)*R w))
    (hL.comp hq) (hn.comp hq) (hs.comp hq) ha (hM.comp hq) (hT.comp hq) hb hd hdig
  have h := readJet_fp e hjet hi
  unfold FFE.ScalarFP at h ⊢
  apply h.of_eq
  intro w
  exact congrArg (fun v => (e v).val) (readJet_spec e _ _ (i w).val (i w).isLt)

-- uses: matrix_fp plan_fp outputColumn_fp Seeds.path_fp order_fp
theorem matB_fp (hn : UnaryFn n) (hs : UnaryFn (fun w => 128 ^ n w)) (hm : UnaryFn m) :
    (fun w => fieldMatrixBits e (matB s (n w) (m w))) ∈ FP := by
  obtain ⟨hM,_,hD,_,hC⟩ := plan_fp hs hm
  have hr : UnaryFn (fun w => towerLength (n w)) := (UnaryFn.const 16256).mul hs
  apply matrix_fp e hr hC (by intro w; unfold towerLength; positivity) (by
    intro w
    unfold count colCount
    positivity) (fun w => matB s (n w) (m w))
  intro q i j hq hi hj
  let N (w : Word) := n (q w)
  let R (w : Word) := m (q w)
  let a (w : Word) := s.path (i w)
  let c (w : Word) := perm (N w) (R w) (j w)
  obtain ⟨hb,hd,hdig⟩ := order_fp (b := fun w => planD (N w) (planT (N w)*R w))
    (hn.comp hq) (hs.comp hq) (hD.comp hq) (u := j) hj
  have ha := s.path_fp e (hn.comp hq).lift (hs.comp hq).lift
    (u := fun z => i (pairFst z)) hi.lift UnaryFn.index
  exact outputColumn_fp (n := N) (a := a) (j := c)
    (d := fun w => planD (N w) (R w)) (b := fun w => planD (N w) (planT (N w)*R w))
    (hn.comp hq) ha (hM.comp hq) hb hd hdig

-- uses: matA_fp matB_fp plan_fp FFE.answer_fp FFE.answer_input frame_fp
theorem basis_fp (hn : UnaryFn n) (hs : UnaryFn (fun w => 128 ^ n w)) (hm : UnaryFn m) :
    (fun w => basisBits e (basis s (n w) (m w))) ∈ FP := by
  have run {a b c : Word → ℕ} (ha : UnaryFn a) (hb : UnaryFn b) (hc : UnaryFn c)
      (A : (w : Word) → Matrix (Fin (b w)) (Fin (a w)) CodeField)
      (B : (w : Word) → Matrix (Fin (c w)) (Fin (a w)) CodeField)
      (hA : (fun w => fieldMatrixBits e (A w)) ∈ FP)
      (hB : (fun w => fieldMatrixBits e (B w)) ∈ FP) :
      (fun w => basisBits e (FFE.outputRows (A w) (B w))) ∈ FP := by
    have h : (fun w => eliminationBits e (A w) (B w)) ∈ FP :=
      Cobham.appendFn_mem_FP (frame_fp ha.mem_FP)
        (Cobham.appendFn_mem_FP (frame_fp hb.mem_FP)
          (Cobham.appendFn_mem_FP (frame_fp hc.mem_FP)
            (Cobham.appendFn_mem_FP (frame_fp hA)
              (Cobham.appendFn_mem_FP (frame_fp hB) (constFn_mem_FP [])))))
    have transfer {f g h : Word → Word} (hf : f ∈ FP) (hg : g ∈ FP)
        (he : ∀ w, g (f w) = h w) : h ∈ FP :=
      mem_FP_of_eq (mem_FP_comp hf hg) he
    exact transfer h (FFE.answer_fp e) (h := fun w => basisBits e (FFE.outputRows (A w) (B w)))
      (fun w => FFE.answer_input e (A w) (B w))
  obtain ⟨_,_,_,hL,hC⟩ := plan_fp hs hm
  have hr : UnaryFn (fun w => towerLength (n w)) := (UnaryFn.const 16256).mul hs
  exact run hC hL hr (fun w => matA s (n w) (m w)) (fun w => matB s (n w) (m w))
    (matA_fp s e hn hs hm) (matB_fp s e hn hs hm)

-- uses: FFE.independent FFE.span_output
theorem basis_rows (n m : ℕ) : Rows (s.points n) m (basis s n m) := by
  exact ⟨count n m, perm n m, FFE.independent _ _, FFE.span_output _ _⟩

def generated (s : Seeds) (n : ℕ) : CodePair :=
  ⟨towerLength n, _, _, basis s n (towerLength n / 12), basis s n (towerLength n / 4)⟩

set_option maxHeartbeats 500000 in
-- uses: basis_fp frame_fp fieldAt_fp fieldAt_pack Seeds.oneToOne Seeds.valid basis_rows
theorem towerProgram (s : Seeds) (e : FFE.Alphabet) {j : Word → ℕ} (hj : UnaryFn j) (hs : UnaryFn (fun w => 128 ^ j w)) :
    ∃ F : Word → Word, F ∈ FP ∧ ∀ w, ∃ p : CodePair, p.r = towerLength (j w) ∧
      Computed (j w) p ∧ F w = codeBits e p := by
  have glue (p : Word → CodePair) (hr : UnaryFn (fun w => (p w).r))
      (hu : (fun w => basisBits e (p w).left) ∈ FP)
      (hv : (fun w => basisBits e (p w).right) ∈ FP) :
      (fun w => codeBits e (p w)) ∈ FP := by
    let out (r : ℕ) (a b : Word) :=
      pack [natBits r, fieldAt a 0, fieldAt b 0, fieldAt a 1, fieldAt b 1]
    have h : (fun w => out (p w).r (basisBits e (p w).left) (basisBits e (p w).right)) ∈ FP :=
      Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP hr))
        (Cobham.appendFn_mem_FP (frame_fp (fieldAt_fp hu (UnaryFn.const 0)))
          (Cobham.appendFn_mem_FP (frame_fp (fieldAt_fp hv (UnaryFn.const 0)))
            (Cobham.appendFn_mem_FP (frame_fp (fieldAt_fp hu (UnaryFn.const 1)))
              (Cobham.appendFn_mem_FP (frame_fp (fieldAt_fp hv (UnaryFn.const 1)))
                (constFn_mem_FP [])))))
    apply mem_FP_of_eq h
    intro w
    unfold out basisBits
    rw [fieldAt_pack _ 0 (by simp), fieldAt_pack _ 0 (by simp),
      fieldAt_pack _ 1 (by simp), fieldAt_pack _ 1 (by simp)]
    rfl
  have hr : UnaryFn (fun w => towerLength (j w)) := (UnaryFn.const 16256).mul hs
  refine ⟨_, glue (fun w => generated s (j w)) hr
    (basis_fp s e hj hs (hr.div (UnaryFn.const 12)))
    (basis_fp s e hj hs (hr.div (UnaryFn.const 4))), ?_⟩
  intro w
  refine ⟨generated s (j w),rfl,?_,rfl⟩
  exact ⟨s.points (j w), _, _, _, _, s.oneToOne _, fun _ => s.valid _,
    basis_rows s _ _, basis_rows s _ _,rfl⟩

end SantaClaus.Tower
