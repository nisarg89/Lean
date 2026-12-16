import Algorithms.SC.SeriesFP
import Algorithms.SC.TowerColumns

/-! Computation of the splitting-place series and of both column blocks. -/
noncomputable section
namespace SantaClaus
open Complexity
open scoped Classical

variable {e : FFE.Alphabet} {L : Word → ℕ}

-- uses: jetBits_length readJet_spec jetBits_congr
theorem JetFP.indexed {v : Word → ℕ → Series} (hl : UnaryFn L)
    (h0 : JetFP e L (fun z => v z 0)) {t : Word → ℕ} (ht : UnaryFn t)
    (F : Word → ℕ → Series → Series)
    (hf : JetFP e (fun z => L (pairFst (pairFst z)))
      (fun z => F (pairFst (pairFst z)) (pairSnd (pairFst z)).length (readJet e (pairSnd z))))
    (hc : ∀ w i a b, JetEq (L w) a b → JetEq (L w) (F w i a) (F w i b))
    (hs : ∀ w i, i < t w → v w (i+1) = F w i (v w i)) :
    JetFP e L (fun w => v w (t w)) := by
  let enc (w : Word) (i : ℕ) :=
    pair (pair w (List.replicate i true)) (jetBits e (L w) (v w i))
  let start (w : Word) := enc w 0
  let step (z : Word) :=
    let w := pairFst (pairFst z)
    let i := (pairSnd (pairFst z)).length
    pair (pair w (List.replicate (i+1) true))
      (jetBits e (L w) (F w i (readJet e (pairSnd z))))
  have hp := Cobham.fstBlock_mem_FP
  have hb : start ∈ FP := mem_FP_pair (mem_FP_pair id_mem_FP (constFn_mem_FP [])) h0
  have hs' : step ∈ FP := mem_FP_pair (mem_FP_pair (mem_FP_comp hp hp)
    (UnaryFn.index.lift.add (UnaryFn.const 1)).mem_FP) hf
  have sim (w : Word) (k : ℕ) (hk : k ≤ t w) : step^[k] (start w) = enc w k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      simp only [step, enc, pairFst_pair, pairSnd_pair, List.length_replicate,
        hs w k (by omega)]
      exact congrArg (pair _) (jetBits_congr (hc _ _ _ _ (readJet_spec e _ _)))
  have hpair := UnaryFn.length (mem_FP_pair id_mem_FP ht.mem_FP)
  have width := (((UnaryFn.const 2).mul hpair).add (UnaryFn.const 2)).add
    (hl.mul (UnaryFn.const 29))
  have short (z : Word) (i : ℕ) (hi : i ≤ (List.replicate (t z) true).length) :
      (step^[i] (start z)).length ≤ (List.replicate
        (2*(pair z (List.replicate (t z) true)).length+2+L z*29) true).length := by
    rw [List.length_replicate] at hi
    rw [sim z i hi]
    simp only [enc, pair_length, List.length_replicate]
    have := jetBits_length e (L z) (v z i)
    omega
  have it := iterate_mem_FP hs' hb ht.mem_FP width.mem_FP short
  apply mem_FP_of_eq (mem_FP_comp it Cobham.sndBlock_mem_FP)
  intro w
  rw [Function.comp_apply, List.length_replicate, sim _ _ le_rfl]
  exact pairSnd_pair _ _

-- uses: JetFP.indexed JetFP.mul JetFP.one JetFP.read JetFP.comp JetEq.mul
theorem JetFP.prod (hl : UnaryFn L) {n : Word → ℕ} (hn : UnaryFn n)
    {f : Word → ℕ → Series}
    (hf : JetFP e (fun z => L (pairFst z)) (fun z => f (pairFst z) (pairSnd z).length)) :
    JetFP e L (fun w => ∏ i ∈ Finset.range (n w), f w i) := by
  let v (w : Word) (j : ℕ) := ∏ i ∈ Finset.range j, f w i
  have h0 : JetFP e L (fun w => v w 0) := by simpa [v] using JetFP.one e hl
  apply JetFP.indexed (v := v) hl h0 hn (fun w i x => x * f w i)
  · exact JetFP.mul hl.lift.lift (JetFP.read e hl.lift.lift Cobham.sndBlock_mem_FP)
      (hf.comp Cobham.fstBlock_mem_FP)
  · intro w i a b h
    exact h.mul (show JetEq (L w) (f w i) (f w i) from fun _ _ => rfl)
  · intro w i _
    exact Finset.prod_range_succ (f w) i

-- uses:
theorem FFE.ScalarFP.lookup {a : Word → ℕ → CodeField}
    (ha : FFE.ScalarFP e (fun z => a (pairFst z) (pairSnd z).length))
    {q : Word → Word} {j : Word → ℕ} (hq : q ∈ FP) (hj : UnaryFn j) :
    FFE.ScalarFP e (fun z => a (q z) (j z)) := by
  unfold FFE.ScalarFP at ha ⊢
  apply (ha.comp (mem_FP_pair hq hj.mem_FP)).of_eq
  intro z
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

-- uses:
theorem JetFP.branch {p q : Word → Series} {P : Word → Prop} [DecidablePred P]
    (h : FPPred P) (hp : JetFP e L p) (hq : JetFP e L q) :
    JetFP e L (fun z => if P z then p z else q z) := by
  apply mem_FP_of_eq (h.ite_mem_FP hp hq)
  intro w
  by_cases hw : P w <;> simp [hw]

namespace Tower

-- uses: JetEq.pow JetEq.add JetEq.mul JetEq.inv JetEq.rootSteps
theorem nextSeries_eq {x y : Series} {l : ℕ} (h : JetEq l x y) (b : CodeField) (k : ℕ) :
    JetEq l (nextSeries x b k) (nextSeries y b k) := by
  have h₁ : JetEq l 1 1 := fun _ _ => rfl
  have h₂ := (h.pow 128).mul (((h.pow 127).add h₁).inv)
  exact h₂.rootSteps (show JetEq l (PowerSeries.C b) (PowerSeries.C b) from fun _ _ => rfl) 128 k

-- uses: JetFP.mul JetFP.add JetFP.pow JetFP.inv JetFP.one JetFP.C JetFP.rootSteps
theorem nextSeries_fp (hl : UnaryFn L) {p : Word → Series} (hp : JetFP e L p)
    {b : Word → CodeField} (hb : FFE.ScalarFP e b) {k : Word → ℕ} (hk : UnaryFn k) :
    JetFP e L (fun w => nextSeries (p w) (b w) (k w)) := by
  have den := JetFP.add hl (JetFP.pow hl hp (UnaryFn.const 127)) (JetFP.one e hl)
  have rhs := JetFP.mul hl (JetFP.pow hl hp (UnaryFn.const 128)) (JetFP.inv hl den)
  exact JetFP.rootSteps hl rhs (JetFP.C hl hb) 128 hk

variable {n : Word → ℕ} {a : Word → ℕ → CodeField}

-- uses: nextSeries_eq nextSeries_fp chartZero chartSucc JetFP.indexed JetFP.read
-- uses: JetFP.add JetFP.C JetFP.X FFE.ScalarFP.lookup
theorem chart_fp (hl : UnaryFn L) (hsize : UnaryFn (fun w => 128 ^ n w))
    (ha : FFE.ScalarFP e (fun z => a (pairFst z) (pairSnd z).length))
    {i : (w : Word) → Fin (n w + 1)} (hi : UnaryFn (fun z => (i z).val)) :
    JetFP e L (fun w => chart (fun j : Fin (n w + 1) => a w j.val) (L w) (i w)) := by
  let t (w : Word) := (i w).val
  let v (w : Word) (k : ℕ) :=
    if hk : k < n w + 1 then chart (fun j : Fin (n w+1) => a w j.val) (L w) ⟨k,hk⟩ else 0
  let F (w : Word) (k : ℕ) (x : Series) := nextSeries x (a w (k+1)) (L w * 128 ^ n w)
  have h0 : JetFP e L (fun w => v w 0) := by
    have hb := FFE.ScalarFP.lookup (a := a) ha id_mem_FP (UnaryFn.const 0)
    apply mem_FP_of_eq (JetFP.add hl (JetFP.C hl hb) (JetFP.X e hl))
    intro w
    simp only [v, Nat.zero_lt_succ, ↓reduceDIte]
    rfl
  have step : JetFP e (fun z => L (pairFst (pairFst z)))
      (fun z => F (pairFst (pairFst z)) (pairSnd (pairFst z)).length (readJet e (pairSnd z))) :=
    nextSeries_fp hl.lift.lift (JetFP.read e hl.lift.lift Cobham.sndBlock_mem_FP)
      (FFE.ScalarFP.lookup (a := a) ha (mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP)
        (UnaryFn.index.lift.add (UnaryFn.const 1))) (hl.mul hsize).lift.lift
  have hs (w : Word) (k : ℕ) (hk : k < t w) : v w (k+1) = F w k (v w k) := by
    have hl' : k < n w := lt_of_lt_of_le hk (Nat.le_of_lt_succ (i w).isLt)
    simp only [v, dite_eq_left (Nat.lt_succ_of_lt hl'), dite_eq_left (Nat.succ_lt_succ hl')]
    exact chartSucc (fun j : Fin (n w+1) => a w j.val) (L w) ⟨k,hl'⟩
  have all := JetFP.indexed (v := v) (t := t) hl h0 hi F step
    (fun _ _ _ _ h => nextSeries_eq h _ _) hs
  apply mem_FP_of_eq all
  intro w
  simp only [t, v, (i w).isLt, ↓reduceDIte, Fin.eta]

section

variable {n d b : ℕ}

def firstBlock : Columns n d b → Prop
  | .inl _ => True
  | .inr _ => False

def columnDegree : Columns n d b → ℕ
  | .inl j => j.1.val
  | .inr j => j.1.val

def columnDigit (j : Columns n d b) (i : ℕ) : ℕ :=
  if h : i < n then
    match j with
    | .inl a => (a.2 ⟨i,h⟩).val
    | .inr a => (a.2 ⟨i,h⟩).val
  else 0

def columnMono {R : Type} [CommRing R] (x : Fin (n+1) → R) : Columns n d b → R
  | .inl j => mono x j
  | .inr j => mono x j

end

variable {d b : Word → ℕ} {j : (w : Word) → Columns (n w) (d w) (b w)}
variable {x : (w : Word) → Fin (n w + 1) → Series}

def coord (x : (w : Word) → Fin (n w + 1) → Series) (w : Word) (i : ℕ) :=
  x w ⟨min i (n w), Nat.lt_succ_of_le (min_le_right _ _)⟩

-- uses: JetFP.prod JetFP.pow JetFP.mul
theorem columnMono_fp (hl : UnaryFn L) (hn : UnaryFn n)
    (hx : JetFP e L (fun w => x w 0))
    (hx' : JetFP e (fun z => L (pairFst z))
      (fun z => coord x (pairFst z) ((pairSnd z).length + 1)))
    (hd : UnaryFn (fun z => columnDegree (j z)))
    (hi : UnaryFn (fun z => columnDigit (j (pairFst z)) (pairSnd z).length)) :
    JetFP e L (fun w => columnMono (x w) (j w)) := by
  let f (w : Word) (i : ℕ) := coord x w (i+1) ^ columnDigit (j w) i
  have prod := JetFP.prod (f := f) hl hn (JetFP.pow hl.lift hx' hi)
  apply mem_FP_of_eq (JetFP.mul hl (JetFP.pow hl hx hd) prod)
  intro w
  apply congrArg (jetBits e (L w))
  dsimp only
  rw [← Fin.prod_univ_eq_prod_range]
  have hcoord (i : Fin (n w)) : coord x w (i.val + 1) = x w i.succ := by
    unfold coord
    exact congrArg (x w) (Fin.ext (min_eq_left (show i.val+1 ≤ n w from i.isLt)))
  unfold f
  simp only [hcoord]
  cases j w <;> simp [columnDegree, columnMono, mono, columnDigit]

-- uses: JetFP.add JetFP.pow
theorem denominator_fp (hl : UnaryFn L) (hx : JetFP e L (fun w => x w 0))
    {M : Word → ℕ} (hm : UnaryFn M) :
    JetFP e L (fun w => denominator (M w) (x w)) := by
  exact JetFP.pow hl (JetFP.add hl (JetFP.pow hl hx (UnaryFn.const 128)) hx) hm

-- uses: mapMono
theorem columnMono_C {n d b : ℕ} (x : Fin (n+1) → CodeField) (j : Columns n d b) :
    columnMono (fun i => PowerSeries.C (x i)) j = PowerSeries.C (columnMono x j) := by
  cases j <;> simp only [columnMono, mapMono]

-- uses: readJet_fp readJet_spec
theorem constant_fp {p : Word → Series} (hp : JetFP e (fun _ => 1) p) :
    FFE.ScalarFP e (fun z => PowerSeries.constantCoeff (p z)) := by
  have h := readJet_fp e hp (UnaryFn.const 0)
  unfold FFE.ScalarFP at h ⊢
  apply h.of_eq
  intro z
  dsimp only
  rw [readJet_spec e 1 (p z) 0 (by decide), PowerSeries.coeff_zero_eq_constantCoeff_apply]

set_option maxHeartbeats 800000 in
-- uses: denominator_fp columnMono_fp FFE.ScalarFP.lookup JetFP.branch JetFP.mul JetFP.neg JetFP.pow chart_fp
theorem chartComparison_fp (hl : UnaryFn L) (hn : UnaryFn n)
    (hsize : UnaryFn (fun w => 128 ^ n w))
    (ha : FFE.ScalarFP e (fun z => a (pairFst z) (pairSnd z).length))
    {M T : Word → ℕ} (hm : UnaryFn M) (ht : UnaryFn T)
    (hb : FPPred (fun w => firstBlock (j w)))
    (hd : UnaryFn (fun z => columnDegree (j z)))
    (hi : UnaryFn (fun z => columnDigit (j (pairFst z)) (pairSnd z).length)) :
    JetFP e L (fun w => comparison (M w) (T w)
      (chart (fun i : Fin (n w+1) => a w i.val) (L w)) (j w)) := by
  let X (w : Word) := chart (fun i : Fin (n w+1) => a w i.val) (L w)
  have hx : JetFP e L (fun w => X w 0) :=
    chart_fp (n := n) (a := a) (i := fun _ => 0) hl hsize ha (UnaryFn.const 0)
  have hs := (UnaryFn.index.add (UnaryFn.const 1)).min hn.lift
  have hx' : JetFP e (fun z => L (pairFst z))
      (fun z => coord X (pairFst z) ((pairSnd z).length + 1)) := by
    apply chart_fp (n := fun z => n (pairFst z)) (a := fun z => a (pairFst z))
      (i := fun z => ⟨min ((pairSnd z).length + 1) (n (pairFst z)), Nat.lt_succ_of_le
        (min_le_right _ _)⟩) hl.lift hsize.lift _ hs
    exact FFE.ScalarFP.lookup (a := a) ha
      (mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP) UnaryFn.index
  have den := denominator_fp (x := X) hl hx hm
  have row := columnMono_fp (x := X) (j := j) hl hn hx hx' hd hi
  have term := JetFP.mul hl den row
  have exp := (UnaryFn.const 2).mul (ht.sub (UnaryFn.const 1))
  have left := JetFP.pow hl term ht
  have right := JetFP.neg hl (JetFP.mul hl (JetFP.pow hl den exp) term)
  apply mem_FP_of_eq (JetFP.branch hb left right)
  intro w
  apply congrArg (jetBits e (L w))
  dsimp only [X]
  cases j w <;> simp only [firstBlock, ↓reduceIte, columnMono, comparison]

set_option maxHeartbeats 800000 in
-- uses: columnMono_fp denominator_fp columnMono_C constant_fp mapDenominator JetFP.C
-- uses: FFE.ScalarFP.ite FFE.ScalarFP.lookup FFE.ScalarFP.binary FFE.ScalarFP.const
theorem outputColumn_fp (hn : UnaryFn n)
    (ha : FFE.ScalarFP e (fun z => a (pairFst z) (pairSnd z).length))
    {M : Word → ℕ} (hm : UnaryFn M)
    (hb : FPPred (fun w => firstBlock (j w)))
    (hd : UnaryFn (fun z => columnDegree (j z)))
    (hi : UnaryFn (fun z => columnDigit (j (pairFst z)) (pairSnd z).length)) :
    FFE.ScalarFP e (fun w => outputColumn (M w) (fun i : Fin (n w+1) => a w i.val) (j w)) := by
  let X (w : Word) (i : Fin (n w+1)) := PowerSeries.C (a w i.val)
  have hl := UnaryFn.const 1
  have hx : JetFP e (fun _ => 1) (fun w => X w 0) :=
    JetFP.C hl (FFE.ScalarFP.lookup (a := a) ha id_mem_FP (UnaryFn.const 0))
  have hx' : JetFP e (fun _ => 1)
      (fun z => coord X (pairFst z) ((pairSnd z).length+1)) :=
    JetFP.C hl (FFE.ScalarFP.lookup (a := a) ha Cobham.fstBlock_mem_FP
      ((UnaryFn.index.add (UnaryFn.const 1)).min hn.lift))
  have den := constant_fp (denominator_fp (x := X) hl hx hm)
  have row := constant_fp (columnMono_fp (x := X) (j := j) hl hn hx hx' hd hi)
  have out := FFE.ScalarFP.ite hb (FFE.ScalarFP.binary (·/·) row den)
    (FFE.ScalarFP.const e 0)
  unfold FFE.ScalarFP at out ⊢
  apply out.of_eq
  intro w
  dsimp only [X]
  let y (i : Fin (n w+1)) := a w i.val
  rw [columnMono_C y (j w), ← mapDenominator PowerSeries.C (M w) y,
    PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C]
  cases j w <;> simp only [firstBlock, ↓reduceIte, columnMono, outputColumn, y]

end Tower
end SantaClaus
