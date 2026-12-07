import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.VerifierLP
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicValuationRowsFP
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.ParetoImprovementWords
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicInputValidationProvider
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedNativeInput
import ArithmeticPrograms.Rational.RationalWordOrderFP
import ArithmeticPrograms.WordPrograms.UniformPolynomial
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.CurrentHistogramArithmeticFP
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.NormalizedSourceFromExistingInputAgreement
import Complexitylib.Classes.FNP.Defs
import Complexitylib.Classes.P.DecisionFn
import Complexitylib.Tactic.PolyTime

/-! A finite polynomial verifier for the exact balanced divisible relation. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.DivisibleMembership

open Complexity Complexity.Tactic.PolyTime FairDivision.Optimization
open BoundedLaxFieldsFP RationalWordOpsFP
open Lax109476.RationalEncoding Lax109476Proofs.WordDecoding
open Lax109476.LinearProgram FairDivision.FE.MixedManna.Interval

namespace Verifier

abbrev quantity := Interval.SampleLPReply.qRows

def n (z : Word) : ℕ := SpernerPublicInputValidation.agents (pairFst z)
def m (z : Word) : ℕ := SpernerPublicInputValidation.items (pairFst z)

def quotaCell {α : Type} (n m r c : ℕ) (zero one : α) (neg : α → α) : α :=
  let nm := n * m
  let i := c / m
  let g := c % m
  if r < nm then if r = c then neg one else zero
  else if r < nm + m then if g = r - nm then one else zero
  else if r < nm + m + m then if g = r - (nm + m) then neg one else zero
  else if r < nm + m + m + n then if i = r - (nm + m + m) then one else zero
  else if i = r - (nm + m + m + n) then neg one else zero

def quotaBound {α : Type} (n m r : ℕ) (zero one fairShare : α) (neg : α → α) : α :=
  let nm := n * m
  if r < nm then zero
  else if r < nm + m then one
  else if r < nm + m + m then neg one
  else if r < nm + m + m + n then fairShare
  else neg fairShare

def matrixCell {α : Type} (n m r c : ℕ) (v : ℕ → ℕ → α) (zero one : α)
    (neg : α → α) (sub : α → α → α) : α :=
  let nm := n * m
  let q := quantity n m
  let fix := q + q
  let envy := fix + nm + nm
  let dominance := envy + n * n
  let benefit := dominance + n
  if r < q then
    if c < nm then quotaCell n m r c zero one neg else zero
  else if r < fix then
    if nm ≤ c ∧ c < nm + nm then quotaCell n m (r - q) (c - nm) zero one neg else zero
  else if r < fix + nm then if c = r - fix then one else zero
  else if r < envy then if c = r - (fix + nm) then neg one else zero
  else if r < dominance then
    if c < nm then
      let i := (r - envy) / n
      let j := (r - envy) % n
      let g := c % m
      sub (if c / m = j then v i g else zero) (if c / m = i then v i g else zero)
    else zero
  else if r < benefit then
    let i := r - dominance
    if c < nm then if c / m = i then v i (c % m) else zero
    else if c < nm + nm then
      if (c - nm) / m = i then neg (v i ((c - nm) % m)) else zero
    else zero
  else if c < nm then v (c / m) (c % m)
  else if c < nm + nm then neg (v ((c - nm) / m) ((c - nm) % m))
  else one

def boundsCell {α : Type} (n m r : ℕ) (x : ℕ → ℕ → α) (zero one fairShare : α)
    (neg : α → α) : α :=
  let nm := n * m
  let q := quantity n m
  let fix := q + q
  if r < q then quotaBound n m r zero one fairShare neg
  else if r < fix then quotaBound n m (r - q) zero one fairShare neg
  else if r < fix + nm then x ((r - fix) / m) ((r - fix) % m)
  else if r < fix + nm + nm then
    neg (x ((r - (fix + nm)) / m) ((r - (fix + nm)) % m))
  else zero

noncomputable def valuationAt (input : Word) (m i g : ℕ) : Word :=
  RationalWordInputsFP.readAt (fun _ => 2 + 3 * (m * i + g))
    (fun _ => SpernerPublicValuationRowsFP.run input) []

/-- The rational quota field uses the existing bounded canonical quotient. -/
def share (z : Word) : Word :=
  field 0 ++ field (((m z : ℚ) / n z).num.natAbs) ++ field (((m z : ℚ) / n z).den)

def rowIndex (z : Word) := (pairSnd (pairFst z)).length
def colIndex (z : Word) := (pairSnd z).length

def rInput (z : Word) := pairFst (pairFst z)

noncomputable def coefficientWord (z : Word) : Word :=
  let u := rInput z
  matrixCell (n u) (m u) (rowIndex z) (colIndex z)
    (valuationAt (pairFst u) (m u)) (rat 0) (rat 1) (run .sub (rat 0)) (run .sub)

noncomputable def boundWord (z : Word) : Word :=
  let u := pairFst z
  boundsCell (n u) (m u) (colIndex z) (valuationAt (pairSnd u) (m u))
    (rat 0) (rat 1) (share u) (run .sub (rat 0))

def objectiveWord (z : Word) : Word :=
  let u := pairFst z
  if colIndex z = n u * m u + n u * m u then rat 1 else rat 0

noncomputable def lpWord : Word → Word :=
  UniformLaxProgramFP.table (fun z => VerifierLP.rows (n z) (m z))
    (fun z => VerifierLP.cols (n z) (m z)) coefficientWord boundWord objectiveWord

private theorem valuationAt_on_table {a b : ℕ} (ha : 0 < a) (v : Fin a → Fin b → ℚ)
    (i : Fin a) (g : Fin b) :
    valuationAt (rationalInstanceBits v) b i.val g.val = rat (v i g) := by
  let I : SpernerPublicAllocationRelation.Instance := ⟨a, b, ha, v⟩
  have hInput : SpernerPublicValuationRowsFP.run (rationalInstanceBits v) = block ([a, b] ++ encodeRows v) :=
    SpernerPublicValuationRowsFP.run_on_source I
  apply RationalWordInputsFP.readAt_agrees [] ([a, b] ++ encodeRows v) _ (2 + 3 * (b * i.val + g.val)) hInput rfl
  · have hi := (finProdFinEquiv (i, g)).isLt
    change g.val + b * i.val < a * b at hi
    simp only [List.length_append, List.length_cons, List.length_nil, encodeRows_length, Nat.mul_assoc]
    omega
  · have h := FixedBlockWordSlices.rows_slice v i g
    simpa only [List.cons_append, List.nil_append, Nat.add_comm 2, Nat.add_assoc,
      Nat.add_left_comm, List.drop_succ_cons] using h

private theorem share_eq (z : Word) : share z = rat ((m z : ℚ) / n z) := by
  have hn := FEBlueprint.CurrentExactHardness.HistogramArithmetic.quotient_num (m z) (n z)
  have hSign : ¬ ((m z : ℚ) / n z).num < 0 := by rw [hn]; exact not_lt_of_ge (Int.natCast_nonneg _)
  simp only [share, rat, encodeRational, hSign, ite_false, field, block,
    BooleanWordCodecsTM2.encodeSymbols, Lax759944.BinaryWordEncoding.encode,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append, List.append_assoc]

private def quotaPosition {n m : ℕ} : QuotaRow n m → ℕ
  | .inl (i, g) => g.val + m * i.val
  | .inr (.inl (.inl g)) => n * m + g.val
  | .inr (.inl (.inr g)) => n * m + (m + g.val)
  | .inr (.inr (.inl i)) => n * m + (m + m + i.val)
  | .inr (.inr (.inr i)) => n * m + (m + m + (n + i.val))

private def rowPosition {n m : ℕ} : VerifierLP.Row n m → ℕ
  | .inl r => quotaPosition r
  | .inr (.inl r) => quantity n m + quotaPosition r
  | .inr (.inr (.inl (i, g))) => quantity n m + (quantity n m + (g.val + m * i.val))
  | .inr (.inr (.inr (.inl (i, g)))) => quantity n m + (quantity n m + (n * m + (g.val + m * i.val)))
  | .inr (.inr (.inr (.inr (.inl (i, j))))) =>
      quantity n m + (quantity n m + (n * m + (n * m + (j.val + n * i.val))))
  | .inr (.inr (.inr (.inr (.inr (.inl i))))) =>
      quantity n m + (quantity n m + (n * m + (n * m + (n * n + i.val))))
  | .inr (.inr (.inr (.inr (.inr (.inr k))))) =>
      quantity n m + (quantity n m + (n * m + (n * m + (n * n + (n + k.val)))))

private def colPosition {n m : ℕ} : VerifierLP.Col n m → ℕ
  | .inl (i, g) => g.val + m * i.val
  | .inr (.inl (i, g)) => n * m + (g.val + m * i.val)
  | .inr (.inr k) => n * m + (n * m + k.val)

private theorem quotaPosition_eq {n m : ℕ} (r : QuotaRow n m) :
    (Interval.SampleLPReply.qCode n m r).val = quotaPosition r := by
  rcases r with ⟨i, g⟩ | ((g | g) | (i | i)) <;> rfl

private theorem rowPosition_eq {n m : ℕ} (r : VerifierLP.Row n m) :
    (VerifierLP.rowCode n m r).val = rowPosition r := by
  rcases r with r | r | ⟨i, g⟩ | ⟨i, g⟩ | ⟨i, j⟩ | i | k
  · exact quotaPosition_eq r
  · exact congrArg (quantity n m + ·) (quotaPosition_eq r)
  all_goals rfl

private theorem colPosition_eq {n m : ℕ} (c : VerifierLP.Col n m) :
    (VerifierLP.colCode n m c).val = colPosition c := by
  rcases c with ⟨i, g⟩ | ⟨i, g⟩ | k <;> rfl

private theorem coordinate_lt {n m : ℕ} (i : Fin n) (g : Fin m) : g.val + m * i.val < n * m :=
  (finProdFinEquiv (i, g)).isLt

private theorem coordinate_div {n m : ℕ} (i : Fin n) (g : Fin m) : (g.val + m * i.val) / m = i.val := by
  have hm : 0 < m := Nat.zero_lt_of_lt g.isLt
  rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt g.isLt, Nat.zero_add]

private theorem coordinate_mod {n m : ℕ} (i : Fin n) (g : Fin m) : (g.val + m * i.val) % m = g.val := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt g.isLt]

private theorem coordinate_inj {n m : ℕ} (i j : Fin n) (g h : Fin m) :
    g.val + m * i.val = h.val + m * j.val ↔ i = j ∧ g = h := by
  change (finProdFinEquiv (i, g)).val = (finProdFinEquiv (j, h)).val ↔ _
  rw [Fin.val_eq_val, Equiv.apply_eq_iff_eq, Prod.mk.injEq]

private theorem quotaPosition_lt {n m : ℕ} (r : QuotaRow n m) : quotaPosition r < quantity n m := by
  rw [← quotaPosition_eq]
  exact (Interval.SampleLPReply.qCode n m r).isLt

private theorem quotaCell_agrees {n m : ℕ} (r : QuotaRow n m) (i : Fin n) (g : Fin m) :
    quotaCell n m (quotaPosition r) (g.val + m * i.val) (rat 0) (rat 1) (run .sub (rat 0)) =
      rat (quotaCoeff r (i, g)) := by
  have sub2 (a b k : ℕ) : a + (b + k) - (a + b) = k := by omega
  have sub3 (a b c k : ℕ) : a + (b + c + k) - (a + b + c) = k := by omega
  have sub4 (a b c d k : ℕ) : a + (b + c + (d + k)) - (a + b + c + d) = k := by omega
  rcases r with ⟨j, h⟩ | ((h | h) | (j | j))
  all_goals try have ht := coordinate_lt j h
  all_goals
    simp (disch := omega) only [quotaCell, quotaPosition, coordinate_div, coordinate_mod,
      quotaCoeff, ite_true, ite_false, ite_eq_left, ite_eq_right, Nat.add_sub_cancel_left,
      sub2, sub3, sub4, Fin.val_eq_val, coordinate_inj, RationalWordOpsFP.run_rat, Op.eval,
      zero_sub, apply_ite rat]
  by_cases hi : i = j <;> by_cases hg : g = h <;> simp_all [eq_comm]

private theorem quotaBound_agrees {n m : ℕ} (r : QuotaRow n m) :
    quotaBound n m (quotaPosition r) (rat 0) (rat 1) (rat ((m : ℚ) / n)) (run .sub (rat 0)) =
      rat (quotaRhs ((m : ℚ) / n) ((m : ℚ) / n) r) := by
  rcases r with ⟨j, h⟩ | ((h | h) | (j | j))
  all_goals try have ht := coordinate_lt j h
  all_goals
    simp (disch := omega) only [quotaBound, quotaPosition, quotaRhs, ite_true, ite_false, if_pos, if_neg,
      RationalWordOpsFP.run_rat, Op.eval, zero_sub]

set_option maxHeartbeats 4000000 in
private theorem matrixCell_agrees {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (val : ℕ → ℕ → Word) (hval : ∀ i : Fin n, ∀ g : Fin m, val i.val g.val = rat (v i g))
    (r : VerifierLP.Row n m) (c : VerifierLP.Col n m) :
    matrixCell n m (rowPosition r) (colPosition c) val (rat 0) (rat 1)
      (run .sub (rat 0)) (run .sub) = rat (VerifierLP.coeff v r c) := by
  have sub2 (a b k : ℕ) : a + (b + k) - (a + b) = k := by omega
  have sub3 (a b c k : ℕ) : a + (b + (c + k)) - (a + b + c) = k := by omega
  have sub4 (a b c d k : ℕ) : a + (b + (c + (d + k))) - (a + b + c + d) = k := by omega
  have sub5 (a b c d e k : ℕ) : a + (b + (c + (d + (e + k)))) - (a + b + c + d + e) = k := by omega
  rcases r with qr | qr | ⟨i, g⟩ | ⟨i, g⟩ | ⟨i, j⟩ | i | k <;>
    rcases c with ⟨a, h⟩ | ⟨a, h⟩ | z
  all_goals try have hqr := quotaPosition_lt qr
  all_goals try have hrg := coordinate_lt i g
  all_goals try have hrj := coordinate_lt i j
  all_goals try have hch := coordinate_lt a h
  all_goals try have hk : k.val = 0 := by omega
  all_goals try have hz : z.val = 0 := by omega
  all_goals
    simp (disch := omega) only [matrixCell, rowPosition, colPosition, VerifierLP.coeff,
      quotaCell_agrees, if_pos, if_neg, ite_true, ite_false, Nat.add_sub_cancel_left,
      sub2, sub3, sub4, sub5, coordinate_div, coordinate_mod, coordinate_inj, Prod.mk.injEq,
      Fin.val_eq_val, hval, RationalWordOpsFP.run_rat, Op.eval, zero_sub, apply_ite rat]
  case inl.inr.inl =>
    let c := n * m + (h.val + m * a.val)
    change (if c < n * m then
      quotaCell n m (quotaPosition qr) c (rat 0) (rat 1) (run .sub (rat 0)) else rat 0) = rat 0
    have hout : ¬ (c < n * m) := by dsimp [c]; omega
    exact ite_eq_right hout
  case inl.inr.inr =>
    let c := n * m + (n * m + z.val)
    change (if c < n * m then
      quotaCell n m (quotaPosition qr) c (rat 0) (rat 1) (run .sub (rat 0)) else rat 0) = rat 0
    have hout : ¬ (c < n * m) := by dsimp [c]; omega
    exact ite_eq_right hout
  case inr.inr.inr.inr.inl.inl =>
    simp only [← apply_ite rat, RationalWordOpsFP.run_rat, Op.eval]

private theorem boundsCell_agrees {n m : ℕ} (x : Fin n → Fin m → ℚ)
    (val : ℕ → ℕ → Word) (hval : ∀ i : Fin n, ∀ g : Fin m, val i.val g.val = rat (x i g))
    (r : VerifierLP.Row n m) :
    boundsCell n m (rowPosition r) val (rat 0) (rat 1) (rat ((m : ℚ) / n)) (run .sub (rat 0)) =
      rat (VerifierLP.rhs x r) := by
  have sub2 (a b k : ℕ) : a + (b + k) - (a + b) = k := by omega
  have sub3 (a b c k : ℕ) : a + (b + (c + k)) - (a + b + c) = k := by omega
  rcases r with qr | qr | ⟨i, g⟩ | ⟨i, g⟩ | ⟨i, j⟩ | i | k
  all_goals try have hqr := quotaPosition_lt qr
  all_goals try have hrg := coordinate_lt i g
  all_goals
    simp (disch := omega) only [boundsCell, rowPosition, VerifierLP.rhs, quotaBound_agrees,
      if_pos, if_neg, ite_true, ite_false, Nat.add_sub_cancel_left, sub2, sub3,
      coordinate_div, coordinate_mod, hval, RationalWordOpsFP.run_rat, Op.eval, zero_sub]

/-- Exact physical word implementation of the typed LP. -/
theorem lpWord_agrees {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (v x : Fin a → Fin b → ℚ) :
    lpWord (pair (rationalInstanceBits v) (rationalInstanceBits x)) =
      UniformLaxProgramFP.chunk (encodeProgram (VerifierLP.program v x)) := by
  let z := pair (rationalInstanceBits v) (rationalInstanceBits x)
  obtain ⟨ha', hb'⟩ := FEBlueprint.NativeTableInputAgreement.agents_items_on_table ha hb v
  have hn : n z = a := by simpa only [n, z, pairFst_pair] using ha'
  have hm : m z = b := by simpa only [m, z, pairFst_pair] using hb'
  apply UniformLaxProgramFP.table_agrees _ _ _ _ _ z (VerifierLP.program v x)
  · rw [hn, hm]
  · rw [hn, hm]
  · intro j k
    obtain ⟨r, rfl⟩ := (VerifierLP.rowCode a b).surjective j
    obtain ⟨c, rfl⟩ := (VerifierLP.colCode a b).surjective k
    simp only [coefficientWord, rInput, rowIndex, colIndex, UniformLaxProgramFP.child,
      pairFst_pair, pairSnd_pair, List.length_replicate, hn, hm, VerifierLP.program,
      Equiv.symm_apply_apply, rowPosition_eq, colPosition_eq, z]
    exact matrixCell_agrees v _ (valuationAt_on_table ha v) r c
  · intro j
    obtain ⟨r, rfl⟩ := (VerifierLP.rowCode a b).surjective j
    simp only [boundWord, share_eq, colIndex, UniformLaxProgramFP.child, pairFst_pair, pairSnd_pair,
      List.length_replicate, hn, hm, VerifierLP.program, Equiv.symm_apply_apply, rowPosition_eq, z]
    exact boundsCell_agrees x _ (valuationAt_on_table ha x) r
  · intro j
    obtain ⟨c, rfl⟩ := (VerifierLP.colCode a b).surjective j
    simp only [objectiveWord, colIndex, UniformLaxProgramFP.child, pairFst_pair, pairSnd_pair,
      List.length_replicate, hn, hm, VerifierLP.program, Equiv.symm_apply_apply, colPosition_eq]
    rcases c with ⟨i, g⟩ | ⟨i, g⟩ | k
    · have h := coordinate_lt i g
      have hne : g.val + b * i.val ≠ a * b + a * b := by omega
      rw [colPosition, ite_eq_right hne]
      rfl
    · have h := coordinate_lt i g
      have hne : a * b + (g.val + b * i.val) ≠ a * b + a * b := by omega
      rw [colPosition, ite_eq_right hne]
      rfl
    · fin_cases k
      simpa [colPosition] using (show rat 1 = UniformLaxProgramFP.chunk (encodeRational 1) by rfl)

private theorem n_unary : UnaryFn n := SpernerPublicInputValidation.agents_unary.comp Cobham.fstBlock_mem_FP
private theorem m_unary : UnaryFn m := SpernerPublicInputValidation.items_unary.comp Cobham.fstBlock_mem_FP

private theorem quantity_unary {a b : Word → ℕ} (ha : UnaryFn a) (hb : UnaryFn b) :
    UnaryFn (fun z => quantity (a z) (b z)) :=
  (ha.mul hb).add ((hb.add hb).add (ha.add ha))

private theorem share_mem_FP : share ∈ FP := by
  open FEBlueprint.CurrentExactHardness.HistogramArithmetic in
  exact Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (constFn_mem_FP _) (field_fp (quotient_numAbs_unary m_unary n_unary)))
    (field_fp (quotient_den_unary m_unary n_unary))

private theorem valuationAt_mem_FP {input : Word → Word} {m i g : Word → ℕ}
    (h : input ∈ FP) (hm : UnaryFn m) (hi : UnaryFn i) (hg : UnaryFn g) :
    (fun z => valuationAt (input z) (m z) (i z) (g z)) ∈ FP :=
  RationalWordInputsFP.readAt_fp ((UnaryFn.const 2).add ((UnaryFn.const 3).mul ((hm.mul hi).add hg)))
    (mem_FP_comp h SpernerPublicValuationRowsFP.run_mem_FP)

private theorem quotaCell_mem_FP {a b r c : Word → ℕ}
    (ha : UnaryFn a) (hb : UnaryFn b) (hr : UnaryFn r) (hc : UnaryFn c) :
    (fun z => quotaCell (a z) (b z) (r z) (c z) (rat 0) (rat 1) (run .sub (rat 0))) ∈ FP := by
  let hab := ha.mul hb
  let h1 := hab.add hb
  let h2 := h1.add hb
  let h3 := h2.add ha
  let hg := hc.mod hb
  let hi := hc.div hb
  have zero := constFn_mem_FP (rat 0)
  have one := constFn_mem_FP (rat 1)
  have neg := run_mem_FP .sub zero one
  exact (FPPred.lt hr hab).ite_mem_FP ((FPPred.eq hr hc).ite_mem_FP neg zero)
    ((FPPred.lt hr h1).ite_mem_FP ((FPPred.eq hg (hr.sub hab)).ite_mem_FP one zero)
    ((FPPred.lt hr h2).ite_mem_FP ((FPPred.eq hg (hr.sub h1)).ite_mem_FP neg zero)
    ((FPPred.lt hr h3).ite_mem_FP ((FPPred.eq hi (hr.sub h2)).ite_mem_FP one zero)
      ((FPPred.eq hi (hr.sub h3)).ite_mem_FP neg zero))))

private theorem quotaBound_mem_FP {a b r : Word → ℕ} {q : Word → Word}
    (ha : UnaryFn a) (hb : UnaryFn b) (hr : UnaryFn r) (hq : q ∈ FP) :
    (fun z => quotaBound (a z) (b z) (r z) (rat 0) (rat 1) (q z) (run .sub (rat 0))) ∈ FP := by
  let hab := ha.mul hb
  let h1 := hab.add hb
  let h2 := h1.add hb
  let h3 := h2.add ha
  have zero := constFn_mem_FP (rat 0)
  have one := constFn_mem_FP (rat 1)
  exact (FPPred.lt hr hab).ite_mem_FP zero ((FPPred.lt hr h1).ite_mem_FP one
    ((FPPred.lt hr h2).ite_mem_FP (run_mem_FP .sub zero one)
      ((FPPred.lt hr h3).ite_mem_FP hq (run_mem_FP .sub zero hq))))

private theorem coefficientWord_mem_FP : coefficientWord ∈ FP := by
  have hU : rInput ∈ FP := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  have hv := mem_FP_comp hU Cobham.fstBlock_mem_FP
  have ha := n_unary.comp hU
  have hb := m_unary.comp hU
  have hr : UnaryFn rowIndex := UnaryFn.index.comp Cobham.fstBlock_mem_FP
  have hc : UnaryFn colIndex := UnaryFn.index
  have hab := ha.mul hb
  have hq := quantity_unary ha hb
  have hf := hq.add hq
  have hf1 := hf.add hab
  have he := hf1.add hab
  have hd := he.add (ha.mul ha)
  have hG := hd.add ha
  have lx := FPPred.lt hc hab
  have ly := FPPred.lt hc (hab.add hab)
  have ia := hc.div hb
  have ga := hc.mod hb
  have ib := (hc.sub hab).div hb
  have gb := (hc.sub hab).mod hb
  have ei := (hr.sub he).div ha
  have ej := (hr.sub he).mod ha
  have di := hr.sub hd
  have zero := constFn_mem_FP (rat 0)
  have one := constFn_mem_FP (rat 1)
  have negOne := run_mem_FP .sub zero one
  have cq1 := lx.ite_mem_FP (quotaCell_mem_FP ha hb hr hc) zero
  have cq2 := ((FPPred.le hab hc).and ly).ite_mem_FP
    (quotaCell_mem_FP ha hb (hr.sub hq) (hc.sub hab)) zero
  have cf1 := (FPPred.eq hc (hr.sub hf)).ite_mem_FP one zero
  have cf2 := (FPPred.eq hc (hr.sub hf1)).ite_mem_FP negOne zero
  have ev := valuationAt_mem_FP hv hb ei ga
  have cef := lx.ite_mem_FP (run_mem_FP .sub
    ((FPPred.eq ia ej).ite_mem_FP ev zero) ((FPPred.eq ia ei).ite_mem_FP ev zero)) zero
  have cd := lx.ite_mem_FP ((FPPred.eq ia di).ite_mem_FP (valuationAt_mem_FP hv hb di ga) zero)
    (ly.ite_mem_FP ((FPPred.eq ib di).ite_mem_FP
      (run_mem_FP .sub zero (valuationAt_mem_FP hv hb di gb)) zero) zero)
  have gain := lx.ite_mem_FP (valuationAt_mem_FP hv hb ia ga)
    (ly.ite_mem_FP (run_mem_FP .sub zero (valuationAt_mem_FP hv hb ib gb)) one)
  exact (FPPred.lt hr hq).ite_mem_FP cq1 ((FPPred.lt hr hf).ite_mem_FP cq2
    ((FPPred.lt hr hf1).ite_mem_FP cf1 ((FPPred.lt hr he).ite_mem_FP cf2
    ((FPPred.lt hr hd).ite_mem_FP cef ((FPPred.lt hr hG).ite_mem_FP cd gain)))))

private theorem boundWord_mem_FP : boundWord ∈ FP := by
  have hU := Cobham.fstBlock_mem_FP
  have hx := mem_FP_comp hU Cobham.sndBlock_mem_FP
  have ha := n_unary.comp hU
  have hb := m_unary.comp hU
  have hr : UnaryFn colIndex := UnaryFn.index
  have hab := ha.mul hb
  have hq := quantity_unary ha hb
  have hf := hq.add hq
  have hf1 := hf.add hab
  have hf2 := hf1.add hab
  have share := mem_FP_comp hU share_mem_FP
  have zero := constFn_mem_FP (rat 0)
  have bq1 := quotaBound_mem_FP ha hb hr share
  have bq2 := quotaBound_mem_FP ha hb (hr.sub hq) share
  have bf1 := valuationAt_mem_FP hx hb ((hr.sub hf).div hb) ((hr.sub hf).mod hb)
  have bf2 := run_mem_FP .sub zero
    (valuationAt_mem_FP hx hb ((hr.sub hf1).div hb) ((hr.sub hf1).mod hb))
  exact (FPPred.lt hr hq).ite_mem_FP bq1 ((FPPred.lt hr hf).ite_mem_FP bq2
    ((FPPred.lt hr hf1).ite_mem_FP bf1 ((FPPred.lt hr hf2).ite_mem_FP bf2 zero)))

private theorem objectiveWord_mem_FP : objectiveWord ∈ FP := by
  have hab := (n_unary.mul m_unary).comp Cobham.fstBlock_mem_FP
  exact (FPPred.eq UnaryFn.index (hab.add hab)).ite_mem_FP (constFn_mem_FP _) (constFn_mem_FP _)

theorem lpWord_mem_FP : lpWord ∈ FP := by
  have ha := n_unary
  have hb := m_unary
  have hab := ha.mul hb
  have hq := quantity_unary ha hb
  have unity := UnaryFn.const (1 : ℕ)
  exact UniformLaxProgramFP.table_fp
    (hq.add (hq.add (hab.add (hab.add ((ha.mul ha).add (ha.add unity))))))
    (hab.add (hab.add unity)) coefficientWord_mem_FP boundWord_mem_FP objectiveWord_mem_FP

noncomputable def solverReply (z : Word) := UniformLaxSolverFP.run (lpWord z)

def gainOffset (z : Word) : ℕ := 1 + 3 * (n z * m z + n z * m z)

noncomputable def acceptsLP (z : Word) : Prop :=
  readField 0 (solverReply z) = field 0 ∧
    RationalWordInputsFP.readAt gainOffset solverReply z = rat 0

private theorem acceptsLP_pred (hlp : lpWord ∈ FP) : FPPred acceptsLP := by
  have hReply : solverReply ∈ FP := mem_FP_comp hlp UniformLaxSolverFP.run_fp
  have hTag : (fun z => readField 0 (solverReply z)) ∈ FP := mem_FP_comp hReply
    (NaturalWordFrame.source_mem_FP [.emitWord (.cell 0)])
  have hab := n_unary.mul m_unary
  have hg : UnaryFn gainOffset := (UnaryFn.const 1).add ((UnaryFn.const 3).mul (hab.add hab))
  exact (FPWordPredicates.wordEq hTag (constFn_mem_FP (field 0))).and
    (FPWordPredicates.wordEq (RationalWordInputsFP.readAt_fp hg hReply) (constFn_mem_FP (rat 0)))

private theorem rat_eq_zero (q : ℚ) : rat q = rat 0 ↔ q = 0 := by
  constructor
  · intro h
    have hz := (RationalWordOrderFP.le_exact 0 0).2 le_rfl
    exact ((RationalWordOrderFP.le_exact q 0).1 (by rw [h]; exact hz)).antisymm
      ((RationalWordOrderFP.le_exact 0 q).1 (by rw [h]; exact hz))
  · rintro rfl
    rfl

private theorem acceptsLP_eq_of_word {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (v x : Fin a → Fin b → ℚ)
    (hWord : lpWord (pair (rationalInstanceBits v) (rationalInstanceBits x)) =
      UniformLaxProgramFP.chunk (encodeProgram (VerifierLP.program v x))) :
    acceptsLP (pair (rationalInstanceBits v) (rationalInstanceBits x)) ↔ VerifierLP.accepts v x := by
  let z := pair (rationalInstanceBits v) (rationalInstanceBits x)
  let P := VerifierLP.program v x
  have tag (xs : List ℕ) : readField 0 (block xs) = field (xs.getD 0 0) := by
    simpa [readField, block, field, NaturalWordFrame.output, NaturalWordFrame.Piece.output,
      NaturalWordFrame.Expr.eval] using NaturalWordFrame.source_on_words [.emitWord (.cell 0)] xs
        (by simp [NaturalWordFrame.Valid, NaturalWordFrame.Piece.Valid])
  obtain ⟨cert, hCert, _⟩ := Lax109476Proofs.RamUniformSolver.correct _ _ P
  have hReply : solverReply z = block (encodeCertificate cert) := by
    unfold solverReply
    rw [hWord]
    change UniformLaxSolverFP.run (block (encodeProgram P)) = _
    exact (UniformLaxSolverFP.run_exact (encodeProgram P)).trans (congrArg block hCert)
  change _ ↔ match FairDivision.Optimization.LaxCertificateDecoder.readCertificate
      (VerifierLP.rows a b) (VerifierLP.cols a b)
      (Lax109476Proofs.RamUniformSolver.solve (encodeProgram P)) with
    | some (.optimal p _) => VerifierLP.gain a b p = 0
    | _ => False
  rw [hCert, FairDivision.Optimization.LaxCertificateDecoder.readCertificate_encode]
  change acceptsLP z ↔ _
  cases cert with
  | infeasible q =>
    simp only [acceptsLP, hReply, tag, encodeCertificate, List.singleton_append, List.cons_append, List.getD_cons_zero,
      show field 1 ≠ field 0 from by decide, false_and]
  | unbounded q d =>
    simp only [acceptsLP, hReply, tag, encodeCertificate, List.singleton_append, List.cons_append, List.getD_cons_zero,
      show field 2 ≠ field 0 from by decide, false_and]
  | optimal p d =>
    let j := VerifierLP.colCode a b (.inr (.inr 0))
    let tape := [0] ++ encodeVector p ++ encodeVector d
    have hOffset : gainOffset z = 1 + 3 * j.val := by
      obtain ⟨ha', hb'⟩ := FEBlueprint.NativeTableInputAgreement.agents_items_on_table ha hb v
      simp only [gainOffset, n, m, z, pairFst_pair, ha', hb', j, colPosition_eq, colPosition, Fin.val_zero,
        Nat.add_zero]
    have hLength : 3 * j.val + 3 ≤ (encodeVector p).length := by
      rw [encodeVector_length]
      have hj := j.isLt
      omega
    have hSlice : (tape.drop (1 + 3 * j.val)).take 3 = encodeRational (p j) := by
      have h := FixedBlockWordSlices.append_slice [0] (encodeVector p) (encodeVector d)
        (3 * j.val) 3 hLength
      simpa only [tape, List.length_singleton, FixedBlockWordSlices.vector_slice] using h
    have hRead : RationalWordInputsFP.readAt gainOffset solverReply z = rat (p j) := by
      apply RationalWordInputsFP.readAt_agrees z tape _ (1 + 3 * j.val) hReply hOffset _ hSlice
      simp only [tape, List.length_append, List.length_singleton]
      omega
    simp only [acceptsLP, hReply, tag, encodeCertificate, List.singleton_append, List.cons_append, List.getD_cons_zero,
      true_and, hRead, rat_eq_zero, j, VerifierLP.gain]

theorem acceptsLP_on_table {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (v x : Fin a → Fin b → ℚ) :
    acceptsLP (pair (rationalInstanceBits v) (rationalInstanceBits x)) ↔ isSolution v x :=
  (acceptsLP_eq_of_word ha hb v x (lpWord_agrees ha hb v x)).trans (VerifierLP.correct v x)

def sourceValid (z : Word) : Prop := (SpernerPublicAllocationRelation.decode (pairFst z)).isSome
def answerValid (z : Word) : Prop := (SpernerPublicAllocationRelation.decode (pairSnd z)).isSome
def sameDimensions (z : Word) : Prop :=
  SpernerPublicInputValidation.agents (pairSnd z) = n z ∧
    SpernerPublicInputValidation.items (pairSnd z) = m z

def withinCap (cap : ℕ → ℕ) (z : Word) : Prop := (pairSnd z).length ≤ cap (pairFst z).length

noncomputable def verdictWith (cap : ℕ → ℕ) (z : Word) : Prop :=
  (sourceValid z ∧ ((m z = 0 ∧ pairSnd z = pairFst z) ∨
    (m z ≠ 0 ∧ answerValid z ∧ sameDimensions z ∧ withinCap cap z ∧ acceptsLP z))) ∨
    (¬sourceValid z ∧ pairSnd z = [])

abbrev verdict := verdictWith answerLengthBound

private theorem verdict_pred (cap : Polynomial ℕ) (hlp : lpWord ∈ FP) :
    FPPred (verdictWith cap.eval) := by
  have hs := SpernerPublicInputValidation.valid_pred.comp Cobham.fstBlock_mem_FP
  have ha := SpernerPublicInputValidation.valid_pred.comp Cobham.sndBlock_mem_FP
  have empty := FPPred.eq m_unary (UnaryFn.const 0)
  have he := FPWordPredicates.wordEq Cobham.sndBlock_mem_FP Cobham.fstBlock_mem_FP
  have hn := SpernerPublicInputValidation.agents_unary.comp Cobham.sndBlock_mem_FP
  have hm := SpernerPublicInputValidation.items_unary.comp Cobham.sndBlock_mem_FP
  have hdims := (FPPred.eq hn n_unary).and (FPPred.eq hm m_unary)
  have hcap := (UnaryFn.length Cobham.fstBlock_mem_FP).polynomial cap
  have hsize := FPPred.le (UnaryFn.length Cobham.sndBlock_mem_FP) hcap
  have dummy := FPWordPredicates.wordEq Cobham.sndBlock_mem_FP (constFn_mem_FP [])
  exact (hs.and ((empty.and he).or (empty.not.and (ha.and (hdims.and (hsize.and (acceptsLP_pred hlp))))))).or
    (hs.not.and dummy)

private theorem decoder_iff_valid (input : Word) :
    (SpernerPublicAllocationRelation.decode input).isSome ↔ validInstance input := by
  constructor
  · intro h
    obtain ⟨I, hI⟩ := Option.isSome_iff_exists.mp h
    exact ⟨I.n, I.m, I.values, I.positive, (SpernerPublicAllocationRelation.decode_some_source hI).symm⟩
  · rintro ⟨n, m, v, hn, rfl⟩
    let I : SpernerPublicAllocationRelation.Instance := ⟨n, m, hn, v⟩
    change (SpernerPublicAllocationRelation.decode (SpernerPublicAllocationRelation.source I)).isSome
    simp

private theorem items_on_table {a b : ℕ} (ha : 0 < a) (v : Fin a → Fin b → ℚ) :
    SpernerPublicInputValidation.items (rationalInstanceBits v) = b := by
  by_cases hb : 0 < b
  · exact (FEBlueprint.NativeTableInputAgreement.agents_items_on_table ha hb v).2
  · have hzero : b = 0 := by omega
    subst b
    have hM : decodeLengthPrefixedNatPrefix
        (Hardness.PublicNaturalFieldFP.skip (rationalInstanceBits v)) = some (0, rationalTableBits v) := by
      simp only [rationalInstanceBits, List.append_assoc, Hardness.PublicNaturalFieldFP.skip_encoded,
        decodeLengthPrefixedNatPrefix_append]
    have h := Hardness.PublicNaturalFieldFP.readCapped_success SpernerPublicInputValidation.cap
      Hardness.PublicNaturalFieldFP.skip (rationalInstanceBits v) 0 (rationalTableBits v) hM
    simpa only [SpernerPublicInputValidation.items, Nat.zero_min] using h

private theorem verdict_correct_of (cap : ℕ → ℕ) (hcap : ∀ length, length ≤ cap length)
    (hLP : ∀ {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (v x : Fin a → Fin b → ℚ),
      acceptsLP (pair (rationalInstanceBits v) (rationalInstanceBits x)) ↔ isSolution v x)
    (input answer : Word) :
    verdictWith cap (pair input answer) ↔ balancedDivisibleRelationWith cap input answer := by
  by_cases hValid : validInstance input
  · obtain ⟨a, b, v, ha, rfl⟩ := hValid
    have hS := (decoder_iff_valid (rationalInstanceBits v)).2 ⟨a, b, v, ha, rfl⟩
    have hm := items_on_table ha v
    rw [relation_on_table_with cap ha v]
    simp only [verdictWith, sourceValid, m, pairFst_pair, pairSnd_pair, hS, hm,
      true_and, not_true_eq_false, false_and, or_false]
    by_cases hb : b = 0
    · subst b
      simp only [ne_eq, eq_self_iff_true, true_and, not_true_eq_false, false_and, or_false]
      constructor
      · rintro rfl
        exact (relation_on_table_with cap ha v _).mp (relation_empty_items_with cap hcap ha v)
      · rintro ⟨x, hx, _, _⟩
        have hEq : x = v := by funext i g; exact Fin.elim0 g
        exact hx.trans (congrArg rationalInstanceBits hEq)
    · simp only [ne_eq, hb, false_and, false_or, not_false_eq_true, true_and]
      have hb' : 0 < b := Nat.pos_of_ne_zero hb
      constructor
      · rintro ⟨hAnswer, hSame, hCap, hCheck⟩
        have hSx : (SpernerPublicAllocationRelation.decode answer).isSome := by
          simpa only [answerValid, pairSnd_pair] using hAnswer
        obtain ⟨a', b', x, ha', rfl⟩ := (decoder_iff_valid answer).mp hSx
        have hB : b' = b := by
          have h := hSame.2
          simp only [sameDimensions, m, pairSnd_pair, pairFst_pair, items_on_table ha', hm] at h
          exact h
        subst b'
        have hxN := (FEBlueprint.NativeTableInputAgreement.agents_items_on_table ha' hb' x).1
        have hvN := (FEBlueprint.NativeTableInputAgreement.agents_items_on_table ha hb' v).1
        have hA : a' = a := by
          have h := hSame.1
          simp only [n, pairFst_pair, pairSnd_pair, hxN, hvN] at h
          exact h
        subst a'
        refine ⟨x, rfl, (hLP ha hb' v x).mp hCheck, ?_⟩
        simpa only [withinCap, pairFst_pair, pairSnd_pair] using hCap
      · rintro ⟨x, rfl, hGood, hLength⟩
        have hSx := (decoder_iff_valid (rationalInstanceBits x)).2 ⟨a, b, x, ha, rfl⟩
        have hxN := (FEBlueprint.NativeTableInputAgreement.agents_items_on_table ha hb' x).1
        have hvN := (FEBlueprint.NativeTableInputAgreement.agents_items_on_table ha hb' v).1
        exact ⟨by simpa only [answerValid, pairSnd_pair] using hSx,
          by simp only [sameDimensions, n, m, pairFst_pair, pairSnd_pair, hxN, hvN,
            items_on_table ha, and_self],
          by simpa only [withinCap, pairFst_pair, pairSnd_pair] using hLength,
          (hLP ha hb' v x).mpr hGood⟩
  · have hs : ¬ (SpernerPublicAllocationRelation.decode input).isSome := mt (decoder_iff_valid input).mp hValid
    rw [balancedDivisibleRelationWith, PromiseTotalization.on_invalid hValid]
    simp [verdictWith, sourceValid, hs]

theorem verdict_with_correct (cap : ℕ → ℕ) (hcap : ∀ length, length ≤ cap length)
    (input answer : Word) :
    verdictWith cap (pair input answer) ↔ balancedDivisibleRelationWith cap input answer :=
  verdict_correct_of cap hcap acceptsLP_on_table input answer

theorem verdict_correct (input answer : Word) :
    verdict (pair input answer) ↔ balancedDivisibleRelation input answer :=
  verdict_with_correct answerLengthBound
    (fun length => (Nat.le_succ length).trans (Nat.le_pow (by decide : 0 < 128))) input answer

end Verifier

/-- Check the literal rational candidate, rather than optimize over all
candidate fair allocations. -/
theorem balanced_divisible_ef_po_relation_with_mem_FNP (cap : Polynomial ℕ)
    (hcap : ∀ length, length ≤ cap.eval length) :
    balancedDivisibleRelationWith cap.eval ∈ FNP := by
  have balance : PolyBalanced (balancedDivisibleRelationWith cap.eval) := by
    refine ⟨cap, ?_⟩
    rintro input answer (⟨_, h⟩ | ⟨_, rfl⟩)
    · obtain ⟨_, _, _, _, _, _, _, _, hLength⟩ := h
      exact hLength
    · simp
  let P (z : Word) := z = pair (pairFst z) (pairSnd z) ∧ Verifier.verdictWith cap.eval z
  have hP : FPPred P :=
    (FPWordPredicates.wordEq id_mem_FP (mem_FP_pair Cobham.fstBlock_mem_FP Cobham.sndBlock_mem_FP)).and
      (Verifier.verdict_pred cap Verifier.lpWord_mem_FP)
  have hEq (z : Word) : P z ↔ z ∈ pairLang (balancedDivisibleRelationWith cap.eval) := by
    constructor
    · rintro ⟨hPair, hVerdict⟩
      refine ⟨pairFst z, pairSnd z, hPair, (Verifier.verdict_with_correct cap.eval hcap _ _).mp ?_⟩
      simpa only [← hPair] using hVerdict
    · rintro ⟨input, answer, rfl, hGood⟩
      exact ⟨by simp, (Verifier.verdict_with_correct cap.eval hcap _ _).mpr hGood⟩
  classical
  let decideWord : Word → Word := fun z => if P z then [true] else [false]
  have hDecide : decideWord ∈ FP := hP.ite_mem_FP (constFn_mem_FP [true]) (constFn_mem_FP [false])
  refine ⟨balance, mem_P_of_decisionFn hDecide ?_⟩
  intro z
  rw [← hEq]
  by_cases hz : P z <;> simp [decideWord, hz]

theorem balanced_divisible_ef_po_relation_mem_FNP : balancedDivisibleRelation ∈ FNP := by
  let cap : Polynomial ℕ := (Polynomial.X + 1) ^ 128
  have he : cap.eval = answerLengthBound := by
    funext length
    simp [cap, answerLengthBound]
  rw [balancedDivisibleRelation, ← he]
  apply balanced_divisible_ef_po_relation_with_mem_FNP cap
  intro length
  rw [congrFun he length]
  exact (Nat.le_succ length).trans (Nat.le_pow (by decide : 0 < 128))


end FairDivision.FE.MixedManna.DivisibleMembership
