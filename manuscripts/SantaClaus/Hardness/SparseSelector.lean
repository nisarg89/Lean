import SantaClaus.Hardness.SparseNormalize
import OAI.Algorithms.SubexponentialSAT.CoreMaskProgram

/-! Masking, counting and choosing the first successful pass of a fixed
search table in the framed word model. -/
noncomputable section
namespace SantaClaus.Sparse
open Complexity OAI.Algorithms.SubexponentialSAT

variable {C H : Word → Clause} {F : Word → Formula}

-- uses: Wire.ite Wire.head Wire.tail Wire.cons
theorem mask_fp (mask : Word) (hC : Wire clause C) :
    Wire clause (fun z => CoreMaskProgram.select mask (C z)) := by
  induction mask generalizing C with
  | nil =>
    apply mem_FP_of_eq (const_wire clause [])
    intro z
    simp only [CoreMaskProgram.select_eq_zip_filterMap, List.zip_nil_left, List.filterMap_nil]
  | cons b mask ih =>
    have ht := ih hC.tail
    have hc : Wire clause (fun z => if b then (C z).headD [] ::
        CoreMaskProgram.select mask (C z).tail else CoreMaskProgram.select mask (C z).tail) := by
      cases b
      · exact ht
      · exact hC.head.cons ht
    apply mem_FP_of_eq (Wire.ite (hC.eq (const_wire clause [])) (const_wire clause []) hc)
    intro z
    change clause.put (if C z = [] then [] else if b then (C z).headD [] ::
      CoreMaskProgram.select mask (C z).tail else CoreMaskProgram.select mask (C z).tail) =
        clause.put (CoreMaskProgram.select (b :: mask) (C z))
    cases C z <;> simp only [CoreMaskProgram.select, List.headD_cons, List.tail_cons,
      List.cons_ne_nil, ite_false, ite_true]
    rfl

-- uses: subset_fp Wire.filter
theorem family_fp (c : ℕ) (hF : Wire formula F) (hH : Wire clause H) :
    Wire formula (fun z => (F z).filter fun a =>
      decide (a.length = c) && ExecCNF.subset (H z) a) := by
  have ha := read_wire clause pairSnd_mem_FP
  exact hF.filter (fun z a => decide (a.length = c) && ExecCNF.subset (H z) a)
    (((FPPred.eq ha.length (UnaryFn.const c)).and (subset_fp hH.lift ha)).of_iff
      fun _ => by simp only [Bool.and_eq_true, decide_eq_true_eq])

-- uses: Wire.length
theorem power_le_fp {m b : Word → ℕ} (hm : UnaryFn m) (hb : UnaryFn b) (k : ℕ) :
    FPPred fun z => m z ^ k ≤ b z := by
  have h := hm.powMin (UnaryFn.const k) (hb.add (UnaryFn.const 1))
  exact (FPPred.le h hb).of_iff fun z => by
    simp

variable {P : Type}

def firstPass (rows : P → Formula) (emitPair : P → Clause → List Formula) :
    List P → List Formula
  | [] => []
  | p :: ps => if rows p = [] then firstPass rows emitPair ps
      else emitPair p ((rows p).headD [])

-- uses: Wire.ite Wire.eq Wire.head
theorem firstPass_fp (rows : Word → P → Formula)
    (emitPair : Word → P → Clause → List Formula)
    (hr : ∀ p, Wire formula (fun z => rows z p))
    (he : ∀ p, ∀ {C : Word → Clause}, Wire clause C →
      Wire (many formula) (fun z => emitPair z p (C z))) (ps : List P) :
    Wire (many formula) (fun z => firstPass (rows z) (emitPair z) ps) := by
  induction ps with
  | nil => exact const_wire (many formula) []
  | cons p ps ih =>
    simp only [firstPass]
    exact Wire.ite ((hr p).eq (const_wire formula [])) ih (he p (hr p).head)

-- uses: firstPass
theorem firstPass_spec (rows : P → Formula) (emitPair : P → Clause → List Formula)
    (ps : List P) :
    (firstPass rows emitPair ps = [] ∧ ∀ p ∈ ps, rows p = []) ∨
      ∃ before p after C, ps = before ++ p :: after ∧ (∀ q ∈ before, rows q = []) ∧
        C ∈ rows p ∧ firstPass rows emitPair ps = emitPair p C := by
  induction ps with
  | nil => exact .inl ⟨rfl, by simp⟩
  | cons p ps ih =>
    by_cases hp : rows p = []
    · rw [firstPass, ite_eq_left hp]
      rcases ih with ⟨hne,hall⟩ | ⟨before,q,after,C,he,hfail,hC,ho⟩
      · exact .inl ⟨hne, List.forall_mem_cons.mpr ⟨hp,hall⟩⟩
      · exact .inr ⟨p :: before,q,after,C,by rw [he]; rfl,
          List.forall_mem_cons.mpr ⟨hp,hfail⟩,hC,ho⟩
    · right
      refine ⟨[],p,ps,(rows p).headD [],rfl,by simp,?_,by rw [firstPass,ite_eq_right hp]⟩
      cases hr : rows p with
      | nil => exact (hp hr).elim
      | cons a l => simp

end SantaClaus.Sparse
