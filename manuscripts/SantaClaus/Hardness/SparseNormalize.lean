import SantaClaus.Hardness.SparseWires
import OAI.Algorithms.SubexponentialSAT.ExecCNF

/-! Replay the exact list normalization on literals encoded by a sign and a binary variable index. -/
noncomputable section
namespace SantaClaus.Sparse
open Complexity OAI.Algorithms.SubexponentialSAT

abbrev Clause := List Word
abbrev Formula := List Clause
abbrev clause := many raw
abbrev formula := many clause

def opposite (w : Word) : Word := (!(w[0]?.getD false)) :: w.drop 1

variable {x : Word → Word} {C D : Word → Clause} {F S : Word → Formula}

-- uses:
theorem opposite_fp (hx : Wire raw x) : Wire raw (fun z => opposite (x z)) := by
  have hb := FPPred.getBit hx (UnaryFn.const 0)
  have hs := hb.ite_mem_FP (constFn_mem_FP [false]) (constFn_mem_FP [true])
  apply mem_FP_of_eq (Cobham.appendFn_mem_FP hs (drop_mem_FP hx (UnaryFn.const 1)))
  intro z
  change (if (x z)[0]?.getD false = true then [false] else [true]) ++ (x z).drop 1 =
    opposite (x z)
  unfold opposite
  cases (x z)[0]?.getD false <;> rfl

-- uses: Wire.any Wire.eq Wire.lift read_wire
theorem member_fp (hx : Wire raw x) (hC : Wire clause C) :
    FPPred (fun z => x z ∈ C z) := by
  have ht := hC.any (fun z a => decide (x z = a))
    ((hx.lift.eq (read_wire raw pairSnd_mem_FP)).of_iff fun _ => by simp)
  exact ht.of_iff fun _ => by simp

-- uses: member_fp
theorem contains_fp (hx : Wire raw x) (hC : Wire clause C) :
    FPPred (fun z => ExecCNF.contains (x z) (C z) = true) := by
  exact (member_fp hx hC).of_iff fun _ => (ExecCNF.contains_true _ _).symm

-- uses: Wire.all Wire.lift read_wire contains_fp
theorem subset_fp (hC : Wire clause C) (hD : Wire clause D) :
    FPPred (fun z => ExecCNF.subset (C z) (D z) = true) := by
  have ht := hC.all (fun z a => ExecCNF.contains a (D z))
    (contains_fp (read_wire raw pairSnd_mem_FP) hD.lift)
  apply ht.of_iff
  intro z
  simp only [List.all_eq_true, ExecCNF.contains_true, ExecCNF.subset_true]
  constructor
  · intro H a ha
    exact ExecCNF.mem_clauseSet.mpr (H a (ExecCNF.mem_clauseSet.mp ha))
  · intro H a ha
    exact ExecCNF.mem_clauseSet.mp (H (ExecCNF.mem_clauseSet.mpr ha))

-- uses: subset_fp
theorem equivalent_fp (hC : Wire clause C) (hD : Wire clause D) :
    FPPred (fun z => ExecCNF.equivalent (C z) (D z) = true) := by
  exact ((subset_fp hC hD).and (subset_fp hD hC)).of_iff
    fun _ => by simp only [ExecCNF.equivalent, Bool.and_eq_true]

-- uses: subset_fp
theorem strict_fp (hC : Wire clause C) (hD : Wire clause D) :
    FPPred (fun z => ExecCNF.strictSubset (C z) (D z) = true) := by
  exact ((subset_fp hC hD).and (subset_fp hD hC).not).of_iff
    fun _ => by simp only [ExecCNF.strictSubset, Bool.and_eq_true, Bool.not_eq_true',
      Bool.not_eq_true]

-- uses: Wire.emit read_wire frameBody_fp frame_fp
theorem keepLast_fp {α : Type} {A : Codec α} {xs : Word → List α}
    (h : Wire (many A) xs) (d : List α → List α) (skip : α → List α → Bool)
    (h0 : d [] = []) (hc : ∀ a l, d (a :: l) = if skip a l then d l else a :: d l)
    (hp : FPPred fun t => skip (A.read (frameBody (pairSnd t)))
      (decodeList A (frameRest (pairSnd t))) = true) :
    Wire (many A) (fun z => d (xs z)) := by
  have ha := read_wire A (mem_FP_comp pairSnd_mem_FP frameBody_fp)
  have hp' := hp.ite_mem_FP (constFn_mem_FP []) (frame_fp ha)
  let g : α → List α → Word := fun a l => if skip a l then [] else frame (A.put a)
  apply mem_FP_of_eq (h.emit (fun _ => g) hp')
  intro z
  change emit g (xs z) = encodeList A (d (xs z))
  induction xs z with
  | nil => rw [h0]; rfl
  | cons a l ih =>
    rw [emit, ih, hc]
    cases he : skip a l <;> simp [g, he, encodeList, pack]

-- uses: keepLast_fp contains_fp read_wire frameBody_fp frameRest_fp
theorem dedupLiterals_fp (hC : Wire clause C) :
    Wire clause (fun z => ExecCNF.dedupLiterals (C z)) := by
  apply keepLast_fp hC ExecCNF.dedupLiterals ExecCNF.contains rfl (fun _ _ => rfl)
  exact contains_fp (read_wire raw (mem_FP_comp pairSnd_mem_FP frameBody_fp))
    (read_wire clause (mem_FP_comp pairSnd_mem_FP frameRest_fp))

-- uses: keepLast_fp Wire.any equivalent_fp Wire.lift read_wire frameBody_fp frameRest_fp
theorem dedupClauses_fp (hF : Wire formula F) :
    Wire formula (fun z => ExecCNF.dedupClauses (F z)) := by
  apply keepLast_fp hF ExecCNF.dedupClauses
    (fun a l => l.any (ExecCNF.equivalent a)) rfl (fun _ _ => rfl)
  have ha := read_wire clause (mem_FP_comp pairSnd_mem_FP frameBody_fp)
  have hl := read_wire formula (mem_FP_comp pairSnd_mem_FP frameRest_fp)
  exact hl.any (fun z b => ExecCNF.equivalent (clause.read (frameBody (pairSnd z))) b)
    (equivalent_fp ha.lift (read_wire clause pairSnd_mem_FP))

-- uses: Wire.any opposite_fp contains_fp Wire.lift read_wire
theorem tautology_fp (hC : Wire clause C) :
    FPPred (fun z => ExecCNF.tautology opposite (C z) = true) := by
  exact hC.any (fun z a => ExecCNF.contains (opposite a) (C z))
    (contains_fp (opposite_fp (read_wire raw pairSnd_mem_FP)) hC.lift)

-- uses: dedupClauses_fp Wire.filter Wire.any strict_fp Wire.lift read_wire
theorem absorb_fp (hF : Wire formula F) :
    Wire formula (fun z => ExecCNF.absorb (F z)) := by
  have ha := read_wire clause pairSnd_mem_FP
  have test := hF.lift.any (fun t b => ExecCNF.strictSubset b (clause.read (pairSnd t)))
    (strict_fp (read_wire clause pairSnd_mem_FP) ha.lift)
  exact (dedupClauses_fp hF).filter
    (fun z a => !((F z).any (fun b => ExecCNF.strictSubset b a)))
    (test.not.of_iff fun _ => by simp)

-- uses: Wire.filter Wire.any equivalent_fp Wire.lift read_wire
theorem erase_fp (hF : Wire formula F) (hS : Wire formula S) :
    Wire formula (fun z => ExecCNF.eraseClauses (F z) (S z)) := by
  have ha := read_wire clause pairSnd_mem_FP
  have test := hS.lift.any (fun t b => ExecCNF.equivalent (clause.read (pairSnd t)) b)
    (equivalent_fp ha.lift (read_wire clause pairSnd_mem_FP))
  exact hF.filter (fun z a => !((S z).any (ExecCNF.equivalent a)))
    (test.not.of_iff fun _ => by simp)

-- uses: absorb_fp Wire.filter tautology_fp Wire.map dedupLiterals_fp read_wire
theorem normalize_fp (hF : Wire formula F) :
    Wire formula (fun z => ExecCNF.normalize opposite (F z)) := by
  have ha := read_wire clause pairSnd_mem_FP
  have hd := hF.map (fun _ a => ExecCNF.dedupLiterals a) (dedupLiterals_fp ha)
  exact absorb_fp (hd.filter (fun _ a => !(ExecCNF.tautology opposite a))
    ((tautology_fp ha).not.of_iff fun _ => by simp only [Bool.not_eq_true', Bool.not_eq_true]))

end SantaClaus.Sparse
