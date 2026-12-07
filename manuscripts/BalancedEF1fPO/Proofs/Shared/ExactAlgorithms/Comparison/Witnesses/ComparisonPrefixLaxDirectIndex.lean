import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixReducedSound
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.EncodedFiniteIndex
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.SparseExplicitMinorAlphabetNodup
import Lax109476Proofs.CertificateSearch
import Mathlib.Data.Fintype.EquivFin

/-!
# Direct finite indices for the comparison-face LP

The pair of agents and anchored potential types depend only on the
fixed agent count.  The row and original-column indices match the already materialized
sparse alphabet arrays.
The item-dependent row coordinate is indexed by its exact position
in the already counted row bank; sum tags and split signs are indexed
by arithmetic offsets.  This removes the item-dependent generic sort from the LP
row and variable codes.  The separate face-prefix ordering still uses
`weakRowEquiv`; its costed rank/lookup bridge scans the same bank.


-/

set_option autoImplicit false

namespace FairDivision.FE

abbrev ComparisonLaxSplitVar (n : ℕ) (anchor : Fin n) :=
  ComparisonMarginColumn n anchor ⊕ ComparisonMarginColumn n anchor

abbrev ComparisonLaxSplitRow (n m : ℕ) (anchor : Fin n) :=
  ComparisonMarginRow n m ⊕ (ComparisonMarginColumn n anchor × Bool)

abbrev ComparisonAgentPair (n : ℕ) :=
  {ij : Fin n × Fin n // ij.1 < ij.2}

/-- A comparison row's program index is exactly its position in
the preprocessed three-array row bank. -/
def comparisonEquationDirectCode (n m : ℕ) :
    ComparisonEquationRow n m ≃
      Fin (m * Fintype.card (ComparisonAgentPair n)) := by
  let e : ComparisonEquationRow n m ≃
      Fin (sparseFERowAlphabet n m).length :=
    (List.Nodup.getEquivOfForallMemList
      (sparseFERowAlphabet n m)
      (sparseFERowAlphabet_nodup n m)
      (fun row => mem_sparseFERowAlphabet row)).symm
  have h : (sparseFERowAlphabet n m).length =
      m * Fintype.card (ComparisonAgentPair n) := by
    simpa [Fintype.card_prod] using
      (Fintype.card_congr e).symm
  exact e.trans (finCongr h)

/-- The original comparison columns are indexed by the existing
two-array column bank; its last added coordinate is the margin. -/
def comparisonEquationColumnDirectCode
    (n : ℕ) (anchor : Fin n) :
    ComparisonEquationColumn n anchor ≃
      Fin (n + Fintype.card {i : Fin n // i ≠ anchor}) := by
  let e : ComparisonEquationColumn n anchor ≃
      Fin (sparseFEColumnAlphabet anchor).length :=
    (List.Nodup.getEquivOfForallMemList
      (sparseFEColumnAlphabet anchor)
      (sparseFEColumnAlphabet_nodup anchor)
      (fun col => mem_sparseFEColumnAlphabet anchor col)).symm
  have h : (sparseFEColumnAlphabet anchor).length =
      n + Fintype.card {i : Fin n // i ≠ anchor} := by
    simpa [ComparisonEquationColumn, Fintype.card_sum] using
      (Fintype.card_congr e).symm
  exact e.trans (finCongr h)

/-- The row inverse used by the LP is the word triple at the same
numeric position in the physical alphabet bank. -/
theorem comparisonEquationDirectCode_symm_bank
    (n m : ℕ)
    (t : Fin (m * Fintype.card (ComparisonAgentPair n))) :
    (comparisonEquationDirectCode n m).symm t =
      (sparseFERowAlphabet n m)[t.val]'(by
        have h : (sparseFERowAlphabet n m).length =
            m * Fintype.card (ComparisonAgentPair n) := by
          simpa [Fintype.card_prod] using
            (Fintype.card_congr
              ((List.Nodup.getEquivOfForallMemList
                (sparseFERowAlphabet n m)
                (sparseFERowAlphabet_nodup n m)
                (fun row => mem_sparseFERowAlphabet row)).symm)).symm
        simpa [h] using t.isLt) := by
  simp [comparisonEquationDirectCode,
    List.Nodup.getEquivOfForallMemList]

/-- The analogous column inverse is one physical tag/agent pair. -/
theorem comparisonEquationColumnDirectCode_symm_bank
    (n : ℕ) (anchor : Fin n)
    (t : Fin (n + Fintype.card
      {i : Fin n // i ≠ anchor})) :
    (comparisonEquationColumnDirectCode n anchor).symm t =
      (sparseFEColumnAlphabet anchor)[t.val]'(by
        have h : (sparseFEColumnAlphabet anchor).length =
            n + Fintype.card {i : Fin n // i ≠ anchor} := by
          simpa [ComparisonEquationColumn, Fintype.card_sum] using
            (Fintype.card_congr
              ((List.Nodup.getEquivOfForallMemList
                (sparseFEColumnAlphabet anchor)
                (sparseFEColumnAlphabet_nodup anchor)
                (fun col => mem_sparseFEColumnAlphabet anchor col)).symm)).symm
        simpa [h] using t.isLt) := by
  simp [comparisonEquationColumnDirectCode,
    List.Nodup.getEquivOfForallMemList]

def comparisonMarginColumnDirectCode
    (n : ℕ) (anchor : Fin n) :
    ComparisonMarginColumn n anchor ≃
      Fin ((n + Fintype.card {i : Fin n // i ≠ anchor}) + 1) :=
  (Equiv.sumCongr
    (comparisonEquationColumnDirectCode n anchor)
    Lax109476Proofs.CertificateSearch.unitFin).trans
      finSumFinEquiv

def comparisonMarginBaseDirectCode (n : ℕ) :
    Fin n ⊕ Bool ≃ Fin (n + 2) :=
  (Equiv.sumCongr (Equiv.refl (Fin n))
    finTwoEquiv.symm).trans finSumFinEquiv

def comparisonMarginRowDirectCode (n m : ℕ) :
    ComparisonMarginRow n m ≃
      Fin ((n + 2) +
        (m * Fintype.card (ComparisonAgentPair n)) * 2) :=
  (Equiv.sumCongr
    (comparisonMarginBaseDirectCode n)
    ((Equiv.prodCongr
      (comparisonEquationDirectCode n m)
      finTwoEquiv.symm).trans
        finProdFinEquiv)).trans
          finSumFinEquiv

def comparisonSplitRowDirectCore
    (n m : ℕ) (anchor : Fin n) :
    ComparisonMarginRow n m ⊕
      (ComparisonMarginColumn n anchor × Bool) ≃
        Fin (((n + 2) +
          (m * Fintype.card (ComparisonAgentPair n)) * 2) +
          (((n + Fintype.card
            {i : Fin n // i ≠ anchor}) + 1) * 2)) :=
  (Equiv.sumCongr
    (comparisonMarginRowDirectCode n m)
    ((Equiv.prodCongr
      (comparisonMarginColumnDirectCode n anchor)
      finTwoEquiv.symm).trans
        finProdFinEquiv)).trans
          finSumFinEquiv

def comparisonSplitVarDirectCore
    (n : ℕ) (anchor : Fin n) :
    ComparisonMarginColumn n anchor ⊕
      ComparisonMarginColumn n anchor ≃
        Fin (((n + Fintype.card
          {i : Fin n // i ≠ anchor}) + 1) +
          ((n + Fintype.card
            {i : Fin n // i ≠ anchor}) + 1)) :=
  (Equiv.sumCongr
    (comparisonMarginColumnDirectCode n anchor)
    (comparisonMarginColumnDirectCode n anchor)).trans
      finSumFinEquiv

/-- Direct row code with the cardinality type expected by `Program`. -/
def comparisonSplitRowDirectCode
    (n m : ℕ) (anchor : Fin n) :
    ComparisonLaxSplitRow n m anchor ≃
      Fin (Fintype.card (ComparisonLaxSplitRow n m anchor)) := by
  let e := comparisonSplitRowDirectCore n m anchor
  have h :
      (((n + 2) +
        (m * Fintype.card (ComparisonAgentPair n)) * 2) +
        (((n + Fintype.card
          {i : Fin n // i ≠ anchor}) + 1) * 2)) =
      Fintype.card (ComparisonLaxSplitRow n m anchor) := by
    simpa [e] using (Fintype.card_congr e).symm
  exact e.trans (finCongr h)

/-- Direct split-variable code with no item-dependent sort. -/
def comparisonSplitVarDirectCode
    (n : ℕ) (anchor : Fin n) :
    ComparisonLaxSplitVar n anchor ≃
      Fin (Fintype.card (ComparisonLaxSplitVar n anchor)) := by
  let e := comparisonSplitVarDirectCore n anchor
  have h :
      (((n + Fintype.card
        {i : Fin n // i ≠ anchor}) + 1) +
        ((n + Fintype.card
          {i : Fin n // i ≠ anchor}) + 1)) =
      Fintype.card (ComparisonLaxSplitVar n anchor) := by
    simpa [e] using (Fintype.card_congr e).symm
  exact e.trans (finCongr h)

end FairDivision.FE
