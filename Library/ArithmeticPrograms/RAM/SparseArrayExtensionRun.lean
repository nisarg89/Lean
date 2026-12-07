import ArithmeticPrograms.RAM.SparseArrayExtensionExpression

/-!
# Lift a costed bounded-RAM proof to fixed maximum-capacity arrays

No IMP+ instruction can observe an unused suffix of an array unless it
reads that suffix. A successful exact-size run never does so, since an
out-of-range read or store would have been stuck. Thus the same
instruction trace, cost, scalar state, tapes, and logical array
prefixes are valid when every array is enlarged beforehand. This
lets FE reuse the existing exact-k and exact-k! factoradic proofs
without changing the uniform physical memory allocation between
selected minors.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Any successful bounded IMP+ run on logical arrays replays at
identical cost on arrays extended with unused physical suffixes. -/
theorem sparseBigStepB_extend_arrays
    {B : ℕ} {c : Com} {small small' : Env} {k : ℕ}
    (hr : BigStepB B c small small' k) :
    ∀ large, SparseArrayExtension small large →
      ∃ large', BigStepB B c large large' k ∧
        SparseArrayExtension small' large' := by
  induction hr with
  | skip =>
      intro large h
      exact ⟨large, .skip, h⟩
  | @assign σ x e v he =>
      intro large h
      have heLarge := sparseExpr_evalB_extension
        B _ large h e v he
      exact ⟨large.setVar x v, .assign heLarge,
        sparseArrayExtension_setVar _ _ h x v⟩
  | @store σ a indexExpr valueExpr index value hi he hk =>
      intro large h
      have hiLarge := sparseExpr_evalB_extension
        B _ large h indexExpr index hi
      have heLarge := sparseExpr_evalB_extension
        B _ large h valueExpr value he
      obtain ⟨suffix, harray⟩ := h.2.2.2 a
      have hkLarge : index < (large.arrs a).length := by
        rw [harray, List.length_append]
        omega
      exact ⟨large.setArr a index value,
        .store hiLarge heLarge hkLarge,
        sparseArrayExtension_setArr _ _ h a index value hk⟩
  | seq _ _ ih₁ ih₂ =>
      intro large h
      obtain ⟨middle, hfirst, hmiddle⟩ := ih₁ large h
      obtain ⟨large', hsecond, hlast⟩ := ih₂ middle hmiddle
      exact ⟨large', .seq hfirst hsecond, hlast⟩
  | ite_true hg _ ih =>
      intro large h
      have hgLarge := sparseCond_evalB_extension
        B _ large h _ _ hg
      obtain ⟨large', hrun, hlast⟩ := ih large h
      exact ⟨large', .ite_true hgLarge hrun, hlast⟩
  | ite_false hg _ ih =>
      intro large h
      have hgLarge := sparseCond_evalB_extension
        B _ large h _ _ hg
      obtain ⟨large', hrun, hlast⟩ := ih large h
      exact ⟨large', .ite_false hgLarge hrun, hlast⟩
  | while_true hg _ _ ihBody ihLoop =>
      intro large h
      have hgLarge := sparseCond_evalB_extension
        B _ large h _ _ hg
      obtain ⟨middle, hbody, hmiddle⟩ := ihBody large h
      obtain ⟨large', hloop, hlast⟩ :=
        ihLoop middle hmiddle
      exact ⟨large', .while_true hgLarge hbody hloop, hlast⟩
  | while_false hg =>
      intro large h
      have hgLarge := sparseCond_evalB_extension
        B _ large h _ _ hg
      exact ⟨large, .while_false hgLarge, h⟩
  | @read σ x v rest hinp =>
      intro large h
      have hlargeInp : large.inp = v :: rest := by
        rw [← h.2.1]
        exact hinp
      let large' := { large.setVar x v with inp := rest }
      have hrun : BigStepB B (.read x) large large' 1 :=
        BigStepB.read hlargeInp
      have hset := sparseArrayExtension_setVar σ large h x v
      refine ⟨large', hrun, ?_⟩
      exact ⟨hset.1, rfl, hset.2.2.1, hset.2.2.2⟩
  | @write σ e v he =>
      intro large h
      have heLarge := sparseExpr_evalB_extension
        B _ large h e v he
      let large' := { large with out := large.out ++ [v] }
      have hrun : BigStepB B (.write e) large large' (1 + e.size) := by
        simpa [large'] using (BigStepB.write heLarge)
      refine ⟨large', hrun, ?_⟩
      rcases h with ⟨hvars, hinp, hout, harr⟩
      refine ⟨by simpa [large'] using hvars,
        by simpa [large'] using hinp,
        by simpa [large'] using congrArg (fun xs => xs ++ [v]) hout,
        ?_⟩
      intro a
      obtain ⟨suffix, heq⟩ := harr a
      exact ⟨suffix, by simpa [large'] using heq⟩

/-- Public `Run` form of the exact-cost array-capacity lift. -/
theorem sparseRun_extend_arrays
    {B K : ℕ} {c : Com} {small small' large : Env}
    (hr : Run B c small small' K)
    (h : SparseArrayExtension small large) :
    ∃ large', Run B c large large' K ∧
      SparseArrayExtension small' large' := by
  obtain ⟨k, hk, hsmall⟩ := hr
  obtain ⟨large', hlarge, hlast⟩ :=
    sparseBigStepB_extend_arrays hsmall large h
  exact ⟨large', ⟨k, hk, hlarge⟩, hlast⟩

end FairDivision.FE
