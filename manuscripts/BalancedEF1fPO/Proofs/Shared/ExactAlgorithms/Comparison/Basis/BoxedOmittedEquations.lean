import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.BoxedWeakBasisSearch

/-! A positive boxed face representative is uniquely pinned by c affine equalities among all columns. -/

set_option autoImplicit false

namespace FairDivision.FE.BoxedOmittedEquations

variable {r c : ℕ}
abbrev Column (r c : ℕ) := Fin (c+(r+c))

def encode (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ) (lo hi x : Fin c → ℚ) : Column r c → ℚ :=
  boxedWeakSlackEncode A b lo hi x ∘ boxedWeakColumnFinEquiv r c

def decode (lo : Fin c → ℚ) (z : Column r c → ℚ) : Fin c → ℚ :=
  boxedWeakSlackDecode lo (z ∘ (boxedWeakColumnFinEquiv r c).symm)

theorem equations (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ) (lo hi x : Fin c → ℚ) :
    (boxedWeakFinMatrix A).mulVec (encode A b lo hi x) = boxedWeakFinRhs A b lo hi := by
  let z := boxedWeakSlackEncode A b lo hi x
  have H : (boxedWeakSlackMatrix A).mulVec z = boxedWeakSlackRhs A b lo hi := by
    funext t
    cases t with
    | inl i =>
      rw [(boxedWeakSlackMatrix_mulVec A z).1 i]
      simp [z,boxedWeakSlackEncode,boxedWeakSlackRhs,Finset.sum_sub_distrib,mul_sub]
    | inr j =>
      rw [(boxedWeakSlackMatrix_mulVec A z).2 j]
      simp [z,boxedWeakSlackEncode,boxedWeakSlackRhs]
  simpa [boxedWeakFinMatrix,boxedWeakFinRhs,encode,Matrix.submatrix_mulVec_equiv,Function.comp_def,z]
    using congrArg (fun w => w ∘ boxedWeakRowFinEquiv r c) H

theorem inverse (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ) (lo hi : Fin c → ℚ)
    (z : Column r c → ℚ) (fz : StandardFeasible (boxedWeakFinMatrix A) (boxedWeakFinRhs A b lo hi) z) :
    encode A b lo hi (decode lo z) = z := by
  let e := boxedWeakColumnFinEquiv r c
  let w := z ∘ e.symm
  have H := ((boxedWeakFin_feasible_iff A b lo hi z).mp fz).2
  change (boxedWeakSlackMatrix A).mulVec w = boxedWeakSlackRhs A b lo hi at H
  have hw : boxedWeakSlackEncode A b lo hi (boxedWeakSlackDecode lo w) = w := by
    funext k
    rcases k with j | i | j
    · simp [boxedWeakSlackEncode,boxedWeakSlackDecode]
    · have hi := congrFun H (.inl i)
      rw [(boxedWeakSlackMatrix_mulVec A w).1 i] at hi
      dsimp [boxedWeakSlackRhs] at hi
      simp only [boxedWeakSlackEncode,boxedWeakSlackDecode,mul_add,Finset.sum_add_distrib]
      linarith
    · have hj := congrFun H (.inr j)
      rw [(boxedWeakSlackMatrix_mulVec A w).2 j] at hj
      dsimp [boxedWeakSlackRhs] at hj
      dsimp [boxedWeakSlackEncode,boxedWeakSlackDecode]
      linarith
  simpa [encode,decode,Function.comp_def,w,e] using congrArg (fun f => f ∘ e) hw

theorem pinned (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ) (lo hi : Fin c → ℚ) (margin : Fin c)
    (x : Fin c → ℚ) (fx : BoxedWeakFeasible A b lo hi x) :
    ∃ (omitted : Finset (Column r c)) (y : Fin c → ℚ), omitted.card=c ∧
      BoxedWeakFeasible A b lo hi y ∧ x margin ≤ y margin ∧
      (∀ k ∈ omitted, encode A b lo hi y k=0) ∧
      ∀ u : Fin c → ℚ, (∀ k ∈ omitted, encode A b lo hi u k=0) → u=y := by
  classical
  let M := boxedWeakFinMatrix A
  let rhs := boxedWeakFinRhs A b lo hi
  let z := encode A b lo hi x
  have fz : StandardFeasible M rhs z := by
    refine ⟨?_,equations A b lo hi x⟩
    intro k
    exact (boxedWeakSlackEncode_feasible A b lo hi x fx).1 (boxedWeakColumnFinEquiv r c k)
  obtain ⟨S,v,hs,li,hn,he,ho⟩ := exists_full_basis_objective_ge_of_no_ray M rhs (boxedWeakMarginCost margin)
    (boxedWeakFin_span A) z fz (boxedWeakFin_no_nonnegative_null A)
  let w := standardExtendZero S v
  let y := decode lo w
  have fw : StandardFeasible M rhs w := by
    refine ⟨?_,(standardRestricted_mulVec M S v).trans he⟩
    intro k
    by_cases hk : k∈S
    · simpa [w,standardExtendZero,hk] using hn ⟨k,hk⟩
    · simp [w,standardExtendZero,hk]
  have ency : encode A b lo hi y=w := inverse A b lo hi w fw
  refine ⟨Sᶜ,y,by rw [Finset.card_compl,hs,Fintype.card_fin]; omega,
    boxedWeakSlackDecode_feasible A b lo hi _ ((boxedWeakFin_feasible_iff A b lo hi w).mp fw),?_,?_,?_⟩
  · rw [boxedWeakMarginCost_objective,boxedWeakMarginCost_objective] at ho
    have hx : z ((boxedWeakColumnFinEquiv r c).symm (.inl margin)) = x margin - lo margin := by
      simp [z,encode,boxedWeakSlackEncode]
    rw [hx] at ho
    change x margin ≤ lo margin + w ((boxedWeakColumnFinEquiv r c).symm (.inl margin))
    change _ ≤ w _ at ho
    linarith
  · intro k hk
    rw [ency]
    simp [w,standardExtendZero,Finset.mem_compl.mp hk]
  · intro u hu
    let U := encode A b lo hi u
    let v' (j : S) := U j.val
    have extU : standardExtendZero S v' = U := by
      funext k
      by_cases hk : k∈S
      · simp [standardExtendZero,hk,v']
      · simp [standardExtendZero,hk,U,hu k (Finset.mem_compl.mpr hk)]
    have eqv : (standardRestrictedMatrix M S).mulVec v' = rhs := by
      rw [←standardRestricted_mulVec,extU]
      exact equations A b lo hi u
    have hv : v'=v := Matrix.mulVec_injective_iff.mpr li (eqv.trans he.symm)
    have hfull : U=w := extU.symm.trans (congrArg (standardExtendZero S) hv)
    funext j
    have hcoord := congrFun hfull ((boxedWeakColumnFinEquiv r c).symm (.inl j))
    have hp : U ((boxedWeakColumnFinEquiv r c).symm (.inl j)) = u j-lo j := by simp [U,encode,boxedWeakSlackEncode]
    rw [hp] at hcoord
    change u j = lo j + w ((boxedWeakColumnFinEquiv r c).symm (.inl j))
    linarith

end FairDivision.FE.BoxedOmittedEquations
