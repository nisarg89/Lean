import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.BoxedReducedReturnedWitnessStructure

/-! Candidate points of all row-labelled boxed programs from small basis-local labels. -/

set_option autoImplicit false

namespace FairDivision.FE.BoxedBasisSampling

variable {r c : ℕ}
abbrev Basis (r c : ℕ) := Finset (Fin (c+(r+c)))
abbrev LocalRows (S : Basis r c) := ↥(omittedWeakSlackRows (boxedBasisSlackRows S))

def sample (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ) (lo hi : Fin c → ℚ)
    (S : Basis r c) (h : S.card=r+c) : Fin c → ℚ :=
  fun j => lo j + if hj : j ∈ boxedBasisVariableColumns S then
    boxedReducedVariableCandidate A b lo hi S h ⟨j,hj⟩ else 0

theorem local_congr (A A' : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ) (S : Basis r c) (h : S.card=r+c)
    (agree : ∀ i : Fin r, Sum.inl i ∈ omittedWeakSlackRows (boxedBasisSlackRows S) → A i = A' i) :
    sample A b lo hi S h = sample A' b lo hi S h := by
  let o := boxedBasisReducedOrderEquiv S h
  have hr (z : LocalRows S) (j : Fin c) :
      boxedReducedVariableMatrix A z.val j = boxedReducedVariableMatrix A' z.val j := by
    rcases z with ⟨i,hi⟩
    cases i with
    | inl i => exact congrFun (agree i hi) j
    | inr j => rfl
  have hsq : boxedReducedSquare A S h = boxedReducedSquare A' S h := by
    funext i j
    exact hr (o i) j.val
  have hb (z : LocalRows S) :
      boxedNegativeSlackRhs A b lo hi z.val = boxedNegativeSlackRhs A' b lo hi z.val := by
    rcases z with ⟨i,hi⟩
    cases i with
    | inl i => simp only [boxedNegativeSlackRhs,agree i hi]
    | inr j => rfl
  have hx : boxedReducedVariableCandidate A b lo hi S h = boxedReducedVariableCandidate A' b lo hi S h := by
    unfold boxedReducedVariableCandidate
    rw [hsq]
    exact congrArg _ (funext fun i => hb (o i))
  funext j
  unfold sample
  split <;> simp only [hx]

def extend {β : Type*} (base : β) (S : Basis r c) (labels : LocalRows S → β) (i : Fin r) : β :=
  if h : Sum.inl i ∈ omittedWeakSlackRows (boxedBasisSlackRows S) then labels ⟨.inl i,h⟩ else base

theorem covers {β : Type*} (base : β) (row : Fin r → β → Fin c → ℚ)
    (label : Fin r → β) (b : Fin r → ℚ) (lo hi : Fin c → ℚ) (margin : Fin c)
    (x : Fin c → ℚ) (found : boxedReducedPositiveMarginSearch (fun i => row i (label i))
      b lo hi margin = some x) :
    ∃ (S : Basis r c) (h : S.card=r+c) (labels : LocalRows S → β),
      sample (fun i => row i (extend base S labels i)) b lo hi S h = x := by
  let A := fun i => row i (label i)
  obtain ⟨S,h,hx⟩ := boxedReducedPositiveMarginSearch_basis A b lo hi margin x found
  let labels (z : LocalRows S) := Sum.elim label (fun _ => base) z.val
  refine ⟨S,h,labels,?_⟩
  have hc : sample (fun i => row i (extend base S labels i)) b lo hi S h = sample A b lo hi S h := by
    apply local_congr
    intro i hi
    simp [extend,hi,labels,A]
  rw [hc,hx]
  funext j
  change lo j + _ = lo j + _
  exact congrArg (lo j + ·) (boxedReducedBasis_variable_or_zero A b lo hi S h j).symm

theorem number_of_local_labels (β : Type*) [Fintype β] [Nonempty β]
    (S : Basis r c) (h : S.card=r+c) :
    Fintype.card (LocalRows S → β) ≤ Fintype.card β ^ c := by
  classical
  rw [Fintype.card_fun]
  apply Nat.pow_le_pow_right (Fintype.card_pos)
  rw [show Fintype.card (LocalRows S) = (omittedWeakSlackRows (boxedBasisSlackRows S)).card from Fintype.card_coe _]
  rw [←boxedBasis_reduced_card S h]
  exact boxedBasisVariableColumns_card_le S

end FairDivision.FE.BoxedBasisSampling
