import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Market.BivaluedAssignment
import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Market.BivaluedMatchingSolver
import FairDivision.Finite.BalancedExistence

/-! The actual finite assignment table for the integral bivalued score. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Interval.BivaluedAssignmentTable

open BivaluedAssignment BivaluedCounts
variable {n m : ℕ}

def order (n m : ℕ) := n*(2*upperSize n m+1)

def leftRaw (n m : ℕ) : Left n m ≃ Fin (m+(n*(upperSize n m+1)+(n*upperSize n m-m))) :=
  ((Equiv.refl (Fin m)).sumCongr ((finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv)).trans finSumFinEquiv

def leftCode (hn : 0 < n) (m : ℕ) : Left n m ≃ Fin (order n m) :=
  (leftRaw n m).trans (finCongr (by
    have a := Fintype.card_congr (leftRaw n m)
    have b := (square (m:=m) hn).1
    simpa only [Fintype.card_fin,order] using a.symm.trans b))

def rightCode (n m : ℕ) : Right n m ≃ Fin (order n m) :=
  ((Equiv.refl (Fin n)).prodCongr
    ((Equiv.optionCongr ((finTwoEquiv.symm.prodCongr (Equiv.refl (Fin (upperSize n m)))).trans finProdFinEquiv)).trans
      (finSuccEquiv (2*upperSize n m)).symm)).trans finProdFinEquiv

instance allowedDecidable (H : Fin n → Finset (Fin m)) (a : Left n m) (z : Right n m) : Decidable (Allowed H a z) := by
  rcases z with ⟨i,s⟩
  rcases a with g|⟨j,t⟩|t
  · cases s with
    | none => exact isFalse (fun h => h)
    | some z => rcases z with ⟨b,r⟩; exact inferInstanceAs (Decidable (b = decide (g ∈ H i)))
  · exact inferInstanceAs (Decidable (j = i))
  · exact inferInstanceAs (Decidable (s = none))

def edge (H : Fin n → Finset (Fin m)) (t : Fin n → ℕ) (D : ℕ) : Left n m → Right n m → ℤ
  | .inl g, (i,s) => ((m*upperSize n m+1 : ℕ):ℤ)*((t i : ℤ) + if g ∈ H i then (D:ℤ) else 0) - slotCost (n:=n) (m:=m) s
  | .inr _, _ => 0

def radius (n m B D : ℕ) := (m*upperSize n m+1)*(B+D)+2*upperSize n m+1

def allowedTable (hn : 0 < n) (H : Fin n → Finset (Fin m)) (i j : Fin (order n m)) : Bool :=
  decide (Allowed H ((leftCode hn m).symm i) ((rightCode n m).symm j))

def weightTable (hn : 0 < n) (H : Fin n → Finset (Fin m)) (t : Fin n → ℕ) (D : ℕ)
    (i j : Fin (order n m)) : ℤ := edge H t D ((leftCode hn m).symm i) ((rightCode n m).symm j)

def allocation (hn : 0 < n) (H : Fin n → Finset (Fin m)) (t : Fin n → ℕ) (B D : ℕ) : Allocation n m :=
  fun g => ((rightCode n m).symm (BivaluedMatchingSolver.choice (allowedTable hn H) (weightTable hn H t D)
    (radius n m B D) (leftCode hn m (.inl g)))).1

theorem sum_edge (H : Fin n → Finset (Fin m)) (t : Fin n → ℕ) (D : ℕ) (p : Matching n m) :
    (∑ a : Left n m, edge H t D a (p a)) = profit H (fun i => t i) D p := by
  classical
  rw [Fintype.sum_sum_type, profit, primary, cost, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [edge, Finset.sum_const_zero, add_zero, owner]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : g ∈ H (p (.inl g)).1 <;> simp [hg]

theorem edge_bound (H : Fin n → Finset (Fin m)) (t : Fin n → ℕ) (B D : ℕ) (ht : ∀ i, t i ≤ B)
    (a : Left n m) (z : Right n m) : |edge H t D a z| ≤ radius n m B D := by
  rcases a with g|f
  · rcases z with ⟨i,s⟩
    have hs : 0 ≤ slotCost (n:=n) (m:=m) s ∧ slotCost (n:=n) (m:=m) s ≤ (2*upperSize n m+1 : ℕ) := by
      rcases s with _|⟨b,r⟩
      · simp [slotCost] <;> positivity
      · have hr : (r.val : ℤ) < upperSize n m := by exact_mod_cast r.isLt
        simp only [slotCost, Option.elim_some, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        omega
    have ht0 : (t i : ℤ) ≤ B := by exact_mod_cast ht i
    have hscore : 0 ≤ (t i : ℤ)+(if g ∈ H i then (D:ℤ) else 0) ∧
        (t i : ℤ)+(if g ∈ H i then (D:ℤ) else 0) ≤ (B:ℤ)+D := by split <;> omega
    have hmul := mul_le_mul_of_nonneg_left hscore.2 (show 0 ≤ ((m*upperSize n m+1 : ℕ):ℤ) by positivity)
    have hpos := mul_nonneg (show 0 ≤ ((m*upperSize n m+1 : ℕ):ℤ) by positivity) hscore.1
    rw [abs_le]; dsimp only [edge, radius]
    push_cast at hs hmul hpos ⊢
    omega
  · simp [edge]

theorem allocation_optimal (hn : 0 < n) (H : Fin n → Finset (Fin m)) (t : Fin n → ℕ) (B D : ℕ)
    (ht : ∀ i, t i ≤ B) :
    IsBalanced (allocation hn H t B D) ∧ ∀ A : Allocation n m, IsBalanced A →
      primary H (fun i => t i) D A ≤ primary H (fun i => t i) D (allocation hn H t B D) ∧
      (primary H (fun i => t i) D A = primary H (fun i => t i) D (allocation hn H t B D) →
      penalty H (allocation hn H t B D) ≤ penalty H A) := by
  classical
  let l := leftCode hn m
  let r := rightCode n m
  let encode (p : Matching n m) := l.symm.trans (p.trans r)
  have hallowed (p : Matching n m) (hp : Valid H p) (i : Fin (order n m)) :
      allowedTable hn H i (encode p i) = true := by
    simp only [allowedTable, decide_eq_true_eq, encode, Equiv.trans_apply, ← show r = rightCode n m from rfl, Equiv.symm_apply_apply]
    exact hp _
  have hweight (p : Matching n m) :
      (∑ i, weightTable hn H t D i (encode p i)) = profit H (fun i => t i) D p := by
    rw [← l.sum_comp, ← sum_edge]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [weightTable, encode, Equiv.trans_apply, ← show l = leftCode hn m from rfl,
      ← show r = rightCode n m from rfl, Equiv.symm_apply_apply]
  obtain ⟨A,hA⟩ := FairDivision.exists_balanced_allocation n m hn
  obtain ⟨w,hw,-,-⟩ := realize hn H A hA
  obtain ⟨bij,feas,opt⟩ := BivaluedMatchingSolver.choice_optimal (allowedTable hn H) (weightTable hn H t D)
    (radius n m B D) (fun i j => edge_bound H t B D ht _ _) ⟨encode w,hallowed w hw⟩
  let perm := Equiv.ofBijective _ bij
  let best := l.trans (perm.trans r.symm)
  have matchOK : Valid H best := by
    intro a
    have h := of_decide_eq_true (feas (l a))
    simpa only [l, r, best, perm, Equiv.trans_apply, Equiv.ofBijective_apply, Equiv.symm_apply_apply] using h
  have roundTrip (i : Fin (order n m)) : encode best i = perm i := by
    simp only [encode, best, Equiv.trans_apply, Equiv.apply_symm_apply]
  apply lexicographic_of_best hn H (fun i => t i) D best matchOK
  intro q hq
  rw [← hweight q, ← hweight best]
  simpa only [roundTrip, perm, Equiv.ofBijective_apply] using opt (encode q) (hallowed q hq)

end FairDivision.FE.MixedManna.Interval.BivaluedAssignmentTable
