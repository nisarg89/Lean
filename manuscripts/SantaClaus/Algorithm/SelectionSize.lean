import SantaClaus.Algorithm.ExchangeSelection

/-! At most one emitted weighted path per decomposition entry and selected
occurrence. No extra factor for repeated labels. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable {s : ExchangeInput}

theorem emitted_length_bound {α β : Type*} (l : List α) (f : α → List β) (m : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ m) :
    (l.map f).flatten.length ≤ l.length * m := by
  rw [List.length_flatten,List.map_map,← List.sum_const_nat]
  have hc : (l.map (fun _ => m)) = List.replicate l.length m := List.map_const'
  rw [← hc]
  exact List.sum_le_sum h

theorem subtree_length_bound (p : CoinPlan s) (u : History s) (k : ℕ) :
    (subtreeNodes p u k).length ≤ Layout.count s.I.n k := by
  induction k generalizing u with
  | zero => simp [subtreeNodes,Layout.count]
  | succ k ih =>
    rw [subtreeNodes,List.length_cons,Layout.count]
    apply Nat.add_le_add_right
    rw [branches,List.length_flatten,List.map_ofFn,List.sum_ofFn]
    have hyp (j : Agent s) (_ : j ∈ Finset.univ) :
        (enabled (p u j) (subtreeNodes p (j :: u) k)).length ≤ Layout.count s.I.n k := by
      unfold enabled
      split
      · exact ih _
      · exact Nat.zero_le _
    exact (Finset.sum_le_sum hyp).trans (by simp [Agent,Nat.mul_comm])

theorem forest_length_bound (p : CoinPlan s) (x : Agent s → ℝ) :
    (forestNodes x p).length ≤ Layout.count s.I.n s.h := by
  have hh := s.depth.1
  rw [forestNodes,branches,List.length_flatten,List.map_ofFn,List.sum_ofFn]
  have hyp (j : Agent s) (_ : j ∈ Finset.univ) :
      (enabled (x j) (subtreeNodes p [j] (s.h-1))).length ≤ Layout.count s.I.n (s.h-1) := by
    unfold enabled
    split
    · exact subtree_length_bound _ _ _
    · exact Nat.zero_le _
  refine (Finset.sum_le_sum hyp).trans ?_
  have he := congrArg (Layout.count s.I.n) (Nat.sub_add_cancel hh)
  rw [Layout.count] at he
  simp only [Agent,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rw [Nat.mul_comm]
  omega

theorem ExchangeSelection.paths_length (a : ExchangeSelection s) :
    a.paths.length ≤ Layout.count s.I.n s.h * (s.I.m+1)^2 := by
  have hrow (u : History s) (hu : u ∈ a.nodes) : (a.row u).length ≤ (s.I.m+1)^2 := by
    have hl := (a.live hu).1
    let f := issuedEntry a.T a.p a.deleted u
    have hf (t : ℚ × PathSplit.Cycle s) (_ : t ∈ a.L u) : (f t).length ≤ 1 := by
      unfold f issuedEntry
      split <;> simp
    refine (emitted_length_bound (a.L u) f 1 hf).trans ?_
    rw [Nat.mul_one]
    exact (a.traces u hl.2.1 hl.1).2
  exact (emitted_length_bound a.nodes a.row _ hrow).trans
    (Nat.mul_le_mul_right _ (forest_length_bound _ _))

end SantaClaus
