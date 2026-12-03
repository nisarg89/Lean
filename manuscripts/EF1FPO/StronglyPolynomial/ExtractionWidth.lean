import EF1FPO.StronglyPolynomial.TrialExtraction

/-! An exact integer trial point is a sum along short paths of its scaled
integer costs. No bit-controller work cells enter the bound. -/

set_option autoImplicit false

namespace EF1FPO.V5TightPathsRAM.TrialExtraction

open V5NativeShortQuery (System)
open V5RamSize (Height)

theorem integer_width {n D : ℕ} (G : System n D) (q : Fin D → ℚ) (z : Fin D → ℤ)
    (y : Fin n → ℤ) (H pow : ℕ)
    (short : ∀ i, Height H (q i))
    (scaled : ∀ i, (2:ℚ)^pow*q i = (z i : ℚ))
    (greatest : G.Greatest (fun e => (z e : ℝ)) (fun i => (y i : ℝ))) :
    (∀ i, (y i).natAbs ≤ 2^(n+pow+H)) ∧ ∀ i, (z i).natAbs ≤ 2^(n+pow+H) := by
  have hp : Height pow ((2 : ℚ)^pow) := by
    have ht : Height 1 (2 : ℚ) := by unfold Height; decide
    simpa using ht.pow pow
  have hz (i : Fin D) : (z i).natAbs ≤ 2^(pow+H) := by
    have hi : Height (pow+H) (z i : ℚ) := scaled i ▸ hp.mul (short i)
    simpa using hi.1
  constructor
  · intro i
    let c : Fin D → ℝ := fun e => (z e : ℝ)
    obtain ⟨v,hv,_,paths⟩ := G.greatest_paths c
    have eq : v = fun i => (y i : ℝ) := le_antisymm (greatest.2 _ hv.1) (hv.2 _ greatest.1)
    obtain ⟨p,_,len,wt⟩ := (paths i).1
    let names := (G.policy c v).pathCosts p
    have hs := (G.policy c v).pathCosts_spec p c
    have hh : names.length ≤ n := hs.1.trans_le (by simpa using len)
    have sumReal : (names.map c).sum = (y i : ℝ) := hs.2.trans (wt.trans (congrFun eq i))
    have sumInt : (names.map z).sum = y i := by
      have hReal : (((names.map z).sum : ℤ) : ℝ) = (y i : ℝ) := by
        rw [Int.cast_list_sum,List.map_map]
        exact sumReal
      exact_mod_cast hReal
    have sumBound (l : List (Fin D)) : (l.map z).sum.natAbs ≤ l.length*2^(pow+H) := by
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
        exact (Int.natAbs_add_le _ _).trans (by simpa [Nat.add_comm] using Nat.add_le_add (hz a) ih)
    rw [← sumInt]
    calc
      (names.map z).sum.natAbs ≤ names.length*2^(pow+H) := sumBound _
      _ ≤ (2^n)*2^(pow+H) := Nat.mul_le_mul_right _ (hh.trans Nat.lt_two_pow_self.le)
      _ = 2^(n+pow+H) := by simp [Nat.add_assoc,pow_add]
  · intro i
    exact (hz i).trans (Nat.pow_le_pow_right (by decide) (by omega))

end EF1FPO.V5TightPathsRAM.TrialExtraction
