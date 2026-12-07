import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerHighDBridge

/-!
# Fixed-size sign witnesses from a StrongSperner answer

The paper's good-copy decoder can initially return an arbitrary finite
nonempty cluster. The answer need only keep one positive and one negative
point per coordinate. This module selects those `2N` points, and proves
that their common cluster and sign coverage survive the selection.

This is a mathematical answer-format theorem. The subsequent word-level
selector must implement the first matching copy for each sign with a
polynomial scan.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

variable {N M K : ℕ}

/-- A finite left-to-right search for the first point bearing a requested
coordinate sign. It is defined even for an invalid answer with no such
point. -/
def StrongSpernerLabel.firstSignIndex?
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (i : Fin N) (sign : Bool) : Option (Fin K) :=
  (List.finRange K).find? (fun k =>
    decide (S.label (points k) i = sign))

/-- A successful finite search returns a point of the requested sign. -/
theorem StrongSpernerLabel.firstSignIndex?_sound
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (i : Fin N) (sign : Bool) (k : Fin K)
    (hfind : S.firstSignIndex? points i sign = some k) :
    S.label (points k) i = sign := by
  unfold StrongSpernerLabel.firstSignIndex? at hfind
  have hpass := List.find?_some hfind
  simpa only [decide_eq_true_eq] using hpass

/-- Sign coverage guarantees that the finite search succeeds. This is the
semantic fact required by the eventual word-level first-match scanner. -/
theorem StrongSpernerLabel.firstSignIndex?_exists_of_solution
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (hsolution : S.IsSolution points)
    (i : Fin N) (sign : Bool) :
    ∃ k : Fin K, S.firstSignIndex? points i sign = some k := by
  cases hfind : S.firstSignIndex? points i sign with
  | some k => exact ⟨k, rfl⟩
  | none =>
      obtain ⟨k, hk⟩ := hsolution.2 i sign
      unfold StrongSpernerLabel.firstSignIndex? at hfind
      have hfalse :=
        (List.find?_eq_none.mp hfind) k (List.mem_finRange k)
      simp [hk] at hfalse

/-- The leftmost matching index. Sign coverage eliminates the impossible
`none` arm, so the chosen index is the output of the finite search rather
than an unrestricted classical witness choice. -/
def StrongSpernerLabel.firstSignIndex
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (hsolution : S.IsSolution points)
    (i : Fin N) (sign : Bool) : Fin K := by
  match hfind : S.firstSignIndex? points i sign with
  | none =>
      exact False.elim (by
        obtain ⟨k,hk⟩:=S.firstSignIndex?_exists_of_solution points hsolution i sign
        rw [hfind] at hk
        cases hk)
  | some k =>
      exact k

/-- The chosen first-match index bears the requested sign. -/
theorem StrongSpernerLabel.firstSignIndex_sound
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (hsolution : S.IsSolution points)
    (i : Fin N) (sign : Bool) :
    S.label (points (S.firstSignIndex points hsolution i sign)) i =
      sign := by
  have hfind : ∃ k : Fin K,
      S.firstSignIndex? points i sign = some k :=
    S.firstSignIndex?_exists_of_solution points hsolution i sign
  obtain ⟨k, hk⟩ := hfind
  have hselected : S.firstSignIndex points hsolution i sign = k := by
    unfold StrongSpernerLabel.firstSignIndex
    split
    · rename_i hnone
      have hbad : (none : Option (Fin K)) = some k := hnone.symm.trans hk
      cases hbad
    · rename_i chosen hchosen
      exact Option.some.inj (hchosen.symm.trans hk)
  rw [hselected]
  exact S.firstSignIndex?_sound points i sign k hk

/-- For each coordinate, choose the first index of each sign. The left
half of the finite sum indexes negative witnesses and the right half
positive witnesses. -/
def StrongSpernerLabel.twoSignIndices
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (hsolution : S.IsSolution points) :
    Fin (N + N) → Fin K :=
  Fin.addCases
    (fun i => S.firstSignIndex points hsolution i false)
    (fun i => S.firstSignIndex points hsolution i true)

/-- The selected answer has exactly `2N` points, independent of the
number of copies in the original answer. -/
def StrongSpernerLabel.twoSignPoints
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (hsolution : S.IsSolution points) :
    Fin (N + N) → Fin N → Fin M :=
  fun j => points (S.twoSignIndices points hsolution j)

/-- Subselecting points cannot violate the unit-cluster condition. -/
theorem StrongSpernerLabel.twoSignPoints_cluster
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (hsolution : S.IsSolution points) :
    StrongSpernerLabel.IsCluster
      (S.twoSignPoints points hsolution) := by
  intro a b i
  exact hsolution.1
    (S.twoSignIndices points hsolution a)
    (S.twoSignIndices points hsolution b) i

/-- The selected negative point for coordinate `i` has a negative label. -/
theorem StrongSpernerLabel.twoSignPoints_negative
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (hsolution : S.IsSolution points)
    (i : Fin N) :
    S.label
      (S.twoSignPoints points hsolution (Fin.castAdd N i)) i = false := by
  simpa only [StrongSpernerLabel.twoSignPoints,StrongSpernerLabel.twoSignIndices,
    Fin.addCases_left] using S.firstSignIndex_sound points hsolution i false

/-- The selected positive point for coordinate `i` has a positive label. -/
theorem StrongSpernerLabel.twoSignPoints_positive
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (hsolution : S.IsSolution points)
    (i : Fin N) :
    S.label
      (S.twoSignPoints points hsolution (Fin.natAdd N i)) i = true := by
  simpa only [StrongSpernerLabel.twoSignPoints,StrongSpernerLabel.twoSignIndices,
    Fin.addCases_right] using S.firstSignIndex_sound points hsolution i true

/-- Exactly two sign witnesses per coordinate suffice for the paper's
StrongSperner answer relation. -/
theorem StrongSpernerLabel.twoSignPoints_solution
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (hsolution : S.IsSolution points) :
    S.IsSolution (S.twoSignPoints points hsolution) := by
  refine ⟨S.twoSignPoints_cluster points hsolution, ?_⟩
  intro i sign
  cases sign with
  | false =>
      exact ⟨Fin.castAdd N i,
        S.twoSignPoints_negative points hsolution i⟩
  | true =>
      exact ⟨Fin.natAdd N i,
        S.twoSignPoints_positive points hsolution i⟩

end FairDivision.FE.Hardness
