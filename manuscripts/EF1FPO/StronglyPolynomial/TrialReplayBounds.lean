import EF1FPO.StronglyPolynomial.ReplayPlacement

/-! Replay arithmetic uses the true factor height and the independently
bounded short ellipsoid center. -/
set_option autoImplicit false
namespace EF1FPO.V5ReplayPairRAM.TrialReplay

open OAI.Optimization.LinearProgramming RAM
open V5NativeShortQuery (System centre capM)
open V5RamSize (Height)
open V5NativeSearchSetup (layout)
open EF1FPO.StronglyPolynomial RuntimeWorkspace ShortPacking

theorem center_height {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (k : ℕ)
    (dim : 2 ≤ D) (positive : ∀ i, 0 < r i) :
    ∀ i, Height (V5ShortScaleRAM.height D k) (centre r G (roster n D) k i) := by
  let src := V5NativeShortQuery.source G (roster n D)
  let ask := V5ExactSearch.query r src
  have legal : ∀ q a, ask q = .inr a → V5SignSearch.Failed r (capM n) q a :=
    fun q a h => V5ExactSearch.query_sound r positive src q a h
  intro i
  exact V5EllipsoidSqrtBounds.of_size ((V5ShortTrialEnvelope.sign_sizes dim r ask legal k).2 i)

def pairWidth (n D k H : ℕ) : ℕ :=
  max (3+2*((V5ShortScaleRAM.height D k+1)*(capM n)))
    (max (3+2*(H*(capM n))) (3+2*(capM n)))

theorem pair_width {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (k H W : ℕ)
    (dim : 2≤D) (positive : ∀ i, 0<r i) (factors : ∀ i, Height H (r i))
    (wide : pairWidth n D k H ≤ W) :
    ∃ A Q K, Width r (centre r G (roster n D) k) (capM n) A Q K W := by
  refine ⟨H,V5ShortScaleRAM.height D k,capM n,⟨factors,center_height r G k dim positive,?_,?_,?_,?_⟩⟩
  · exact Nat.lt_two_pow_self.le
  · exact (le_max_left _ _).trans wide
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans wide)
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans wide)

theorem geometry_of_ready {n D : ℕ} (r : Fin D → ℚ) (G : System n D)
    (k : ℕ) (anchor : ℕ → ℕ) (u : Mem)
    (dim : 2≤D) (positive : ∀ i, 0<r i)
    (ready : V5EllipsoidNativeSearch.Ready r (V5NativeShortQuery.source G (roster n D))
      (layout D) k (restoredHeaders u))
    (valid : (layout D).Valid D) (low : LowLayout (restoredHeaders u) (limitCap D n))
    (held : ∀ j ∈ stableIndices, (restoredHeaders u).index j = anchor j)
    (short : ∀ j ≤ V5EllipsoidNativeSearch.indexCap, (restoredHeaders u).index j ≤ searchBase D n) :
    State r G anchor k u := by
  refine ⟨by change 310 < 1024; decide,low,valid,ready,held,short,?_⟩
  intro j _ live other
  exact live_width r G k _ dim positive ready j live other

end EF1FPO.V5ReplayPairRAM.TrialReplay
