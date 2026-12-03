import EF1FPO.StronglyPolynomial.ReplayGeometry
import EF1FPO.StronglyPolynomial.NativeSearchSetup

/-! Short live matrix and center entries follow from the verified mathematical
ellipsoid trajectory at the current trial. -/

set_option autoImplicit false
namespace EF1FPO.V5ReplayPairRAM.TrialReplay

open OAI.Optimization.LinearProgramming RAM
open V5NativeShortQuery (System source capM)
open V5NativeSearchSetup (layout)
open EF1FPO.StronglyPolynomial.ShortPacking (live)

theorem live_width {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (k : ℕ) (m : Mem)
    (dim : 2 ≤ D) (positive : ∀ i, 0 < r i)
    (ready : V5EllipsoidNativeSearch.Ready r (source G (V5TightPathsRAM.Reader.roster n D)) (layout D) k m) :
    ∀ j, live m j → (j < (layout D).a ∨ (layout D).a+D ≤ j) →
      ratBits (m.data j) ≤ V5EllipsoidStepRAM.width D (capM n) k := by
  let L := layout D
  let src := source G (V5TightPathsRAM.Reader.roster n D)
  let q := V5EllipsoidNativeSearch.query r src
  let B := 60+6*k+14*D
  have legal : ∀ z a, q z = .inr a → V5SignSearch.Failed r (capM n) z a :=
    fun z a h => V5ExactSearch.query_sound r positive src z a h
  obtain ⟨ash,csh⟩ := V5SignSearch.searchState_encoding_size dim r q legal k
  have sz (x : ℚ) (h : Lax759944.BinaryWordEncoding.bitSize
      (Lax109476.RationalEncoding.encodeRational x) ≤ B) : ratBits x ≤ V5EllipsoidStepRAM.width D (capM n) k := by
    have hx := (Lax109476Proofs.EncodingSize.rational_size_bounds x).2.trans h
    have hh : V5RamSize.Height B x :=
      ⟨(Nat.size_le.mp (by omega : x.num.natAbs.size ≤ B)).le,
        (Nat.size_le.mp (by omega : x.den.size ≤ B)).le⟩
    apply hh.ratBits.trans
    unfold V5EllipsoidStepRAM.width V5EllipsoidMatrix.width V5EllipsoidMatrix.rawHeight
      V5EllipsoidStepRAM.matrixHeight V5EllipsoidSqrtBounds.gridExponent
    dsimp [B]
    omega
  have i3 : m.index 3 = L.A := ready.1.2.1
  have i5 : m.index 5 = L.u := ready.1.2.2.2.1
  have i6 : m.index 6 = L.c := ready.1.2.2.2.2.1
  have i7 : m.index 7 = L.C := ready.1.2.2.2.2.2.1
  have d1 : L.A+D*D=L.a := rfl
  have d2 : L.a+D=L.u := rfl
  have d3 : L.c+D=L.C := rfl
  have posD : 0 < D := by omega
  intro j hLive hNormal
  change j < L.a ∨ L.a+D ≤ j at hNormal
  unfold live at hLive
  rw [i3,i5,i6,i7] at hLive
  rcases hLive with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · let off := j-L.A
    have bound : off < D*D := by dsimp [off]; omega
    let a : Fin D := ⟨off/D,(Nat.div_lt_iff_lt_mul posD).mpr bound⟩
    let b : Fin D := ⟨off%D,Nat.mod_lt _ posD⟩
    have key : a.val*D+b.val = off := by
      simpa [a,b,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div off D
    have eq : j = L.A+a.val*D+b.val := by dsimp [off] at key; omega
    rw [eq]
    change ratBits (V5EllipsoidStepRAM.matrix D L m a b) ≤ _
    rw [ready.2.1]
    exact sz _ (ash a b)
  · let a : Fin D := ⟨j-L.c,by omega⟩
    have eq : j = L.c+a.val := by dsimp [a]; omega
    rw [eq]
    change ratBits (V5EllipsoidStepRAM.center D L m a) ≤ _
    rw [ready.2.2]
    exact sz _ (csh a)

end EF1FPO.V5ReplayPairRAM.TrialReplay
