import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnBoundaryDoor

/-!
# Barycentric lattice points on a nested simplex face

The recursive Sperner graph uses the face where the final coordinate is zero.
These maps transport lattice points between that face of the dimension-(d+1)
simplex and the dimension-d simplex. Cell transport and oriented boundary
routing are separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

open CRNT.Analysis.SpernerN

/-- Append a zero barycentric coordinate to a lower-dimensional lattice point. -/
def kuhnFaceEmbed {d q : ℕ} (p : Pt d q) : Pt (d + 1) q :=
  ⟨Fin.snoc p.1 0, by
    rw [Fin.sum_univ_castSucc]
    simpa using p.2⟩

@[simp] theorem kuhnFaceEmbed_castSucc {d q : ℕ}
    (p : Pt d q) (i : Fin (d + 1)) :
    (kuhnFaceEmbed p).1 i.castSucc = p.1 i := by
  simp [kuhnFaceEmbed]

@[simp] theorem kuhnFaceEmbed_last {d q : ℕ}
    (p : Pt d q) :
    (kuhnFaceEmbed p).1 (Fin.last (d + 1)) = 0 := by
  simp [kuhnFaceEmbed]

/-- Forget the final coordinate of a point lying on the final-coordinate-zero face. -/
def kuhnFaceRestrict {d q : ℕ}
    (p : Pt (d + 1) q)
    (hzero : p.1 (Fin.last (d + 1)) = 0) : Pt d q :=
  ⟨fun i => p.1 i.castSucc, by
    have hsum := p.2
    rw [Fin.sum_univ_castSucc] at hsum
    simpa [hzero] using hsum⟩

@[simp] theorem kuhnFaceRestrict_embed {d q : ℕ}
    (p : Pt d q) :
    kuhnFaceRestrict (kuhnFaceEmbed p) (kuhnFaceEmbed_last p) = p := by
  apply Pt.ext
  funext i
  simp [kuhnFaceRestrict]

theorem kuhnFaceEmbed_restrict {d q : ℕ}
    (p : Pt (d + 1) q)
    (hzero : p.1 (Fin.last (d + 1)) = 0) :
    kuhnFaceEmbed (kuhnFaceRestrict p hzero) = p := by
  apply Pt.ext
  funext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · simp [kuhnFaceEmbed, kuhnFaceRestrict]
  · simpa [kuhnFaceEmbed] using hzero.symm

theorem kuhnFaceEmbed_injective {d q : ℕ} :
    Function.Injective (kuhnFaceEmbed (d := d) (q := q)) := by
  intro p p' h
  apply Pt.ext
  funext i
  have hi := congrArg (fun x : Pt (d + 1) q => x.1 i.castSucc) h
  simpa using hi


/-- A proper Sperner coloring restricts to the top-color-zero face:
the top color is impossible there, so the remaining color has a lower
finite index. -/
def kuhnFaceColor {d q : ℕ}
    (C : SpernerColoring (d + 1) q) : SpernerColoring d q where
  color p :=
    ⟨(C.color (kuhnFaceEmbed p)).val, by
      have hpos := C.proper (kuhnFaceEmbed p)
        (C.color (kuhnFaceEmbed p)) rfl
      have hne : C.color (kuhnFaceEmbed p) ≠ Fin.last (d + 1) := by
        intro heq
        rw [heq] at hpos
        simpa using hpos
      have hneval : (C.color (kuhnFaceEmbed p)).val ≠ d + 1 := by
        intro heq
        exact hne (Fin.ext (by simpa using heq))
      have hbound := (C.color (kuhnFaceEmbed p)).isLt
      omega⟩
  proper := by
    intro p i hi
    have hcolor :
        C.color (kuhnFaceEmbed p) = i.castSucc := by
      apply Fin.ext
      have hval := congrArg Fin.val hi
      simpa using hval
    have hpos := C.proper (kuhnFaceEmbed p) i.castSucc hcolor
    simpa using hpos

theorem kuhnFaceColor_castSucc {d q : ℕ}
    (C : SpernerColoring (d + 1) q) (p : Pt d q) :
    ((kuhnFaceColor C).color p).castSucc =
      C.color (kuhnFaceEmbed p) := by
  apply Fin.ext
  rfl

end FairDivision.FE
