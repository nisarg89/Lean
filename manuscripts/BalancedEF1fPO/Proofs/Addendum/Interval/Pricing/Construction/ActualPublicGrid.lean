import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.ActualVertexObservation
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.PublicVertexBank

/-! The addendum's unconditional physically computed Sperner coloring on the original interval instance. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.ActualPublicGrid
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP CRNT.Analysis.SpernerN
abbrev W := List Bool
noncomputable def colour:=PublicVertexBank.lab ActualVertexObservation.colour
noncomputable def owners:=PublicVertexBank.out ActualVertexObservation.owners
theorem physical : PublicVertexBank.frame∈FP ∧ colour∈FP ∧ owners∈FP :=
  PublicVertexBank.physical ActualVertexObservation.physical.1 ActualVertexObservation.physical.2
theorem solves {d m:ℕ} (hm:0 < m) (v:Fin (d+1)→Fin m→ℚ) (lo hi:ℤ) (had:Admissible (d+1) m lo hi) :
    let I:IntegralInput:=⟨d+1,m,Nat.succ_pos d,v,lo,hi,had⟩
    let N:=exactMesh (d+1) m (upperQuota m hi) (NormalizedSeed.V I)
    PublicVertexBank.frame I.word=KuhnMeshFrame.pack I.word d N ∧ 0<N ∧ ∃ l:Pt d N→Fin (d+1),
      (∀p:Pt d N,0 < p.1 (l p)) ∧ (∀p:Pt d N,colour (pair I.word (block (List.ofFn p.1)))=List.replicate (l p).val true) ∧
      ∀c:Cell d N,(∀i,∃k,l (c.vertex k)=i) →
        ∃k,RelationFNP.inner (pair I.word (owners (pair I.word (block (List.ofFn (c.vertex k).1))))) := by
  have observed : PublicVertexBank.Correct ActualVertexObservation.colour ActualVertexObservation.owners :=
    ActualVertexObservation.observed
  exact PublicVertexBank.legal observed hm v lo hi had
end FairDivision.FE.MixedManna.Interval.ActualPublicGrid
