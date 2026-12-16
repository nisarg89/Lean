import SantaClaus.Gap.RawFields
import SantaClaus.Gap.RegularBudget
import SantaClaus.Gap.SourcePadding

/-! The same padded word is used for the regular code lengths and for the
short code lengths in the Steiner reduction. -/
noncomputable section
namespace SantaClaus
open QueryNetwork

def FieldDomain (short : Bool) (x : GapSource) : Prop :=
  if short then x.d = 3 ∧ x.K^2 ≤ x.H else x.K^x.d ≤ x.H

def FieldBudget (short : Bool) (x : GapSource) {p : CodePair} {J s L : ℕ}
    (G : QueryNetwork p J s L) : Prop :=
  if short then ShortBudget G x.K x.H else RegularBudget G x.d x.K x.H

def ReadsPadded (short : Bool) : Prop :=
  ∃ (e : CodeField ≃ Fin 16384) (u : CodeFieldˣ ≃ Fin 16383) (d : Word → RawFields),
    RawFields.Computable e d ∧
    ∀ x : GapSource, GapValid x → FieldDomain short x → ∀ pad : Word, 2^(2^60*x.H) ≤ pad.length →
      ∃ (p : CodePair) (J s L : ℕ) (G : QueryNetwork p J s L),
        NeZero J ∧ FieldBudget short x G ∧ p.Good ∧ (gapYes x ↔ G.hasZero) ∧
          (d (frame (gapBits x) ++ pad)).Fits G e u

def SuppliesFields (short : Bool) : Prop :=
  ∃ (e : CodeField ≃ Fin 16384) (u : CodeFieldˣ ≃ Fin 16383) (d : Word → RawFields)
    (M : Machine) (B : ℝ), RawFields.Computable e d ∧ 0 < B ∧
    ∀ x : GapSource, GapValid x → FieldDomain short x →
      ∃ (p : CodePair) (J s L : ℕ) (G : QueryNetwork p J s L) (w : Word),
        NeZero J ∧ FieldBudget short x G ∧ p.Good ∧ (gapYes x ↔ G.hasZero) ∧
          (d w).Fits G e u ∧ Runs M (gapBits x) w (2^(B*x.H))

-- uses: sourcePadding
theorem suppliesFields {short : Bool} (h : ReadsPadded short) : SuppliesFields short := by
  obtain ⟨e,u,d,hd,read⟩ := h
  obtain ⟨M,B,hB,time⟩ := sourcePadding
  refine ⟨e,u,d,M,B,hd,hB,?_⟩
  intro x hx hdom
  have hK : x.K^2 ≤ x.H := by
    cases short
    · have h₂ : 2 ≤ x.d := by
        rcases hx.2.2.2 with ⟨he,_⟩ | ⟨he,_⟩ <;> omega
      exact (Nat.pow_le_pow_right hx.1 h₂).trans hdom
    · exact hdom.2
  obtain ⟨p,J,s,L,G,hJ,b,hp,he,fit⟩ :=
    read x hx hdom (List.replicate (2^(2^60*x.H)) true) (by rw [List.length_replicate])
  exact ⟨p,J,s,L,G,sourcePad x,hJ,b,hp,he,fit,time x hx hK⟩

end SantaClaus
