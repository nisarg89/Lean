import SantaClaus.Gap.FieldCaps
import SantaClaus.Gap.WireReader
import SantaClaus.Gap.RawPlanFP
import SantaClaus.Gap.SelectedPlan

/-! Assemble the two input formats and the two code lengths on padded words. -/
noncomputable section
namespace SantaClaus
open Complexity QueryNetwork FFE

namespace ListData

def target (short : Bool) (r : ListData) := fieldTarget short r.d r.K r.H

theorem Computable.target_fp {r : Word → ListData} (hr : Computable r)
    (short : Bool) : UnaryFn (fun w => target short (r w)) := by
  have round {a b : Word → ℕ} (ha : UnaryFn a) (hb : UnaryFn b) :
      UnaryFn (fun w => roundQuotient (a w) (b w)) :=
    ((ha.add hb).sub (UnaryFn.const 1)).div hb
  have hshort := round ((UnaryFn.const 65536).mul hr.budget) (hr.q_fp.pow_const 2)
  cases short
  · exact UnaryFn.ite (FPPred.eq hr.mode (UnaryFn.const 3))
      (((UnaryFn.const 1024).mul ((UnaryFn.const 2).mul hr.q_fp)).max hshort)
      (round ((UnaryFn.const 1024).mul hr.budget) (hr.lists.pow_const 3))
  · exact hshort

variable {r : ListData} {x : GapSource} {short : Bool} {p : CodePair}
    (hr : r.Fits x) (hv : GapValid x) (hd : FieldDomain short x)
    (hp : p.Good) (hl : target short r ≤ p.r) (hu : p.r ≤ 16256 * target short r)

include hr hv hd hp hl hu

theorem Fits.packed {cap : ℕ} (hc : 2^(2^60*x.H) ≤ cap) :
    Packed x p.k (r.selectPlan p.k cap) := by
  have hk : p.r/16 ≤ p.k := by have := hp.2.2.1; omega
  obtain ⟨_,_,hh,hcap⟩ := fieldTargetBounds hv hd
  unfold target at hl hu
  rw [hr.mode,hr.lists,hr.budget] at hl hu
  rcases hv.2.2.2 with ⟨he,_⟩ | ⟨he,_⟩
  · have hs : shortCodeLength x.K x.H ≤ p.r := by
      apply le_trans _ hl
      simp only [fieldTarget,regularCodeLength,he,ite_true]
      split
      · exact le_rfl
      · exact le_max_right _ _
    obtain ⟨hs',hb⟩ := shortPacking hv.1 hh hs
    exact hr.plan_eq hv he hh (hs'.trans (Nat.mul_le_mul_left _ hk)) hb (hcap.trans hc)
  · cases short
    · change x.K^x.d ≤ x.H at hd
      rw [he] at hd hl hu
      have hm := (regularXOR hv.1 hd hl hu).2
      exact hr.plan_xor hv he (hm.trans (Nat.mul_le_mul_left _ hk))
    · exact False.elim (by have := hd.1; omega)

theorem Fits.planBudget {A : MatrixPlan} (h : Packed x p.k A) :
    FieldBudget short x ((MatrixPlan.layout p h.geometry).network hp) := by
  unfold target at hl hu
  rw [hr.mode,hr.lists,hr.budget] at hl hu
  cases short
  · refine ⟨hv.1,hd,?_,hl,hu,fun i => h.counts i i.isLt⟩
    rcases h.shape with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
    · exact .inl ⟨h₁,h₂,congrArg Nat.succ h₃⟩
    · exact .inr ⟨h₁,h₂,congrArg Nat.succ h₃⟩
  · obtain ⟨h₁,h₂⟩ := (show x.d = 3 ∧ x.K^2 ≤ x.H from hd)
    obtain ⟨_,hJ,ha⟩ := h.shape.resolve_right (fun h4 => by have := h4.1; omega)
    exact ⟨hv.1,h₂,hJ,congrArg Nat.succ ha,hl,hu,fun i => h.counts i i.isLt⟩

end ListData

namespace PaddedPlan

def Generator (e : Alphabet) : Prop :=
  ∀ {r : Word → ℕ}, UnaryFn r →
    ∃ F : Word → Word, F ∈ FP ∧ ∀ w, ∃ p : CodePair,
      r w ≤ p.r ∧ (1 ≤ r w → p.r ≤ 16256 * r w) ∧ p.Good ∧
      F w = codeBits e p

def data (e : Alphabet) (u : CodeFieldˣ ≃ Fin 16383) (r : ListData)
    (cap : ℕ) (w : Word) :=
  let c := CodeData.read e cap w
  (r.selectPlan c.k cap).raw c cap e u

theorem data_fp (e : Alphabet) (u : CodeFieldˣ ≃ Fin 16383)
    {r : Word → ListData} (hr : ListData.Computable r) {f : Word → Word} (hf : f ∈ FP) :
    RawFields.Computable e (fun w => data e u (r w) w.length (f w)) := by
  have hb : UnaryFn (fun w : Word => w.length) := UnaryFn.length id_mem_FP
  have hc := CodeData.read_fp e hb hf
  exact (hr.select_fp e hc.leftRows hb).raw_fp hc hb u

theorem data_correct (e : Alphabet) (u : CodeFieldˣ ≃ Fin 16383)
    {r : ListData} {x : GapSource} {short : Bool} {p : CodePair}
    (hr : r.Fits x) (hv : GapValid x) (hd : FieldDomain short x) (hp : p.Good)
    (hl : ListData.target short r ≤ p.r) (hu : p.r ≤ 16256 * ListData.target short r)
    {cap : ℕ} (hc : 2^(2^60*x.H) ≤ cap) :
    ∃ (J s L : ℕ) (G : QueryNetwork p J s L),
      NeZero J ∧ FieldBudget short x G ∧ (gapYes x ↔ G.hasZero) ∧
        (data e u r cap (codeBits e p)).Fits G e u := by
  have hb : p.r ≤ cap := by
    apply hu.trans
    rw [ListData.target,hr.mode,hr.lists,hr.budget]
    exact (fieldTargetBounds hv hd).2.1.trans hc
  have hcode := CodeData.read_fits e hp hb
  have ha := hr.packed hv hd hp hl hu hc
  let _ := ha.stages
  have budget := hr.planBudget hv hd hp hl hu ha
  let G := (MatrixPlan.layout p ha.geometry).network hp
  obtain ⟨hcap,hD⟩ := fieldTokenBound G hv hd budget
  refine ⟨_,_,_,G,ha.stages,budget,ha.selections.trans
    (MatrixPlan.satisfiable_iff p ha.geometry hp),?_⟩
  unfold data
  dsimp only
  rw [hcode.leftRows]
  exact MatrixPlan.rawFits e u ha.geometry hcode hp (hcap.trans hc) hD

theorem build (g : ∀ e, Generator e) (short : Bool) : ReadsPadded short := by
  classical
  let _ : Fintype CodeField := Fintype.ofFinite _
  have hq : Nat.card CodeField = 16384 := GaloisField.card 2 14 (by decide)
  let e : Alphabet := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,hq])
  let u : CodeFieldˣ ≃ Fin 16383 := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,Nat.card_units,hq])
  obtain ⟨r,hr,read⟩ := ListData.existsReader
  obtain ⟨F,hF,hout⟩ := g e (hr.target_fp short)
  refine ⟨e,u,fun w => data e u (r w) w.length (F w),data_fp e u hr hF,?_⟩
  intro x hv hd pad hpad
  let w := frame (gapBits x) ++ pad
  obtain ⟨ht,_,hh,he⟩ := fieldTargetBounds hv hd
  have hw : 2^(2^60*x.H) ≤ w.length := by
    rw [show w = frame (gapBits x) ++ pad from rfl,List.length_append]
    exact hpad.trans (Nat.le_add_left _ _)
  have hx : (r w).Fits x := read x hv hh pad
    ((Nat.pow_le_pow_right (by decide) (by omega : x.H ≤ 8*x.H)).trans (he.trans hpad))
  have ht' : 1 ≤ ListData.target short (r w) := by
    rw [ListData.target,hx.mode,hx.lists,hx.budget]
    exact ht
  obtain ⟨p,hl,hu,hp,hv'⟩ := hout w
  obtain ⟨J,s,L,G,hJ,b,hsel,hfit⟩ := data_correct e u hx hv hd hp hl (hu ht') hw
  refine ⟨p,J,s,L,G,hJ,b,hp,hsel,?_⟩
  change (data e u (r w) w.length (F w)).Fits G e u
  rwa [hv']

end PaddedPlan
end SantaClaus
