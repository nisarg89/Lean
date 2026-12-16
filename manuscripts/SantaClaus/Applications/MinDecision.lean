import SantaClaus.Applications.MinGroups
import SantaClaus.Gap.Finalize

/-! Turn a grouped minimization construction into a decision procedure.
The algorithm receives the first field. The cost checker sees the full
package followed by the answer. Empty outputs are negative certificates. -/
noncomputable section
namespace SantaClaus.MinGroup
open Complexity
open scoped Classical

structure Job (d : ℕ) (R : GapSource → Word → Prop) (good : Source → ℕ → ℕ → Prop) where
  s : Source
  t : ℕ
  H : ℕ
  w : Word
  valid : Allowed s d t H
  margin : good s t H
  result : Result R s t H w

def Solves (d : ℕ) (good : Source → ℕ → ℕ → Prop) : Prop :=
  ∃ (P : Machine) (C : ℕ), 0 < C ∧ ∀ (s : Source) (t H : ℕ), Allowed s d t H →
    good s t H → Decision P (EqualityMachine.input s t H) s.yes ((2:ℝ)^((C:ℝ)*H))

variable {d : ℕ} {R : GapSource → Word → Prop} {good : Source → ℕ → ℕ → Prop}

-- uses: Poly.bind Poly.retain Poly.skipEmpty poly_of_fp frame_split renderTime
theorem solve (builder : Builder d R) {check : Word → Prop} (hc : FPPred check)
    (algorithm : Poly
      (fun j : {j : Job d R good // j.w ≠ []} => fieldAt j.val.w 0)
      (fun j answer => check (frame j.val.w ++ answer) ↔ j.val.s.yes)) :
    Solves d good := by
  let X := Job d R good
  let W := fun j : X => j.w
  let Y := {j : X // W j ≠ []}
  let post := fun (j : X) (v : Word) => check (frame j.w ++ v) ↔ j.s.yes
  have field : Poly (fun j : Y => j.val.w) (fun j w => w = fieldAt j.val.w 0) :=
    poly_of_fp (fieldAt_fp id_mem_FP (UnaryFn.const 0)) (fun _ => rfl)
  have alg : Poly (fun j : Y => j.val.w) (fun j => post j.val) := by
    apply field.bind
    obtain ⟨A,C,k,run⟩ := algorithm
    refine ⟨A,C,k,?_⟩
    rintro ⟨⟨j,z⟩,hz⟩
    change z = fieldAt j.val.w 0 at hz
    subst z
    exact run j
  have guarded := Poly.skipEmpty (enc := W) (post := post) alg
  have decode : Poly W (fun j w => w = [decide j.s.yes]) := by
    apply guarded.retain.bind
    have pos := FPPred.lt (UnaryFn.const 0) (UnaryFn.length frameBody_fp)
    apply poly_of_fp (pos.and hc).flag_mem_FP
    rintro ⟨⟨j,z⟩,answer,hz,correct⟩
    change z = frame j.w ++ answer at hz
    change (if j.w = [] then answer = [] else post j answer) at correct
    change [decide (0 < (frameBody z).length ∧ check z)] = [decide j.s.yes]
    rw [hz,(frame_split _ _).1]
    by_cases empty : j.w = []
    · have no : ¬j.s.yes := by
        rcases j.result with ⟨_,no⟩ | ⟨_,_,_,_,_,_,ne,_⟩
        · exact no
        · exact (ne empty).elim
      simp [empty,no]
    · rw [ite_eq_right empty] at correct
      change check _ ↔ _ at correct
      have len := List.length_pos_of_ne_nil empty
      simp [len,correct]
  obtain ⟨A,C,k,run⟩ := decode
  obtain ⟨P,B,hB,b⟩ := builder
  obtain ⟨K,hK,time⟩ := renderTime (by exact_mod_cast hB : (0:ℝ)<B) C k
  obtain ⟨D,hD⟩ := exists_nat_ge K
  refine ⟨compose P A,D,?_,?_⟩
  · exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℝ)<2^60) (hK.trans hD))
  intro s t H hv hg
  obtain ⟨w,hw,result⟩ := b s t H hv
  let j : X := ⟨s,t,H,w,hv,hg,result⟩
  obtain ⟨v,ha,rfl⟩ := run j
  have h := time (hv.2.1.trans hv.2.2.2.1) hw ha
  exact ⟨_,h.mono (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right hD (by positivity))),decide_eq_true_iff⟩

end SantaClaus.MinGroup
