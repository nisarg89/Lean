import SantaClaus.Hardness.UtilityAnswer
import SantaClaus.Hardness.PromiseHard

/-! The two promise decisions share the same machine and the same XP budget. -/
noncomputable section
namespace SantaClaus
open PromiseTest Complexity
open scoped Classical

theorem xp_of_test {T : Scale PromiseInput} {y : PromiseInput → Word}
    (ht : Clock T) (hc : T.Call promiseBits y) {p : Word → Prop} (hp : FPPred p)
    (yes : PromiseInput → Prop) (hok : ∀ x, (yes x → p (y x)) ∧ (promiseNo x → ¬ p (y x))) :
    XP promiseBits promiseParam yes promiseNo := by
  let b (x : PromiseInput) := decide (p (y x))
  have he : T.Call promiseBits (fun x => [b x]) :=
    hc.map hp.flag_mem_FP (fun _ => rfl)
  obtain ⟨M,f,d,hf,hd,run⟩ := ht _ he
  exact ⟨M,f,d,hf,hd,fun x => ⟨b x,run x,
    fun h => decide_eq_true ((hok x).1 h),fun h => decide_eq_false ((hok x).2 h)⟩⟩

set_option maxHeartbeats 1800000 in
theorem xp_of_answer {p : Word → Prop} (hp : FPPred p)
    (hok : ∀ (C : ℕ) (x : PromiseInput) (a : Alloc x.1), Covers C x.1 (promiseParam x) a →
      let y := frame (padded C x) ++ out x.1 a
      (1 ≤ opt x.1 → p y) ∧ (promiseNo x → ¬ p y))
    (h : UniformGuarantee) :
    XP promiseBits promiseParam (fun p => opt p.1 = 1) promiseNo ∧
    XP promiseBits promiseParam (fun p => 1 ≤ opt p.1) promiseNo := by
  obtain ⟨T,C,a,hT,hcall,hcov⟩ := combined h
  have he := fun x => hok C x (a x) (hcov x)
  refine ⟨xp_of_test hT hcall hp _ ?_,xp_of_test hT hcall hp _ he⟩
  exact fun x => ⟨fun hx => (he x).1 hx.ge,(he x).2⟩


theorem promiseXP (h : UniformGuarantee) :
    XP promiseBits promiseParam (fun p => opt p.1 = 1) promiseNo ∧
    XP promiseBits promiseParam (fun p => 1 ≤ opt p.1) promiseNo := by
  exact xp_of_answer answer_fp answer_correct h

theorem parameterizedGap_of_uniform (h : UniformGuarantee) :
    XP promiseBits promiseParam (fun p => opt p.1 = 1) promiseNo ∧
    XP promiseBits promiseParam (fun p => 1 ≤ opt p.1) promiseNo ∧
    WHard promiseBits promiseParam (fun p => opt p.1 = 1) promiseNo := by
  obtain ⟨h₁,h₂⟩ := promiseXP h
  exact ⟨h₁,h₂,promiseHard⟩

end SantaClaus
