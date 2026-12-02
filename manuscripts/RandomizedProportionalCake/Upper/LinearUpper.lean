import RandomizedProportionalCake.Model
import RandomizedProportionalCake.Upper.Rounds
import RandomizedProportionalCake.Upper.BurntRoundAcceptance
import RandomizedProportionalCake.Upper.WeightedRecursion
import RandomizedProportionalCake.SharpBounds

/-! The measured physical rounds supply the capped linear protocol in both modes. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1300000

noncomputable section

namespace RandomizedProportionalCake.Upper.LinearQueries

open FairDivision.Cake

open MeasureTheory SettlementLedger WeightedRecursion
open scoped BigOperators ENNReal

private theorem charge_at_empty {k : ℕ} (pr : Protocol k) (profile : Profile k)
    (policy : CutPolicy k) :
    FiniteCalls.MeanCharge pr profile policy History.empty QueryHistory.empty =
      pr.expectedQueries profile policy := by
  simp [FiniteCalls.MeanCharge,Calls.PrefixCharge,Protocol.expectedQueries,
    Protocol.queryCost,Protocol.run,RunState.queryCount,QueryHistory.empty]

/-- Use locally empty observed round histories, routing each subsequent call
through the real physical prefix inside the weighted recursion. -/
theorem linearUpperOfAvailable (rp : Upper.Parameters.RoundParameters) (hp : rp.Valid)
    (kind : Kind) (h : Rounds.Available rp kind) : LinearUpper kind := by
  obtain ⟨Q,E,hAvail⟩ := h
  choose f gap hf using fun k : {k : ℕ // 2*rp.g≤k} => hAvail k.val k.property
  let p := Parameters.ofRoundParameters rp hp
  let inp (k : ℕ) (w : Weights k) : RoundAcceptance.TrialInput k × History k :=
    ((w,Rounds.minimum w),History.empty)
  let code (k : ℕ) (w : Weights k) : Protocol k :=
    if hk : 2*rp.g≤k then (f ⟨k,hk⟩).protocol (inp k w) else Combine.immediate ⟨0,Fin.elim0⟩
  let decoder (k : ℕ) (z : Weights k × History k) : Weights k :=
    if hk : 2*rp.g≤k then (f ⟨k,hk⟩).amounts (inp k z.1,z.2) else fun _ => 0
  let stepGap (k : ℕ) : ℕ := if hk : 2*rp.g≤k then gap ⟨k,hk⟩ else 0
  have hInp (k : ℕ) : Measurable (inp k) :=
    (measurable_id.prodMk (Rounds.measurable_minimum k)).prodMk measurable_const
  have hCode (k : ℕ) : Calls.MeasurableFamily (code k) := by
    by_cases hk : 2*rp.g≤k
    · exact (by
        simp only [code,dite_eq_left hk]
        exact (f ⟨k,hk⟩).measurable_next.comp
          (((hInp k).comp measurable_fst).prodMk measurable_snd))
    · simp only [code,dite_eq_right hk,Calls.MeasurableFamily,Combine.immediate]
      exact measurable_const
  have hDecode (k : ℕ) : Measurable (decoder k) := by
    by_cases hk : 2*rp.g≤k
    · simp only [decoder,dite_eq_left hk]
      exact (f ⟨k,hk⟩).measurable_amounts.comp
        (((hInp k).comp measurable_fst).prodMk measurable_snd)
    · simp only [decoder,dite_eq_right hk]
      exact measurable_const
  have hCert (k : ℕ) (w : Weights k) (a : ℝ) (hw : Balanced w a)
      (profile : Profile k) (hn : Normalized profile) (policy : CutPolicy k) (hPol : policy.Legal profile)
      (hk : 2*p.g≤k) :
      FiniteCalls.CertifiedAt (stepGap k) (code k w) profile policy History.empty QueryHistory.empty
        ((Q*k:ℕ):ℝ≥0∞)
        (fun H D => Rounds.Correct rp kind w (decoder k (w,H)) profile E H D) := by
    have hK : 2*rp.g≤k := hk
    have hWeights := Rounds.minimum_weights w a (SettlementLedger.trialWeights_of_balanced hw)
    simpa only [code,decoder,stepGap,dite_eq_left hK] using
      (hf ⟨k,hK⟩ (inp k w).1 hWeights profile policy hn hPol History.empty QueryHistory.empty)
  let F : RoundFamily p kind Q E :=
    ⟨fun k => ⟨code k,hCode k⟩,decoder,hDecode,by
      intro k w a profile hk hw hn policy hPol
      obtain ⟨hLegal,hReturn,hTerm,hMean,_⟩ := hCert k w a hw profile hn policy hPol hk
      have hQ : ((Q*k:ℕ):ℝ≥0∞) = ENNReal.ofReal ((Q:ℝ)*k) := by
        rw [← Nat.cast_mul,ENNReal.ofReal_natCast]
      refine ⟨hLegal,hTerm,(charge_at_empty _ _ _).symm.trans_le (hQ ▸ hMean),?_⟩
      intro seed t H D q hRet
      obtain ⟨hComp,hInt,hCuts,hSum,hWeights,hFew,hPartial,hFair⟩ :=
        hReturn seed t H D q hRet
      refine ⟨hComp,(by exact_mod_cast hInt),hCuts,?_,hSum,hFew,hPartial⟩
      intro i
      refine ⟨(hWeights i).1,(hWeights i).2,?_⟩
      cases kind <;> exact hFair i⟩
  exact linearUpperOfRounds p kind Q E (by positivity) (by positivity) F stepGap
    (fun k w a profile hk hw hn policy hPol => (hCert k w a hw profile hn policy hPol hk).2.2.2.2)

end RandomizedProportionalCake.Upper.LinearQueries

namespace RandomizedProportionalCake

/-- The measured ordinary cake trial yields a capped, complete proportional protocol
with linear expected charge and a linear interval bound. -/
theorem cake_linear_upper : LinearUpper .cake := by
  obtain ⟨p,hp⟩ := Upper.Parameters.parameters_exist
  exact Upper.LinearQueries.linearUpperOfAvailable p hp .cake
    (Upper.Rounds.compose_rounds p hp .cake
      ⟨Upper.RoundAcceptance.trialQueryCoeff, Upper.RoundAcceptance.certified_goods_trials p hp⟩)

/-- Theorem 1: the expected Robertson–Webb query complexity of proportional cake
cutting is linear, with complete outputs and a pointwise linear interval bound. -/
theorem cake_queries_theta : LinearSharp .cake :=
  cake_queries_theta_of_linearUpper cake_linear_upper

/-- The measured burnt-cake trial yields the corresponding capped physical protocol. -/
theorem burnt_cake_linear_upper : LinearUpper .burntCake := by
  obtain ⟨p,hp⟩ := Upper.Parameters.parameters_exist
  exact Upper.LinearQueries.linearUpperOfAvailable p hp .burntCake
    (Upper.Rounds.compose_rounds p hp .burntCake
      (Upper.BurntRoundAcceptance.certified_burnt_trials p hp))

/-- Theorem 2: the expected Robertson–Webb query complexity of proportional burnt
cake cutting is linear, with complete outputs and a pointwise linear interval bound. -/
theorem burnt_cake_queries_theta : LinearSharp .burntCake :=
  burnt_cake_queries_theta_of_linearUpper burnt_cake_linear_upper

end RandomizedProportionalCake
