import SantaClaus.Applications.RandomBuilder
import SantaClaus.Applications.MinRandomTime
import SantaClaus.Hardness.Effective

/-! One-sided effective parameterized approximation. -/
noncomputable section
namespace SantaClaus
open Trial

set_option maxHeartbeats 1200000 in
-- endpoint
-- uses: Trial.builder scoreVerifier scoreTest Trial.graph_read Trial.fixed_scale Trial.prepare Trial.constructor_run Trial.margin Trial.graph_yes randomTrial MinGroup.graphPolynomial
theorem randomizedEffective (u : SizeMode) (α : ℕ → ℝ) :
    Effective α → RandomApprox u α → RandomCliqueFPT := by
  rintro ⟨_,τ,hτ,limit⟩ alg
  obtain ⟨B⟩ := Trial.builder
  obtain ⟨R⟩ := graph_read
  obtain ⟨δ,hδ,prep⟩ := prepare B R hτ
  obtain ⟨T,clock,len,charge,exponent⟩ := fixed_scale B hτ hδ (Computable.const 0) 1
  let H := timeHeight B τ
  let input := fun G => pack [(graph G).bits,natBits (graph G).k,natBits (H G)]
  have setup : T.Call cliqueBits input := by
    refine (prep T len charge).map frameRest_fp ?_
    intro G
    exact (frame_split _ _).2
  have small : T.Small (fun G => (2:ℝ)^((B.C:ℝ)*H G)) := by
    apply exponent.mono
    intro G
    rw [← Nat.cast_mul,Real.rpow_natCast]
    simp [H]
  have construct (G : CliqueInput) :
      ∃ w, Runs B.M (input G) w ((2:ℝ)^((B.C:ℝ)*H G)) ∧ ScoreReady u α (IsCliqueYes G) w := by
    obtain ⟨w,hw,out⟩ := constructor_run B R τ G
    refine ⟨w,hw,?_⟩
    rw [← graph_yes G]
    rcases out with he | ⟨I,A,eq,hi,hn,ha,hA,sizes,price,yes,no⟩
    · exact Or.inl he
    refine Or.inr ⟨I,A,eq,hi,hn,ha,hA,?_,yes,no⟩
    rw [R.degree G] at price
    let k := (graph G).k
    let b := accuracy B.C 6 k
    have hb : 0 < b := accuracy_pos B.pos (R.start G)
    have reserve : Trial.reserve B.C 6 k (τ b) ≤ H G := Nat.le_add_left _ _
    obtain ⟨cut,fit⟩ := Trial.margin B.pos (R.start G) (sizeOfSC_pos u I) ha
      reserve (sizes u).1 (sizes u).2 price
    apply le_trans _ fit
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    exact ((limit b hb).2 _ cut).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  choose w build ready using construct
  have call : T.Call cliqueBits w := setup.trans ⟨B.M,_,small,build⟩
  obtain ⟨A,M,check,C,r,hc,test⟩ := scoreTest scoreVerifier alg
  choose packet ticks write claim using fun G => test _ _ (ready G)
  have packets : T.Call cliqueBits (fun G => pack [packet G,List.replicate (ticks G) true]) :=
    call.trans ⟨A,_,call.size.poly (fun _ => Nat.cast_nonneg _) C r,write⟩
  obtain ⟨P,F,d,hF,launch⟩ := clock _ packets
  obtain ⟨N,U,e,fire⟩ := randomTrial P M (check := check) hc
  obtain ⟨V,v,hV,bound⟩ := MinGroup.graphPolynomial hF d U e
  refine ⟨N,V,v,hV,?_⟩
  intro G
  obtain ⟨ht,yes,no⟩ := fire _ _ _ _ _ (launch G) (claim G)
  exact ⟨ht.mono (bound G),yes,no⟩

end SantaClaus
