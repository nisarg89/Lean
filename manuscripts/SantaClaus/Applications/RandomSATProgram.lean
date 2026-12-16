import SantaClaus.Hardness.SATPower
import SantaClaus.Applications.MinRandomContracts
import SantaClaus.Applications.RandomBuilder

/-! Compose an explicit SAT gap packet with the one-sided approximation test.
The packet includes the cost of the small-input branch. -/
noncomputable section
namespace SantaClaus.RandomSATProgram

-- uses: scoreTest randomTrial Scale.Call.trans Scale.Call.size RunEnvelope.poly SATInputCost.length SATEnvelope.size Scale.Small.add Scale.Small.poly HaltsBy.mono Runs.pos
theorem decide {u : SizeMode} {α f : ℕ → ℝ} (hf : SATEnvelope.Growth f)
    (hp : SATEnvelope.Packet u α hf) (hc : Trial.Check) (ha : RandomApprox u α) :
    RandomSATTime (fun n => (2:ℝ)^f n) := by
  obtain ⟨w,hw,ht⟩ := hp
  obtain ⟨B,M,check,C,d,hc',hB⟩ := scoreTest hc ha
  let post (s : SATInput) (v : Word) := ∃ (q : Word) (T : ℕ),
    v = pack [q,List.replicate T true] ∧ TrialClaim M check (satYes s) q T
  have test : Poly w post := by
    refine ⟨B,C,d,?_⟩
    intro s
    obtain ⟨q,T,hq,h⟩ := hB _ _ (ht s)
    exact ⟨_,hq,q,T,rfl,h⟩
  obtain ⟨z,hz,he⟩ := RunEnvelope.poly hw.size test
  obtain ⟨P,t,hsmall,hr⟩ := hw.trans hz
  obtain ⟨Z,A,e,hZ⟩ := randomTrial P M hc'
  have hl := SATInputCost.length (SATEnvelope.size hf)
  obtain ⟨L,r,hL⟩ := (hl.add hsmall).poly
    (fun s => add_nonneg (by positivity) (hr s).pos.le) A e
  refine ⟨Z,L,r,fun s => ?_⟩
  obtain ⟨q,T,hq,h⟩ := he s
  have run := hr s
  rw [hq] at run
  obtain ⟨htime,hok⟩ := hZ _ _ _ _ _ run h
  exact ⟨htime.mono (hL s),hok⟩

end SantaClaus.RandomSATProgram
