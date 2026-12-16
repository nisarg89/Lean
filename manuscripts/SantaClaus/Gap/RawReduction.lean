import SantaClaus.Gap.FieldSource
import SantaClaus.Gap.RawArithmetic
import SantaClaus.Gap.Finalize
import SantaClaus.Gap.RowWriter
import SantaClaus.Gap.NetworkWriter

/-! The two instance constructions from the same padded scalar reader. -/
noncomputable section
namespace SantaClaus
open QueryNetwork

-- uses: suppliesFields rowData_exact rowData_fp writePair_runs regularBudgetBounds renderTime
theorem targetsOfFields (input : ReadsPadded false) : PreparesTargets := by
  obtain ⟨e,u,d,M,B,hd,hB,gen⟩ := suppliesFields input
  obtain ⟨r,a⟩ := hd.rowData_fp u
  obtain ⟨T,C,k,run⟩ := RowData.writePair_runs r a
  obtain ⟨K,hK,clock⟩ := renderTime hB C k
  refine ⟨e,u,compose M T,K,lt_of_lt_of_le (by norm_num) hK,?_⟩
  intro x hx hh
  obtain ⟨p,J,s,L,G,w,hJ,hb,hp,he,hr,hm⟩ := gen x hx hh
  let : NeZero J := hJ
  have b : RegularBudget G x.d x.K x.H := hb
  let hD := G.largeD (regularBudgetBounds G b).1
  obtain ⟨fit,factor⟩ := RawFields.rowData_exact hr hD
  have out := run w fit hD
  rw [factor] at out
  exact ⟨p,J,s,L,G,hJ,b,hp,he,clock hx.2.1 hm out⟩

-- uses: targetsOfFields allocationOfTargets NetworkWriter.allocation_runs
theorem allocationOfFields (input : ReadsPadded false) :
    ∃ (c C : ℝ) (M : Machine), 0 < c ∧ 0 < C ∧
      ∀ x : GapSource, GapValid x → x.K ^ x.d ≤ x.H →
      ∃ (I : Inst) (A : ℕ), GapOutput x I A c C ∧
        Runs M (gapBits x) (pack [encode I, natBits A]) ((2 : ℝ) ^ (C * x.H)) := by
  exact allocationOfTargets (targetsOfFields input) NetworkWriter.allocation_runs

-- uses: targetsOfFields schedulingOfTargets NetworkWriter.schedule_runs
theorem schedulingOfFields (input : ReadsPadded false) :
    ∃ (c C : ℝ) (P : Machine), 0 < c ∧ 0 < C ∧
      ∀ x : GapSource, GapValid x → x.d = 3 → x.K ^ 3 ≤ x.H →
      ∃ (s : ScheduleInput) (A D : ℕ), SchedGap x s A D ∧
        (2 : ℝ) ^ (c * x.H / (x.K : ℝ) ^ 3) ≤ A ∧
        Runs P (gapBits x) (pack [schedBits s, natBits A]) ((2 : ℝ) ^ (C * x.H)) := by
  apply schedulingOfTargets (targetsOfFields input)
  obtain ⟨M,C,d,h⟩ := NetworkWriter.schedule_runs
  exact ⟨M,C,d,fun N t A _ => h N t A⟩

end SantaClaus
