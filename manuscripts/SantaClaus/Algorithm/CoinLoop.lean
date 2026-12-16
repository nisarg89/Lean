import SantaClaus.Algorithm.FixCoin
import SantaClaus.Algorithm.CoinKeys
import SantaClaus.Algorithm.SupportedSchedule

/-! The conditional-expectation loop processes all keys in reverse numbering order. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable {s : ExchangeInput} (T : History s → ExchangeTree.Flow s) (A : Parts s)
    (x : Agent s → ℝ)

def fixMany : List (CoinKey s) → CoinPlan s
  | [] => meanSchedule T
  | w :: ws => fixCoin T A x (fixMany ws) w.1.1 w.2

theorem fixMany_spec (h : Feasible T) (L : List (CoinKey s)) :
    let p := fixMany T A x L
    SupportedSchedule T p ∧
      selectionMark T A x p ≤ selectionMark T A x (meanSchedule T) ∧
      ∀ w ∈ L, p w.1.1 w.2 = 0 ∨ p w.1.1 w.2 = 1 := by
  induction L with
  | nil =>
    simp only [fixMany]
    exact ⟨supported_mean h, le_rfl, by simp⟩
  | cons w L ih =>
    let q := fixMany T A x L
    let r := fixCoin T A x q w.1.1 w.2
    have hs : SupportedSchedule T q := ih.1
    have hp := hs w.1.1 w.1.2 w.2
    have hz : r w.1.1 w.2 = 0 ∨ r w.1.1 w.2 = 1 := by
      unfold r fixCoin
      split <;> simp [vary]
    have ho (u : History s) (i : Agent s) (hne : ¬(u = w.1.1 ∧ i = w.2)) :
        r u i = q u i := by
      unfold r fixCoin
      split <;> simp [vary,hne]
    have hf : SupportedSchedule T r := by
      intro u hu i
      by_cases he : u = w.1.1 ∧ i = w.2
      · rw [he.1,he.2]
        refine ⟨?_,?_,?_⟩
        · rcases hz with hv|hv <;> simp [hv]
        · rcases hz with hv|hv <;> simp [hv]
        intro ht
        have hn := hp.2.2 ht
        simp [r,fixCoin,hn,vary]
      · rw [ho u i he]
        exact hs u hu i
    refine ⟨hf,(fixCoin_small T A x q w.1.1 w.2 ⟨hp.1,hp.2.1⟩).trans ih.2.1,?_⟩
    intro a ha
    change r a.1.1 a.2 = 0 ∨ r a.1.1 a.2 = 1
    by_cases he : a.1.1 = w.1.1 ∧ a.2 = w.2
    · rw [he.1,he.2]
      exact hz
    rw [ho _ _ he]
    apply ih.2.2 a
    exact (List.mem_cons.mp ha).resolve_left fun heq => he (by rw [heq]; simp)

theorem fixMany_binary (h : Feasible T) : BinarySchedule (fixMany T A x (coinKeys s)) := by
  intro u hu i
  exact (fixMany_spec T A x h (coinKeys s)).2.2 (⟨u,hu⟩,i) (coinKeys_all _ _)

end SantaClaus
