import FairDivision.Definitions

/-! A finite counting bound for one-bit query transcripts. -/

set_option autoImplicit false

namespace FairDivision.Query

open scoped Classical in
/-- For padded one-bit transcripts, at most `2^queries` fixed outputs can contribute successes. -/
theorem card_successes_le_two_pow_mul {Input Output : Type*} (inputs : Finset Input)
    {queries bound : ℕ} (transcript : Input → (Fin queries → Bool))
    (output : (Fin queries → Bool) → Output) (correct : Input → Output → Prop)
    (perOutput : ∀ result, (inputs.filter fun input => correct input result).card ≤ bound) :
    (inputs.filter fun input => correct input (output (transcript input))).card ≤
      2 ^ queries * bound := by
  classical
  let successes := inputs.filter fun input => correct input (output (transcript input))
  calc
    successes.card = ∑ bits : Fin queries → Bool,
        (successes.filter fun input => transcript input = bits).card :=
      Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (f := transcript)
        (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _bits : Fin queries → Bool, bound := by
      refine Finset.sum_le_sum fun bits _ => le_trans (Finset.card_le_card ?_) (perOutput (output bits))
      intro input hinput
      obtain ⟨hsuccess, hbits⟩ := Finset.mem_filter.mp hinput
      obtain ⟨hin, hok⟩ := Finset.mem_filter.mp hsuccess
      exact Finset.mem_filter.mpr ⟨hin, by simpa only [hbits] using hok⟩
    _ = _ := by simp [Nat.mul_comm]


end FairDivision.Query
