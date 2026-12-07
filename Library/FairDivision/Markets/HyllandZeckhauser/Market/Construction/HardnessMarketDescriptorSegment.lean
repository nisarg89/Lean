import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketNumericBlockDescriptors
import Mathlib.Tactic

/-!
# Indexed constant segments of FE descriptor blocks

The costed constant-block writer asks only that its target array has a
fixed value between two adjacent block boundaries.  These small list
lemmas provide that fact for each repeated buyer and good role group,
without reopening the finite market index equivalences.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketDescriptorSegment

/-- A replicate segment is constant at every index between its
boundaries, regardless of the prefix and suffix lists. -/
theorem getElem_append_replicate_append
    {α : Type*} («prefix» suffix : List α)
    (count i : ℕ) (value : α)
    (hstart : «prefix».length ≤ i)
    (hfinish : i < «prefix».length + count) :
    («prefix» ++ List.replicate count value ++ suffix)[i]'(by
      simp only [List.length_append, List.length_replicate]
      omega) = value := by
  have hi : i - «prefix».length < count := by omega
  have hprefix : i < («prefix» ++ List.replicate count value).length := by
    simpa only [List.length_append, List.length_replicate] using hfinish
  rw [List.getElem_append_left hprefix]
  rw [List.getElem_append_right hstart]
  exact List.getElem_replicate _

/-- The same segment lookup in a representation that can be reassociated
before establishing the final indexed list's length. -/
theorem getD_append_replicate_append
    («prefix» suffix : List ℕ) (count i value : ℕ)
    (hstart : «prefix».length ≤ i) (hfinish : i < «prefix».length + count) :
    («prefix» ++ List.replicate count value ++ suffix).getD i 0 = value := by
  have hi : i < («prefix» ++ List.replicate count value ++ suffix).length := by
    simp only [List.length_append, List.length_replicate]
    omega
  rw [List.getD_eq_getElem _ _ hi]
  exact getElem_append_replicate_append «prefix» suffix count i value hstart hfinish

/-- The same property stated using the start and end numbers consumed
by the counted block-fill program. -/
theorem constant_between
    {α : Type*} («prefix» suffix : List α)
    (count start finish i : ℕ) (value : α)
    (hstart : start = «prefix».length)
    (hfinish : finish = «prefix».length + count)
    (hiStart : start ≤ i) (hiFinish : i < finish) :
    («prefix» ++ List.replicate count value ++ suffix)[i]'(by
      simp only [List.length_append, List.length_replicate]
      omega) = value := by
  exact getElem_append_replicate_append
    «prefix» suffix count i value
    (by simpa [hstart] using hiStart)
    (by simpa [hfinish] using hiFinish)

end MarketDescriptorSegment
end FairDivision.FE.Hardness
