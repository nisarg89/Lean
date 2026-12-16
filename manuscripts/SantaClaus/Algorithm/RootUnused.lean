import SantaClaus.Algorithm.RootConservation

/-! The root uses only unmatched starts and matched goods. -/
noncomputable section
namespace SantaClaus
open ExchangeTree
variable {s : ExchangeInput} {T : History s → ExchangeTree.Flow s}

theorem unused_start (h : Feasible T) (i : Agent s) (hi : i ∉ s.R) :
    (T []).starts i = 0 := by
  have f := h.localFlow [] (Nat.zero_le _)
  rw [ExchangeTree.Flow.starts, (f.empty i).2 (fun he => hi he.2), zero_add]
  exact Finset.sum_eq_zero (fun g _ => (f.initial i g).2 (by simp [legal,hi]))

theorem unused_small (h : Feasible T) (i : Agent s) (g : Good s)
    (hg : s.I.v i g < 1 / loss s) :
    (T []).first i g + (T []).more i g = 0 := by
  have f := h.localFlow [] (Nat.zero_le _)
  rw [(f.initial i g).2 (by simp only [legal, ite_true]; exact fun he => hg.not_ge he.2), (f.big i g).2 hg, add_zero]

theorem unused_free (h : Feasible T) (g : Good s) (hg : s.M g = none) :
    (T []).load g = 0 := by
  let f := T []
  have hf := h.localFlow [] (Nat.zero_le _)
  have hb : ∑ g, f.load g = ∑ i, f.arrival i := by
    have he (i : Agent s) : (∑ g, (f.first i g + f.more i g)) =
        f.starts i + f.arrival i - f.stop i := by
      rw [Finset.sum_add_distrib,ExchangeTree.Flow.starts]
      have hc : f.stop i + ∑ g, f.more i g = f.empty i + f.arrival i := hf.balance i
      linarith
    simp only [ExchangeTree.Flow.load]
    rw [Finset.sum_comm]
    simp_rw [he]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs : ∑ i, f.starts i = ∑ i, f.stop i :=
      (hf.source rfl).2.1.trans (hf.source rfl).2.2.symm
    rw [hs]
    ring
  let gap (j : Good s) := f.load j - ∑ i, if s.M j = some i then f.load j else 0
  have hp (j : Good s) (_ : j ∈ Finset.univ) : 0 ≤ gap j := by
    unfold gap
    cases he : s.M j with
    | none =>
      simpa using (show 0 ≤ f.load j from h.load_nonneg [] (Nat.zero_le _) j)
    | some i => simp
  have hz : ∑ j, gap j = 0 := by
    unfold gap
    rw [Finset.sum_sub_distrib, hb]
    unfold ExchangeTree.Flow.arrival
    rw [Finset.sum_comm, sub_self]
  have he := (Finset.sum_eq_zero_iff_of_nonneg hp).mp hz g (Finset.mem_univ _)
  simpa [gap,hg,f] using he

end SantaClaus
