import SantaClaus.Appendix.Queue
import SantaClaus.Appendix.SamplingData

/-! Independent finite ticket draws, implemented one good at a time. -/
namespace SantaClaus
noncomputable section
open Classical
open scoped ENNReal

variable {I : Inst}

def ticketOptions (T : TicketTable I) (g : Fin I.m) : List (Option (Fin I.n)) :=
  none :: (List.ofFn fun i => List.replicate (T g i) (some i)).flatten

abbrev LatentTickets (T : TicketTable I) := (g : Fin I.m) → Fin (ticketOptions T g).length

def ticketWinner (T : TicketTable I) (g : Fin I.m) (j : ℕ) : Option (Fin I.n) :=
  if hj : j < (ticketOptions T g).length then (ticketOptions T g).get ⟨j,hj⟩ else none

def revealAllocation (T : TicketTable I) (a : Alloc I) (k : ℕ) (t : LatentTickets T) : Alloc I :=
  fun g => if g.val < k then a g else (ticketOptions T g).get (t g)

def lotteryFee (T : TicketTable I) (a : Alloc I) (k : ℕ) (f : Alloc I → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ t : LatentTickets T, f (revealAllocation T a k t)) / Fintype.card (LatentTickets T)

def swapLottery (T : TicketTable I) (g : Fin I.m) :
    Fin (ticketOptions T g).length × LatentTickets T →
      Fin (ticketOptions T g).length × LatentTickets T :=
  fun z => (z.2 g, Function.update z.2 g z.1)

def sampledWord (R : Requested I) (a : Alloc I) :=
  pack [tab (fun i => bundleBits (R i)), out I a]

def sampledEvent (P : Requested I → Alloc I → Prop) (w : Word) : Prop :=
  ∃ (R : Requested I) (a : Alloc I),
    w = sampledWord R a ∧ (∀ i, received I a i ⊆ R i) ∧ P R a

def stoppedFee (ω : Labeling I) (f : Word → ℝ≥0∞) :=
  lotteryFee (branchTickets ω (stopDepth ω)) (fun _ => none) 0
    (fun a => f (sampledWord (rootRequests I ω) a))

variable (T : TicketTable I) (a : Alloc I) (g : Fin I.m)

theorem ticketOptions_length : (ticketOptions T g).length = (∑ i, T g i) + 1 := by
  simp only [ticketOptions,List.length_cons,List.length_flatten,List.map_ofFn,
    List.sum_ofFn,Function.comp_apply,List.length_replicate]

theorem swapLottery_involutive : Function.Involutive (swapLottery T g) := by
  rintro ⟨j,t⟩
  simp [swapLottery]

theorem revealAllocation_next (j : Fin (ticketOptions T g).length) (t : LatentTickets T) :
    revealAllocation T (Function.update a g (ticketWinner T g j.val)) (g.val+1) t =
      revealAllocation T a g.val (Function.update t g j) := by
  funext h
  by_cases he : h = g
  · subst h
    simp [revealAllocation,ticketWinner,j.isLt]
  have hn : h.val ≠ g.val := fun hh => he (Fin.ext hh)
  have hl : h.val < g.val+1 ↔ h.val < g.val := by omega
  simp [revealAllocation,Function.update_of_ne he,hl]

-- uses: swapLottery_involutive revealAllocation_next
theorem lotteryFee_step (f : Alloc I → ℝ≥0∞) :
    let d := (ticketOptions T g).length
    (∑ j ∈ Finset.range d, lotteryFee T (Function.update a g (ticketWinner T g j)) (g.val+1) f) / d =
      lotteryFee T a g.val f := by
  let d := (ticketOptions T g).length
  let J := Fin d × LatentTickets T
  let σ : Equiv.Perm J :=
    ⟨swapLottery T g,swapLottery T g,swapLottery_involutive T g,swapLottery_involutive T g⟩
  have hd : (d : ℝ≥0∞) ≠ 0 := by simp [d,ticketOptions]
  have hs : (∑ j : Fin d, ∑ t : LatentTickets T, f (revealAllocation T a g.val
      (Function.update t g j))) = d * ∑ t : LatentTickets T, f (revealAllocation T a g.val t) := by
    have h := Equiv.sum_comp σ (fun z : J => f (revealAllocation T a g.val z.2))
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
    have hx (j : Fin d) (t : LatentTickets T) : (σ (j,t)).2 = Function.update t g j := rfl
    simpa only [hx,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] using h
  dsimp only
  rw [Finset.sum_range]
  simp only [lotteryFee,revealAllocation_next,ENNReal.div_eq_inv_mul,← Finset.mul_sum]
  rw [hs,mul_left_comm,← mul_assoc ((d : ℝ≥0∞)⁻¹) d,ENNReal.inv_mul_cancel hd (ENNReal.natCast_ne_top _),one_mul]

theorem lotteryFee_final (f : Alloc I → ℝ≥0∞) :
    lotteryFee T a I.m f = f a := by
  have hn : Nonempty (LatentTickets T) := ⟨fun _ => ⟨0,by simp [ticketOptions]⟩⟩
  have hp : (Fintype.card (LatentTickets T) : ℝ≥0∞) ≠ 0 :=
    by exact_mod_cast (Fintype.card_pos (α := LatentTickets T)).ne'
  have he (t : LatentTickets T) : revealAllocation T a I.m t = a := by
    funext g
    simp [revealAllocation,g.isLt]
  simp only [lotteryFee,he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [ENNReal.div_eq_inv_mul,← mul_assoc,ENNReal.inv_mul_cancel hp (ENNReal.natCast_ne_top _),one_mul]

theorem lotteryFee_sum (f h : Alloc I → ℝ≥0∞) (hs : ∀ b, f b + h b = 1) (k : ℕ) :
    lotteryFee T a k f + lotteryFee T a k h = 1 := by
  have hn : Nonempty (LatentTickets T) := ⟨fun _ => ⟨0,by simp [ticketOptions]⟩⟩
  have hp : (Fintype.card (LatentTickets T) : ℝ≥0∞) ≠ 0 :=
    by exact_mod_cast (Fintype.card_pos (α := LatentTickets T)).ne'
  rw [lotteryFee,lotteryFee,ENNReal.div_eq_inv_mul,ENNReal.div_eq_inv_mul,← mul_add,
    ← Finset.sum_add_distrib]
  simp only [hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact ENNReal.inv_mul_cancel hp (ENNReal.natCast_ne_top _)

-- uses: requestEncoding_injective ticketAllocation_feasible
theorem stoppedFee_event (ω : Labeling I) (P : Requested I → Alloc I → Prop) :
    stoppedFee ω (fun w => if sampledEvent P w then 1 else 0) = stoppedEvent ω P := by
  have he (t : TicketVector ω (stopDepth ω)) :
      sampledEvent P (sampledWord (rootRequests I ω) (ticketAllocation t)) ↔
      P (rootRequests I ω) (ticketAllocation t) := by
    constructor
    · rintro ⟨R,a,he,_,hp⟩
      obtain ⟨rfl,rfl⟩ := requestEncoding_injective he
      exact hp
    · exact fun hp => ⟨_,_,rfl,ticketAllocation_feasible t,hp⟩
  have ha (t : TicketVector ω (stopDepth ω)) :
      revealAllocation (branchTickets ω (stopDepth ω)) (fun _ => none) 0 t = ticketAllocation t := by
    funext g
    simp [revealAllocation,ticketAllocation,ticketOptions,ticketList]
  rw [stoppedFee,lotteryFee,stoppedEvent,← Finset.sum_boole]
  apply congrArg (· / (Fintype.card (TicketVector ω (stopDepth ω)) : ℝ≥0∞))
  apply Finset.sum_congr rfl
  intro t _
  rw [ha t]
  simp only [he t]

end
end SantaClaus
