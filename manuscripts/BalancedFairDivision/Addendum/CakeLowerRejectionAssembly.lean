import BalancedFairDivision.Addendum.CakeLowerBBranchComparisons
import BalancedFairDivision.Addendum.CakeLowerCombinedLimit
import BalancedFairDivision.Addendum.CakeLowerDisplacedOutput
import BalancedFairDivision.Addendum.CakeLowerHBranchComparisons
import BalancedFairDivision.Addendum.CakeLowerHMeasureTransport

/-! Halt rejection for the actual rigid prefix, using one normalized local
partition and the same displaced profile throughout both branch comparisons. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeLowerRejectionAssembly

open Set MeasureTheory CakeQueryModel CakeQueryLowerHeadline CakeRigidMeasureLedger
open CakeLowerPrefixSupport CakeLowerHClipping CakeLowerHNormalize CakeLowerLocalH
open CakeLowerReplyBridge (profile16 agentEquiv)
open CakeLowerPrefixRetention (OrderedSlots)
open CakeLowerResponseAssembly (State)
open CakeLowerInitialState (fixedCopies)
open FairDivision.Cake.CumulativeLimits (SlopeBounds)
open CakeLowerDisplacedOutput (OutputRealization rejects_of_local_extraction)
open CakeLowerHBranchComparisons (takesH_of_clean mixed_no_B clean_B_of_clean_side)
open CakeLowerHMeasureTransport (prefix_local_lower prefix_own_value_in_H prefix_own_value_in_B)
open CakeLowerBBranchComparisons (takesB_prefix)

/-- An acceptable output for the displaced prefix profile would give a local
extraction using those same slots, CDFs, and oriented physical H cuts. -/
theorem local_extraction {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 16)
    {history : History (Fin 16)}
    (state : State (fixedCopies hε hsmall) (1 - 1 / 100) (1 + 1 / 100) history)
    {division : Division 16} (slots : OrderedSlots division)
    (moved : OutputRealization state.ledger slots.left slots.right)
    (accepted : Acceptable ε (profile16 (moved.stage.profile (fixedCopies hε hsmall))) division) :
    ∃ copy : Fin 2, Nonempty (LocalExtraction
      (profile16 (moved.stage.profile (fixedCopies hε hsmall))) division slots.left slots.right
      (physical copy ((fixedCopies hε hsmall).block copy).left
        ((fixedCopies hε hsmall).block copy).right) (moved.cumulative copy)) := by
  let extent : ℝ := (1 / 16 - ε) / 2
  have positive : 0 < extent := by dsimp [extent]; linarith
  have full : extent ≤ 1 := by dsimp [extent]; linarith
  let stage := moved.stage
  let P := profile16 (stage.profile (fixedCopies hε hsmall))
  have hlow : (0 : ℝ) ≤ 1 - 1 / 100 := by norm_num
  have hslope (row : Row) : SlopeBounds (1 - 1 / 100) (1 + 1 / 100) (stage.cdf row) := by
    intro x y hxy
    rcases lt_or_eq_of_le hxy with h | rfl
    · exact ⟨(moved.strict row x y h).2.1.le, (moved.strict row x y h).2.2.le⟩
    · simp
  have hac : ∀ i, (P i).measure ≪ (volume : Measure ℝ) :=
    profile16_ac positive full stage.cdf stage.continuous stage.monotone stage.normalized hlow hslope
  obtain ⟨retained, copy, n, _, hret, cleanSide, cleanH, ⟨chain⟩⟩ :=
    exists_prefix_H_chain positive full stage.cdf stage.continuous stage.monotone stage.normalized
      hlow hslope slots accepted hsmall rfl
  let H := blockAt positive full copy 0
  let F := blockAt positive full copy 1
  have roles := prefix_H_roles positive full stage.cdf stage.continuous stage.monotone
    stage.normalized hlow hslope copy chain accepted.1 hret
  have fNotRow : fAgent copy ∉ Set.range (rowEmbedding copy) := by
    rintro ⟨r, he⟩
    have h : (Sum.inl r : Fin 4 ⊕ Fin 4) = .inr 0 :=
      congrArg Prod.snd (agentEquiv.injective he)
    cases h
  have fTerminal (i : Fin n) (hi : (chain.slot i).1 = fAgent copy) :
      if copy = 0 then i.val + 1 = n else i.val = 0 := by
    have supported : (P (chain.slot i).1).measure (Icc F.left F.right) = 1 := by
      rw [hi]
      exact profile16_auxiliary_full positive full stage.cdf stage.continuous stage.monotone
        stage.normalized copy 0
    have ends := chain.support_outside_is_terminal hac hret i supported
    fin_cases copy
    · exact ends.1 (by norm_num [H, F, blockAt_left, blockAt_right])
    · exact ends.2 (by norm_num [H, F, blockAt_left, blockAt_right])
  obtain ⟨part, same, image, branch⟩ :=
    exists_localPartition accepted.1 copy H chain (rowEmbedding copy) (fAgent copy)
      fNotRow roles.1 roles.2 fTerminal
  subst retained
  have lower := prefix_local_lower positive full stage.cdf stage.continuous stage.monotone
    stage.normalized copy slots part (moved.cumulative copy) (moved.cumulative_on_unit copy)
    image hlow hslope cleanH
  refine ⟨copy, ⟨⟨part, rowEmbedding copy, lower, ?_⟩⟩⟩
  rcases branch with ⟨mixedH, dest, owns, hpieces, _⟩ |
    ⟨mixedNoH, dest, destTwo, _, owns, endEq, hpieces, _⟩
  · apply Or.inl
    have noB := mixed_no_B positive full stage.cdf stage.continuous stage.monotone
      stage.normalized slots part.retained copy accepted.1 hac hret cleanSide mixedH
    have own := prefix_own_value_in_H positive full stage.cdf stage.continuous stage.monotone
      stage.normalized copy slots part (moved.cumulative copy) (moved.cumulative_on_unit copy)
      image hlow hslope cleanH dest owns hpieces noB
    exact takesH_of_clean positive full stage.cdf stage.continuous stage.monotone stage.normalized
      slots part.retained copy accepted.1 accepted.2.2.2 hac hret cleanSide mixedH part.owner
      (pieceValue (moved.cumulative copy) part.cut) dest owns own
  · apply Or.inr
    have own := prefix_own_value_in_B positive full stage.cdf stage.continuous stage.monotone
      stage.normalized copy slots part (moved.cumulative copy) (moved.cumulative_on_unit copy)
      image hlow hslope cleanH dest destTwo owns hpieces
    have cleanB := clean_B_of_clean_side positive full slots part.retained copy cleanSide
    exact takesB_prefix positive full stage.cdf stage.continuous stage.monotone stage.normalized
      hlow hslope copy slots accepted.1 part (moved.cumulative copy) dest destTwo owns endEq own
      accepted.2.2.2 cleanH cleanB mixedNoH

/-- Every output can be rejected by a profile realizing the actual retained state. -/
theorem rejects {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 16) {history : History (Fin 16)}
    (state : State (fixedCopies hε hsmall) (1 - 1 / 100) (1 + 1 / 100) history)
    (division : Division 16) : ∃ profile, state.realizes profile ∧ ¬ Acceptable ε profile division :=
  rejects_of_local_extraction state division (local_extraction hε hsmall state)

/-- No ordinary deterministic Robertson–Webb protocol terminates correctly on
all sixteen-agent profiles for this range of balance tolerances. -/
theorem not_terminating_correct {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 16)
    (protocol : Protocol (Fin 16) (Division 16)) :
    ¬ (protocol.Terminates ∧ ∀ profile oracle, oracle.Valid profile →
      ∀ step output, protocol.HaltsAt oracle step output → Acceptable ε profile output) :=
  CakeLowerCombinedLimit.not_terminating_correct_of_rejects hε hsmall protocol
    (fun state output _ => rejects hε hsmall state output)

theorem cake_query_lower (ε : ℝ) (hε : 0 < ε) (hsmall : ε < 1 / 16) :
    ¬ ∃ protocol : Protocol (Fin 16) (Division 16), protocol.Terminates ∧
      ∀ profile oracle, oracle.Valid profile →
        ∀ step output, protocol.HaltsAt oracle step output → Acceptable ε profile output := by
  rintro ⟨protocol, correct⟩
  exact not_terminating_correct hε hsmall protocol correct


end FairDivision.BF.Addendum.CakeLowerRejectionAssembly
