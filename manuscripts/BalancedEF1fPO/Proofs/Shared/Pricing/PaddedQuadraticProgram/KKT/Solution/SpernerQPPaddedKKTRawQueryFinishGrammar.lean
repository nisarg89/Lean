import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawFlagGrammar
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTPrefixPhysicalSuffix
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawGuardedHeaderRAM

/-!
# The total FE reader's final acceptance equals the full pure decoder

The guarded header, eight rational fields, and trailing-input check accept
exactly the word lists parsed by `decodeSpernerQPPaddedKKTQuery`. This is a
pure grammar theorem, independent of how the incoming rational triples are
spelled and of the RAM cost proof.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRawQueryFinishGrammar

open FairDivision.FE
open SpernerQPPaddedKKTRawPayloadTotalRAM

/-- The acceptance predicate computed by the fixed reader and final check. -/
def finalAccept (xs : List ℕ) : Prop :=
  SpernerQPPaddedKKTRawGuardedHeaderRAM.accepted xs ∧
    flagAll (xs.drop 4) (xs.headD 0) (xs.tail.headD 0) 1 = 1 ∧
    afterAll (xs.drop 4) (xs.headD 0) (xs.tail.headD 0) = []

theorem decode_some_implies_prefix_nil
    (xs : List ℕ) (q : SpernerQPPaddedKKTQuery)
    (h : decodeSpernerQPPaddedKKTQuery xs = some q) :
    readSpernerQPPaddedKKTQueryPrefix xs = some (q, []) := by
  rw [SpernerQPPaddedKKTRawFlagGrammar.decode_query_eq_prefix_finish] at h
  cases hp : readSpernerQPPaddedKKTQueryPrefix xs with
  | none => simp [hp] at h
  | some qr =>
      rcases qr with ⟨q', rest⟩
      cases rest with
      | nil =>
          simp [hp] at h
          subst q
          rfl
      | cons z rest =>
          simp [hp] at h

theorem finalAccept_iff_decode_exists (xs : List ℕ) :
    finalAccept xs ↔
      ∃ q : SpernerQPPaddedKKTQuery,
        decodeSpernerQPPaddedKKTQuery xs = some q := by
  match xs with
  | n :: m :: D :: C :: payload =>
      have haccepted :
          SpernerQPPaddedKKTRawGuardedHeaderRAM.accepted
              ([n, m, D, C] ++ payload) ↔
            n ≤ payload.length ∧ m ≤ payload.length ∧
              n * m ≤ payload.length :=
        SpernerQPPaddedKKTRawGuardedHeaderRAM.accepted_four
          n m D C payload
      constructor
      · rintro ⟨ha, hflag, hrest⟩
        have hdim := haccepted.mp ha
        obtain ⟨q, rest, hprefix⟩ :=
          (SpernerQPPaddedKKTRawFlagGrammar.flag_one_iff_prefix_exists
            n m D C payload hdim).mp
            (by simpa using hflag)
        have hphysical :=
          spernerQPPaddedKKTPrefix_physical_suffix
            n m D C payload rest q hprefix
        have hnil : rest = [] := hphysical.trans (by simpa using hrest)
        subst rest
        refine ⟨q, ?_⟩
        rw [SpernerQPPaddedKKTRawFlagGrammar.decode_query_eq_prefix_finish]
        have he : readSpernerQPPaddedKKTQueryPrefix (n::m::D::C::payload) = some (q,[]) :=
          hprefix.trans (by rw [hnil])
        rw [he]
        rfl
      · rintro ⟨q, hdecode⟩
        have hprefix := decode_some_implies_prefix_nil
          ([n, m, D, C] ++ payload) q hdecode
        obtain ⟨hn, hm, _, _, _⟩ :=
          spernerQPPaddedKKTRawPayloadWitness_of_prefix
            n m D C payload q [] hprefix
        have hdim : n ≤ payload.length ∧ m ≤ payload.length ∧
            n * m ≤ payload.length := by
          by_contra hh
          simp [readSpernerQPPaddedKKTQueryPrefix, hh] at hprefix
        have ha := haccepted.mpr hdim
        have hflag :=
          SpernerQPPaddedKKTPrefixToRawFlag.flag_one_of_prefix
            n m D C payload [] q hprefix
        have hphysical :=
          spernerQPPaddedKKTPrefix_physical_suffix
            n m D C payload [] q hprefix
        refine ⟨ha, ?_, ?_⟩
        · simpa using hflag
        · simpa using hphysical.symm
  | [] | [_] | [_, _] | [_, _, _] =>
      simp [finalAccept,
        SpernerQPPaddedKKTRawGuardedHeaderRAM.accepted,
        decodeSpernerQPPaddedKKTQuery]

end FairDivision.FE.SpernerQPPaddedKKTRawQueryFinishGrammar
