import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.SpernerLemmas.SpernerKuhnNestedWordDecompose
import Mathlib.Tactic

/-!
# Unconditional raw fixed-word agreement for the complete nested reader

All three physical branches are assembled here. A malformed source or cell
is rejected by the same success predicate as the existing public decoder.
The proof does not assume that a raw vertex was originally encoded from a
geometric state. This is the domain required by the graph-word hit and
candidate producers.
-/

set_option autoImplicit false
set_option maxRecDepth 2048

namespace FairDivision.FE.SpernerKuhnNestedStateRawRAM

open FairDivision.FE CRNT.Analysis.SpernerN
open Hardness.LiteralBitEmitterRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamFrame
open SpernerKuhnNestedStateReadRAM SpernerKuhnNestedStateReadAgreement
open SpernerKuhnNestedWordDecompose SpernerKuhnNestedWordListLayout

/-- The array extent is a proof-side view of initially zero RAM. The
compiled source never inspects an array length or allocates a tag table. -/
def dimension {n q : ℕ} (w : EOLWord (kuhnNestedWordBits n q)) : ℕ :=
  if kuhnNestedWordSourceFlag w then 0 else if tag w < n then tag w + 1 else 0

/-- Only local decoded data, not a proposed valid geometric cell, enters
the physical parser's state relation. -/
def Parsed {n q : ℕ} (w : EOLWord (kuhnNestedWordBits n q)) (σ : Env) : Prop :=
  σ.vars "state.valid" =
      (if (kuhnRecursiveStateFromList? n q (eolWordToList w)).isSome then 1 else 0) ∧
    σ.vars "state.isSource" = bitWord (kuhnNestedWordSourceFlag w) ∧
    ∀ (j : Fin n), kuhnNestedWordSourceFlag w = false → tag w = j.val →
      σ.vars "state.face" = j.val ∧ σ.vars "kuhn.dimension" = j.val + 1 ∧
      σ.arrs "kuhn.base" = SpernerKuhnCellFieldReadRAM.baseValues (rawFields w j) ∧
      σ.arrs "kuhn.perm" = SpernerKuhnCellFieldReadRAM.permValues (rawFields w j)

def runCost (n q : ℕ) : ℕ :=
  2000 * (n + 1) ^ 2 + 200 * (n + 1) * (q.size + n.size + 1) +
    100 * kuhnNestedWordBits n q + 1000

private theorem invalid_program_spec (n q tagValue B : ℕ)
    (payload : List Bool) (tail : List ℕ)
    (htag : tagValue < 2 ^ n.size) (houtside : n ≤ tagValue)
    (hB : wordBound n q < B) :
    Spec B (fun σ => σ.vars "kuhn.topDimension" = n ∧ σ.vars "kuhn.q" = q ∧
      σ.inp = bitWords (false :: (SpernerKuhnFixedWidthBitsRAM.bits tagValue n.size ++ payload)) ++ tail)
      program
      (fun σ τ => τ.vars "state.valid" = 0 ∧ τ.vars "state.isSource" = 0 ∧
        τ.out = σ.out ∧ τ.arrs = σ.arrs)
      (12 * q.size + 37 * n.size + 55) := by
  have hw := widths_spec n q B hB
  have hc := spec_with_write_frame ["state.isSource"]
    (invalid_tag_spec n q tagValue B (bitWords payload ++ tail) htag houtside hB)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst x; decide)
  have wrongBranch : Spec B (fun _ => False) source (fun _ _ => False) 0 := by
    intro _ impossible
    exact impossible.elim
  obtain ⟨hn4, _, _, _, _⟩ := register_bounds hB
  intro σ hσ
  unfold program dispatch
  run_vcg [hw,hc,wrongBranch]
  all_goals simp_all [FieldsAgree,bitWords,bitWord,List.map_append,List.append_assoc]
  all_goals unfold wordBound at hB
  all_goals omega

/-- Every fixed-width Boolean input word runs through the actual parser
and gets exactly the native canonical decoder's success bit. -/
theorem program_spec {n q : ℕ} (w : EOLWord (kuhnNestedWordBits n q))
    (tail : List ℕ) (B : ℕ) (hB : wordBound n q < B) :
    Spec B (fun σ => σ.vars "kuhn.topDimension" = n ∧ σ.vars "kuhn.q" = q ∧
      σ.arrs "kuhn.base" = List.replicate (dimension w + 1) 0 ∧
      σ.arrs "kuhn.perm" = List.replicate (dimension w) 0 ∧
      (σ.arrs "kuhn.inverse").length = dimension w ∧
      σ.inp = bitWords (eolWordToList w) ++ tail)
      program
      (fun σ τ => Parsed w τ ∧ τ.out = σ.out)
      (runCost n q) := by
  have times : q.size + n.size + 1 ≤ (n + 1) * (q.size + n.size + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  intro σ ⟨hn,hq,hab,hap,hil,hin⟩
  cases hf : kuhnNestedWordSourceFlag w with
  | true =>
      have hin' : σ.inp = bitWords (true :: sourceRest w) ++ tail := by
        simpa [projection_list,hf,sourceRest] using hin
      obtain ⟨τ,hr,hvalid,hsource,_,hout,_⟩ :=
        program_source_spec n q B (sourceRest w) tail (sourceRest_length w) hB σ
          ⟨hn,hq,hin'⟩
      refine ⟨τ,hr.mono (by rw [sourceRest_length]; unfold runCost; simp only [Nat.mul_assoc]; omega),?_,hout⟩
      refine ⟨?_,by simpa [hf,bitWord] using hsource,?_⟩
      · simpa [source_decode_success w hf] using hvalid
      · intro j hfalse htag
        rw [hf] at hfalse
        contradiction
  | false =>
      by_cases ht : tag w < n
      · let j : Fin n := ⟨tag w,ht⟩
        have hj : tag w = j.val := rfl
        have hdim : dimension w = j.val + 1 := by simp [dimension,hf,ht,j]
        have hword := valid_tag_list w hf j hj
        obtain ⟨τ,hr,hvalid,hsource,hface,hdimτ,hbase,hperm,_,hout⟩ :=
          program_cell_spec j (rawFields w j) (rawPadding w j) tail B
            (rawPadding_length w j) hB σ
            ⟨hn,hq,by simpa [hdim] using hab,by simpa [hdim] using hap,
              by simpa [hdim] using hil,by simpa [hword] using hin⟩
        refine ⟨τ,hr.mono (by unfold runCost; simp only [Nat.mul_assoc]; omega),?_,hout⟩
        refine ⟨by simpa [hword] using hvalid,
          by simpa [hf,bitWord] using hsource,?_⟩
        intro k hfalse htag
        have hk : k = j := Fin.ext (htag.symm.trans hj)
        subst k
        exact ⟨hface,hdimτ,hbase,hperm⟩
      · have houtside : n ≤ tag w := by omega
        have hin' : σ.inp = bitWords (false ::
            (SpernerKuhnFixedWidthBitsRAM.bits (tag w) n.size ++ eolWordToList (kuhnNestedWordPayload w))) ++ tail := by
          simpa [raw_tag_list,hf] using hin
        obtain ⟨τ,hr,hvalid,hsource,hout,_⟩ := invalid_program_spec n q (tag w) B
          (eolWordToList (kuhnNestedWordPayload w)) tail (tag_bound w) houtside hB σ
          ⟨hn,hq,hin'⟩
        refine ⟨τ,hr.mono (by unfold runCost; simp only [Nat.mul_assoc]; omega),?_,hout⟩
        refine ⟨by simpa [invalid_tag_decode w hf houtside] using hvalid,
          by simpa [hf,bitWord] using hsource,?_⟩
        intro j hfalse htag
        have := j.isLt
        omega

/-- On every accepted actual cell, the physical arrays are its original
base and forward permutation, rather than arrays of a replacement cell. -/
theorem parsed_accepted_cell {n q : ℕ}
    (w : EOLWord (kuhnNestedWordBits n q)) (σ : Env) (hparsed : Parsed w σ)
    (j : Fin n) (c : Cell (j.val + 1) q)
    (h : kuhnRecursiveStateFromList? n q (eolWordToList w) = some (some ⟨j,c⟩)) :
    σ.vars "state.valid" = 1 ∧ σ.vars "state.isSource" = 0 ∧
      σ.vars "state.face" = j.val ∧ σ.vars "kuhn.dimension" = j.val + 1 ∧
      σ.arrs "kuhn.base" = List.ofFn c.base ∧
      σ.arrs "kuhn.perm" = List.ofFn (fun i => (c.perm i).val) := by
  have hcanon := list_of_accepted (eolWordToList w) (some ⟨j,c⟩) h
  have hw : kuhnNestedCellWord j c = w := by
    funext i
    have he := congrArg (fun l : List Bool => l[i.val]!) hcanon
    simpa [kuhnRecursiveStateToList,kuhnRecursiveStateWord,eolWordToList,
      getElem!_pos, i.isLt] using he
  have hflag : kuhnNestedWordSourceFlag w = false := by
    rw [← hw]
    exact kuhnNestedCellFlag_false j c
  have htag : tag w = j.val := by
    rw [← hw]
    rw [tag, kuhnNestedWordDimension_cell]
    change (bitVecOfFn (fun i => (BitVec.ofNatLT j.val
      (j.isLt.trans (Nat.lt_size_self n))).getLsb i)).toNat = j.val
    rw [bitVecOfFn_getLsb_roundtrip, BitVec.toNat_ofNatLT]
  obtain ⟨hface,hdim,hbase,hperm⟩ := hparsed.2.2 j hflag htag
  have hf : rawFields w j = kuhnCellFields c := by
    rw [← hw]
    simp [rawFields,kuhnNestedWordPayload_cell,kuhnNestedCellPayload_trim,
      kuhnCellWordFields_encode]
  exact ⟨by simpa [h] using hparsed.1,
    by simpa [hflag,bitWord] using hparsed.2.1,hface,hdim,
    by simpa [hf,SpernerKuhnCellFieldReadRAM.baseValues,kuhnCellFields] using hbase,
    by simpa [hf,SpernerKuhnCellFieldReadRAM.permValues,kuhnCellFields] using hperm⟩

end FairDivision.FE.SpernerKuhnNestedStateRawRAM
