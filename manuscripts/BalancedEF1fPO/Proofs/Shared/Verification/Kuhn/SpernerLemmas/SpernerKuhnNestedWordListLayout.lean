import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnCanonicalListFields
import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.SpernerLemmas.SpernerKuhnNestedStateReadRAM
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellWordCanonical
import Mathlib.Tactic

/-!
# Exact flat-list layout and acceptance of the physical state reader

The source/tag/payload machine uses the already public nested Boolean
encoding. These identities identify its literal padded fields with that
encoding and show that field validity plus zero padding is exactly the
canonical list decoder's acceptance condition.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerKuhnNestedWordListLayout

open FairDivision.FE CRNT.Analysis.SpernerN
open SpernerKuhnFixedWidthBitsRAM SpernerKuhnFixedWidthReadRAM
open SpernerKuhnNestedCellPayloadRAM

/-- Raw false-source spelling parsed by the physical cell branch. -/
def rawCellList {n q : ℕ} (j : Fin n)
    (f : KuhnCellFields (j.val + 1) q) (padding : List Bool) : List Bool :=
  false :: (bits j.val n.size ++ eolWordToList (kuhnCellFieldsWord f) ++ padding)

theorem rawCellList_length {n q : ℕ} (j : Fin n)
    (f : KuhnCellFields (j.val + 1) q) (padding : List Bool)
    (hp : padding.length = paddingLength n q (j.val + 1)) :
    (rawCellList j f padding).length = kuhnNestedWordBits n q := by
  have hfit := kuhnCellWordBits_le_nested (q := q) j
  simp only [rawCellList,List.length_cons,List.length_append,bits_length,
    eolWordToList_length,hp]
  unfold paddingLength kuhnNestedWordBits at *
  omega

private theorem split_append {α : Type*} (xs ys zs ws : List α)
    (hlen : xs.length = ys.length) (h : xs ++ zs = ys ++ ws) :
    xs = ys ∧ zs = ws := by
  induction xs generalizing ys with
  | nil =>
      have hy : ys = [] := List.length_eq_zero_iff.mp hlen.symm
      subst ys
      exact ⟨rfl, by simpa only [List.nil_append] using h⟩
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          have hxy : x = y := (List.cons.inj h).1
          have htail : xs ++ zs = ys ++ ws := (List.cons.inj h).2
          obtain ⟨hxs,hzs⟩ := ih ys (by simpa using hlen) htail
          exact ⟨by simp [hxy,hxs],hzs⟩

private theorem toList_injective {a : ℕ} :
    Function.Injective (eolWordToList (bits := a)) := by
  intro u v h
  funext i
  have he := congrArg (fun l : List Bool => l[i.val]!) h
  simpa [eolWordToList,getElem!_pos, i.isLt] using he

/-- Same-tag raw and canonical lists agree exactly when the raw field tuple
is that cell's tuple and every unused common-payload bit is zero. -/
theorem raw_eq_canonical_iff {n q : ℕ} (j : Fin n)
    (f : KuhnCellFields (j.val + 1) q) (padding : List Bool)
    (c : Cell (j.val + 1) q) :
    rawCellList j f padding = kuhnRecursiveStateToList (some ⟨j,c⟩) ↔
      f = kuhnCellFields c ∧
        padding = List.replicate (paddingLength n q (j.val + 1)) false := by
  rw [cell_toList]
  constructor
  · intro h
    have htail := (List.cons.inj h).2
    simp only [List.append_assoc] at htail
    have hrest := List.append_cancel_left htail
    obtain ⟨hword,hpad⟩ := split_append
      (eolWordToList (kuhnCellFieldsWord f))
      (eolWordToList (kuhnCellFieldsWord (kuhnCellFields c))) padding
      (List.replicate (paddingLength n q (j.val + 1)) false)
      (by simp) hrest
    exact ⟨kuhnCellFieldsWord_injective (toList_injective hword),hpad⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Every accepted list is exactly its returned state's public list. -/
theorem list_of_accepted {n q : ℕ} (l : List Bool)
    (s : KuhnRecursiveState n q)
    (h : kuhnRecursiveStateFromList? n q l = some s) :
    kuhnRecursiveStateToList s = l := by
  unfold kuhnRecursiveStateFromList? at h
  cases hw : eolWordOfList? (kuhnNestedWordBits n q) l with
  | none => simp [hw] at h
  | some w =>
      have hd : kuhnRecursiveStateFromWord? w = some s := by simpa [hw] using h
      have hword := kuhnRecursiveStateWord_of_accepted w s hd
      have hl : eolWordToList w = l := by
        unfold eolWordOfList? at hw
        split_ifs at hw with hlen
        · have heq := Option.some.inj hw
          rw [← heq]
          exact eolWordToList_ofList l hlen
      simpa [kuhnRecursiveStateToList,hword] using hl

/-- Exact returned-cell agreement, without an assumption that the raw
fields are geometrically valid. -/
theorem decode_raw_cell_iff {n q : ℕ} (j : Fin n)
    (f : KuhnCellFields (j.val + 1) q) (padding : List Bool)
    (hp : padding.length = paddingLength n q (j.val + 1))
    (c : Cell (j.val + 1) q) :
    kuhnRecursiveStateFromList? n q (rawCellList j f padding) = some (some ⟨j,c⟩) ↔
      kuhnCellFromFields? f = some c ∧ padding.all Bool.not = true := by
  constructor
  · intro h
    have heq := (list_of_accepted _ _ h).symm
    obtain ⟨hf,hpad⟩ := (raw_eq_canonical_iff j f padding c).mp heq
    refine ⟨?_,?_⟩
    · rw [hf]
      exact kuhnCellFromFields?_fields c
    · apply (SpernerKuhnZeroPaddingRAM.all_not_iff padding).mpr
      simpa [hp] using hpad
  · rintro ⟨hc,hpad⟩
    have hf : f = kuhnCellFields c := (kuhnCellFields_of_accepted f c hc).symm
    have hz := (SpernerKuhnZeroPaddingRAM.all_not_iff padding).mp hpad
    have heq := (raw_eq_canonical_iff j f padding c).mpr
      ⟨hf,by simpa [hp] using hz⟩
    rw [heq]
    exact kuhnRecursiveStateFromList?_encode _

/-- The existing parser cannot return another face tag from these bits. -/
theorem accepted_tag {n q : ℕ} (j k : Fin n)
    (f : KuhnCellFields (j.val + 1) q) (padding : List Bool)
    (c : Cell (k.val + 1) q)
    (h : kuhnRecursiveStateFromList? n q (rawCellList j f padding) = some (some ⟨k,c⟩)) :
    j = k := by
  have heq := (list_of_accepted _ _ h).symm
  rw [cell_toList] at heq
  have htail := (List.cons.inj heq).2
  have htags := (split_append (bits j.val n.size) (bits k.val n.size)
    (eolWordToList (kuhnCellFieldsWord f) ++ padding)
    (eolWordToList (kuhnCellFieldsWord (kuhnCellFields c)) ++
      List.replicate (paddingLength n q (k.val + 1)) false)
    (by simp) (by simpa [List.append_assoc] using htail)).1
  have hv := congrArg Hardness.littleEndianValue htags
  rw [littleEndianValue_bits,littleEndianValue_bits,
    Nat.mod_eq_of_lt (j.isLt.trans (Nat.lt_size_self n)),
    Nat.mod_eq_of_lt (k.isLt.trans (Nat.lt_size_self n))] at hv
  exact Fin.ext hv

/-- Exact Boolean acceptance criterion checked by the concrete payload
machine, including malformed geometric fields and nonzero padding. -/
theorem decode_raw_success_iff {n q : ℕ} (j : Fin n)
    (f : KuhnCellFields (j.val + 1) q) (padding : List Bool)
    (hp : padding.length = paddingLength n q (j.val + 1)) :
    (kuhnRecursiveStateFromList? n q (rawCellList j f padding)).isSome = true ↔
      (kuhnCellFromFields? f).isSome = true ∧ padding.all Bool.not = true := by
  constructor
  · intro h
    cases hd : kuhnRecursiveStateFromList? n q (rawCellList j f padding) with
    | none => simp [hd] at h
    | some s =>
        cases s with
        | none =>
            have heq := list_of_accepted _ _ hd
            rw [source_toList] at heq
            have hflag := (List.cons.inj heq).1
            contradiction
        | some kc =>
            obtain ⟨k,c⟩ := kc
            have htag := accepted_tag j k f padding c hd
            subst k
            obtain ⟨hf,hpad⟩ := (decode_raw_cell_iff j f padding hp c).mp hd
            exact ⟨by simp [hf],hpad⟩
  · rintro ⟨hf,hpad⟩
    cases hc : kuhnCellFromFields? f with
    | none => simp [hc] at hf
    | some c =>
        have hd := (decode_raw_cell_iff j f padding hp c).mpr ⟨hc,hpad⟩
        simp [hd]

end FairDivision.FE.SpernerKuhnNestedWordListLayout
