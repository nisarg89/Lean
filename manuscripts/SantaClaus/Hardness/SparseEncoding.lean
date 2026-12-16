import SantaClaus.Hardness.SparseNormalize
import Algorithms.SC.Output
import OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.CountModel
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriority

/-! Bridge the signed CNF encoding and sizes to the disjoint count traversal. -/
noncomputable section
namespace SantaClaus.Sparse
open Complexity OAI.Algorithms.SubexponentialSAT
open SqrtLogSpace.DisjointReuse
variable {v : ℕ}

def literalBits (l : SAT.Literal (Fin v)) : Word := l.positive :: natBits l.variable.val

def asWords (F : RawCNF v) : Formula := F.map (List.map literalBits)

def toRaw (cs : List (List (Fin v × Bool))) : RawCNF v :=
  cs.map (List.map fun l => ⟨l.1, l.2⟩)

def present (F : RawCNF v) : SATInput :=
  .cnf v (F.map (List.map fun l => (l.variable, l.positive)))

def message (n : Word) (F : Formula) : Word := false :: pack [n, formula.put F]

-- uses: frame_fp
theorem message_fp {n : Word → Word} {F : Word → Formula}
    (hn : n ∈ FP) (hF : Wire formula F) :
    Wire raw (fun z => message (n z) (F z)) := by
  exact Cobham.appendFn_mem_FP (constFn_mem_FP [false])
    (Cobham.appendFn_mem_FP (frame_fp hn)
      (Cobham.appendFn_mem_FP (frame_fp hF) (constFn_mem_FP [])))

-- uses: natBits_injective
theorem literal_injective : Function.Injective (literalBits (v := v)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  obtain ⟨rfl,hb⟩ := List.cons.inj h
  have hij : i = j := Fin.ext (natBits_injective hb)
  subst j
  rfl

-- uses:
theorem literal_negate (l : SAT.Literal (Fin v)) :
    literalBits l.negate = opposite (literalBits l) := by
  rfl

-- uses: literal_injective literal_negate
theorem normalize_words (F : RawCNF v) :
    ExecCNF.normalize opposite (asWords F) =
      asWords (ExecCNF.normalize SAT.Literal.negate F) := by
  exact ExecCNFCodeTransport.normalize_map literalBits literal_injective
    SAT.Literal.negate opposite literal_negate F

-- uses:
theorem present_toRaw (cs : List (List (Fin v × Bool))) :
    present (toRaw cs) = SATInput.cnf v cs := by
  simp [present, toRaw, List.map_map, Function.comp_def]

-- uses:
theorem toRaw_width {cs : List (List (Fin v × Bool))} (hw : ∀ c ∈ cs, c.length ≤ 3) :
    ∀ c ∈ toRaw cs, c.length ≤ 3 := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  simpa using hw d hd

-- uses:
theorem present_bits (F : RawCNF v) :
    satBits (present F) = message (natBits v) (asWords F) := by
  change false :: pack [natBits v, pack ((F.map
    (List.map fun l => (l.variable,l.positive))).map fun c =>
      pack (c.map fun l => l.2 :: natBits l.1.val))] =
    false :: pack [natBits v, encodeList clause (asWords F)]
  simp only [asWords, List.map_map, Function.comp_def, literalBits, encodeList,
    clause, many, raw, id_eq]

-- uses:
theorem present_count (F : RawCNF v) : satYes (present F) ↔ 0 < rawCount F := by
  rw [rawCount, SAT.count_pos_iff]
  simp [present, satYes, SAT.Satisfiable, SAT.CNF.eval_eq_true,
    SAT.Clause.eval_eq_true, ExecCNF.mem_formulaSet]
  constructor <;> rintro ⟨a,h⟩ <;> refine ⟨a, fun c hc => ?_⟩ <;>
    obtain ⟨l,hl,he⟩ := h c hc <;> exact ⟨l,hl,he.symm⟩

-- uses: present_count
theorem normalized_count (F : RawCNF v) :
    satYes (present F) ↔ 0 < rawCount (ExecCNF.normalize SAT.Literal.negate F) := by
  rw [present_count, rawCount, rawCount, SAT.count_pos_iff, SAT.count_pos_iff]
  simp only [SAT.Satisfiable, ExecCNF.eval_normalize]

-- uses:
theorem present_size (F : RawCNF v) :
    satSize (present F) = v + F.length + (F.map List.length).sum := by
  simp [present, satSize, List.map_map, Function.comp_def]

-- uses:
theorem length_eq_card (F : RawCNF v) (hd : (F.map ExecCNF.clauseSet).Nodup) :
    F.length = (ExecCNF.formulaSet F).card := by
  rw [ExecCNF.formulaSet, List.toFinset_card_of_nodup hd, List.length_map]

-- uses:
theorem length_sum (F : RawCNF v) (hw : ∀ c ∈ F, c.length ≤ 3) :
    (F.map List.length).sum ≤ F.length * 3 := by
  have h : ∀ a ∈ F.map List.length, a ≤ 3 := by
    intro a ha
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
    exact hw c hc
  simpa using List.sum_le_length_nsmul _ _ h

-- uses:
theorem width_set (F : RawCNF v) (hw : ∀ c ∈ F, c.length ≤ 3) :
    SAT.WidthAtMost 3 (ExecCNF.formulaSet F) := by
  intro C hC
  obtain ⟨c,hc,rfl⟩ := ExecCNF.mem_formulaSet.mp hC
  exact (List.toFinset_card_le c).trans (hw c hc)

-- uses: width_set length_eq_card length_sum present_size present_bits satBits_length
theorem node_width (F : RawCNF v) (hd : (F.map ExecCNF.clauseSet).Nodup)
    (hw : ∀ c ∈ F, c.length ≤ 3) :
    (formula.put (asWords F)).length ≤ 128 * (v + 16*(2*v+1)^3 + 1)^2 := by
  have hc := SparsePriority.clause_card_le _ 3 (width_set F hw)
  rw [← length_eq_card F hd] at hc
  have hs : satSize (present F) ≤ v + 16*(2*v+1)^3 := by
    rw [present_size]
    have := length_sum F hw
    omega
  have henc : (formula.put (asWords F)).length ≤ (satBits (present F)).length := by
    rw [present_bits]
    simp only [message, pack, List.flatMap_cons, List.flatMap_nil, frame,
      List.length_append, List.length_cons, List.length_replicate, List.length_nil]
    omega
  apply henc.trans ((satBits_length _).trans _)
  gcongr

-- uses: length_eq_card length_sum present_size
theorem leaf_size (F : RawCNF v) (hd : (F.map ExecCNF.clauseSet).Nodup)
    (hw : ∀ c ∈ F, c.length ≤ 3) {B : ℕ}
    (hb : ∀ x, SAT.occurrences x (ExecCNF.formulaSet F) ≤ B) :
    satSize (present F) ≤ v + 4*(v*B) + 1 := by
  let incident (x : Fin v) := (ExecCNF.formulaSet F).filter
    (fun C => ∃ l ∈ C, l.variable = x)
  let U := Finset.univ.biUnion incident
  have hU : U.card ≤ v*B := by
    simpa using Finset.card_biUnion_le_card_mul Finset.univ incident B (fun x _ => hb x)
  have mem (c) (hc : c ∈ F) (hn : c ≠ []) : ExecCNF.clauseSet c ∈ U := by
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil c hn
    exact Finset.mem_biUnion.mpr ⟨l.variable, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨ExecCNF.mem_formulaSet.mpr ⟨c,hc,rfl⟩,
        l, ExecCNF.mem_clauseSet.mpr hl, rfl⟩⟩
  have hlen : F.length ≤ v*B + 1 := by
    rw [length_eq_card F hd]
    apply le_trans _ ((Finset.card_insert_le (∅ : SAT.Clause (Fin v)) U).trans
      (Nat.add_le_add_right hU 1))
    apply Finset.card_le_card
    intro C hC
    obtain ⟨c,hc,rfl⟩ := ExecCNF.mem_formulaSet.mp hC
    by_cases he : c = []
    · simp [he, ExecCNF.clauseSet]
    · exact Finset.mem_insert_of_mem (mem c hc he)
  let G := F.filter fun c => decide (c ≠ [])
  have hnd : (G.map ExecCNF.clauseSet).Nodup :=
    hd.sublist (List.filter_sublist.map _)
  have hg : G.length ≤ v*B := by
    rw [length_eq_card G hnd]
    apply le_trans (Finset.card_le_card _) hU
    intro C hC
    obtain ⟨c,hc,rfl⟩ := ExecCNF.mem_formulaSet.mp hC
    obtain ⟨hF,hne⟩ := List.mem_filter.mp hc
    exact mem c hF (of_decide_eq_true hne)
  have hsum (l : RawCNF v) : (l.map List.length).sum =
      ((l.filter fun c => decide (c ≠ [])).map List.length).sum := by
    induction l with
    | nil => rfl
    | cons c l ih =>
      by_cases hc : c = [] <;> simp [hc, ih]
  have hu := length_sum G (fun c hc => hw c (List.mem_filter.mp hc).1)
  rw [present_size, hsum F]
  change v + F.length + (G.map List.length).sum ≤ _
  omega

end SantaClaus.Sparse
