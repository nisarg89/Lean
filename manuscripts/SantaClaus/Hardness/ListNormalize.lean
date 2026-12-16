import SantaClaus.Hardness.ListScale
import SantaClaus.Hardness.ListRead

/-! Ensure the preprocessor can read a positive, polynomially bounded
group count, while retaining the original answer and time bound. -/
noncomputable section
namespace SantaClaus.ListNormalize
open ListRead ListScale Complexity
open scoped Classical

def Allowed : Source → Prop
  | .sat _ => False
  | .subset _ _ => True
  | s => 1 ≤ s.k

def no : Source := .clique ⟨0,1,fun _ _ => false⟩
def yes : Source := .subset [0] 0

def normal : Source → Source
  | .clique g => if g.V < g.k then no else .clique g
  | .subset xs u => if xs.length = 0 then yes else .subset xs u
  | s => s

def fixInput (w : Word) :=
  let x := fieldAt w 1
  if tag w = 1 ∧ bitsLT (fieldAt x 0) (fieldAt x 1) then no.bits
  else if tag w = 4 ∧ packedCount x = 0 then yes.bits
  else w

variable {ε : ℝ} {s : Source} {B : ℕ}


-- uses: ListRead.tag_fp bitsLT_fp fieldAt_fp packedCount_fp
theorem fix_fp : fixInput ∈ FP := by
  have x := fieldAt_fp id_mem_FP (UnaryFn.const 1)
  have h := bitsLT_fp (fieldAt_fp x (UnaryFn.const 0)) (fieldAt_fp x (UnaryFn.const 1))
  exact ((FPPred.eq tag_fp (UnaryFn.const 1)).and h).ite_mem_FP (constFn_mem_FP _)
    (((FPPred.eq tag_fp (UnaryFn.const 4)).and
      (FPPred.eq (packedCount_fp.comp x) (UnaryFn.const 0))).ite_mem_FP
        (constFn_mem_FP _) id_mem_FP)

-- uses: bitsLT_iff fieldAt_pack cappedNat_bits
theorem clique_fix (g : CliqueInput) : fixInput (Source.clique g).bits = (normal (.clique g)).bits := by
  have ht : tag (Source.clique g).bits = 1 := by
    rw [tag,Source.bits,fieldAt_pack _ 0 (by simp)]
    exact cappedNat_bits (by decide : 1 ≤ 5)
  have hw : fieldAt (Source.clique g).bits 1 = cliqueBits g :=
    fieldAt_pack _ _ (by simp)
  have hv : fieldAt (cliqueBits g) 0 = natBits g.V := by
    rw [cliqueBits,fieldAt_pack _ 0 (by simp)]
    rfl
  have hk : fieldAt (cliqueBits g) 1 = natBits g.k := by
    rw [cliqueBits,fieldAt_pack _ 1 (by simp)]
    rfl
  simp [fixInput,ht,hw,hv,hk,bitsLT_iff,normal]
  split <;> rfl

-- uses: clique_fix ListRead.triple packedCount_pack
theorem fix_eq (hs : Allowed s) : fixInput s.bits = (normal s).bits := by
  cases s with
  | sat => exact hs.elim
  | clique g => exact clique_fix g
  | subset xs u =>
    obtain ⟨ht,hw,_⟩ := triple (by decide : 4 ≤ 5) (pack (xs.map Source.intWord)) (Source.intWord u)
    simp [fixInput,normal,Source.bits,ht,hw,packedCount_pack]
    split <;> rfl
  | xor rs u =>
    obtain ⟨ht,_,_⟩ := triple (by decide : 2 ≤ 5)
      (pack (rs.map fun r => pack (r.map natBits))) (natBits u)
    simp [fixInput,normal,Source.bits,ht]
  | sum rs u =>
    obtain ⟨ht,_,_⟩ := triple (by decide : 3 ≤ 5)
      (pack (rs.map fun r => pack (r.map Source.intWord))) (Source.intWord u)
    simp [fixInput,normal,Source.bits,ht]
  | grid n e =>
    obtain ⟨ht,_,_⟩ := triple (by decide : 5 ≤ 5) (natBits n) (tab fun i => List.ofFn (e i))
    simp [fixInput,normal,Source.bits,ht]

-- uses:
theorem positive (hs : Allowed s) : 1 ≤ (normal s).k ∧ Clean (normal s) := by
  cases s with
  | sat => exact hs.elim
  | clique g =>
    change 1 ≤ g.k at hs
    rw [normal]
    split
    · exact ⟨le_rfl,le_rfl⟩
    · change 1 ≤ g.k ∧ g.k ≤ g.V+1
      omega
  | subset xs u =>
    rw [normal]
    split
    · exact ⟨le_rfl,trivial⟩
    · change 1 ≤ xs.length ∧ True
      exact ⟨by omega,trivial⟩
  | xor | sum | grid => exact ⟨hs,trivial⟩

-- uses: ListLengths.positive
theorem nonempty (hs : Allowed s) : 1 ≤ s.V := by
  cases s with
  | sat => exact hs.elim
  | subset => exact le_rfl
  | xor | sum | clique | grid => exact ListLengths.positive hs

-- uses:
theorem empty_target {u : ℤ} (hb : (Source.subset [] u).bounded B) : u = 0 := by
  have h := hb u.natAbs (by simp [Source.magnitudes])
  simp [Source.x,Source.k] at h
  exact Int.natAbs_eq_zero.mp (Nat.size_eq_zero.mp h)

-- uses: empty_target
theorem answer (hb : s.bounded B) : (normal s).yes ↔ s.yes := by
  cases s with
  | clique g =>
    rw [normal]
    split
    · rename_i h
      constructor
      · rintro ⟨S,hS,_⟩
        have hv := Finset.card_le_univ S
        change S.card = 1 at hS
        change S.card ≤ Fintype.card (Fin 0) at hv
        simp only [Fintype.card_fin] at hv
        omega
      · rintro ⟨S,hS,_⟩
        have hv := Finset.card_le_univ S
        rw [Fintype.card_fin,hS] at hv
        omega
    · exact Iff.rfl
  | subset xs u =>
    rw [normal]
    split
    · rename_i h
      have e : xs = [] := List.length_eq_zero_iff.mp h
      subst xs
      rw [empty_target hb]
      exact iff_of_true ⟨[],List.nil_sublist _,rfl⟩ ⟨[],List.nil_sublist _,rfl⟩
    · exact Iff.rfl
  | _ => exact Iff.rfl

-- uses:
theorem bounded (hb : s.bounded B) : (normal s).bounded B := by
  cases s with
  | clique g =>
    rw [normal]
    split
    · intro y hy
      exact False.elim (List.not_mem_nil hy)
    · exact hb
  | subset xs u =>
    rw [normal]
    split
    · intro y hy
      simp [yes,Source.magnitudes] at hy
      subst y
      simp [yes,Source.x,Source.k,Source.V,show lg 2 = 1 from Real.logb_self_eq_one (by norm_num)]
    · exact hb
  | _ => exact hb

-- uses: ListScale.lower nonempty
theorem cost (hε : 0 < ε) (hs : Allowed s) : expense ε (normal s) ≤ expense ε s := by
  have h := (ListScale.lower hε (nonempty hs)).2.2
  have hh : lg 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hn : expense ε no = 2 := by
    norm_num [expense,no,Source.x,Source.k,Source.V,hh,PowerControl.rate]
  cases s <;> simp only [normal] <;> try exact le_rfl
  all_goals split <;> first | exact le_rfl | exact hn.le.trans h

end SantaClaus.ListNormalize
