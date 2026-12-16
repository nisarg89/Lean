import SantaClaus.Hardness.ListLengths
import SantaClaus.Hardness.IntegerProgram
import SantaClaus.Hardness.XorProgram
import Algorithms.SC.RatioLog

/-! Dispatch by source tag in one padded computation. The empty word is
reserved for a proved negative result, including oversized Clique. -/
noncomputable section
namespace SantaClaus.ListMachine
open Complexity GroupingCore ListLengths
open scoped Classical

def choose (B : ℕ) (s fallback : Word) (t H y : ℕ) : Word :=
  let d := cappedNat (fieldAt s 0) 5
  let w := fieldAt s 1
  let u := fieldAt s 2
  if d = 2 then XorProgram.output B w u t H y
  else if d = 3 then IntegerProgram.output B false w u t H y
  else if d = 4 then IntegerProgram.output B true w u t H y
  else if d = 1 ∧ bitsLT (fieldAt w 0) (fieldAt w 1) then []
  else fallback

def program (B : ℕ) (b : Word) :=
  let z := frameBody b
  let y := (b.length+1)^2
  choose B (fieldAt z 0) (EqualityMachine.program b)
    (cappedNat (fieldAt z 1) y) (cappedNat (fieldAt z 2) y) y

variable {s : Source} {B t H y : ℕ}

-- uses: XorProgram.output_fp IntegerProgram.output_fp bitsLT_fp EqualityMachine.program_fp fieldAt_fp frameBody_fp cappedNat_fp
theorem program_fp (B : ℕ) : program B ∈ FP := by
  have hy := ((UnaryFn.length id_mem_FP).add (UnaryFn.const 1)).pow_const 2
  have hs := fieldAt_fp frameBody_fp (UnaryFn.const 0)
  have ht := cappedNat_fp (fieldAt_fp frameBody_fp (UnaryFn.const 1)) hy
  have hH := cappedNat_fp (fieldAt_fp frameBody_fp (UnaryFn.const 2)) hy
  have tag := cappedNat_fp (fieldAt_fp hs (UnaryFn.const 0)) (UnaryFn.const 5)
  have w := fieldAt_fp hs (UnaryFn.const 1)
  have u := fieldAt_fp hs (UnaryFn.const 2)
  have test (n : ℕ) := FPPred.eq tag (UnaryFn.const n)
  have large := bitsLT_fp (fieldAt_fp w (UnaryFn.const 0)) (fieldAt_fp w (UnaryFn.const 1))
  exact (test 2).ite_mem_FP (XorProgram.output_fp B w u ht hH hy)
    ((test 3).ite_mem_FP (IntegerProgram.output_fp B false w u ht hH hy)
      ((test 4).ite_mem_FP (IntegerProgram.output_fp B true w u ht hH hy)
        (((test 1).and large).ite_mem_FP (constFn_mem_FP []) EqualityMachine.program_fp)))

-- uses: EqualityMachine.program_input frame_split fieldAt_pack cappedNat_bits
theorem program_eq (B : ℕ) (s : Source) (ht : t ≤ H) :
    let w := EqualityMachine.padded s t H
    program B w = choose B s.bits (EqualityMachine.program w) t H ((w.length+1)^2) ∧
      2^H ≤ (w.length+1)^2 := by
  let w := EqualityMachine.padded s t H
  have hy : 2^H ≤ (w.length+1)^2 := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (by positivity : 0 < 2^H) (show 1 ≤ 2 by decide)).trans
        (EqualityMachine.program_input s ht).2
  have hH := Nat.lt_two_pow_self.le.trans hy
  have hf : frameBody w = EqualityMachine.input s t H := (frame_split _ _).1
  refine ⟨?_,hy⟩
  change program B w = _
  rw [program,hf]
  unfold EqualityMachine.input
  rw [fieldAt_pack _ 0 (by simp),fieldAt_pack _ 1 (by simp),fieldAt_pack _ 2 (by simp)]
  simp only [List.getElem_cons_zero,List.getElem_cons_succ,cappedNat_bits hH,
    cappedNat_bits (ht.trans hH)]
  rfl

-- uses: EqualityMachine.program_correct
theorem fallback (h : (make B s t H).Valid) (hs : EqualityMachine.Admissible s) :
    Prepared s t H (EqualityMachine.program (EqualityMachine.padded s t H)) := by
  have hb : 24 * (s.x / t) ≤ H := by
    have hc : (24 : ℝ) ≤ ListPlan.constant B := by
      exact_mod_cast (show 24 ≤ ListPlan.constant B by unfold ListPlan.constant; omega)
    rcases le_total 0 (s.x/t) with hp | hp
    · exact (mul_le_mul_of_nonneg_right hc hp).trans h.cost
    · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hp).trans (Nat.cast_nonneg H)
  rcases EqualityMachine.program_correct hs h.positive h.enough h.time hb with
    hn|⟨x,hx,hv,he,hd,hk,hy⟩
  · exact Or.inl hn
  refine Or.inr ⟨x,hx,hv,he,?_,hy⟩
  rw [hd]
  have hpow := Nat.pow_le_pow_left hk 3
  rw [← pow_mul] at hpow
  rcases hs with ⟨q,rfl⟩ | ⟨g,rfl,_⟩ | ⟨k,e,rfl⟩ <;> exact hpow

-- uses: bitsLT_iff fieldAt_pack
theorem clique (g : CliqueInput) (B t H y : ℕ) (w : Word) :
    choose B (Source.clique g).bits w t H y = if g.V < g.k then [] else w := by
  have d : fieldAt (Source.clique g).bits 0 = natBits 1 :=
    fieldAt_pack [natBits 1,cliqueBits g] 0 (by simp)
  have v : fieldAt (Source.clique g).bits 1 = cliqueBits g :=
    fieldAt_pack [natBits 1,cliqueBits g] 1 (by simp)
  have hv : fieldAt (cliqueBits g) 0 = natBits g.V := by
    rw [cliqueBits, fieldAt_pack _ 0 (by simp)]
    rfl
  have hk : fieldAt (cliqueBits g) 1 = natBits g.k := by
    rw [cliqueBits, fieldAt_pack _ 1 (by simp)]
    rfl
  simp [choose,d,v,hv,hk,bitsLT_iff,cappedNat_bits (by decide : 1 ≤ 5)]

set_option maxHeartbeats 800000 in
-- uses: fallback clique XorProgram.correct IntegerProgram.sum_correct IntegerProgram.subset_correct fieldAt_pack
theorem correct (h : (make B s t H).Valid) (hb : s.bounded B) (hy : 2^H ≤ y) :
    Prepared s t H (choose B s.bits (EqualityMachine.program (EqualityMachine.padded s t H)) t H y) := by
  cases s with
  | sat q =>
    have hd : fieldAt (Source.sat q).bits 0 = natBits 0 := by rw [Source.bits,fieldAt_pack _ 0 (by simp)]; rfl
    simp [choose,hd,cappedNat_bits (by decide : 0 ≤ 5)]
    exact fallback h (Or.inl ⟨q,rfl⟩)
  | clique g =>
    rw [clique]
    split
    · rename_i hx
      refine Or.inl ⟨rfl,?_⟩
      rintro ⟨S,hS,_⟩
      have hv := Finset.card_le_univ S
      rw [hS,Fintype.card_fin] at hv
      exact (not_le_of_gt hx) hv
    · rename_i hx
      exact fallback h (Or.inr (Or.inl ⟨g,rfl,le_of_not_gt hx⟩))
  | grid k e =>
    have hd : fieldAt (Source.grid k e).bits 0 = natBits 5 := by rw [Source.bits,fieldAt_pack _ 0 (by simp)]; rfl
    simp [choose,hd,cappedNat_bits (le_refl 5)]
    exact fallback h (Or.inr (Or.inr ⟨k,e,rfl⟩))
  | xor rs u =>
    have he := XorProgram.correct (rs := rs) h rfl rfl hy hb
    have d : fieldAt (Source.xor rs u).bits 0 = natBits 2 := by
      rw [Source.bits,fieldAt_pack _ 0 (by simp)]; rfl
    have w : fieldAt (Source.xor rs u).bits 1 = ListReader.table natBits rs := by
      rw [Source.bits,fieldAt_pack _ 1 (by simp)]; rfl
    have U : fieldAt (Source.xor rs u).bits 2 = natBits u := by
      rw [Source.bits,fieldAt_pack _ 2 (by simp)]; rfl
    simp [choose,d,w,U,cappedNat_bits (by decide : 2 ≤ 5)]
    exact he
  | sum rs u =>
    have he := IntegerProgram.sum_correct (rs := rs) h rfl rfl hy hb
    have d : fieldAt (Source.sum rs u).bits 0 = natBits 3 := by
      rw [Source.bits,fieldAt_pack _ 0 (by simp)]; rfl
    have w : fieldAt (Source.sum rs u).bits 1 = ListReader.table Source.intWord rs := by
      rw [Source.bits,fieldAt_pack _ 1 (by simp)]; rfl
    have U : fieldAt (Source.sum rs u).bits 2 = Source.intWord u := by
      rw [Source.bits,fieldAt_pack _ 2 (by simp)]; rfl
    simp [choose,d,w,U,cappedNat_bits (by decide : 3 ≤ 5)]
    exact he
  | subset xs u =>
    have he := IntegerProgram.subset_correct (xs := xs) h rfl rfl hy hb
    have d : fieldAt (Source.subset xs u).bits 0 = natBits 4 := by
      rw [Source.bits,fieldAt_pack _ 0 (by simp)]; rfl
    have w : fieldAt (Source.subset xs u).bits 1 = pack (xs.map Source.intWord) := by
      rw [Source.bits,fieldAt_pack _ 1 (by simp)]; rfl
    have U : fieldAt (Source.subset xs u).bits 2 = Source.intWord u := by
      rw [Source.bits,fieldAt_pack _ 2 (by simp)]; rfl
    simp [choose,d,w,U,cappedNat_bits (by decide : 4 ≤ 5)]
    exact he

-- uses: program_fp program_eq correct ListLengths.valid ListLengths.input EqualityMachine.time_bound fieldAt_fp fieldAt_pack runs_of_fp Runs.padEncoded Runs.comp Runs.mono
theorem uniform (B : ℕ) : Builder (fun s => s.bounded B) := by
  obtain ⟨M,C,d,hM⟩ := runs_of_fp (fieldAt_fp id_mem_FP (UnaryFn.const 2))
  obtain ⟨N,D,e,hN⟩ := runs_of_fp (program_fp B)
  refine ⟨compose (padMachine M) N,ListPlan.constant B,EqualityMachine.budget C d D e,
    by unfold ListPlan.constant; omega,?_⟩
  intro s hb t H ht hk htH hh
  have h := ListLengths.valid ht hk htH hh
  obtain ⟨hn,hm⟩ := ListLengths.input h hb
  have hr : Runs M (EqualityMachine.input s t H) (natBits H)
      (C * ((EqualityMachine.input s t H).length+1 : ℝ)^d) := by
    have he : fieldAt (EqualityMachine.input s t H) 2 = natBits H :=
      fieldAt_pack [s.bits,natBits t,natBits H] 2 (by simp)
    rw [← he]
    exact hM _
  have r := hr.padEncoded.comp (hN (EqualityMachine.padded s t H))
  refine ⟨_,r.mono (EqualityMachine.time_bound C d D e _ _ (ht.trans htH) hn hm),?_⟩
  obtain ⟨he,hy⟩ := program_eq B s htH
  rw [he]
  exact correct h hb hy

end SantaClaus.ListMachine
