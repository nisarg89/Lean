import SantaClaus.Hardness.UtilityBudget
import SantaClaus.Hardness.ScanControl

/-! Decode, pad, and call the approximation machine at doubled accuracy. -/
noncomputable section
namespace SantaClaus.PromiseTest
open Complexity

def payload (w : Word) := frameBody (frameBody (frameBody w))
def accuracy (w : Word) := (frameRest (frameBody (frameBody w))).length
def limit (w : Word) := (frameRest (frameBody w)).length
def instanceWord (w : Word) := fieldAt (payload w) 0

theorem fields_fp : instanceWord ∈ FP ∧ UnaryFn accuracy ∧ UnaryFn limit := by
  have h₂ := mem_FP_comp frameBody_fp frameBody_fp
  exact ⟨fieldAt_fp (mem_FP_comp h₂ frameBody_fp) (UnaryFn.const 0),
    UnaryFn.length (mem_FP_comp h₂ frameRest_fp),
    UnaryFn.length (mem_FP_comp frameBody_fp frameRest_fp)⟩

theorem fields (C : ℕ) (x : PromiseInput) :
    instanceWord (padded C x) = encode x.1 ∧ accuracy (padded C x) = promiseParam x ∧
    limit (padded C x) = cutoff C (promiseParam x) ∧
    (frameRest (padded C x)).length = 2^exponent C x := by
  simp only [instanceWord,payload,accuracy,limit,padded,setup,expanded,
    (frame_split _ _).1,(frame_split _ _).2,List.length_replicate]
  exact ⟨fieldAt_pack [encode x.1,natBits (promiseParam x)] 0 (by simp),trivial,trivial,trivial⟩

variable {T : Scale PromiseInput}

theorem expand_call (hl : T.Small (fun x => (promiseBits x).length))
    (hb : T.Small (fun x => promiseParam x)) : T.Call promiseBits expanded := by
  have hr : T.Call promiseBits (fun x => natBits (promiseParam x)) :=
    Scale.fp hl (fieldAt_fp id_mem_FP (UnaryFn.const 1)) (fun _ => fieldAt_pack _ 1 (by simp))
  have hd : T.Call (fun x => natBits (promiseParam x))
      (fun x => List.replicate (promiseParam x) true) := by
    refine ⟨decodeUnary,_,?_,fun x => decodeUnary_bits _⟩
    apply (hb.poly (fun _ => Nat.cast_nonneg _) 10 1).mono
    intro x
    have hh : ((natBits (promiseParam x)).length:ℝ) ≤ promiseParam x := by
      exact_mod_cast (show (natBits (promiseParam x)).length ≤ promiseParam x by
        rw [natBits,Nat.size_eq_bits_len]
        exact Nat.size_le.mpr Nat.lt_two_pow_self)
    norm_num
    linarith
  exact (hr.trans hd).retain hl

theorem pad_call (C : ℕ) (hs : T.Small (fun x => (setup C x).length))
    (hp : T.Small (fun x => (2:ℝ)^exponent C x)) : T.Call (setup C) (padded C) := by
  have hb := UnaryFn.length (mem_FP_comp frameBody_fp frameRest_fp)
  have hL := UnaryFn.length (mem_FP_comp frameBody_fp frameBody_fp)
  have hn := (((UnaryFn.const 2).mul hb).mul (hL.add (UnaryFn.const 1))).add (UnaryFn.const 1)
  have hh := (UnaryFn.length frameRest_fp).mul ((UnaryFn.const 2).clog hn)
  have h₁ : T.Call (setup C) (fun x => List.replicate (exponent C x) true) := by
    apply Scale.fp hs hh.mem_FP
    intro x
    simp only [Function.comp_apply,setup,expanded,(frame_split _ _).1,(frame_split _ _).2,
      List.length_replicate]
    rfl
  have h₂ : T.Call (fun x => List.replicate (exponent C x) true)
      (fun x => List.replicate (2^exponent C x) true) := by
    refine ⟨exponentialPad,fun x => 5*(2:ℝ)^exponent C x + 4*(exponent C x:ℝ) + 3,?_,?_⟩
    · apply (hp.poly (fun _ => by positivity) 10 1).mono
      intro x
      have h : (exponent C x:ℝ) ≤ (2:ℝ)^exponent C x := by
        exact_mod_cast (Nat.lt_two_pow_self : exponent C x < 2^exponent C x).le
      norm_num
      linarith
    · intro x
      simpa only [List.length_replicate] using exponentialPad_runs (List.replicate (exponent C x) true)
  exact (h₁.trans h₂).retain hs

theorem prepare_call (C d : ℕ) :
    ∃ T : Scale PromiseInput, Clock T ∧ T.Call promiseBits (padded C) ∧
      T.Small (fun x => (C:ℝ) * (x.1.n:ℝ)^(C*(2*promiseParam x)) * (bits x.1 + 1:ℝ)^d) := by
  obtain ⟨M,δ,hδ,run⟩ := computable_machine (cutoff_computable C)
  obtain ⟨T,ht,hl,hb,hd,hp,hc⟩ := budget C d hδ
  have he := expand_call hl hb
  have h₁ : T.Call expanded (fun x => List.replicate (promiseParam x) true) :=
    Scale.fp he.size frameRest_fp (fun _ => (frame_split _ _).2)
  have h₂ : T.Call (fun x => List.replicate (promiseParam x) true)
      (fun x => List.replicate (cutoff C (promiseParam x)) true) :=
    ⟨M,_,hd,fun x => run (promiseParam x)⟩
  have h₃ : T.Call promiseBits (setup C) := he.extend (h₁.trans h₂)
  exact ⟨T,ht,h₃.trans (pad_call C h₃.size hp),hc⟩

theorem combined (h : UniformGuarantee) :
    ∃ (T : Scale PromiseInput) (C : ℕ) (a : ∀ x : PromiseInput, Alloc x.1),
      Clock T ∧ T.Call promiseBits (fun x => frame (padded C x) ++ out x.1 (a x)) ∧
      ∀ x, Covers C x.1 (promiseParam x) (a x) := by
  obtain ⟨M,C,d,_,run⟩ := large_call h
  choose a ha hc using fun x : PromiseInput => run x.1 (promiseParam x) x.2.property
  obtain ⟨T,ht,hp,hs⟩ := prepare_call C d
  have hr : T.Call (padded C) (fun x => request x.1 (2*promiseParam x)) := by
    have hu := bits_mem_FP ((UnaryFn.const 2).mul fields_fp.2.1)
    have hw := Cobham.appendFn_mem_FP (frame_fp fields_fp.1)
      (Cobham.appendFn_mem_FP (frame_fp hu) (constFn_mem_FP []))
    apply Scale.fp hp.size hw
    intro x
    rw [(fields C x).1,(fields C x).2.1]
    rfl
  have hm : T.Call (fun x => request x.1 (2*promiseParam x)) (fun x => out x.1 (a x)) :=
    ⟨M,_,hs,ha⟩
  exact ⟨T,C,a,ht,hp.extend (hr.trans hm),hc⟩

end SantaClaus.PromiseTest
