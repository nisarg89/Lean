import Algorithms.SC.FP
import Complexitylib.Classes.P

/-! Polynomial-time access to the manuscript's framed fields and tables.
A numeral is converted to unary only with an explicit cap. Binary rational
magnitudes and denominators can instead be recoded one bit at a time. -/
namespace SantaClaus
open Complexity

def frameSize (w : Word) : ℕ := (w.takeWhile id).length
def frameBody (w : Word) : Word := (w.drop (frameSize w + 1)).take (frameSize w)
def frameRest (w : Word) : Word := (w.drop (frameSize w + 1)).drop (frameSize w)
def fieldAt (w : Word) (i : ℕ) : Word := frameBody (frameRest^[i] w)
def cappedNat (w : Word) (cap : ℕ) := min (Nat.fromBitsLE w) cap

theorem frame_fp {f : Word → Word} (hf : f ∈ FP) : (fun z => frame (f z)) ∈ FP := by
  exact Cobham.appendFn_mem_FP (UnaryFn.length hf).mem_FP
    (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) hf)

theorem frameBody_fp : frameBody ∈ FP := by
  have hl : UnaryFn frameSize := UnaryFn.leadingTrueLength id_mem_FP
  exact take_mem_FP (drop_mem_FP id_mem_FP (hl.add (UnaryFn.const 1))) hl

theorem frameRest_fp : frameRest ∈ FP := by
  have hl : UnaryFn frameSize := UnaryFn.leadingTrueLength id_mem_FP
  exact drop_mem_FP (drop_mem_FP id_mem_FP (hl.add (UnaryFn.const 1))) hl

theorem fieldAt_fp {f : Word → Word} {g : Word → ℕ} (hf : f ∈ FP) (hg : UnaryFn g) :
    (fun z => fieldAt (f z) (g z)) ∈ FP := by
  have step (z : Word) (i : ℕ) (_ : i < (List.replicate (g z) true).length) :
      (frameRest^[i+1] (f z)).length ≤ (frameRest^[i] (f z)).length + 0 := by
    rw [Function.iterate_succ_apply']
    simp only [frameRest, List.length_drop]
    omega
  have it := iterate_mem_FP_of_step_le frameRest_fp hf hg.mem_FP 0 step
  simpa only [List.length_replicate, Function.comp_def, fieldAt] using mem_FP_comp it frameBody_fp

theorem cappedNat_fp {f : Word → Word} {g : Word → ℕ} (hf : f ∈ FP) (hg : UnaryFn g) :
    UnaryFn (fun z => cappedNat (f z) (g z)) := by
  exact UnaryFn.fromBitsLE_min hf hg

private theorem frameSize_pack (b : Word) (ws : List Word) :
    frameSize (pack (b :: ws)) = b.length := by
  change ((frame b ++ pack ws).takeWhile id).length = b.length
  unfold frame
  rw [List.append_assoc, List.takeWhile_append_of_pos (by simp)]
  simp

theorem frameBody_pack (b : Word) (ws : List Word) :
    frameBody (pack (b :: ws)) = b := by
  unfold frameBody
  rw [frameSize_pack]
  change (((List.replicate b.length true ++ (false :: b)) ++ pack ws).drop
    (b.length + 1)).take b.length = b
  rw [List.append_assoc, ← List.drop_drop, List.drop_left' (by simp)]
  simp

theorem frameRest_pack (b : Word) (ws : List Word) :
    frameRest (pack (b :: ws)) = pack ws := by
  unfold frameRest
  rw [frameSize_pack]
  change (((List.replicate b.length true ++ (false :: b)) ++ pack ws).drop
    (b.length + 1)).drop b.length = pack ws
  rw [List.append_assoc, ← List.drop_drop, List.drop_left' (by simp)]
  simp

theorem fieldAt_pack (ws : List Word) (i : ℕ) (hi : i < ws.length) :
    fieldAt (pack ws) i = ws[i] := by
  induction i generalizing ws with
  | zero =>
    cases ws with
    | nil => contradiction
    | cons b ws => exact frameBody_pack _ _
  | succ i ih =>
    cases ws with
    | nil => contradiction
    | cons b ws =>
      unfold fieldAt
      rw [Function.iterate_succ_apply, frameRest_pack]
      exact ih ws (by simpa using hi)

theorem fieldAt_tab {n : ℕ} (f : Fin n → Word) (i : Fin n) :
    fieldAt (tab f) i = f i := by
  unfold tab
  rw [fieldAt_pack _ _ (by simp), List.getElem_ofFn]

theorem cappedNat_bits {n cap : ℕ} (h : n ≤ cap) : cappedNat (natBits n) cap = n := by
  simp only [cappedNat, natBits, Nat.fromBitsLE_bits, min_eq_left h]

def symbolDigit (b : Bool) : Word := if b then [true, false] else [false, true]
def binaryField (w : Word) : Word := [false, false] ++ w.flatMap symbolDigit
def rationalFields (w : Word) : Word :=
  binaryField (if (fieldAt w 0)[0]?.getD false then [true] else []) ++
    binaryField (fieldAt w 1) ++ binaryField (fieldAt w 2)

theorem binaryField_fp : binaryField ∈ FP := by
  let rule (u : Word) := symbolDigit ((pairFst u)[(pairSnd u).length]?.getD false)
  have hr : rule ∈ FP :=
    (FPPred.getBit Cobham.fstBlock_mem_FP UnaryFn.index).ite_mem_FP
      (constFn_mem_FP [true,false]) (constFn_mem_FP [false,true])
  apply mem_FP_of_eq (Cobham.appendFn_mem_FP (constFn_mem_FP [false,false])
    (flatMap_range_mem_FP hr id_mem_FP))
  intro w
  have e : (List.range w.length).map (fun i => w[i]?.getD false) = w := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp only [List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hj, Option.getD_some]
  simp only [rule, pairFst_pair, pairSnd_pair, List.length_replicate, id_eq]
  rw [← List.flatMap_map, e]
  rfl

theorem rationalFields_fp : rationalFields ∈ FP := by
  have atPos (i : ℕ) : (fun z => fieldAt z i) ∈ FP := fieldAt_fp id_mem_FP (UnaryFn.const i)
  have head := (FPPred.getBit (atPos 0) (UnaryFn.const 0)).ite_mem_FP
    (constFn_mem_FP [true]) (constFn_mem_FP [])
  have H := Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (mem_FP_comp head binaryField_fp)
    (mem_FP_comp (atPos 1) binaryField_fp)) (mem_FP_comp (atPos 2) binaryField_fp)
  exact H

end SantaClaus
