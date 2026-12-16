import SantaClaus.Hardness.Exhaustive
import Algorithms.SC.Padding
import Algorithms.SC.Scale

/-! Read the binary variable count once. Its unary expansion need only
be small in the target running time, even when most variables are unused. -/
noncomputable section
namespace SantaClaus.SATInputCost
open Complexity
open scoped Classical

def vars : SATInput → ℕ
  | .cnf v _ | .circuit v _ _ _ => v

def padded (s : SATInput) := frame (satBits s) ++ List.replicate (vars s) true

def read (w : Word) :=
  let x := frameBody w
  (frameRest w).length + if x[0]?.getD false then 3 * packedCount (fieldAt (x.drop 1) 3)
    else cnfWeight (fieldAt (x.drop 1) 1)

variable {T : Scale SATInput}


-- uses:
theorem vars_le (s : SATInput) : vars s ≤ satSize s := by
  cases s <;> simp only [vars,satSize] <;> omega

-- uses: fieldAt_pack
theorem head (s : SATInput) : fieldAt ((satBits s).drop 1) 0 = natBits (vars s) := by
  cases s <;> simp (disch := simp) only [satBits,vars,List.drop_one,List.tail_cons,
    fieldAt_pack,List.getElem_cons_zero]

-- uses: frameBody_fp frameRest_fp packedCount_fp fieldAt_fp cnfWeight_fp
theorem read_fp : UnaryFn read := by
  have rest := drop_mem_FP frameBody_fp (UnaryFn.const 1)
  have g := packedCount_fp.comp (fieldAt_fp rest (UnaryFn.const 3))
  have c := cnfWeight_fp.comp (fieldAt_fp rest (UnaryFn.const 1))
  exact (UnaryFn.length frameRest_fp).add (UnaryFn.ite
    (FPPred.getBit frameBody_fp (UnaryFn.const 0)) ((UnaryFn.const 3).mul g) c)

-- uses: frame_split fieldAt_pack packedCount_pack cnfWeight_pack
theorem read_eq (s : SATInput) : read (padded s) = satSize s := by
  rw [read,padded,(frame_split _ _).1,(frame_split _ _).2,List.length_replicate]
  cases s with
  | cnf v cs =>
    let literal (l : Fin v × Bool) : Word := l.2 :: natBits l.1.val
    have h := cnfWeight_pack (cs.map fun d => d.map literal)
    simp only [List.length_map, List.map_map, Function.comp_def] at h
    simp (disch := simp) only [satBits,satSize,vars,List.drop_one,List.tail_cons,
      List.getElem?_cons_zero,Option.getD_some,fieldAt_pack,
      List.getElem_cons_succ,List.getElem_cons_zero]
    change v + cnfWeight (pack (cs.map fun d => pack (d.map literal))) = _
    rw [h]
    exact (Nat.add_assoc _ _ _).symm
  | circuit v g gates o =>
    simp (disch := simp) only [satBits,satSize,vars,List.drop_one,List.tail_cons,
      List.getElem?_cons_zero,Option.getD_some,↓reduceIte,fieldAt_pack,
      List.getElem_cons_succ,List.getElem_cons_zero,packedCount_pack,List.length_ofFn]
    omega

-- uses: satBits_length Scale.Small.poly Scale.Small.mono
theorem length (hs : T.Small (fun s => satSize s)) :
    T.Small (fun s => (satBits s).length) := by
  apply (hs.poly (fun _ => Nat.cast_nonneg _) 128 2).mono
  intro s
  exact_mod_cast satBits_length s

-- uses: head length vars_le Scale.fp Scale.Call.retain Scale.Call.trans Scale.Call.size Scale.Small.add Scale.Small.mono Scale.Small.poly decodeUnary_bits
theorem prepare (hs : T.Small (fun s => satSize s)) : T.Call satBits padded := by
  have hl := length hs
  have h₁ : T.Call satBits (fun s => natBits (vars s)) :=
    Scale.fp hl (fieldAt_fp (drop_mem_FP id_mem_FP (UnaryFn.const 1)) (UnaryFn.const 0)) head
  have hv : T.Small (fun s => vars s) := hs.mono (fun s => Nat.cast_le.mpr (vars_le s))
  have h₂ : T.Call (fun s => natBits (vars s)) (fun s => List.replicate (vars s) true) := by
    refine ⟨decodeUnary,_,?_,fun s => decodeUnary_bits (vars s)⟩
    have ht := (hv.add h₁.size).poly (fun _ => by positivity) 5 1
    apply ht.mono
    intro s
    push_cast
    rw [pow_one]
    linarith [Nat.cast_nonneg (α := ℝ) (natBits (vars s)).length]
  exact (h₁.trans h₂).retain hl

end SantaClaus.SATInputCost
