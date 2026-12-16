import SantaClaus.Hardness.TrialDriver

/-! Decode the complete SAT size, including variableCount declared in binary. -/
noncomputable section
namespace SantaClaus.Trial
open Complexity

def variableCount : SATInput → ℕ
  | .cnf v _ => v
  | .circuit v _ _ _ => v

def satWord (s : SATInput) := frame (satBits s) ++ List.replicate (variableCount s) true

def rawSize (w : Word) :=
  let z := frameBody w
  (frameRest w).length + if z[0]?.getD false then
    3 * packedCount (fieldAt (z.drop 1) 3)
  else cnfWeight (fieldAt (z.drop 1) 1)

def satCount (w : Word) := max 1 (rawSize w)

def satSource (s : SATInput) :=
  Source.sat (if satSize s = 0 then .cnf 1 [] else s)

theorem satWord_call {T : Scale SATInput} (h : T.Small (fun s => satSize s)) :
    T.Call satBits satWord := by
  have hs : T.Small (fun s => (satBits s).length) := by
    apply (h.poly (fun _ => Nat.cast_nonneg _) 128 2).mono
    intro s
    exact_mod_cast satBits_length s
  have hv (s : SATInput) : variableCount s ≤ satSize s := by
    cases s <;> simp [variableCount,satSize] <;> omega
  have hread : T.Call satBits (fun s => natBits (variableCount s)) := by
    apply Scale.fp hs (fieldAt_fp (drop_mem_FP id_mem_FP (UnaryFn.const 1)) (UnaryFn.const 0))
    intro s
    cases s <;> simp only [satBits,variableCount,List.drop_one,List.tail_cons] <;>
      exact fieldAt_pack _ 0 (by simp)
  have hdec : T.Call (fun s => natBits (variableCount s))
      (fun s => List.replicate (variableCount s) true) := by
    refine ⟨decodeUnary,_,?_,fun s => decodeUnary_bits (variableCount s)⟩
    apply (h.poly (fun _ => Nat.cast_nonneg _) 12 1).mono
    intro s
    have h₁ : ((natBits (variableCount s)).length:ℝ) ≤ satSize s := by
      exact_mod_cast (EqualityMachine.nat_length _).trans (hv s)
    have h₂ : (variableCount s : ℝ) ≤ satSize s := by exact_mod_cast hv s
    norm_num
    linarith
  exact (hread.trans hdec).retain hs

theorem rawSize_fp : UnaryFn rawSize := by
  have hrest := drop_mem_FP frameBody_fp (UnaryFn.const 1)
  exact (UnaryFn.length frameRest_fp).add
    (UnaryFn.ite (FPPred.getBit frameBody_fp (UnaryFn.const 0))
      ((UnaryFn.const 3).mul (packedCount_fp.comp (fieldAt_fp hrest (UnaryFn.const 3))))
      (cnfWeight_fp.comp (fieldAt_fp hrest (UnaryFn.const 1))))

theorem rawSize_exact (s : SATInput) : rawSize (satWord s) = satSize s := by
  simp only [rawSize,satWord,(frame_split _ _).1,(frame_split _ _).2,List.length_replicate]
  cases s with
  | cnf v cs =>
    let literal (l : Fin v × Bool) : Word := l.2 :: natBits l.1.val
    have h := cnfWeight_pack (cs.map fun d => d.map literal)
    simp only [List.length_map,List.map_map,Function.comp_def,literal] at h
    simp only [satBits,variableCount,satSize,List.drop_one,List.tail_cons,List.getElem?_cons_zero,
      Option.getD_some,Bool.false_eq_true,↓reduceIte]
    rw [fieldAt_pack _ 1 (by simp)]
    simp only [List.getElem_cons_zero,List.getElem_cons_succ,h,add_assoc]
  | circuit v g gates out =>
    simp only [satBits,variableCount,satSize,List.drop_one,List.tail_cons,List.getElem?_cons_zero,
      Option.getD_some,↓reduceIte]
    rw [fieldAt_pack _ 3 (by simp)]
    simp only [List.getElem_cons_zero,List.getElem_cons_succ,packedCount_pack,List.length_ofFn]
    omega

theorem satCount_fp : UnaryFn satCount := by
  exact (UnaryFn.const 1).max rawSize_fp

theorem satCount_exact (s : SATInput) : satCount (satWord s) = max 1 (satSize s) := by
  rw [satCount,rawSize_exact]

theorem satSource_yes (s : SATInput) : (satSource s).yes ↔ satYes s := by
  unfold satSource
  split
  · rename_i h
    cases s with
    | cnf v cs =>
      have he : cs = [] := List.length_eq_zero_iff.mp (by rw [satSize] at h; omega)
      simp [he,Source.yes,satYes]
    | circuit v g gates out =>
      rw [satSize] at h
      have := out.isLt
      omega
  · rfl

theorem satSource_shape (s : SATInput) :
    (satSource s).k = max 1 (satSize s) ∧ (satSource s).V = 1 ∧ (satSource s).a = 3 := by
  unfold satSource
  split
  · rename_i h
    rw [h]
    exact ⟨rfl,rfl,rfl⟩
  · rename_i h
    exact ⟨(max_eq_right (show 1 ≤ satSize s by omega)).symm,rfl,rfl⟩

theorem sat_read {t : ℕ → ℕ} (ht : ∀ n : Word → ℕ, UnaryFn n → UnaryFn (fun w => t (n w)))
    (hpos : ∀ n, 1 ≤ n → 1 ≤ t n) (hle : ∀ n, 1 ≤ n → t n ≤ n) :
    Nonempty (Read satWord satSource (fun s => t (max 1 (satSize s))) 3) := by
  let b (w : Word) := if rawSize w = 0 then satBits (.cnf 1 []) else frameBody w
  have hb : b ∈ FP := (FPPred.eq rawSize_fp (UnaryFn.const 0)).ite_mem_FP
    (constFn_mem_FP _) frameBody_fp
  refine ⟨⟨fun w => pack [natBits 0,b w],satCount,fun _ => 1,fun w => t (satCount w),
    ?_,satCount_fp,UnaryFn.const _,ht _ satCount_fp,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact Cobham.appendFn_mem_FP (constFn_mem_FP (frame (natBits 0)))
      (Cobham.appendFn_mem_FP (frame_fp hb) (constFn_mem_FP []))
  · intro s
    simp only [b,rawSize_exact,satSource,Source.bits]
    split <;> simp only [satWord,(frame_split _ _).1]
  · exact fun s => (satCount_exact s).trans (satSource_shape s).1.symm
  · exact fun s => (satSource_shape s).2.1.symm
  · exact fun s => congrArg t (satCount_exact s)
  · exact fun s => (satSource_shape s).2.2
  · exact fun _ => .inl ⟨_,rfl⟩
  · intro s
    exact (satSource_shape s).2.1.symm.le
  · exact fun s => hpos _ (le_max_left _ _)
  · exact fun s => (hle _ (le_max_left _ _)).trans (satSource_shape s).1.symm.le

end SantaClaus.Trial
