import ArithmeticPrograms.Rational.UniformGridInput
import ArithmeticPrograms.CircuitCompiler.UniformBitblastMultiplyRequests
import ArithmeticPrograms.CircuitCompiler.RationalAIGGridInput

/-!
# Exact low-to-high cached atom installation for grid inputs

The native induction follows RationalAIGGridInput.atomPrefix itself. The
source retains a full raw address vector, initially false and updated at
the current public input index. The complete graph/cache, not only its
Boolean denotation, agrees after every installed atom.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformGridInput

open Complexity Std.Sat AIGRawBuilder UniformAIG UniformNatTable
open UniformBitblastFrames RationalAIGGridInput

variable {D M U W T : ℕ}

def parameters (T D M U W : ℕ) : Word := UniformNatTable.encode T [D,M,U,W]

def ParameterFits (T D M U W : ℕ) : Prop := D ≤ T ∧ M ≤ T ∧ U ≤ T ∧ W ≤ T

def Room (D M U W : ℕ) : Prop := D + U + 3 * (D * M.size) + 10 ≤ W

@[simp] theorem parameters_reads (h : ParameterFits T D M U W) :
    dimension (parameters T D M U W) = D ∧ sideLength (parameters T D M U W) = M ∧
    workingWidth (parameters T D M U W) = U ∧ tableWidth (parameters T D M U W) = W := by
  rcases h with ⟨hD,hM,hU,hW⟩
  simp [parameters, dimension, sideLength, workingWidth, tableWidth,
    UniformNatTable.slot_encode, min_eq_left hD, min_eq_left hM, min_eq_left hU, min_eq_left hW]

def nativeAtoms (K k : ℕ) : (Fin K → Wire) × AIG (Fin K) :=
  RationalAIGGridInput.atomPrefix K k AIG.empty

def atomCode (z : Word) (W K k : ℕ) : Word := pack z k 0
  (pair (UniformVectorTable.encode W (UniformVectorTable.addresses (nativeAtoms K k).1))
    (UniformAIG.encode W (nativeAtoms K k).2))

theorem nativeAtoms_size (K k : ℕ) : (nativeAtoms K k).2.decls.size ≤ 1 + k := by
  simpa [nativeAtoms, AIG.empty] using
    RationalAIGGridInput.atomPrefix_size K k (AIG.empty : AIG (Fin K))

theorem nativeAtoms_valid (K k : ℕ) : validWord (nativeAtoms K k).2 (nativeAtoms K k).1 := by
  exact (RationalAIGGridInput.atomPrefix_correct K k AIG.empty (fun _ => false)).1

@[simp] theorem emptyGraph_parameters (hFit : ParameterFits T D M U W) :
    emptyGraph (parameters T D M U W) = UniformAIG.encode W (AIG.empty : AIG (Fin (D*M.size))) := by
  have hRead := parameters_reads hFit
  rw [emptyGraph, UniformNatTable.produce_eq]
  simp [hRead.2.2.2, UniformAIG.encode, UniformAIG.fields, UniformAIG.scalar,
    UniformAIG.kind, UniformAIG.first, UniformAIG.second, UniformAIG.cacheFlag,
    AIG.empty, AIG.Cache.empty]
  rfl

theorem atomInit_code (hFit : ParameterFits T D M U W) :
    atomInit (parameters T D M U W) = atomCode (parameters T D M U W) W (D*M.size) 0 := by
  have hRead := parameters_reads hFit
  simp [atomInit, zeroAtoms, UniformVectorTable.produce_eq, atomCount,
    coordinateBits, hRead.1, hRead.2.1, hRead.2.2.2,
    atomCode, nativeAtoms, RationalAIGGridInput.atomPrefix, UniformVectorTable.addresses,
    RationalAIGBooleanCall.falseWire, emptyGraph_parameters hFit, Pure.pure, StateT.pure,
    List.ofFn_const]

private theorem nativeAtoms_succ (K k : ℕ) (hk : k < K) :
    nativeAtoms K (k + 1) =
      let old := nativeAtoms K k
      let result := RationalAIGGridInput.atom ⟨k, hk⟩ old.2
      (Function.update old.1 ⟨k, hk⟩ result.1, result.2) := by
  unfold nativeAtoms
  simp [RationalAIGGridInput.atomPrefix, hk, Bind.bind, Pure.pure, StateT.bind, StateT.pure]
  rcases RationalAIGGridInput.atomPrefix K k (AIG.empty : AIG (Fin K)) with ⟨bank, old⟩
  change (match RationalAIGGridInput.atom ⟨k, hk⟩ old with
    | (value, next) => (Function.update bank ⟨k, hk⟩ value, next)) = _
  cases RationalAIGGridInput.atom ⟨k, hk⟩ old
  rfl

theorem atomCall_code (hFit : ParameterFits T D M U W) (hRoom : Room D M U W)
    (k : ℕ) (hk : k < D*M.size) :
    atomCall (atomCode (parameters T D M U W) W (D*M.size) k) =
      UniformAIG.entryCode W ((nativeAtoms (D*M.size) k).2.mkAtomCached ⟨k,hk⟩) := by
  let z := parameters T D M U W
  let s := atomCode z W (D*M.size) k
  let aig := (nativeAtoms (D*M.size) k).2
  have hRead := parameters_reads hFit
  have hSize : aig.decls.size ≤ 1 + k := nativeAtoms_size _ _
  have hRoom' : D + U + 3 * (D*M.size) + 10 ≤ W := hRoom
  have hFits : UniformAIG.Fits W aig := fits_of_size aig (by omega) (by omega)
  have hSource : source s = z := by simp [s, atomCode]
  have hIndex : index s = k := by simp [s, atomCode]
  have hGraph : UniformBitblastFrames.graph s = UniformAIG.encode W aig := by
    simp [s, atomCode, aig]
  have hArguments : atomArguments s = UniformNatTable.encode W [k] := by
    rw [atomArguments, UniformNatTable.produce_eq, hSource, hRead.2.2.2]
    simp only [List.range_one, List.map_cons, List.map_nil, pairFst_pair, hIndex]
  change atomCall s = UniformAIG.entryCode W (aig.mkAtomCached ⟨k,hk⟩)
  rw [atomCall, Function.comp_apply, atomRequest, hGraph, hArguments]
  change UniformAIG.mkAtom (UniformAIG.atomRequest W aig k) = _
  exact mkAtom_correct aig ⟨k,hk⟩ hFits (by omega) (by omega)

theorem atomVector_code (hFit : ParameterFits T D M U W) (hRoom : Room D M U W)
    (k : ℕ) (hk : k < D*M.size) :
    atomVector (atomCode (parameters T D M U W) W (D*M.size) k) =
      UniformVectorTable.encode W (UniformVectorTable.addresses (nativeAtoms (D*M.size) (k+1)).1) := by
  let z := parameters T D M U W
  let K := D*M.size
  let s := atomCode z W K k
  let old := nativeAtoms K k
  have hRead := parameters_reads hFit
  have hSize : old.2.decls.size ≤ 1 + k := nativeAtoms_size K k
  have hRoom' : D + U + 3 * (D*M.size) + 10 ≤ W := hRoom
  have hK : K ≤ W := by dsimp [K]; omega
  have hAig : 2 * old.2.decls.size ≤ W := by dsimp [K] at *; omega
  have hRefs := UniformVectorTable.addresses_fit old.2 old.1 hAig (nativeAtoms_valid K k)
  have hSource : source s = z := by simp [s, atomCode]
  have hIndex : index s = k := by simp [s, atomCode]
  have hVector : vector s = UniformVectorTable.encode W (UniformVectorTable.addresses old.1) := by
    simp [s, atomCode, old]
  have hCount : atomCount z = K := by simp [atomCount, coordinateBits, K, z, hRead.1, hRead.2.1]
  change atomVector s = UniformVectorTable.encode W
    (UniformVectorTable.addresses (nativeAtoms K (k+1)).1)
  unfold atomVector
  rw [UniformVectorTable.produce_eq, hSource, hRead.2.2.2, hCount]
  apply congrArg (UniformVectorTable.encode W)
  unfold UniformVectorTable.addresses
  apply UniformBitblastMultiplyRequests.range_map_addresses
  intro i
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate, hIndex, hVector, nativeAtoms_succ K k hk]
  change (if i.val = k then atomAddress (pair s (List.replicate i.val true))
      else UniformVectorTable.get (UniformVectorTable.encode W (UniformVectorTable.addresses old.1)) i.val) =
    (Function.update old.1 ⟨k,hk⟩ (RationalAIGGridInput.atom ⟨k,hk⟩ old.2).1 i).val
  by_cases hi : i.val = k
  · have heq : i = ⟨k,hk⟩ := Fin.ext hi
    subst i
    simp only [ite_true, Function.update_self, atomAddress, Function.comp_apply, pairFst_pair]
    have hCall := atomCall_code hFit hRoom k hk
    change atomCall s = UniformAIG.entryCode W (old.2.mkAtomCached ⟨k,hk⟩) at hCall
    rw [hCall, resultWire_entryCode]
    simp [RationalAIGGridInput.atom, AIGRawBuilder.writeRef, UniformAIG.fanin_mk_value]
  · rw [ite_eq_right hi, Function.update_of_ne (show i ≠ ⟨k,hk⟩ from
      fun e => hi (congrArg Fin.val e))]
    exact UniformCompilerTemplate.vectorCode_get old.1 hK hRefs i

theorem atomStep_code (hFit : ParameterFits T D M U W) (hRoom : Room D M U W)
    (k : ℕ) (hk : k < D*M.size) :
    atomStep (atomCode (parameters T D M U W) W (D*M.size) k) =
      atomCode (parameters T D M U W) W (D*M.size) (k+1) := by
  let z := parameters T D M U W
  let K := D*M.size
  let s := atomCode z W K k
  have hRead := parameters_reads hFit
  have hSource : source s = z := by simp [s, atomCode]
  have hIndex : index s = k := by simp [s, atomCode]
  have hCount : atomCount z = K := by simp [atomCount, coordinateBits, K, z, hRead.1, hRead.2.1]
  change atomStep s = atomCode z W K (k+1)
  rw [atomStep, hIndex, hSource, hCount, ite_eq_left hk]
  have hVector := atomVector_code hFit hRoom k hk
  have hCall := atomCall_code hFit hRoom k hk
  change atomVector s = _ at hVector
  change atomCall s = _ at hCall
  rw [hVector, atomGraph, Function.comp_apply, hCall, resultGraph_entryCode]
  unfold atomCode
  rw [nativeAtoms_succ K k hk]
  rfl

theorem atomIterate_code (hFit : ParameterFits T D M U W) (hRoom : Room D M U W)
    (k : ℕ) (hk : k ≤ D*M.size) :
    atomStep^[k] (atomInit (parameters T D M U W)) =
      atomCode (parameters T D M U W) W (D*M.size) k := by
  induction k with
  | zero => exact atomInit_code hFit
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega), atomStep_code hFit hRoom k (by omega)]

theorem atomCode_length_le_cap (hFit : ParameterFits T D M U W) (hRoom : Room D M U W)
    (k : ℕ) (hk : k ≤ D*M.size) :
    (atomCode (parameters T D M U W) W (D*M.size) k).length ≤
      cap (parameters T D M U W) := by
  have hSize := nativeAtoms_size (D*M.size) k
  have hK : D*M.size ≤ W := by unfold Room at hRoom; omega
  have hW : W ≤ (parameters T D M U W).length := by
    have hWT := hFit.2.2.2
    simp [parameters, UniformNatTable.encode, pair_length, field_length]
    omega
  let L := (parameters T D M U W).length
  have hKL : D*M.size ≤ L := hK.trans hW
  have hkL : k ≤ L := hk.trans hKL
  have hSizeL : (nativeAtoms (D*M.size) k).2.decls.size ≤ L + 1 := by omega
  have hWK : W * (D*M.size) ≤ L * L := Nat.mul_le_mul hW hKL
  have hWS : W * (nativeAtoms (D*M.size) k).2.decls.size ≤ L * (L + 1) :=
    Nat.mul_le_mul hW hSizeL
  have hQuartic : 1 ≤ (L + 1)^4 := Nat.one_le_pow 4 (L + 1) (by omega)
  have hSquare : (L + 1)^2 ≤ (L + 1)^6 := by
    have h := Nat.mul_le_mul_left ((L + 1)^2) hQuartic
    rw [← pow_add] at h
    simpa using h
  simp only [atomCode, pack_length, pair_length, UniformVectorTable.encoded_length,
    UniformVectorTable.addresses_length, UniformAIG.encoded_length, cap]
  nlinarith

/-- Protected all-word atom installation reproduces the complete actual
native atomPrefix result on the canonical parameter table. -/
theorem atoms_code (hFit : ParameterFits T D M U W) (hRoom : Room D M U W) :
    atoms (parameters T D M U W) =
      atomCode (parameters T D M U W) W (D*M.size) (D*M.size) := by
  have hRead := parameters_reads hFit
  have hCount : atomCount (parameters T D M U W) = D*M.size := by
    simp [atomCount, coordinateBits, hRead.1, hRead.2.1]
  rw [atoms, UniformBoundedLoop.run_exact]
  · rw [hCount, atomIterate_code hFit hRoom _ le_rfl]
  · intro k hk
    rw [hCount] at hk
    rw [atomIterate_code hFit hRoom k hk]
    exact atomCode_length_le_cap hFit hRoom k hk

end FairDivision.Optimization.UniformGridInput
