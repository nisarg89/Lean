import SantaClaus.Gap.IncidenceList
import Algorithms.SC.WordOps

/-! Materialize both incidence matrices in row-major order, retaining
the unsplit headers used by the two downstream output formats. -/
noncomputable section
namespace SantaClaus.IncidenceList
open Complexity FairDivision.Optimization.UniformLaxProgramFP ScheduleLayout
open scoped Classical

def bitEntry (p : Word → ℕ → ℕ → Prop) (z : Word) : Word :=
  flag (p (pairFst (pairFst z)) (pairSnd (pairFst z)).length (pairSnd z).length)

def flags (cnt : Word → ℕ) (p : Word → ℕ → ℕ → Prop) (z : Word) : Word :=
  emit cnt (fun y => frame (emit (fun u => width (pairFst u))
    (fun v => frame (bitEntry p v)) y)) z

def materialize (z : Word) : Word :=
  pack [fieldAt z 0, fieldAt z 1, fieldAt z 2, fieldAt z 3,
    flags (dim 0) gateHit z, flags slots slotHit z]

-- uses: emit_frames
theorem flags_exact (cnt : Word → ℕ) (p : Word → ℕ → ℕ → Prop)
    (z : Word) {n m : ℕ} (hc : cnt z = n) (hw : width z = m)
    (q : Fin n → Fin m → Prop) [∀ i, DecidablePred (q i)]
    (he : ∀ (i : Fin n) (j : Fin m), p z i j ↔ q i j) :
    flags cnt p z = tab (fun i => tab fun j => flag (q i j)) := by
  apply emit_frames cnt (fun y => emit (fun u => width (pairFst u))
    (fun v => frame (bitEntry p v)) y) z _ hc
  intro i
  apply emit_frames (fun u => width (pairFst u)) (bitEntry p) (child z i)
  · simp only [child, pairFst_pair, hw]
  · intro j
    simp only [bitEntry, child, pairFst_pair, pairSnd_pair, List.length_replicate]
    by_cases h : q i j
    · exact (ite_eq_left ((he _ _).mpr h)).trans (ite_eq_left h).symm
    · exact (ite_eq_right (mt (he _ _).mp h)).trans (ite_eq_right h).symm

set_option maxHeartbeats 1300000 in
-- uses: targets_fp
theorem materialize_fp : materialize ∈ FP := by
  obtain ⟨hG, hS, hw, hp⟩ := targets_fp
  have build {cnt : Word → ℕ} {p : Word → ℕ → ℕ → Prop} (h : UnaryFn cnt)
      (q : FPPred fun z => p (pairFst (pairFst z)) (pairSnd (pairFst z)).length
        (pairSnd z).length) : flags cnt p ∈ FP := by
    have hentry : bitEntry p ∈ FP := q.ite_mem_FP (constFn_mem_FP [true]) (constFn_mem_FP [])
    have hr : (fun w => emit (fun u => width (pairFst u))
        (fun v => frame (bitEntry p v)) w) ∈ FP := by
      refine mem_FP_of_eq (emit_fp hw.lift (frame_fp hentry)) ?_
      intro w
      rfl
    refine mem_FP_of_eq (emit_fp h (frame_fp hr)) ?_
    intro z
    rfl
  obtain ⟨hg, hs⟩ := hp (mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP)
    UnaryFn.index.lift UnaryFn.index
  have f (i : ℕ) := frame_fp (fieldAt_fp id_mem_FP (UnaryFn.const i))
  have f5 := Cobham.appendFn_mem_FP
    (frame_fp (build (p := slotHit) hS hs)) (constFn_mem_FP [])
  have f4 := Cobham.appendFn_mem_FP (frame_fp (build (p := gateHit) hG hg)) f5
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (f 0) (Cobham.appendFn_mem_FP (f 1)
    (Cobham.appendFn_mem_FP (f 2) (Cobham.appendFn_mem_FP (f 3) f4)))) ?_
  intro z
  rfl

-- uses: targets_exact dimensions flags_exact
theorem materialize_exact {N : WideNet} (t : Targets N) :
    materialize (source t) = wideBits N := by
  obtain ⟨hh,hg,hs,hw⟩ := IncidenceList.dimensions t
  obtain ⟨hg', hs'⟩ := targets_exact t
  have gates := flags_exact (dim 0) gateHit _ hg hw
    (fun j a => a ∈ N.choices j) hg'
  have slots' := flags_exact slots slotHit _ hs hw
    (fun j a => N.gift (finProdFinEquiv.symm j) = some a) hs'
  rw [materialize, gates, slots', hh 0 (by decide), hh 1 (by decide),
    hh 2 (by decide), hh 3 (by decide)]
  unfold wideBits
  rw [fieldAt_pack _ _ (by simp), fieldAt_pack _ _ (by simp),
    fieldAt_pack _ _ (by simp), fieldAt_pack _ _ (by simp)]
  rfl

end SantaClaus.IncidenceList
