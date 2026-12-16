import SantaClaus.Gap.ListData
import SantaClaus.Hardness.ScanControl

/-! Read the finite lists and the pairing of ports from a padded gap instance.
The input length bounds every scalar field after squaring. -/
noncomputable section
namespace SantaClaus.ListData
open Complexity

def scalarLimit (w : Word) := (w.length + 4)^2

def blockAt (w : Word) (i : ℕ) := fieldAt (fieldAt (frameBody w) 3) i

def addressAt (w : Word) (i a : ℕ) := fieldAt (fieldAt (blockAt w i) 3) a

def reader (w : Word) : ListData where
  K := cappedNat (fieldAt (frameBody w) 0) (scalarLimit w)
  H := cappedNat (fieldAt (frameBody w) 1) (scalarLimit w)
  d := cappedNat (fieldAt (frameBody w) 2) (scalarLimit w)
  width i := cappedNat (fieldAt (blockAt w i) 0) (scalarLimit w)
  count i := cappedNat (fieldAt (blockAt w i) 1) (scalarLimit w)
  bit i j a := (fieldAt (fieldAt (blockAt w i) 2) j)[a]?.getD false
  otherList i a := cappedNat (fieldAt (addressAt w i a) 0) (scalarLimit w)
  otherPort i a := cappedNat (fieldAt (addressAt w i a) 1) (scalarLimit w)

-- uses: frameBody_fp fieldAt_fp cappedNat_fp frame_split fieldAt_pack fieldAt_tab cappedNat_bits
theorem existsReader :
    ∃ r : Word → ListData, Computable r ∧
      ∀ x : GapSource, GapValid x → x.K^2 ≤ x.H → ∀ pad : Word,
        2^x.H ≤ pad.length → Fits (r (frame (gapBits x) ++ pad)) x := by
  refine ⟨reader,?_,?_⟩
  · have cap : UnaryFn scalarLimit :=
      ((UnaryFn.length id_mem_FP).add (UnaryFn.const 4)).pow_const 2
    have block {z : Word → Word} {i : Word → ℕ} (hz : z ∈ FP) (hi : UnaryFn i) :
        (fun w => blockAt (z w) (i w)) ∈ FP :=
      fieldAt_fp (fieldAt_fp (mem_FP_comp hz frameBody_fp) (UnaryFn.const 3)) hi
    have addr {z : Word → Word} {i a : Word → ℕ} (hz : z ∈ FP)
        (hi : UnaryFn i) (ha : UnaryFn a) : (fun w => addressAt (z w) (i w) (a w)) ∈ FP :=
      fieldAt_fp (fieldAt_fp (block hz hi) (UnaryFn.const 3)) ha
    exact {
      lists := cappedNat_fp (fieldAt_fp frameBody_fp (UnaryFn.const 0)) cap
      budget := cappedNat_fp (fieldAt_fp frameBody_fp (UnaryFn.const 1)) cap
      mode := cappedNat_fp (fieldAt_fp frameBody_fp (UnaryFn.const 2)) cap
      width := fun hz hi => cappedNat_fp (fieldAt_fp (block hz hi) (UnaryFn.const 0)) (cap.comp hz)
      count := fun hz hi => cappedNat_fp (fieldAt_fp (block hz hi) (UnaryFn.const 1)) (cap.comp hz)
      bit := fun hz hi hj ha => FPPred.getBit
        (fieldAt_fp (fieldAt_fp (block hz hi) (UnaryFn.const 2)) hj) ha
      otherList := fun hz hi ha => cappedNat_fp (fieldAt_fp (addr hz hi ha) (UnaryFn.const 0))
        (cap.comp hz)
      otherPort := fun hz hi ha => cappedNat_fp (fieldAt_fp (addr hz hi ha) (UnaryFn.const 1))
        (cap.comp hz)
    }
  · intro x hx hk pad hp
    let w := frame (gapBits x) ++ pad
    have hK := (Nat.le_self_pow (show 2 ≠ 0 by decide) x.K).trans hk
    have hL : 2^x.H ≤ w.length := hp.trans (by simp [w])
    have hH := (Nat.lt_two_pow_self : x.H < 2^x.H).le.trans hL
    have base : w.length + 4 ≤ scalarLimit w :=
      Nat.le_self_pow (show 2 ≠ 0 by decide) _
    have hw : ∀ i, x.width i ≤ scalarLimit w := by
      intro i
      rcases hx.2.2.2 with he|⟨_,p,hle,he⟩
      · have := he.2.1 i
        omega
      rw [he i]
      exact hle.trans ((Nat.mul_le_mul (show x.K ≤ w.length+4 by omega)
        (show x.H ≤ w.length+4 by omega)).trans_eq (sq _).symm)
    have hd : x.d ≤ scalarLimit w := by
      rcases hx.2.2.2 with ⟨h,_⟩|⟨h,_⟩ <;> omega
    let port (i : Fin x.K) (a : Fin (x.width i)) :=
      pack [natBits (x.mate ⟨i,a⟩).1.val, natBits (x.mate ⟨i,a⟩).2.val]
    let row (i : Fin x.K) := pack [natBits (x.width i), natBits (x.count i),
      tab (fun j => List.ofFn (x.entry i j)), tab (port i)]
    have source : frameBody w = pack [natBits x.K, natBits x.H, natBits x.d, tab row] :=
      (frame_split (gapBits x) pad).1
    have block (i : Fin x.K) : blockAt w i.val = row i := by
      rw [blockAt, source, fieldAt_pack _ 3 (by simp)]
      exact fieldAt_tab row i
    have mate (i : Fin x.K) (a : Fin (x.width i)) :
        addressAt w i.val a.val = port i a := by
      rw [addressAt, block]
      dsimp only [row]
      rw [fieldAt_pack _ 3 (by simp)]
      exact fieldAt_tab (port i) a
    change Fits (reader w) x
    constructor
    · simp only [reader, source]
      rw [fieldAt_pack _ 0 (by simp)]
      exact cappedNat_bits (by omega)
    · simp only [reader, source]
      rw [fieldAt_pack _ 1 (by simp)]
      exact cappedNat_bits (by omega)
    · simp only [reader, source]
      rw [fieldAt_pack _ 2 (by simp)]
      exact cappedNat_bits hd
    · intro i
      simp only [reader, block, row]
      rw [fieldAt_pack _ 0 (by simp)]
      exact cappedNat_bits (hw i)
    · intro i
      simp only [reader, block, row]
      rw [fieldAt_pack _ 1 (by simp)]
      have := (hx.2.2.1 i).2
      exact cappedNat_bits (by omega)
    · intro i j a
      simp only [reader, block, row]
      rw [fieldAt_pack _ 2 (by simp)]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, fieldAt_tab]
      rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
      rfl
    · intro i a
      simp only [reader, mate, port]
      rw [fieldAt_pack _ 0 (by simp)]
      exact cappedNat_bits ((x.mate ⟨i,a⟩).1.isLt.le.trans (by omega))
    · intro i a
      simp only [reader, mate, port]
      rw [fieldAt_pack _ 1 (by simp)]
      exact cappedNat_bits ((x.mate ⟨i,a⟩).2.isLt.le.trans (hw _))

end SantaClaus.ListData

